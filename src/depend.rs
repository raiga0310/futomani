//! Length guards that decide where a literal slice index is live.

use std::collections::BTreeMap;

use crate::contract::{SkippedReason, SkippedTest, TestCase};
use crate::ir::{Body, CmpOp, Expr, Signature, Value, ValueExpr};

/// Sentence appended to the guarantee scope when short slices are excluded.
pub(crate) const DOMAIN_EXCLUSION: &str = "Lengths shorter than an unguarded slice index are outside the function domain and are excluded from this decomposition.";

/// Literal indices beyond this count are an extraction limit.
const MAX_LITERAL_INDICES: usize = 4;

/// One literal index the body reads, and the length it needs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct IndexPlan {
    /// Slice parameter.
    pub param: usize,
    /// Literal index.
    pub index: u32,
    /// Smallest length on which this index is live.
    pub reach: i128,
    /// The body evaluates this index without a sufficient length guard.
    pub unguarded: bool,
}

/// Why the index walk stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DependLimit {
    /// The body is outside the index fragment.
    Extraction(String),
    /// The walk could not settle a bound.
    Undetermined(String),
}

struct IndexRead {
    param: usize,
    index: u32,
    /// Proven minimum length at the read, when the path has one.
    min_len: Option<i128>,
}

/// Plans for every literal index in `body`, plus the domain floor of each slice that has an unguarded read.
pub(crate) fn index_plans(
    signature: &Signature,
    body: &Body,
) -> Result<Vec<IndexPlan>, DependLimit> {
    let mut reads = Vec::new();
    if let Some(precondition) = signature.precondition() {
        walk_expr(precondition, &BTreeMap::new(), &mut reads);
    }
    let initial = signature
        .precondition()
        .map(lower_bounds)
        .unwrap_or_default();
    match body {
        Body::Bool(expr) => walk_expr(expr, &initial, &mut reads),
        Body::Valued(expr) => walk_value(expr, &initial, &mut reads),
    }
    group_reads(reads)
}

/// Domain floors: parameter index to the shortest length still inside the function.
pub(crate) fn domain_floors(plans: &[IndexPlan]) -> BTreeMap<usize, i128> {
    let mut floors = BTreeMap::new();
    for plan in plans {
        if !plan.unguarded {
            continue;
        }
        floors
            .entry(plan.param)
            .and_modify(|current: &mut i128| *current = (*current).max(plan.reach))
            .or_insert(plan.reach);
    }
    floors
}

/// Removes tests whose slice is shorter than an unguarded index.
pub(crate) fn without_short_slices(
    floors: &BTreeMap<usize, i128>,
    tests: &[TestCase],
) -> (Vec<TestCase>, Vec<SkippedTest>) {
    if floors.is_empty() {
        return (tests.to_vec(), Vec::new());
    }
    let mut kept = Vec::new();
    let mut skipped = Vec::new();
    for test in tests {
        if slice_is_short(&test.inputs, floors) {
            skipped.push(SkippedTest {
                reason: SkippedReason::SliceTooShort,
                test: None,
            });
        } else {
            kept.push(test.clone());
        }
    }
    (kept, skipped)
}

fn slice_is_short(inputs: &[Value], floors: &BTreeMap<usize, i128>) -> bool {
    floors.iter().any(|(param, floor)| {
        let Some(Value::Slice(elements)) = inputs.get(*param) else {
            return false;
        };
        i128::try_from(elements.len())
            .ok()
            .is_none_or(|len| len < *floor)
    })
}

fn group_reads(reads: Vec<IndexRead>) -> Result<Vec<IndexPlan>, DependLimit> {
    let mut groups: BTreeMap<(usize, u32), Vec<Option<i128>>> = BTreeMap::new();
    for read in reads {
        groups
            .entry((read.param, read.index))
            .or_default()
            .push(read.min_len);
    }
    if groups.len() > MAX_LITERAL_INDICES {
        return Err(DependLimit::Extraction(
            "the body reads more than 4 literal slice indices".to_owned(),
        ));
    }
    let mut plans = Vec::new();
    for ((param, index), mins) in groups {
        let unguarded = mins.iter().any(|min| min.unwrap_or(0) <= i128::from(index));
        let reach = if unguarded {
            i128::from(index).checked_add(1).ok_or_else(|| {
                DependLimit::Undetermined("the index domain floor does not fit in i128".to_owned())
            })?
        } else {
            mins.into_iter().flatten().min().ok_or_else(|| {
                DependLimit::Undetermined("a guarded index has no length bound".to_owned())
            })?
        };
        plans.push(IndexPlan {
            param,
            index,
            reach,
            unguarded,
        });
    }
    Ok(plans)
}

fn walk_value(expr: &ValueExpr, env: &BTreeMap<usize, i128>, reads: &mut Vec<IndexRead>) {
    match expr {
        ValueExpr::If(condition, then_branch, else_branch) => {
            walk_expr(condition, env, reads);
            let then_env = merge_max(env.clone(), lower_bounds(condition));
            walk_value(then_branch, &then_env, reads);
            let else_env = merge_max(env.clone(), negated_lower(condition));
            walk_value(else_branch, &else_env, reads);
        }
        ValueExpr::Seq(elements) => {
            for element in elements {
                walk_value(element, env, reads);
            }
        }
        ValueExpr::Record { fields, .. } => {
            for (_, field) in fields {
                walk_value(field, env, reads);
            }
        }
        ValueExpr::Ctor { payload, .. } => walk_value(payload, env, reads),
        ValueExpr::EnumCtor { payloads, .. } => {
            for payload in payloads {
                walk_value(payload, env, reads);
            }
        }
        ValueExpr::Const(_)
        | ValueExpr::Param(_)
        | ValueExpr::Arith(_)
        | ValueExpr::Panic
        | ValueExpr::Payload { .. }
        | ValueExpr::Unread(_) => {}
    }
}

fn walk_expr(expr: &Expr, env: &BTreeMap<usize, i128>, reads: &mut Vec<IndexRead>) {
    match expr {
        Expr::IndexCmp { param, index, .. } | Expr::IndexEq { param, index, .. } => {
            reads.push(IndexRead {
                param: *param,
                index: *index,
                min_len: env.get(param).copied(),
            });
        }
        Expr::Not(inner) => walk_expr(inner, env, reads),
        Expr::And(left, right) => {
            walk_expr(left, env, reads);
            let right_env = merge_max(env.clone(), lower_bounds(left));
            walk_expr(right, &right_env, reads);
        }
        Expr::Or(left, right) => {
            walk_expr(left, env, reads);
            let right_env = merge_max(env.clone(), negated_lower(left));
            walk_expr(right, &right_env, reads);
        }
        Expr::Lit(_)
        | Expr::Var(_)
        | Expr::Is(_, _)
        | Expr::Cmp(_, _, _)
        | Expr::Rel(..)
        | Expr::Rem { .. }
        | Expr::LenCmp { .. }
        | Expr::LenEq { .. }
        | Expr::Sorted(_)
        | Expr::Contains { .. }
        | Expr::ContainsParam { .. }
        | Expr::Quant { .. }
        | Expr::Tag { .. }
        | Expr::PayloadCmp { .. }
        | Expr::PayloadEq { .. }
        | Expr::PayloadIs { .. }
        | Expr::PayloadSame { .. } => {}
    }
}

/// Lengths that hold whenever `expr` is true.
fn lower_bounds(expr: &Expr) -> BTreeMap<usize, i128> {
    match expr {
        Expr::LenCmp { param, op, value } => match op {
            CmpOp::Gt => bound_at(*param, value.checked_add(1)),
            CmpOp::Ge => bound_at(*param, Some(*value)),
            CmpOp::Lt | CmpOp::Le => BTreeMap::new(),
        },
        Expr::LenEq { param, value } => bound_at(*param, Some(*value)),
        Expr::Not(inner) => negated_lower(inner),
        Expr::And(left, right) => merge_max(lower_bounds(left), lower_bounds(right)),
        Expr::Or(left, right) => intersect_min(&lower_bounds(left), &lower_bounds(right)),
        Expr::Lit(_)
        | Expr::Var(_)
        | Expr::Is(_, _)
        | Expr::Cmp(_, _, _)
        | Expr::Rel(..)
        | Expr::Rem { .. }
        | Expr::Sorted(_)
        | Expr::Contains { .. }
        | Expr::ContainsParam { .. }
        | Expr::Quant { .. }
        | Expr::Tag { .. }
        | Expr::PayloadCmp { .. }
        | Expr::PayloadEq { .. }
        | Expr::PayloadIs { .. }
        | Expr::PayloadSame { .. }
        | Expr::IndexCmp { .. }
        | Expr::IndexEq { .. } => BTreeMap::new(),
    }
}

/// Lengths that hold whenever `expr` is false.
fn negated_lower(expr: &Expr) -> BTreeMap<usize, i128> {
    match expr {
        Expr::LenCmp { param, op, value } => match op {
            CmpOp::Lt => bound_at(*param, Some(*value)),
            CmpOp::Le => bound_at(*param, value.checked_add(1)),
            CmpOp::Gt | CmpOp::Ge => BTreeMap::new(),
        },
        Expr::LenEq { param, value } if *value == 0 => bound_at(*param, Some(1)),
        Expr::Not(inner) => lower_bounds(inner),
        Expr::And(left, right) => intersect_min(&negated_lower(left), &negated_lower(right)),
        Expr::Or(left, right) => merge_max(negated_lower(left), negated_lower(right)),
        Expr::LenEq { .. }
        | Expr::Lit(_)
        | Expr::Var(_)
        | Expr::Is(_, _)
        | Expr::Cmp(_, _, _)
        | Expr::Rel(..)
        | Expr::Rem { .. }
        | Expr::Sorted(_)
        | Expr::Contains { .. }
        | Expr::ContainsParam { .. }
        | Expr::Quant { .. }
        | Expr::Tag { .. }
        | Expr::PayloadCmp { .. }
        | Expr::PayloadEq { .. }
        | Expr::PayloadIs { .. }
        | Expr::PayloadSame { .. }
        | Expr::IndexCmp { .. }
        | Expr::IndexEq { .. } => BTreeMap::new(),
    }
}

fn bound_at(param: usize, bound: Option<i128>) -> BTreeMap<usize, i128> {
    let mut bounds = BTreeMap::new();
    if let Some(bound) = bound {
        bounds.insert(param, bound);
    }
    bounds
}

fn merge_max(
    mut left: BTreeMap<usize, i128>,
    right: BTreeMap<usize, i128>,
) -> BTreeMap<usize, i128> {
    for (param, bound) in right {
        left.entry(param)
            .and_modify(|current| *current = (*current).max(bound))
            .or_insert(bound);
    }
    left
}

fn intersect_min(
    left: &BTreeMap<usize, i128>,
    right: &BTreeMap<usize, i128>,
) -> BTreeMap<usize, i128> {
    let mut out = BTreeMap::new();
    for (param, left_bound) in left {
        let Some(right_bound) = right.get(param) else {
            continue;
        };
        out.insert(*param, (*left_bound).min(*right_bound));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn index_gt(index: u32, value: i128) -> Expr {
        Expr::IndexCmp {
            param: 0,
            index,
            op: CmpOp::Gt,
            value,
        }
    }

    fn len_gt(value: i128) -> Expr {
        Expr::LenCmp {
            param: 0,
            op: CmpOp::Gt,
            value,
        }
    }

    fn reads_of(expr: &Expr) -> Vec<IndexRead> {
        let mut reads = Vec::new();
        walk_expr(expr, &BTreeMap::new(), &mut reads);
        reads
    }

    #[test]
    fn conjunction_strengthens_the_right_hand_index() {
        let expr = Expr::And(Box::new(len_gt(0)), Box::new(index_gt(0, 0)));
        let reads = reads_of(&expr);
        assert_eq!(reads.len(), 1);
        assert_eq!(reads[0].min_len, Some(1));
    }

    #[test]
    fn disjunction_carries_the_negated_length_bound() {
        let expr = Expr::Or(
            Box::new(Expr::LenEq { param: 0, value: 0 }),
            Box::new(index_gt(0, 0)),
        );
        let reads = reads_of(&expr);
        assert_eq!(reads[0].min_len, Some(1));
    }

    #[test]
    fn an_index_on_the_left_of_or_is_unguarded() {
        let expr = Expr::Or(
            Box::new(index_gt(0, 0)),
            Box::new(Expr::LenEq { param: 0, value: 0 }),
        );
        let reads = reads_of(&expr);
        assert_eq!(reads[0].min_len, None);
    }

    #[test]
    fn two_indices_under_len_gt_one_both_reach_two() {
        let expr = Expr::And(
            Box::new(len_gt(1)),
            Box::new(Expr::And(
                Box::new(index_gt(0, 0)),
                Box::new(index_gt(1, 0)),
            )),
        );
        let reads = reads_of(&expr);
        assert_eq!(reads.len(), 2);
        assert!(reads.iter().all(|read| read.min_len == Some(2)));
    }
}
