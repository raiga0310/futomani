//! Enumerates bounded Boolean expressions and retains the first representative of each truth table.

use std::collections::HashSet;

use crate::ir::{CmpOp, Expr, Ty, Value, ValueExpr};
use crate::semantics::{assignments, inputs};

/// Visited portion of the bounded expression class at a fixed arity.
#[derive(Debug, PartialEq, Eq)]
pub struct CandidateSpace {
    pub(crate) arity: usize,
    pub(crate) max_nodes: usize,
    pub(crate) max_candidates: usize,
    pub(crate) domain_size: usize,
    candidates: Vec<Expr>,
    truncated: bool,
    generated_count: usize,
    over_cap: bool,
    /// Largest expression size whose nodes were all visited.
    ///
    /// Zero when the cap cut size 1, or when exploration was skipped.
    completed_size: usize,
    /// Expression size the cap cut, when enumeration stopped early.
    truncated_size: Option<usize>,
    /// Candidates retained from completed sizes.
    ///
    /// Candidates after this index were found inside the cut size.
    stable_candidates: usize,
}

impl CandidateSpace {
    /// Returns the earliest expression for each visited truth table, in enumeration order.
    #[must_use]
    pub fn candidates(&self) -> &[Expr] {
        &self.candidates
    }

    /// Returns whether the cap left at least one expression unvisited.
    #[must_use]
    pub fn truncated(&self) -> bool {
        self.truncated
    }

    /// Returns whether exploration was skipped entirely because the domain has more rows than the candidate checks range over, as in [`CandidateSpace::over_cap`].
    #[must_use]
    pub fn over_cap(&self) -> bool {
        self.over_cap
    }

    /// Counts visited expressions before truth-table deduplication.
    #[must_use]
    pub fn generated_count(&self) -> usize {
        self.generated_count
    }

    /// Returns the number of input assignments in the explored domain.
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    /// Returns the largest expression size that was fully visited.
    ///
    /// This is zero when the cap cut the first size, or when exploration
    /// was skipped because the domain is over the row cap.
    #[must_use]
    pub fn completed_size(&self) -> usize {
        self.completed_size
    }

    /// Returns the expression size the cap cut, if enumeration stopped early.
    #[must_use]
    pub fn truncated_size(&self) -> Option<usize> {
        self.truncated_size
    }

    /// Counts candidates retained from completed sizes.
    ///
    /// Candidates past this index were discovered inside [`Self::truncated_size`].
    /// When enumeration finishes, every retained candidate is stable.
    #[must_use]
    pub fn stable_candidate_count(&self) -> usize {
        self.stable_candidates
    }
}

fn fresh_space(
    arity: usize,
    max_nodes: usize,
    max_candidates: usize,
    domain_size: usize,
    over_cap: bool,
) -> CandidateSpace {
    CandidateSpace {
        arity,
        max_nodes,
        max_candidates,
        domain_size,
        candidates: Vec::new(),
        truncated: false,
        generated_count: 0,
        over_cap,
        completed_size: 0,
        truncated_size: None,
        stable_candidates: 0,
    }
}

fn close_space(space: &mut CandidateSpace) {
    space.completed_size = space.max_nodes;
    space.stable_candidates = space.candidates.len();
}

fn cut_space(space: &mut CandidateSpace, size: usize, stable_at_size: usize) {
    space.truncated = true;
    space.completed_size = size.saturating_sub(1);
    space.truncated_size = Some(size);
    space.stable_candidates = stable_at_size;
}

#[derive(Clone, Copy)]
enum Node {
    Lit(bool),
    Var(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
}

struct Entry {
    node: Node,
    table: u16,
}

/// Boolean candidates for an arity of one to four parameters.
///
/// # Panics
///
/// Panics unless the arity is 1 through 4. Tables are `u16`, so this
/// generator stays in that range. Zero parameters use [`generate_typed`].
#[expect(
    clippy::indexing_slicing,
    reason = "Completed layers append entries and offset boundaries together. Operand sizes reference completed layers, whose ranges contain only initialized entries."
)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "The arity guard bounds the mask width to 2–16. Layer partitions subtract only positive sizes from a larger size, and the count increments only below the cap."
)]
pub fn generate(arity: usize, max_nodes: usize, max_candidates: usize) -> CandidateSpace {
    fn to_expr(node: Node, entries: &[Entry]) -> Expr {
        let child = |index: usize| Box::new(to_expr(entries[index].node, entries));
        match node {
            Node::Lit(value) => Expr::Lit(value),
            Node::Var(index) => Expr::Var(index),
            Node::Not(index) => Expr::Not(child(index)),
            Node::And(left, right) => Expr::And(child(left), child(right)),
            Node::Or(left, right) => Expr::Or(child(left), child(right)),
        }
    }

    assert!(
        (1..=4).contains(&arity),
        "arity must be 1 through 4, got {arity}"
    );
    let mut space = fresh_space(arity, max_nodes, max_candidates, 1 << arity, false);
    let mut entries = Vec::<Entry>::new();
    let mut offsets = vec![0];
    let mut seen = HashSet::new();
    let mask = u16::MAX >> (16 - (1 << arity));
    let leaves = [Node::Lit(false), Node::Lit(true)]
        .into_iter()
        .chain((0..arity).map(Node::Var));

    for size in 1..=max_nodes {
        let stable_at_size = space.candidates.len();
        let mut layer = Vec::new();
        let nodes: Box<dyn Iterator<Item = Node>> = if size == 1 {
            Box::new(leaves.clone())
        } else {
            let indices = |size| offsets[size - 1]..offsets[size];
            let unary = indices(size - 1).map(Node::Not);
            let binary = (1..size - 1).flat_map(move |left_size| {
                let right = indices(size - 1 - left_size);
                indices(left_size).flat_map(move |left| {
                    right
                        .clone()
                        .flat_map(move |right| [Node::And(left, right), Node::Or(left, right)])
                })
            });
            Box::new(unary.chain(binary))
        };
        for node in nodes {
            if space.generated_count == max_candidates {
                cut_space(&mut space, size, stable_at_size);
                return space;
            }
            let table = match node {
                Node::Lit(false) => 0,
                Node::Lit(true) => mask,
                Node::Var(index) => inputs(arity).enumerate().fold(0, |table, (row, input)| {
                    let Some(&value) = input.get(index) else {
                        panic!("variable index {index} must be below arity {arity}");
                    };
                    table | (u16::from(value) << row)
                }),
                Node::Not(index) => !entries[index].table & mask,
                Node::And(left, right) => entries[left].table & entries[right].table,
                Node::Or(left, right) => entries[left].table | entries[right].table,
            };
            if seen.insert(table) {
                space.candidates.push(to_expr(node, &entries));
            }
            // Duplicate tables still occupy their structural position and count toward the cap.
            layer.push(Entry { node, table });
            space.generated_count += 1;
        }
        entries.extend(layer);
        offsets.push(entries.len());
    }
    close_space(&mut space);
    space
}

#[derive(Clone)]
enum TypedNode {
    Lit(bool),
    Var(usize),
    Pred(usize, Value),
    Cmp(usize, CmpOp, i128),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
}

struct TypedEntry {
    node: TypedNode,
    table: u64,
}

#[expect(
    clippy::indexing_slicing,
    reason = "Operand indices reference completed layers, whose entries are all initialized, as in generate."
)]
fn typed_to_expr(node: &TypedNode, entries: &[TypedEntry]) -> Expr {
    let child = |index: usize| Box::new(typed_to_expr(&entries[index].node, entries));
    match node {
        TypedNode::Lit(value) => Expr::Lit(*value),
        TypedNode::Var(index) => Expr::Var(*index),
        TypedNode::Pred(index, value) => Expr::Is(*index, value.clone()),
        TypedNode::Cmp(index, op, value) => Expr::Cmp(*index, *op, *value),
        TypedNode::Not(index) => Expr::Not(child(*index)),
        TypedNode::And(left, right) => Expr::And(child(*left), child(*right)),
        TypedNode::Or(left, right) => Expr::Or(child(*left), child(*right)),
    }
}

fn typed_row_table(rows: &[Vec<Value>], index: usize, expected: &Value) -> u64 {
    rows.iter().enumerate().fold(0, |table, (row, input)| {
        let Some(value) = input.get(index) else {
            panic!("variable index {index} must be below parameter count");
        };
        table | (u64::from(value == expected) << row)
    })
}

fn typed_cmp_table(rows: &[Vec<Value>], index: usize, op: CmpOp, expected: i128) -> u64 {
    rows.iter().enumerate().fold(0, |table, (row, input)| {
        let Some(Value::Int(value)) = input.get(index) else {
            panic!("variable index {index} must hold an integer value");
        };
        table | (u64::from(op.apply(*value, expected)) << row)
    })
}

#[expect(
    clippy::indexing_slicing,
    reason = "Operand indices reference completed layers, whose entries are all initialized, as in generate."
)]
fn typed_table(node: &TypedNode, entries: &[TypedEntry], rows: &[Vec<Value>], mask: u64) -> u64 {
    match node {
        TypedNode::Lit(false) => 0,
        TypedNode::Lit(true) => mask,
        TypedNode::Var(index) => typed_row_table(rows, *index, &Value::Bool(true)),
        TypedNode::Pred(index, value) => typed_row_table(rows, *index, value),
        TypedNode::Cmp(index, op, value) => typed_cmp_table(rows, *index, *op, *value),
        TypedNode::Not(index) => !entries[*index].table & mask,
        TypedNode::And(left, right) => entries[*left].table & entries[*right].table,
        TypedNode::Or(left, right) => entries[*left].table | entries[*right].table,
    }
}

fn typed_leaves(types: &[Ty]) -> Vec<TypedNode> {
    [TypedNode::Lit(false), TypedNode::Lit(true)]
        .into_iter()
        .chain(
            types
                .iter()
                .enumerate()
                .filter_map(|(index, ty)| ty.is_bool().then_some(TypedNode::Var(index))),
        )
        .collect()
}

/// The size-three atoms of the typed grammar, in parameter order.
fn typed_predicates(types: &[Ty]) -> Vec<TypedNode> {
    types
        .iter()
        .enumerate()
        .flat_map(|(index, ty)| {
            if !ty.supports_point_predicates() {
                return Vec::new();
            }
            ty.predicate_constants()
                .into_iter()
                .flat_map(|value| {
                    let mut atoms = vec![TypedNode::Pred(index, value.clone())];
                    if let Value::Int(cut) = value {
                        atoms.extend(
                            [CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge]
                                .into_iter()
                                .map(|op| TypedNode::Cmp(index, op, cut)),
                        );
                    }
                    atoms
                })
                .collect()
        })
        .collect()
}

/// The number of domain rows for the given parameter types, or `None` when the product overflows.
fn row_product(types: &[Ty]) -> Option<u64> {
    types
        .iter()
        .try_fold(1_u64, |size, ty| size.checked_mul(ty.domain_len()))
}

/// The output column of one valued node over the domain rows.
///
/// Zero parameters are the one empty row. The Boolean leaves are the two constants.
#[expect(
    clippy::indexing_slicing,
    reason = "Completed layers append entries and offset boundaries together, as in generate. Operand sizes reference completed layers, whose ranges contain only initialized entries."
)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "The guards bound rows to at most 64, so shifts stay below the u64 width. Layer partitions subtract only positive sizes from a larger size, and the count increments only below the cap."
)]
pub fn generate_typed(types: &[Ty], max_nodes: usize, max_candidates: usize) -> CandidateSpace {
    if types.iter().any(|ty| ty.unclaimed_type_name().is_some()) {
        return fresh_space(types.len(), max_nodes, max_candidates, 0, true);
    }
    let product = row_product(types);
    if product.is_none_or(|rows| rows > 64) {
        return fresh_space(
            types.len(),
            max_nodes,
            max_candidates,
            usize::try_from(product.unwrap_or(u64::MAX)).unwrap_or(usize::MAX),
            true,
        );
    }
    let rows = assignments(types);
    let mask = if rows.len() == 64 {
        u64::MAX
    } else {
        (1_u64 << rows.len()) - 1
    };
    let mut space = fresh_space(types.len(), max_nodes, max_candidates, rows.len(), false);
    let leaves = typed_leaves(types);
    let predicates = typed_predicates(types);
    let mut entries = Vec::<TypedEntry>::new();
    let mut offsets = vec![0];
    let mut seen = HashSet::new();

    for size in 1..=max_nodes {
        let stable_at_size = space.candidates.len();
        let mut layer = Vec::new();
        let nodes: Box<dyn Iterator<Item = TypedNode>> = if size == 1 {
            Box::new(leaves.clone().into_iter())
        } else {
            let indices = |size| offsets[size - 1]..offsets[size];
            let atoms: Box<dyn Iterator<Item = TypedNode>> = if size == 3 {
                Box::new(predicates.clone().into_iter())
            } else {
                Box::new(std::iter::empty())
            };
            let unary = indices(size - 1).map(TypedNode::Not);
            let binary = (1..size - 1).flat_map(move |left_size| {
                let right = indices(size - 1 - left_size);
                indices(left_size).flat_map(move |left| {
                    right.clone().flat_map(move |right| {
                        [TypedNode::And(left, right), TypedNode::Or(left, right)]
                    })
                })
            });
            Box::new(atoms.chain(unary).chain(binary))
        };
        for node in nodes {
            if space.generated_count == max_candidates {
                cut_space(&mut space, size, stable_at_size);
                return space;
            }
            let table = typed_table(&node, &entries, &rows, mask);
            if seen.insert(table) {
                space.candidates.push(typed_to_expr(&node, &entries));
            }
            // Duplicate tables still occupy their structural position and count toward the cap.
            layer.push(TypedEntry { node, table });
            space.generated_count += 1;
        }
        entries.extend(layer);
        offsets.push(entries.len());
    }
    close_space(&mut space);
    space
}

/// Exploration counts shared by the Boolean and valued candidate spaces, for report metadata.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SpaceSummary {
    /// Inclusive upper bound on candidate expression size.
    pub max_nodes: usize,
    /// Number of positional parameters available to candidates.
    pub arity: usize,
    /// Cap on expressions visited before deduplication.
    pub max_candidates: usize,
    /// Number of input assignments in the explored domain.
    pub domain_size: usize,
    /// Expressions visited before deduplication.
    pub generated_count: usize,
    /// Whether the cap prevented visiting the whole bounded class.
    pub truncated: bool,
}

impl CandidateSpace {
    pub(crate) fn summary(&self) -> SpaceSummary {
        SpaceSummary {
            max_nodes: self.max_nodes,
            arity: self.arity,
            max_candidates: self.max_candidates,
            domain_size: self.domain_size,
            generated_count: self.generated_count,
            truncated: self.truncated,
        }
    }
}

/// The result of enumerating valued candidates: one smallest expression per distinct output column over the full type domain.
#[derive(Debug, PartialEq, Eq)]
pub struct ValuedCandidateSpace {
    pub(crate) arity: usize,
    pub(crate) max_nodes: usize,
    pub(crate) max_candidates: usize,
    pub(crate) domain_size: usize,
    candidates: Vec<ValueExpr>,
    truncated: bool,
    generated_count: usize,
    over_cap: bool,
}

impl ValuedCandidateSpace {
    /// Returns the earliest expression for each visited output column, in enumeration order.
    #[must_use]
    pub fn candidates(&self) -> &[ValueExpr] {
        &self.candidates
    }

    /// Returns whether the cap left at least one expression unvisited.
    #[must_use]
    pub fn truncated(&self) -> bool {
        self.truncated
    }

    /// Returns whether exploration was skipped entirely because the domain has more rows than the candidate checks range over, as in [`CandidateSpace::over_cap`].
    #[must_use]
    pub fn over_cap(&self) -> bool {
        self.over_cap
    }

    /// Counts visited expressions before output deduplication.
    #[must_use]
    pub fn generated_count(&self) -> usize {
        self.generated_count
    }

    /// Returns the number of input assignments in the explored domain.
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    pub(crate) fn summary(&self) -> SpaceSummary {
        SpaceSummary {
            max_nodes: self.max_nodes,
            arity: self.arity,
            max_candidates: self.max_candidates,
            domain_size: self.domain_size,
            generated_count: self.generated_count,
            truncated: self.truncated,
        }
    }
}

#[derive(Clone)]
enum ValuedNode {
    Const(Value),
    Param(usize),
    If(Expr, usize, usize),
}

struct ValuedEntry {
    node: ValuedNode,
    outputs: Vec<Value>,
}

/// The output column of one valued node over the domain rows.
///
/// Zero parameters are the one empty row. Constants of the return type are the leaves.
#[expect(
    clippy::indexing_slicing,
    reason = "Completed layers append entries and offset boundaries together, as in generate_typed. Branch sizes reference completed layers, whose ranges contain only initialized entries."
)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "Size partitions subtract only positive sizes from a larger size, and the count increments only below the cap."
)]
pub fn generate_valued(
    types: &[Ty],
    return_ty: &Ty,
    constants: &[Value],
    max_nodes: usize,
    max_candidates: usize,
) -> ValuedCandidateSpace {
    if types.iter().any(|ty| ty.unclaimed_type_name().is_some()) {
        return ValuedCandidateSpace {
            arity: types.len(),
            max_nodes,
            max_candidates,
            domain_size: 0,
            candidates: Vec::new(),
            truncated: false,
            generated_count: 0,
            over_cap: true,
        };
    }
    let product = row_product(types);
    if product.is_none_or(|rows| rows > 64) {
        return ValuedCandidateSpace {
            arity: types.len(),
            max_nodes,
            max_candidates,
            domain_size: usize::try_from(product.unwrap_or(u64::MAX)).unwrap_or(usize::MAX),
            candidates: Vec::new(),
            truncated: false,
            generated_count: 0,
            over_cap: true,
        };
    }
    let rows = assignments(types);
    let (conditions, pool_truncated) = condition_pool(types, &rows, max_nodes, max_candidates);

    let mut space = ValuedCandidateSpace {
        arity: types.len(),
        max_nodes,
        max_candidates,
        domain_size: rows.len(),
        candidates: Vec::new(),
        truncated: pool_truncated,
        generated_count: 0,
        over_cap: false,
    };
    let mut entries = Vec::<ValuedEntry>::new();
    let mut offsets = vec![0];
    let mut seen = HashSet::new();

    for size in 1..=max_nodes {
        let mut layer = Vec::new();
        let nodes: Vec<ValuedNode> = if size == 1 {
            constants
                .iter()
                .cloned()
                .map(ValuedNode::Const)
                .chain(
                    types
                        .iter()
                        .enumerate()
                        .filter(|(_, ty)| ty.same_type(return_ty))
                        .map(|(index, _)| ValuedNode::Param(index)),
                )
                .collect()
        } else {
            let mut nodes = Vec::new();
            for (cond_size, pool) in conditions.iter().enumerate() {
                if cond_size == 0 || cond_size > size.saturating_sub(3) {
                    continue;
                }
                for then_size in 1..=(size - 2 - cond_size) {
                    let else_size = size - 1 - cond_size - then_size;
                    for (condition, _) in pool {
                        for then_index in offsets[then_size - 1]..offsets[then_size] {
                            for else_index in offsets[else_size - 1]..offsets[else_size] {
                                nodes.push(ValuedNode::If(
                                    condition.clone(),
                                    then_index,
                                    else_index,
                                ));
                            }
                        }
                    }
                }
            }
            nodes
        };
        for node in nodes {
            if space.generated_count == max_candidates {
                space.truncated = true;
                return space;
            }
            let outputs = valued_outputs(&node, &entries, &rows);
            if seen.insert(outputs.clone()) {
                space.candidates.push(to_value_expr(&node, &entries));
            }
            layer.push(ValuedEntry { node, outputs });
            space.generated_count += 1;
        }
        entries.extend(layer);
        offsets.push(entries.len());
    }
    space
}

/// Boolean candidate conditions grouped by node count, each with its truth table over the valued domain rows.
type ConditionPool = Vec<Vec<(Expr, Vec<bool>)>>;

/// The condition pool for valued generation: Boolean candidates over the same parameters, grouped by node count, each with its truth table over the same rows the valued outputs range over.
fn condition_pool(
    types: &[Ty],
    rows: &[Vec<Value>],
    max_nodes: usize,
    max_candidates: usize,
) -> (ConditionPool, bool) {
    let bool_space = if types.iter().all(Ty::is_bool) && (1..=4).contains(&types.len()) {
        generate(types.len(), max_nodes, max_candidates)
    } else {
        generate_typed(types, max_nodes, max_candidates)
    };
    let mut conditions: ConditionPool = vec![Vec::new(); max_nodes.saturating_add(1)];
    for candidate in bool_space.candidates() {
        let size = crate::ir::node_count(candidate);
        if let Some(pool) = conditions.get_mut(size) {
            pool.push((
                candidate.clone(),
                crate::semantics::behavior(candidate, rows),
            ));
        }
    }
    (conditions, bool_space.truncated())
}

#[expect(
    clippy::indexing_slicing,
    reason = "Branch indices reference completed layers, whose entries are all initialized, as in generate_valued."
)]
fn to_value_expr(node: &ValuedNode, entries: &[ValuedEntry]) -> ValueExpr {
    match node {
        ValuedNode::Const(value) => ValueExpr::Const(value.clone()),
        ValuedNode::Param(index) => ValueExpr::Param(*index),
        ValuedNode::If(condition, then_index, else_index) => ValueExpr::If(
            Box::new(condition.clone()),
            Box::new(to_value_expr(&entries[*then_index].node, entries)),
            Box::new(to_value_expr(&entries[*else_index].node, entries)),
        ),
    }
}

/// The output column of one valued node over the domain rows.
///
/// # Panics
///
/// Panics if a parameter index is outside a row.
#[expect(
    clippy::indexing_slicing,
    reason = "Branch indices reference completed layers, whose entries are all initialized, as in generate_valued."
)]
fn valued_outputs(node: &ValuedNode, entries: &[ValuedEntry], rows: &[Vec<Value>]) -> Vec<Value> {
    match node {
        ValuedNode::Const(value) => vec![value.clone(); rows.len()],
        ValuedNode::Param(index) => rows.iter().map(|row| row[*index].clone()).collect(),
        ValuedNode::If(condition, then_index, else_index) => {
            let table = crate::semantics::behavior(condition, rows);
            let then_outputs = &entries[*then_index].outputs;
            let else_outputs = &entries[*else_index].outputs;
            table
                .iter()
                .zip(then_outputs.iter().zip(else_outputs.iter()))
                .map(|(picked, (then_value, else_value))| {
                    if *picked {
                        then_value.clone()
                    } else {
                        else_value.clone()
                    }
                })
                .collect()
        }
    }
}
