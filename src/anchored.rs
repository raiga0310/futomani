//! Cell decomposition read from the implementation's own predicates.

use std::collections::{BTreeMap, BTreeSet};

use crate::contract::{DiagnosticStatus, TestCase};
use crate::depend::{self, IndexPlan};
use crate::ir::{
    Arith, ArithOp, Body, CmpOp, ElementPred, Expr, FloatPoint, PayloadNest, PayloadSide,
    QuantKind, RecordForm, RemKind, Signature, TagKind, Ty, Value, ValueExpr, arith_is_constant,
    enum_field_value, integer_type_bounds, render_arith, render_element_pred, render_sequence,
};
use crate::semantics::eval;
use crate::slice::{self, LenRange, QuantNeed, QuantState, SliceProjection};

/// Upper bound on the product of axis lengths.
const CELL_CAP: usize = 4096;

/// Sentinel stored for an axis that is inactive in a dependent cell.
const INACTIVE: usize = usize::MAX;

/// Note recorded when unguarded indices exclude short slices.
pub(crate) use crate::depend::DOMAIN_EXCLUSION;

/// Remainder periods above this are not grouped.
const LCM_CAP: i64 = 1_000_000;

/// Japanese tag for a body the decomposition cannot read.
pub const TAG_EXTRACTION: &str = "抽出の限界";

/// Japanese tag for a decomposition that was read but not settled.
pub const TAG_UNDETERMINED: &str = "読めたが未決定";

/// Why an anchored check is unknown.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ReasonTag {
    /// The implementation could not be read as a decomposition.
    ExtractionLimit,
    /// The decomposition was read, but the tests do not settle it.
    Undetermined,
}

/// How far predicate extraction got.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct Decomposition {
    /// Whether every predicate the body uses was turned into cells.
    pub complete: bool,
    /// Number of cells, when the product was built.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cell_count: Option<usize>,
    /// Factual notes. Empty when extraction finished quietly.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    /// Axes of a model that was fully built.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub axes: Option<Vec<DecompositionAxis>>,
    /// Cells of that model, in the same order as the text.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cells: Option<Vec<DecompositionCell>>,
}

/// One axis of a fully built decomposition.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct DecompositionAxis {
    /// Name the cell text writes for this axis.
    pub parameter: String,
    /// Segments in the order a cell's indices use.
    pub segments: Vec<DecompositionSegment>,
}

/// One segment of an axis.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct DecompositionSegment {
    /// Fragment joined into a cell's text description.
    pub label: String,
}

/// One cell of a fully built decomposition.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct DecompositionCell {
    /// Segment index on each axis, in [`DecompositionAxis`] order.
    pub segments: Vec<usize>,
    /// Whether a readable test input falls in this cell.
    pub witnessed: bool,
    /// Behavior notation for the cell.
    pub label: Option<String>,
    /// Call written on this cell's `Suggested input:` line.
    pub suggestion: Option<String>,
}

/// Inclusive range of undetermined coordinates.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct UndeterminedRange {
    /// Inclusive lower end, or `None` when that end is open.
    #[serde(serialize_with = "crate::ir::serialize_optional_int")]
    pub from: Option<i128>,
    /// Inclusive upper end, or `None` when that end is open.
    #[serde(serialize_with = "crate::ir::serialize_optional_int")]
    pub to: Option<i128>,
}

/// Undetermined coordinate ranges of one parameter.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct UndeterminedParameter {
    /// Parameter name as the boundary line writes it.
    pub parameter: String,
    /// Ranges in the order the boundary lines name them.
    pub ranges: Vec<UndeterminedRange>,
}

/// Lines of evidence for one anchored check.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, Default)]
pub struct AnchoredEvidence {
    /// Report lines, in display order.
    pub lines: Vec<String>,
    /// Undetermined ranges from coordinate determination.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub undetermined: Vec<UndeterminedParameter>,
}

/// Whether the suite can be judged, or a prior check blocks it.
#[derive(Debug)]
pub(crate) enum SuiteGate {
    /// Consistency passed and at least the readable-suite rules allow a verdict.
    Ready,
    /// Tests mention the target, but none could be read.
    Unreadable { reason: String },
    /// The same input is required to produce two outputs.
    Inconsistent,
}

/// One anchored check before it is wrapped in [`crate::analyzer::Check`].
#[derive(Debug, Clone)]
pub(crate) struct RawCheck {
    pub status: DiagnosticStatus,
    pub reason: Option<String>,
    pub reason_tag: Option<ReasonTag>,
    pub lines: Vec<String>,
    pub undetermined: Vec<UndeterminedParameter>,
}

/// The anchored checks for one signature.
#[derive(Debug)]
pub(crate) struct Diagnosis {
    pub decomposition: Decomposition,
    pub feasibility: RawCheck,
    pub type_determination: Option<RawCheck>,
    pub coordinate_determination: Option<RawCheck>,
    pub partition_determination: Option<RawCheck>,
    /// A value test sits in a panics cell, or a panic witness sits in a value cell.
    pub kind_mismatch: Option<String>,
}

/// Sentence printed with every partition verdict, including a pass.
const PARTITION_SCOPE: &str = "This check decides which shape sits on which cell and whether boundary positions are pinned. The value a non-constant shape takes at an untested point is outside this check.";

/// Scope sentence for a record return, used instead of [`PARTITION_SCOPE`].
const RECORD_PARTITION_SCOPE: &str = "This check decides which record sits on which cell and whether boundary positions are pinned. The value a non-constant field takes at an untested point is outside this check.";

/// Scope sentence for a tuple return, same rank as [`RECORD_PARTITION_SCOPE`].
const TUPLE_PARTITION_SCOPE: &str = "This check decides which tuple sits on which cell and whether boundary positions are pinned. The value a non-constant element takes at an untested point is outside this check.";

/// Which partition sentence a non-Boolean return uses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PartitionScope {
    /// A scalar value return, including `String`.
    Value,
    /// A named-field struct.
    Record,
    /// A tuple carried by the record shape.
    Tuple,
}

fn partition_scope(ty: &Ty) -> PartitionScope {
    if ty.is_tuple() {
        PartitionScope::Tuple
    } else if ty.is_record() {
        PartitionScope::Record
    } else {
        PartitionScope::Value
    }
}

fn partition_sentence(scope: PartitionScope) -> &'static str {
    match scope {
        PartitionScope::Record => RECORD_PARTITION_SCOPE,
        PartitionScope::Tuple => TUPLE_PARTITION_SCOPE,
        PartitionScope::Value => PARTITION_SCOPE,
    }
}

/// Diagnose the anchored checks.
#[must_use]
pub(crate) fn diagnose(
    signature: &Signature,
    body: Result<&Body, &str>,
    tests: &[TestCase],
    gate: SuiteGate,
) -> Diagnosis {
    let bool_return = signature.return_ty().is_bool();
    let scope = partition_scope(signature.return_ty());
    let body = match body {
        Ok(body) => body,
        Err(reason) => {
            return failed(bool_return, scope, ReasonTag::ExtractionLimit, reason);
        }
    };
    let model = match build_model(signature, body) {
        Ok(model) => model,
        Err(limit) => {
            return failed(bool_return, scope, limit.tag(), limit.detail());
        }
    };
    let mut diagnosis = judge(signature, &model, tests, gate, bool_return, scope);
    diagnosis.kind_mismatch = kind_mismatch_reason(signature, &model, tests);
    if let Some(reason) = unread_value(body) {
        diagnosis.decomposition.complete = false;
        diagnosis.decomposition.notes.push(format!(
            "a panic cell was kept, but the value shape was not read: {reason}"
        ));
    }
    if index_plans_exclude(signature, body) {
        diagnosis
            .decomposition
            .notes
            .push(DOMAIN_EXCLUSION.to_owned());
    }
    if diagnosis.decomposition.complete {
        diagnosis
            .decomposition
            .notes
            .extend(overflow_notes(signature, body, &model));
    }
    diagnosis
}

/// The first branch whose value shape was not read.
///
/// A panic split can succeed while the other branch cannot. That branch
/// stays in the cell product, and the decomposition is marked incomplete.
fn unread_value(body: &Body) -> Option<&str> {
    let Body::Valued(expr) = body else {
        return None;
    };
    unread_expr(expr)
}

fn unread_expr(expr: &ValueExpr) -> Option<&str> {
    match expr {
        ValueExpr::Unread(reason) => Some(reason.as_str()),
        ValueExpr::If(_, then_branch, else_branch) => {
            unread_expr(then_branch).or_else(|| unread_expr(else_branch))
        }
        ValueExpr::Seq(elements) => elements.iter().find_map(unread_expr),
        ValueExpr::Record { fields, .. } => fields.iter().find_map(|(_, field)| unread_expr(field)),
        ValueExpr::Ctor { payload, .. } => unread_expr(payload),
        ValueExpr::EnumCtor { payloads, .. } => payloads.iter().find_map(unread_expr),
        ValueExpr::Const(_)
        | ValueExpr::Param(_)
        | ValueExpr::Arith(_)
        | ValueExpr::Panic
        | ValueExpr::Payload { .. } => None,
    }
}

/// Notes for source arithmetic that can leave its operand type inside a cell.
///
/// The cell's success or failure stays the mathematical integer result.
/// [`Arith::Wide`] is the method-lowered carrier and is not a source operator.
fn overflow_notes(signature: &Signature, body: &Body, model: &Model) -> Vec<String> {
    let Body::Valued(expr) = body else {
        return Vec::new();
    };
    let mut notes = Vec::new();
    for cell in &model.cells {
        let ranges = param_ranges(model, cell);
        let mut expressions = Vec::new();
        collect_live_overflows(
            expr,
            &cell.representative,
            signature,
            &ranges,
            &mut expressions,
        );
        if expressions.is_empty() {
            continue;
        }
        let listed = expressions
            .iter()
            .map(|text| format!("`{text}`"))
            .collect::<Vec<_>>()
            .join(", ");
        notes.push(format!(
            "{}: {listed} can overflow in this range",
            cell.label
        ));
    }
    notes
}

fn param_ranges(model: &Model, cell: &ProductCell) -> BTreeMap<usize, (i128, i128)> {
    let mut ranges = BTreeMap::new();
    for (position, chosen) in cell.axis_index.iter().enumerate() {
        if *chosen == INACTIVE {
            continue;
        }
        let Some(axis) = model.axes.get(position) else {
            continue;
        };
        let Some(axis_cell) = axis.cells.get(*chosen) else {
            continue;
        };
        match (&axis.source, &axis_cell.kind) {
            (AxisSource::Param(param), AxisKind::Integer { interval, .. }) => {
                let Some(span) = axis.span else {
                    continue;
                };
                let Some(bounds) = closed_bounds(*interval, span) else {
                    continue;
                };
                ranges.entry(*param).or_insert(bounds);
            }
            (AxisSource::Zone { params, spans, .. }, AxisKind::Zone { intervals, .. }) => {
                for ((param, span), interval) in params.iter().zip(spans).zip(intervals) {
                    let Some(bounds) = closed_bounds(*interval, *span) else {
                        continue;
                    };
                    ranges.entry(*param).or_insert(bounds);
                }
            }
            _ => {}
        }
    }
    ranges
}

fn collect_live_overflows(
    expr: &ValueExpr,
    inputs: &[Value],
    signature: &Signature,
    ranges: &BTreeMap<usize, (i128, i128)>,
    found: &mut Vec<String>,
) {
    match expr {
        ValueExpr::Const(_)
        | ValueExpr::Param(_)
        | ValueExpr::Panic
        | ValueExpr::Payload { .. }
        | ValueExpr::Unread(_) => {}
        ValueExpr::Arith(arith) => collect_arith_overflows(arith, signature, ranges, found),
        ValueExpr::If(condition, then_branch, else_branch) => {
            let branch = if eval(condition, inputs) {
                then_branch
            } else {
                else_branch
            };
            collect_live_overflows(branch, inputs, signature, ranges, found);
        }
        ValueExpr::Seq(elements) => {
            for element in elements {
                collect_live_overflows(element, inputs, signature, ranges, found);
            }
        }
        ValueExpr::Record { fields, .. } => {
            for (_, field) in fields {
                collect_live_overflows(field, inputs, signature, ranges, found);
            }
        }
        ValueExpr::Ctor { payload, .. } => {
            collect_live_overflows(payload, inputs, signature, ranges, found);
        }
        ValueExpr::EnumCtor { payloads, .. } => {
            for payload in payloads {
                collect_live_overflows(payload, inputs, signature, ranges, found);
            }
        }
    }
}

fn collect_arith_overflows(
    arith: &Arith,
    signature: &Signature,
    ranges: &BTreeMap<usize, (i128, i128)>,
    found: &mut Vec<String>,
) {
    match arith {
        Arith::Wide(_) | Arith::Lit(_) | Arith::Param(_) => {}
        Arith::Neg(inner) => {
            collect_arith_overflows(inner, signature, ranges, found);
            if neg_can_overflow(inner, signature, ranges) {
                push_overflow(found, render_arith(arith, signature.params()));
            }
        }
        Arith::Bin(op, left, right) => {
            collect_arith_overflows(left, signature, ranges, found);
            collect_arith_overflows(right, signature, ranges, found);
            if matches!(op, ArithOp::Add | ArithOp::Sub | ArithOp::Mul)
                && bin_can_overflow(*op, left, right, signature, ranges)
            {
                push_overflow(found, render_arith(arith, signature.params()));
            }
        }
    }
}

fn push_overflow(found: &mut Vec<String>, text: String) {
    if !found.iter().any(|held| held == &text) {
        found.push(text);
    }
}

fn neg_can_overflow(
    inner: &Arith,
    signature: &Signature,
    ranges: &BTreeMap<usize, (i128, i128)>,
) -> bool {
    let Some(limits) = carrier_limits(inner, signature) else {
        return false;
    };
    let Some((lo, hi)) = arith_interval(inner, ranges) else {
        return false;
    };
    match (hi.checked_neg(), lo.checked_neg()) {
        (Some(neg_lo), Some(neg_hi)) => exceeds(neg_lo, neg_hi, limits),
        _ => true,
    }
}

fn bin_can_overflow(
    op: ArithOp,
    left: &Arith,
    right: &Arith,
    signature: &Signature,
    ranges: &BTreeMap<usize, (i128, i128)>,
) -> bool {
    let whole = Arith::Bin(op, Box::new(left.clone()), Box::new(right.clone()));
    let Some(limits) = carrier_limits(&whole, signature) else {
        return false;
    };
    let (Some((left_lo, left_hi)), Some((right_lo, right_hi))) =
        (arith_interval(left, ranges), arith_interval(right, ranges))
    else {
        return false;
    };
    match op {
        ArithOp::Add => match (left_lo.checked_add(right_lo), left_hi.checked_add(right_hi)) {
            (Some(lo), Some(hi)) => exceeds(lo, hi, limits),
            _ => true,
        },
        ArithOp::Sub => match (left_lo.checked_sub(right_hi), left_hi.checked_sub(right_lo)) {
            (Some(lo), Some(hi)) => exceeds(lo, hi, limits),
            _ => true,
        },
        ArithOp::Mul => mul_exceeds(left_lo, left_hi, right_lo, right_hi, limits),
        ArithOp::Div | ArithOp::Rem => false,
    }
}

fn mul_exceeds(
    left_lo: i128,
    left_hi: i128,
    right_lo: i128,
    right_hi: i128,
    limits: crate::ir::IntLimits,
) -> bool {
    let corners = [
        left_lo.checked_mul(right_lo),
        left_lo.checked_mul(right_hi),
        left_hi.checked_mul(right_lo),
        left_hi.checked_mul(right_hi),
    ];
    if corners.iter().any(Option::is_none) {
        return true;
    }
    let mut lo = i128::MAX;
    let mut hi = i128::MIN;
    for corner in corners.into_iter().flatten() {
        lo = lo.min(corner);
        hi = hi.max(corner);
    }
    exceeds(lo, hi, limits)
}

fn exceeds(lo: i128, hi: i128, limits: crate::ir::IntLimits) -> bool {
    let Some(max) = limits.max else {
        return lo < limits.min;
    };
    lo < limits.min || hi > max
}

fn carrier_limits(arith: &Arith, signature: &Signature) -> Option<crate::ir::IntLimits> {
    if let Some(index) = first_arith_param(arith) {
        return int_ty_limits(signature.param_types().get(index)?);
    }
    int_ty_limits(signature.return_ty()).or_else(|| match signature.return_ty() {
        Ty::Option(inner) => int_ty_limits(inner),
        _ => None,
    })
}

fn int_ty_limits(ty: &Ty) -> Option<crate::ir::IntLimits> {
    let Ty::Int { name, .. } = ty else {
        return None;
    };
    integer_type_bounds(name)
}

fn first_arith_param(arith: &Arith) -> Option<usize> {
    match arith {
        Arith::Param(index) => Some(*index),
        Arith::Wide(inner) | Arith::Neg(inner) => first_arith_param(inner),
        Arith::Bin(_, left, right) => first_arith_param(left).or_else(|| first_arith_param(right)),
        Arith::Lit(_) => None,
    }
}

fn arith_interval(arith: &Arith, ranges: &BTreeMap<usize, (i128, i128)>) -> Option<(i128, i128)> {
    match arith {
        Arith::Wide(inner) => arith_interval(inner, ranges),
        Arith::Lit(value) => Some((*value, *value)),
        Arith::Param(index) => ranges.get(index).copied(),
        Arith::Neg(inner) => {
            let (lo, hi) = arith_interval(inner, ranges)?;
            Some((hi.checked_neg()?, lo.checked_neg()?))
        }
        Arith::Bin(op, left, right) => {
            let (left_lo, left_hi) = arith_interval(left, ranges)?;
            let (right_lo, right_hi) = arith_interval(right, ranges)?;
            match op {
                ArithOp::Add => Some((
                    left_lo.checked_add(right_lo)?,
                    left_hi.checked_add(right_hi)?,
                )),
                ArithOp::Sub => Some((
                    left_lo.checked_sub(right_hi)?,
                    left_hi.checked_sub(right_lo)?,
                )),
                ArithOp::Mul => mul_interval(left_lo, left_hi, right_lo, right_hi),
                ArithOp::Div | ArithOp::Rem => None,
            }
        }
    }
}

fn mul_interval(
    left_lo: i128,
    left_hi: i128,
    right_lo: i128,
    right_hi: i128,
) -> Option<(i128, i128)> {
    let corners = [
        left_lo.checked_mul(right_lo)?,
        left_lo.checked_mul(right_hi)?,
        left_hi.checked_mul(right_lo)?,
        left_hi.checked_mul(right_hi)?,
    ];
    let mut lo = i128::MAX;
    let mut hi = i128::MIN;
    for corner in corners {
        lo = lo.min(corner);
        hi = hi.max(corner);
    }
    Some((lo, hi))
}

fn index_plans_exclude(signature: &Signature, body: &Body) -> bool {
    depend::index_plans(signature, body)
        .is_ok_and(|plans| !depend::domain_floors(&plans).is_empty())
}

fn failed(bool_return: bool, scope: PartitionScope, tag: ReasonTag, detail: &str) -> Diagnosis {
    let check = RawCheck::unknown(tag, detail);
    let decomposition = Decomposition {
        complete: false,
        cell_count: None,
        notes: vec![format!("{}: {detail}", tag.phrase())],
        axes: None,
        cells: None,
    };
    branched(bool_return, scope, decomposition, check.clone(), check)
}

fn branched(
    bool_return: bool,
    scope: PartitionScope,
    decomposition: Decomposition,
    feasibility: RawCheck,
    other: RawCheck,
) -> Diagnosis {
    if bool_return {
        Diagnosis {
            decomposition,
            feasibility,
            type_determination: Some(other.clone()),
            coordinate_determination: Some(other),
            partition_determination: None,
            kind_mismatch: None,
        }
    } else {
        let mut partition = other;
        partition.lines.push(partition_sentence(scope).to_owned());
        Diagnosis {
            decomposition,
            feasibility,
            type_determination: None,
            coordinate_determination: None,
            partition_determination: Some(partition),
            kind_mismatch: None,
        }
    }
}

impl ReasonTag {
    fn phrase(self) -> &'static str {
        match self {
            Self::ExtractionLimit => TAG_EXTRACTION,
            Self::Undetermined => TAG_UNDETERMINED,
        }
    }
}

impl RawCheck {
    fn satisfied(lines: Vec<String>) -> Self {
        Self {
            status: DiagnosticStatus::Satisfied,
            reason: None,
            reason_tag: None,
            lines,
            undetermined: Vec::new(),
        }
    }

    fn violated(lines: Vec<String>) -> Self {
        Self {
            status: DiagnosticStatus::Violated,
            reason: None,
            reason_tag: None,
            lines,
            undetermined: Vec::new(),
        }
    }

    fn unknown(tag: ReasonTag, detail: impl Into<String>) -> Self {
        let detail = detail.into();
        Self {
            status: DiagnosticStatus::Unknown,
            reason: Some(format!("{}: {detail}", tag.phrase())),
            reason_tag: Some(tag),
            lines: Vec::new(),
            undetermined: Vec::new(),
        }
    }
}

enum Limit {
    Extraction(String),
    Undetermined(String),
}

impl Limit {
    fn tag(&self) -> ReasonTag {
        match self {
            Self::Extraction(_) => ReasonTag::ExtractionLimit,
            Self::Undetermined(_) => ReasonTag::Undetermined,
        }
    }

    fn detail(&self) -> &str {
        match self {
            Self::Extraction(detail) | Self::Undetermined(detail) => detail,
        }
    }
}

#[derive(Clone, Copy)]
struct Interval {
    lo: Option<i128>,
    hi: Option<i128>,
}

#[derive(Clone, PartialEq, Eq)]
struct RemAtom {
    modulus: i64,
    residue: i64,
    kind: RemKind,
}

struct RemClass {
    vector: Vec<bool>,
    residues: Vec<i64>,
}

enum AxisKind {
    Discrete,
    StringOther {
        excluded: Vec<String>,
    },
    /// Every finite float of this parameter except the named points.
    FloatOther {
        excluded: Vec<FloatPoint>,
    },
    Integer {
        interval: Interval,
        order_index: usize,
        rem_vector: Option<Vec<bool>>,
        /// Arithmetic-progression form of the cell's remainder
        /// class (`400k`, `4k + 1 (k >= 0)`), when the class sits on
        /// a full-span interval and the form is worth stating.
        family: Option<String>,
    },
    /// Matches every value with this tag, whatever the payload is.
    Tag {
        kind: TagKind,
    },
    /// One cell for a sum the body does not observe.
    Any,
    /// One region of a difference-constraint cluster.
    ///
    /// `signs` is `-1`, `0`, or `1` for each pair (left compared with right).
    /// `intervals` and `orders` are parallel to the cluster variables.
    /// `values` is a feasible representative.
    Zone {
        signs: Vec<i8>,
        intervals: Vec<Interval>,
        orders: Vec<usize>,
        values: Vec<i128>,
    },
}

struct AxisCell {
    label: String,
    representative: Value,
    kind: AxisKind,
}

/// Where an axis reads its coordinate.
#[derive(Clone)]
enum AxisSource {
    Param(usize),
    Length(usize),
    Sorted(usize),
    Contains {
        param: usize,
        key: Value,
    },
    Quant {
        param: usize,
        kind: QuantKind,
        pred: ElementPred,
    },
    Relation {
        slice: usize,
        key: usize,
    },
    /// Integer, string, or finite payload, live only under `guard`.
    Payload {
        param: usize,
        side: PayloadSide,
    },
    /// Equality of two fields of one parameter, live only under `guard`.
    PayloadRel {
        param: usize,
        left: PayloadSide,
        right: PayloadSide,
    },
    /// Literal slice index, live only on length cells that contain it.
    Index {
        param: usize,
        index: u32,
    },
    /// The inner `Option` of `Option<Option<integer>>`.
    Inner {
        /// Parameter index in signature order.
        param: usize,
    },
    /// Integer parameters joined by difference constraints.
    Zone {
        /// Signature indices, in signature order.
        params: Vec<usize>,
        /// Display names, parallel to `params`.
        names: Vec<String>,
        /// Carrier of each variable.
        spans: Vec<crate::ir::IntSpan>,
        /// Pair indices into `params`, in the order the source first wrote them.
        pairs: Vec<(usize, usize)>,
    },
}

/// An earlier axis's cells on which this axis is part of the sum.
#[derive(Clone)]
struct AxisGuard {
    /// Index into the axis list. The guarded axis is built later.
    axis: usize,
    /// Cells of that axis for which this axis is live.
    cells: Vec<usize>,
}

struct Axis {
    /// Name printed as the decomposition parameter.
    name: String,
    source: AxisSource,
    cells: Vec<AxisCell>,
    rem_atoms: Vec<RemAtom>,
    span: Option<crate::ir::IntSpan>,
    /// When set, combinations outside these cells are not cells.
    guard: Option<AxisGuard>,
}

#[derive(Clone, PartialEq, Eq)]
enum Behavior {
    Constant(Value),
    Varying(String),
    /// The cell's result is `panics`.
    Panics,
}

struct ProductCell {
    label: String,
    representative: Vec<Value>,
    axis_index: Vec<usize>,
    behavior: Behavior,
}

struct Model {
    axes: Vec<Axis>,
    /// Equivalence class of each cell on each axis. Variant cells the
    /// body does not name share one class; every other cell is its own.
    classes: Vec<Vec<usize>>,
    cells: Vec<ProductCell>,
    /// Times the body was evaluated while building cell behaviors.
    /// Equivalent variants share the representative's evaluation.
    #[cfg(test)]
    behavior_evaluations: usize,
}

struct Collected {
    flips: Vec<(usize, i128)>,
    rems: Vec<(usize, RemAtom)>,
    strings: BTreeMap<usize, Vec<String>>,
    floats: BTreeMap<usize, Vec<FloatPoint>>,
    lengths: Vec<(usize, i128)>,
    sorted: BTreeSet<usize>,
    contains: BTreeMap<usize, Vec<Value>>,
    quants: Vec<(usize, QuantKind, ElementPred)>,
    relations: Vec<(usize, usize)>,
    /// Tags named by the body. Either tag is enough to split the sum.
    tags: BTreeSet<(usize, TagKind)>,
    /// Integer cuts on a payload, keyed by parameter and side.
    payload_flips: BTreeMap<(usize, PayloadSide), Vec<i128>>,
    /// Finite payloads the body reads (`bool`, `char` through equality, an enum).
    payload_finite: BTreeSet<(usize, PayloadSide)>,
    /// String literals a payload is compared with. The lattice is those
    /// literals plus one other cell, the same lattice as a string parameter.
    payload_strings: BTreeMap<(usize, PayloadSide), Vec<String>>,
    /// Payloads the body reads, including a field compared only with another field.
    payload_read: BTreeSet<(usize, PayloadSide)>,
    /// Equality of two payloads of one parameter. Sides are ordered.
    payload_relations: Vec<(usize, PayloadSide, PayloadSide)>,
    /// Integer cuts on a literal slice index.
    index_flips: BTreeMap<(usize, u32), Vec<i128>>,
    /// Non-integer elements compared at a literal index.
    index_finite: BTreeSet<(usize, u32)>,
    /// Enum variants named by an equality atom, per parameter.
    /// Variants absent from this set are behaviorally identical.
    variants: BTreeMap<usize, BTreeSet<String>>,
    /// Integer-parameter comparisons, in first-seen operand order.
    /// The operator does not change the geometry.
    rels: Vec<(usize, usize)>,
}

fn build_model(signature: &Signature, body: &Body) -> Result<Model, Limit> {
    let mut collected = Collected {
        flips: Vec::new(),
        rems: Vec::new(),
        strings: BTreeMap::new(),
        floats: BTreeMap::new(),
        lengths: Vec::new(),
        sorted: BTreeSet::new(),
        contains: BTreeMap::new(),
        quants: Vec::new(),
        relations: Vec::new(),
        tags: BTreeSet::new(),
        payload_flips: BTreeMap::new(),
        payload_finite: BTreeSet::new(),
        payload_strings: BTreeMap::new(),
        payload_read: BTreeSet::new(),
        payload_relations: Vec::new(),
        index_flips: BTreeMap::new(),
        index_finite: BTreeSet::new(),
        variants: BTreeMap::new(),
        rels: Vec::new(),
    };
    if let Some(precondition) = signature.precondition() {
        collect_expr(precondition, &mut collected);
    }
    match body {
        Body::Bool(expr) => collect_expr(expr, &mut collected),
        Body::Valued(expr) => collect_value(expr, &mut collected),
    }
    let plans = depend::index_plans(signature, body).map_err(limit_from_depend)?;
    let axes = build_axes(signature, &collected, &plans)?;
    let classes = axis_classes(&axes, &collected.variants);
    let mut cache = BehaviorCache::new();
    let cells = product(signature, body, &axes, &classes, &mut cache)?;
    Ok(Model {
        axes,
        classes,
        cells,
        #[cfg(test)]
        behavior_evaluations: cache.evaluations,
    })
}

fn limit_from_depend(limit: depend::DependLimit) -> Limit {
    match limit {
        depend::DependLimit::Extraction(detail) => Limit::Extraction(detail),
        depend::DependLimit::Undetermined(detail) => Limit::Undetermined(detail),
    }
}

fn collect_value(expr: &ValueExpr, collected: &mut Collected) {
    match expr {
        ValueExpr::Const(_)
        | ValueExpr::Param(_)
        | ValueExpr::Arith(_)
        | ValueExpr::Panic
        | ValueExpr::Payload { .. }
        | ValueExpr::Unread(_) => {}
        ValueExpr::If(condition, then_branch, else_branch) => {
            collect_expr(condition, collected);
            collect_value(then_branch, collected);
            collect_value(else_branch, collected);
        }
        ValueExpr::Seq(elements) => {
            for element in elements {
                collect_value(element, collected);
            }
        }
        ValueExpr::Record { fields, .. } => {
            for (_, field) in fields {
                collect_value(field, collected);
            }
        }
        ValueExpr::Ctor { payload, .. } => collect_value(payload, collected),
        ValueExpr::EnumCtor { payloads, .. } => {
            for payload in payloads {
                collect_value(payload, collected);
            }
        }
    }
}

fn collect_expr(expr: &Expr, collected: &mut Collected) {
    match expr {
        Expr::Is(index, Value::Int(value)) => {
            let bound = *value;
            collected.flips.push((*index, bound));
            if let Some(next) = bound.checked_add(1) {
                collected.flips.push((*index, next));
            }
        }
        Expr::Is(index, Value::Char(ch)) => {
            let bound = crate::ir::code_point(*ch);
            collected.flips.push((*index, bound));
            if let Some(next) = bound.checked_add(1) {
                collected.flips.push((*index, next));
            }
        }
        Expr::Is(index, Value::Str(literal)) => {
            collected
                .strings
                .entry(*index)
                .or_default()
                .push(literal.clone());
        }
        Expr::Is(index, Value::Float(point)) => {
            collected.floats.entry(*index).or_default().push(*point);
        }
        Expr::Cmp(index, op, value) => {
            for flip in cmp_flips(*op, *value) {
                collected.flips.push((*index, flip));
            }
        }
        Expr::Rel(left, _, right) => {
            let pair = (*left, *right);
            if !collected.rels.contains(&pair) {
                collected.rels.push(pair);
            }
        }
        Expr::Rem {
            param,
            modulus,
            residue,
            kind,
        } => collected.rems.push((
            *param,
            RemAtom {
                modulus: *modulus,
                residue: *residue,
                kind: *kind,
            },
        )),
        Expr::LenCmp { param, op, value } => {
            for flip in cmp_flips(*op, *value) {
                collected.lengths.push((*param, flip));
            }
        }
        Expr::LenEq { param, value } => {
            collected.lengths.push((*param, *value));
            if let Some(next) = value.checked_add(1) {
                collected.lengths.push((*param, next));
            }
        }
        Expr::Sorted(param) => {
            collected.sorted.insert(*param);
        }
        Expr::Contains { param, key } => {
            collected
                .contains
                .entry(*param)
                .or_default()
                .push(key.clone());
        }
        Expr::ContainsParam { slice, key } => collected.relations.push((*slice, *key)),
        Expr::Quant { param, kind, pred } => {
            let known = collected
                .quants
                .iter()
                .any(|(index, seen_kind, seen_pred)| {
                    *index == *param && seen_kind == kind && seen_pred == pred
                });
            if !known {
                collected.quants.push((*param, *kind, pred.clone()));
            }
        }
        Expr::Tag { .. }
        | Expr::PayloadCmp { .. }
        | Expr::PayloadEq { .. }
        | Expr::PayloadIs { .. }
        | Expr::PayloadSame { .. }
        | Expr::IndexCmp { .. }
        | Expr::IndexEq { .. } => collect_observed(expr, collected),
        Expr::Is(index, value) => record_variant_atom(collected, *index, value),
        Expr::Lit(_) | Expr::Var(_) => {}
        Expr::Not(inner) => collect_expr(inner, collected),
        Expr::And(left, right) | Expr::Or(left, right) => {
            collect_expr(left, collected);
            collect_expr(right, collected);
        }
    }
}

fn collect_observed(expr: &Expr, collected: &mut Collected) {
    match expr {
        Expr::Tag { param, kind } => {
            collected.tags.insert((*param, *kind));
        }
        Expr::PayloadCmp {
            param,
            side,
            op,
            value,
        } => {
            collected.payload_read.insert((*param, *side));
            let flips = collected.payload_flips.entry((*param, *side)).or_default();
            flips.extend(cmp_flips(*op, *value));
        }
        Expr::PayloadEq { param, side, value } => {
            collected.payload_read.insert((*param, *side));
            let flips = collected.payload_flips.entry((*param, *side)).or_default();
            flips.push(*value);
            if let Some(next) = value.checked_add(1) {
                flips.push(next);
            }
        }
        Expr::PayloadIs { param, side, value } => {
            collected.payload_read.insert((*param, *side));
            if let Value::Str(literal) = value {
                collected
                    .payload_strings
                    .entry((*param, *side))
                    .or_default()
                    .push(literal.clone());
            } else {
                collected.payload_finite.insert((*param, *side));
            }
        }
        Expr::PayloadSame {
            param, left, right, ..
        } => {
            collected.payload_read.insert((*param, *left));
            collected.payload_read.insert((*param, *right));
            let (left, right) = if *left <= *right {
                (*left, *right)
            } else {
                (*right, *left)
            };
            let relation = (*param, left, right);
            if !collected.payload_relations.contains(&relation) {
                collected.payload_relations.push(relation);
            }
        }
        Expr::IndexCmp {
            param,
            index,
            op,
            value,
        } => {
            let flips = collected.index_flips.entry((*param, *index)).or_default();
            flips.extend(cmp_flips(*op, *value));
        }
        Expr::IndexEq {
            param,
            index,
            value,
        } => match value {
            Value::Int(number) => {
                let flips = collected.index_flips.entry((*param, *index)).or_default();
                flips.push(*number);
                if let Some(next) = number.checked_add(1) {
                    flips.push(next);
                }
            }
            _ => {
                collected.index_finite.insert((*param, *index));
            }
        },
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
        | Expr::Not(_)
        | Expr::And(_, _)
        | Expr::Or(_, _) => {}
    }
}

/// Records `param == Enum::Variant`. Unnamed variants stay one class.
fn record_variant_atom(collected: &mut Collected, index: usize, value: &Value) {
    let Value::Variant(path) = value else {
        return;
    };
    collected
        .variants
        .entry(index)
        .or_default()
        .insert(path.clone());
}

fn cmp_flips(op: CmpOp, value: i128) -> Vec<i128> {
    let bound = value;
    match op {
        CmpOp::Lt | CmpOp::Ge => vec![bound],
        CmpOp::Le | CmpOp::Gt => bound.checked_add(1).into_iter().collect(),
    }
}

/// One connected component of integer parameters that are compared with each other.
struct ZoneCluster {
    /// Lowest signature index. The zone axis is emitted there.
    lead: usize,
    /// Members, in signature order.
    members: Vec<usize>,
    /// Pairs in first-seen operand order. An unordered pair is kept once.
    pairs: Vec<(usize, usize)>,
}

fn clusters_of(rels: &[(usize, usize)]) -> Vec<ZoneCluster> {
    let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
    for (left, right) in rels {
        parent.entry(*left).or_insert(*left);
        parent.entry(*right).or_insert(*right);
        let left_root = zone_find(&parent, *left);
        let right_root = zone_find(&parent, *right);
        if left_root != right_root {
            parent.insert(right_root, left_root);
        }
    }
    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let keys: Vec<usize> = parent.keys().copied().collect();
    for key in keys {
        groups.entry(zone_find(&parent, key)).or_default().push(key);
    }
    let mut clusters = Vec::new();
    for (_, mut members) in groups {
        members.sort_unstable();
        let Some(lead) = members.first().copied() else {
            continue;
        };
        let owned: BTreeSet<usize> = members.iter().copied().collect();
        clusters.push(ZoneCluster {
            lead,
            members,
            pairs: dedup_pairs(rels, &owned),
        });
    }
    clusters.sort_by_key(|cluster| cluster.lead);
    clusters
}

fn zone_find(parent: &BTreeMap<usize, usize>, mut node: usize) -> usize {
    while let Some(next) = parent.get(&node).copied() {
        if next == node {
            break;
        }
        node = next;
    }
    node
}

/// Keeps the first orientation of each unordered pair whose ends are both in `members`.
fn dedup_pairs(rels: &[(usize, usize)], members: &BTreeSet<usize>) -> Vec<(usize, usize)> {
    let mut seen = BTreeSet::new();
    let mut pairs = Vec::new();
    for (left, right) in rels {
        if !members.contains(left) || !members.contains(right) {
            continue;
        }
        let key = if left <= right {
            (*left, *right)
        } else {
            (*right, *left)
        };
        if seen.insert(key) {
            pairs.push((*left, *right));
        }
    }
    pairs
}

fn build_zone_axis(
    signature: &Signature,
    cluster: &ZoneCluster,
    collected: &Collected,
) -> Result<Axis, Limit> {
    if cluster
        .members
        .iter()
        .any(|member| signature.absorbed.contains(member))
    {
        return Err(Limit::Extraction(
            "a parameter absorbed into a slice relation is also compared with another parameter, which is outside difference constraints"
                .to_owned(),
        ));
    }
    for member in &cluster.members {
        if collected.rems.iter().any(|(param, _)| param == member) {
            let name = signature.params().get(*member).map_or("_", String::as_str);
            return Err(Limit::Extraction(format!(
                "a remainder predicate on `{name}`, which is also compared with another parameter, is outside difference constraints"
            )));
        }
    }
    let mut names = Vec::new();
    let mut spans = Vec::new();
    let mut intervals_per_var = Vec::new();
    for member in &cluster.members {
        let name = signature
            .params()
            .get(*member)
            .map_or("_", String::as_str)
            .to_owned();
        let Some(ty) = signature.param_types().get(*member) else {
            return Err(Limit::Extraction(format!(
                "parameter `{name}` is outside the signature"
            )));
        };
        let Some(span) = ty.anchor_span() else {
            let type_name = ty.unclaimed_type_name().unwrap_or("integer");
            return Err(Limit::Extraction(crate::ir::unclaimed_bound_reason(
                &name, type_name,
            )));
        };
        let intervals = param_intervals(*member, span, collected);
        names.push(name);
        spans.push(span);
        intervals_per_var.push(intervals);
    }
    let local_pairs = local_pair_indices(cluster);
    ensure_zone_cap(&local_pairs, &intervals_per_var)?;
    let cells = zone_cells(&names, &spans, &intervals_per_var, &local_pairs);
    Ok(Axis {
        name: names.join(", "),
        source: AxisSource::Zone {
            params: cluster.members.clone(),
            names,
            spans,
            pairs: local_pairs,
        },
        cells,
        rem_atoms: Vec::new(),
        span: None,
        guard: None,
    })
}

fn local_pair_indices(cluster: &ZoneCluster) -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    for (left, right) in &cluster.pairs {
        let Some(left_at) = cluster.members.iter().position(|member| member == left) else {
            continue;
        };
        let Some(right_at) = cluster.members.iter().position(|member| member == right) else {
            continue;
        };
        pairs.push((left_at, right_at));
    }
    pairs
}

fn param_intervals(index: usize, span: crate::ir::IntSpan, collected: &Collected) -> Vec<Interval> {
    let mut flips: Vec<i128> = collected
        .flips
        .iter()
        .filter(|(param, _)| *param == index)
        .map(|(_, flip)| *flip)
        .collect();
    flips.sort_unstable();
    flips.dedup();
    clip_intervals(&intervals_from_flips(&flips), span)
}

fn ensure_zone_cap(pairs: &[(usize, usize)], intervals: &[Vec<Interval>]) -> Result<(), Limit> {
    let mut count = 1_usize;
    for _ in pairs {
        count = count
            .checked_mul(3)
            .filter(|count| *count <= CELL_CAP)
            .ok_or_else(cap_limit)?;
    }
    for var_intervals in intervals {
        count = count
            .checked_mul(var_intervals.len())
            .filter(|count| *count <= CELL_CAP)
            .ok_or_else(cap_limit)?;
    }
    Ok(())
}

fn cap_limit() -> Limit {
    Limit::Undetermined(format!(
        "the cell product exceeds {CELL_CAP}, so the cells were not built"
    ))
}

fn zone_cells(
    names: &[String],
    spans: &[crate::ir::IntSpan],
    intervals_per_var: &[Vec<Interval>],
    pairs: &[(usize, usize)],
) -> Vec<AxisCell> {
    let mut cells = Vec::new();
    for signs in sign_rows(pairs.len()) {
        for choice in interval_rows(intervals_per_var) {
            let chosen: Vec<Interval> = choice.iter().map(|(interval, _)| *interval).collect();
            let orders: Vec<usize> = choice.iter().map(|(_, order)| *order).collect();
            let diffs = zone_diffs(spans, &chosen, pairs, &signs);
            let Some(values) = crate::dbm::solve(names.len(), &diffs) else {
                continue;
            };
            if !values_fit(&values, spans, &chosen) {
                continue;
            }
            let representative = values.first().copied().unwrap_or(0);
            cells.push(AxisCell {
                label: zone_label(names, pairs, &signs, intervals_per_var, &chosen),
                representative: Value::Int(representative),
                kind: AxisKind::Zone {
                    signs: signs.clone(),
                    intervals: chosen,
                    orders,
                    values,
                },
            });
        }
    }
    cells
}

fn values_fit(values: &[i128], spans: &[crate::ir::IntSpan], intervals: &[Interval]) -> bool {
    values
        .iter()
        .zip(spans)
        .zip(intervals)
        .all(|((value, span), interval)| interval_contains(*interval, *value, *span))
}

fn zone_label(
    names: &[String],
    pairs: &[(usize, usize)],
    signs: &[i8],
    intervals_per_var: &[Vec<Interval>],
    chosen: &[Interval],
) -> String {
    let mut parts = Vec::new();
    for (sign, (left, right)) in signs.iter().zip(pairs) {
        let left_name = names.get(*left).map_or("_", String::as_str);
        let right_name = names.get(*right).map_or("_", String::as_str);
        let op = match sign {
            -1 => "<",
            0 => "==",
            _ => ">",
        };
        parts.push(format!("{left_name} {op} {right_name}"));
    }
    for (name, (all, interval)) in names.iter().zip(intervals_per_var.iter().zip(chosen)) {
        if all.len() <= 1 {
            continue;
        }
        parts.push(render_interval(name, *interval));
    }
    if parts.is_empty() {
        "the relation".to_owned()
    } else {
        parts.join(", ")
    }
}

fn sign_rows(pair_count: usize) -> Vec<Vec<i8>> {
    let mut rows = vec![Vec::new()];
    for _ in 0..pair_count {
        let mut next = Vec::new();
        for row in &rows {
            for sign in [-1_i8, 0, 1] {
                let mut extended = row.clone();
                extended.push(sign);
                next.push(extended);
            }
        }
        rows = next;
    }
    rows
}

fn interval_rows(intervals_per_var: &[Vec<Interval>]) -> Vec<Vec<(Interval, usize)>> {
    let mut rows = vec![Vec::new()];
    for var_intervals in intervals_per_var {
        let mut next = Vec::new();
        for row in &rows {
            for (order, interval) in var_intervals.iter().enumerate() {
                let mut extended = row.clone();
                extended.push((*interval, order));
                next.push(extended);
            }
        }
        rows = next;
    }
    rows
}

fn zone_diffs(
    spans: &[crate::ir::IntSpan],
    intervals: &[Interval],
    pairs: &[(usize, usize)],
    signs: &[i8],
) -> Vec<crate::dbm::Diff> {
    let mut diffs = Vec::new();
    for (var, span) in spans.iter().enumerate() {
        push_lower(&mut diffs, var, span.min);
        if let Some(max) = span.max {
            push_upper(&mut diffs, var, max);
        }
        let Some(interval) = intervals.get(var) else {
            continue;
        };
        if let Some(lo) = interval.lo {
            push_lower(&mut diffs, var, lo);
        }
        if let Some(hi) = interval.hi {
            push_upper(&mut diffs, var, hi);
        }
    }
    for (sign, (left, right)) in signs.iter().zip(pairs) {
        match sign {
            -1 => diffs.push(crate::dbm::Diff {
                left: Some(*left),
                right: Some(*right),
                constant: -1,
            }),
            0 => {
                diffs.push(crate::dbm::Diff {
                    left: Some(*left),
                    right: Some(*right),
                    constant: 0,
                });
                diffs.push(crate::dbm::Diff {
                    left: Some(*right),
                    right: Some(*left),
                    constant: 0,
                });
            }
            1 => diffs.push(crate::dbm::Diff {
                left: Some(*right),
                right: Some(*left),
                constant: -1,
            }),
            _ => {}
        }
    }
    diffs
}

/// `var >= bound`, skipped when negating `bound` does not fit in `i128`.
fn push_lower(diffs: &mut Vec<crate::dbm::Diff>, var: usize, bound: i128) {
    let Some(constant) = bound.checked_neg() else {
        return;
    };
    diffs.push(crate::dbm::Diff {
        left: None,
        right: Some(var),
        constant,
    });
}

/// `var <= bound`, skipped at `i128::MAX` where the bound is the whole carrier.
fn push_upper(diffs: &mut Vec<crate::dbm::Diff>, var: usize, bound: i128) {
    if bound == i128::MAX {
        return;
    }
    diffs.push(crate::dbm::Diff {
        left: Some(var),
        right: None,
        constant: bound,
    });
}

fn build_axes(
    signature: &Signature,
    collected: &Collected,
    plans: &[IndexPlan],
) -> Result<Vec<Axis>, Limit> {
    let clusters = clusters_of(&collected.rels);
    let mut axes = Vec::new();
    for (index, ty) in signature.param_types().iter().enumerate() {
        if let Some(cluster) = clusters.iter().find(|cluster| cluster.lead == index) {
            axes.push(build_zone_axis(signature, cluster, collected)?);
            continue;
        }
        if clusters
            .iter()
            .any(|cluster| cluster.members.contains(&index))
        {
            continue;
        }
        if signature.absorbed.contains(&index) {
            continue;
        }
        let name = signature.params().get(index).map_or("_", String::as_str);
        if matches!(ty, Ty::Slice { .. }) {
            let origin = axes.len();
            axes.extend(slice_axes(
                signature, index, name, collected, plans, origin,
            )?);
        } else if is_sum_param(ty) {
            let origin = axes.len();
            axes.extend(build_sum_axes(origin, index, name, ty, collected)?);
        } else if enum_payload_observed(ty, index, collected) {
            let origin = axes.len();
            axes.extend(build_enum_axes(origin, index, name, ty, collected)?);
        } else {
            axes.push(build_axis(index, name, ty, collected)?);
        }
    }
    Ok(axes)
}

fn is_sum_param(ty: &Ty) -> bool {
    ty.is_option_int() || ty.is_nested_option_int() || matches!(ty, Ty::Result { .. })
}

fn build_axis(index: usize, name: &str, ty: &Ty, collected: &Collected) -> Result<Axis, Limit> {
    match ty {
        Ty::Bool | Ty::Enum { .. } | Ty::Unit => Ok(discrete_axis(index, name, ty.values())),
        Ty::Option(inner) if inner.is_bool() || ty.is_flat_option() => {
            Ok(discrete_axis(index, name, ty.values()))
        }
        Ty::Option(_) | Ty::Result { .. } => Err(Limit::Extraction(
            "Option and Result arguments are lowered through the dependent sum".into(),
        )),
        Ty::Str | Ty::String => Ok(string_axis(
            index,
            name,
            collected.strings.get(&index).cloned().unwrap_or_default(),
        )),
        Ty::Float { width } => Ok(float_axis(
            index,
            name,
            *width,
            collected.floats.get(&index).cloned().unwrap_or_default(),
        )),
        Ty::Char => build_char_axis(index, name, collected),
        Ty::Int { .. } => build_int_axis(index, name, ty, collected),
        Ty::Slice { .. } => Err(Limit::Extraction(
            "slice arguments are lowered through projections".into(),
        )),
        Ty::Record { .. } => Err(Limit::Extraction(
            "a record is a return type, not an input axis".into(),
        )),
    }
}

/// `char` on the integer axis. Equality is a degenerate interval.
fn build_char_axis(index: usize, name: &str, collected: &Collected) -> Result<Axis, Limit> {
    let span = crate::ir::char_span();
    let mut flips: Vec<i128> = collected
        .flips
        .iter()
        .filter(|(param, _)| *param == index)
        .map(|(_, flip)| *flip)
        .collect();
    flips.sort_unstable();
    flips.dedup();
    let intervals = clip_intervals(&intervals_from_flips(&flips), span);
    let mut cells = Vec::new();
    for interval in intervals {
        let Some(representative) = char_representative(interval, span) else {
            continue;
        };
        let order_index = cells.len();
        cells.push(AxisCell {
            label: render_char_interval(name, interval),
            representative: Value::Char(representative),
            kind: AxisKind::Integer {
                interval,
                order_index,
                rem_vector: None,
                family: None,
            },
        });
    }
    if cells.is_empty() {
        return Err(Limit::Extraction(
            "the char decomposition contained no Unicode scalar".into(),
        ));
    }
    Ok(Axis {
        name: name.to_owned(),
        source: AxisSource::Param(index),
        cells,
        rem_atoms: Vec::new(),
        span: Some(span),
        guard: None,
    })
}

fn char_representative(interval: Interval, span: crate::ir::IntSpan) -> Option<char> {
    let (lo, hi) = closed_bounds(interval, span)?;
    let preferred = interval.lo.or(interval.hi).unwrap_or(0).clamp(lo, hi);
    crate::ir::nearest_scalar(preferred, lo, hi)
}

fn closed_bounds(interval: Interval, span: crate::ir::IntSpan) -> Option<(i128, i128)> {
    let lo = interval.lo.unwrap_or(span.min).max(span.min);
    let hi = match (interval.hi, span.max) {
        (Some(hi), Some(max)) => hi.min(max),
        (Some(hi), None) => hi,
        (None, Some(max)) => max,
        (None, None) => return None,
    };
    (lo <= hi).then_some((lo, hi))
}

fn render_char_interval(name: &str, interval: Interval) -> String {
    let show = |ch: char| format!("{ch:?}");
    match (interval.lo, interval.hi) {
        (None, None) => format!("{name} (any)"),
        (None, Some(hi)) => {
            if let Some(next) = hi.checked_add(1).and_then(crate::ir::first_scalar_from) {
                format!("{name} < {}", show(next))
            } else if let Some(ch) = crate::ir::last_scalar_through(hi) {
                format!("{name} <= {}", show(ch))
            } else {
                format!("{name} (any)")
            }
        }
        (Some(lo), None) => match crate::ir::first_scalar_from(lo) {
            Some(ch) => format!("{name} >= {}", show(ch)),
            None => format!("{name} (any)"),
        },
        (Some(lo), Some(hi)) => match (
            crate::ir::first_scalar_from(lo),
            crate::ir::last_scalar_through(hi),
        ) {
            (Some(lo_ch), Some(hi_ch)) if lo_ch == hi_ch => format!("{name} == {}", show(lo_ch)),
            (Some(lo_ch), Some(hi_ch)) => {
                format!("{} <= {name} <= {}", show(lo_ch), show(hi_ch))
            }
            _ => format!("{name} (any)"),
        },
    }
}

/// Class id of each cell. Enum variants no atom names share one id.
fn axis_classes(axes: &[Axis], mentioned: &BTreeMap<usize, BTreeSet<String>>) -> Vec<Vec<usize>> {
    axes.iter()
        .map(|axis| classes_of_axis(axis, mentioned))
        .collect()
}

fn classes_of_axis(axis: &Axis, mentioned: &BTreeMap<usize, BTreeSet<String>>) -> Vec<usize> {
    let AxisSource::Param(param) = axis.source else {
        return (0..axis.cells.len()).collect();
    };
    let variant_axis = axis
        .cells
        .iter()
        .any(|cell| matches!(cell.representative, Value::Variant(_)));
    if !variant_axis {
        return (0..axis.cells.len()).collect();
    }
    let named = mentioned.get(&param);
    let mut shared = None;
    let mut classes = Vec::with_capacity(axis.cells.len());
    for (index, cell) in axis.cells.iter().enumerate() {
        let Value::Variant(path) = &cell.representative else {
            classes.push(index);
            continue;
        };
        if named.is_some_and(|set| set.contains(path)) {
            classes.push(index);
            continue;
        }
        let class = shared.unwrap_or(index);
        shared = Some(class);
        classes.push(class);
    }
    classes
}

fn discrete_axis(index: usize, name: &str, values: Vec<Value>) -> Axis {
    let cells = values
        .into_iter()
        .map(|value| AxisCell {
            label: format!("{name} = {}", value.render()),
            representative: value,
            kind: AxisKind::Discrete,
        })
        .collect();
    Axis {
        name: name.to_owned(),
        source: AxisSource::Param(index),
        cells,
        rem_atoms: Vec::new(),
        span: None,
        guard: None,
    }
}

fn string_axis(index: usize, name: &str, literals: Vec<String>) -> Axis {
    Axis {
        name: name.to_owned(),
        source: AxisSource::Param(index),
        cells: string_cells(name, literals),
        rem_atoms: Vec::new(),
        span: None,
        guard: None,
    }
}

/// One cell per body literal, plus one cell for every other string.
fn string_cells(name: &str, mut literals: Vec<String>) -> Vec<AxisCell> {
    let mut seen = BTreeSet::new();
    literals.retain(|literal| seen.insert(literal.clone()));
    if literals.is_empty() {
        return vec![AxisCell {
            label: format!("{name} (any)"),
            representative: Value::Str(String::from("other")),
            kind: AxisKind::StringOther {
                excluded: Vec::new(),
            },
        }];
    }
    let mut cells: Vec<AxisCell> = literals
        .iter()
        .map(|literal| AxisCell {
            label: format!("{name} == {literal:?}"),
            representative: Value::Str(literal.clone()),
            kind: AxisKind::Discrete,
        })
        .collect();
    let representative = other_representative(&literals);
    cells.push(AxisCell {
        label: other_label(name, &literals),
        representative: Value::Str(representative),
        kind: AxisKind::StringOther { excluded: literals },
    });
    cells
}

fn float_axis(
    index: usize,
    name: &str,
    width: crate::ir::FloatWidth,
    mut points: Vec<FloatPoint>,
) -> Axis {
    let mut seen = BTreeSet::new();
    points.retain(|point| seen.insert(*point));
    if points.is_empty() {
        return Axis {
            name: name.to_owned(),
            source: AxisSource::Param(index),
            cells: vec![AxisCell {
                label: format!("{name} (any)"),
                representative: Value::Float(FloatPoint::other_than(width, &[])),
                kind: AxisKind::FloatOther {
                    excluded: Vec::new(),
                },
            }],
            rem_atoms: Vec::new(),
            span: None,
            guard: None,
        };
    }
    let mut cells: Vec<AxisCell> = points
        .iter()
        .map(|point| AxisCell {
            label: format!("{name} == {}", point.literal()),
            representative: Value::Float(*point),
            kind: AxisKind::Discrete,
        })
        .collect();
    let representative = FloatPoint::other_than(width, &points);
    cells.push(AxisCell {
        label: float_other_label(name, &points),
        representative: Value::Float(representative),
        kind: AxisKind::FloatOther { excluded: points },
    });
    Axis {
        name: name.to_owned(),
        source: AxisSource::Param(index),
        cells,
        rem_atoms: Vec::new(),
        span: None,
        guard: None,
    }
}

fn float_other_label(name: &str, points: &[FloatPoint]) -> String {
    let listed = points
        .iter()
        .map(|point| point.literal())
        .collect::<Vec<_>>()
        .join(" nor ");
    format!("{name} is neither {listed}")
}

fn other_representative(literals: &[String]) -> String {
    let mut candidate = String::from("other");
    while literals.iter().any(|literal| literal == &candidate) {
        candidate.push('_');
    }
    candidate
}

fn other_label(name: &str, literals: &[String]) -> String {
    let listed = literals
        .iter()
        .map(|literal| format!("{literal:?}"))
        .collect::<Vec<_>>()
        .join(" nor ");
    format!("{name} is neither {listed}")
}

fn build_int_axis(index: usize, name: &str, ty: &Ty, collected: &Collected) -> Result<Axis, Limit> {
    let Some(span) = ty.anchor_span() else {
        let type_name = ty.unclaimed_type_name().unwrap_or("integer");
        return Err(Limit::Extraction(crate::ir::unclaimed_bound_reason(
            name, type_name,
        )));
    };
    let mut flips: Vec<i128> = collected
        .flips
        .iter()
        .filter(|(param, _)| *param == index)
        .map(|(_, flip)| *flip)
        .collect();
    flips.sort_unstable();
    flips.dedup();
    let mut atoms: Vec<RemAtom> = collected
        .rems
        .iter()
        .filter(|(param, _)| *param == index)
        .map(|(_, atom)| atom.clone())
        .collect();
    atoms.sort_by(|left, right| {
        (left.modulus, left.residue, rem_kind_ord(left.kind)).cmp(&(
            right.modulus,
            right.residue,
            rem_kind_ord(right.kind),
        ))
    });
    atoms.dedup();
    let classes = if atoms.is_empty() {
        Vec::new()
    } else {
        rem_classes(&atoms)?
    };
    let intervals = clip_intervals(&intervals_from_flips(&flips), span);
    let cells = int_cells(name, span, &intervals, &atoms, &classes)?;
    Ok(Axis {
        name: name.to_owned(),
        source: AxisSource::Param(index),
        cells,
        rem_atoms: atoms,
        span: Some(span),
        guard: None,
    })
}

fn rem_kind_ord(kind: RemKind) -> u8 {
    match kind {
        RemKind::Trunc => 0,
        RemKind::Euclid => 1,
    }
}

fn intervals_from_flips(flips: &[i128]) -> Vec<Interval> {
    if flips.is_empty() {
        return vec![Interval { lo: None, hi: None }];
    }
    let mut intervals = Vec::new();
    if let Some(first) = flips.first() {
        intervals.push(Interval {
            lo: None,
            hi: first.checked_sub(1),
        });
    }
    for pair in flips.windows(2) {
        let Some(start) = pair.first().copied() else {
            continue;
        };
        let Some(end_flip) = pair.get(1).copied() else {
            continue;
        };
        intervals.push(Interval {
            lo: Some(start),
            hi: end_flip.checked_sub(1),
        });
    }
    if let Some(last) = flips.last().copied() {
        intervals.push(Interval {
            lo: Some(last),
            hi: None,
        });
    }
    intervals
}

fn clip_intervals(intervals: &[Interval], span: crate::ir::IntSpan) -> Vec<Interval> {
    intervals
        .iter()
        .filter_map(|interval| clip_interval(*interval, span))
        .collect()
}

fn clip_interval(interval: Interval, span: crate::ir::IntSpan) -> Option<Interval> {
    let min = span.min;
    let lo_bound = interval.lo.unwrap_or(min).max(min);
    let hi_bound = match (interval.hi, span.max) {
        (Some(hi), Some(max)) => Some(hi.min(max)),
        (Some(hi), None) => Some(hi),
        (None, Some(max)) => Some(max),
        (None, None) => None,
    };
    if hi_bound.is_some_and(|hi_bound| lo_bound > hi_bound) {
        return None;
    }
    let lo = match interval.lo {
        Some(lo) => Some(lo.max(min)),
        None if span.stated => Some(min),
        None => None,
    };
    let hi = match interval.hi {
        Some(hi) => Some(match span.max {
            Some(max) => hi.min(max),
            None => hi,
        }),
        None if span.stated => span.max,
        None => None,
    };
    Some(Interval { lo, hi })
}

fn int_cells(
    name: &str,
    span: crate::ir::IntSpan,
    intervals: &[Interval],
    atoms: &[RemAtom],
    classes: &[RemClass],
) -> Result<Vec<AxisCell>, Limit> {
    if atoms.is_empty() {
        return Ok(intervals
            .iter()
            .enumerate()
            .filter_map(|(order_index, interval)| {
                integer_cell(name, span, *interval, order_index, None)
            })
            .collect());
    }
    let period = lcm_of(atoms)?;
    let mut cells = Vec::new();
    for (order_index, interval) in intervals.iter().enumerate() {
        for class in classes {
            let Some(representative) =
                representative_in_class(*interval, span, class, atoms, period)
            else {
                continue;
            };
            // The progression form is stated only when the interval
            // is the whole span; inside a cut interval the class
            // members outside it would overpromise.
            let family = covers_span(*interval, span)
                .then(|| rem_family(class, atoms, period))
                .flatten();
            let Some(cell) = integer_cell(
                name,
                span,
                *interval,
                order_index,
                Some(RemCell {
                    vector: class.vector.clone(),
                    atoms,
                    representative,
                    family,
                }),
            ) else {
                continue;
            };
            cells.push(cell);
        }
    }
    Ok(cells)
}

/// Whether an interval reaches both ends of the span.
fn covers_span(interval: Interval, span: crate::ir::IntSpan) -> bool {
    let lo_full = interval.lo.is_none_or(|lo| lo <= span.min);
    let hi_full = match (interval.hi, span.max) {
        (None, _) => true,
        (Some(hi), Some(max)) => hi >= max,
        (Some(_), None) => false,
    };
    lo_full && hi_full
}

/// The remainder-class half of an integer cell: the class's truth
/// vector over the axis's atoms, a verified representative, and the
/// progression form stated in suggestions.
struct RemCell<'a> {
    vector: Vec<bool>,
    atoms: &'a [RemAtom],
    representative: i128,
    family: Option<String>,
}

fn integer_cell(
    name: &str,
    span: crate::ir::IntSpan,
    interval: Interval,
    order_index: usize,
    rem: Option<RemCell<'_>>,
) -> Option<AxisCell> {
    let mut label = render_interval(name, interval);
    let (representative, rem_vector, family) = match rem {
        Some(rem) => {
            let rendered = render_rem(name, rem.atoms, &rem.vector);
            if label.ends_with("(any)") {
                label = rendered;
            } else {
                label = format!("{label}, {rendered}");
            }
            (rem.representative, Some(rem.vector), rem.family)
        }
        None => (representative_int(interval, span)?, None, None),
    };
    Some(AxisCell {
        label,
        representative: Value::Int(representative),
        kind: AxisKind::Integer {
            interval,
            order_index,
            rem_vector,
            family,
        },
    })
}

fn render_interval(name: &str, interval: Interval) -> String {
    match (interval.lo, interval.hi) {
        (None, None) => format!("{name} (any)"),
        (None, Some(hi)) => match hi.checked_add(1) {
            Some(next) => format!("{name} < {next}"),
            None => format!("{name} <= {hi}"),
        },
        (Some(lo), None) => format!("{name} >= {lo}"),
        (Some(lo), Some(hi)) if lo == hi => format!("{name} == {lo}"),
        (Some(lo), Some(hi)) => format!("{lo} <= {name} <= {hi}"),
    }
}

fn render_rem(name: &str, atoms: &[RemAtom], vector: &[bool]) -> String {
    atoms
        .iter()
        .zip(vector)
        .map(|(atom, holds)| {
            let relation = if *holds { "==" } else { "!=" };
            let head = match atom.kind {
                RemKind::Trunc => format!("{name} % {}", atom.modulus),
                RemKind::Euclid => format!("{name}.rem_euclid({})", atom.modulus),
            };
            format!("{head} {relation} {}", atom.residue)
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn representative_int(interval: Interval, span: crate::ir::IntSpan) -> Option<i128> {
    let min = span.min;
    let lo = interval.lo.unwrap_or(min).max(min);
    // An open top with no claimed maximum is represented by its
    // finite lower end. A fully open interval still prefers 0, so
    // a closed type's full-range cell keeps the representative it
    // had when the carrier was `i64`.
    let Some(max) = span.max.or(interval.hi) else {
        return Some(interval.lo.unwrap_or(lo));
    };
    let hi = interval.hi.unwrap_or(max).min(max);
    if lo > hi {
        return None;
    }
    let preferred = interval.lo.or(interval.hi).unwrap_or(0);
    Some(preferred.clamp(lo, hi))
}

/// A representative of one remainder class inside an interval, or
/// `None` when the class has no member there.
///
/// A residue alone does not pin the class down for truncating
/// remainders: `x % m` on a negative `x` answers with the negative
/// residue, so one residue names two sign classes. Candidates are
/// therefore taken per sign — the member nearest zero on each side —
/// and verified against the atoms before one is believed. The
/// winner is the verified member closest to zero, so a class
/// representative is anchored at the zero element, like the
/// interval representatives, not at the domain's edge.
fn representative_in_class(
    interval: Interval,
    span: crate::ir::IntSpan,
    class: &RemClass,
    atoms: &[RemAtom],
    period: i64,
) -> Option<i128> {
    let min = span.min;
    let lo = interval.lo.unwrap_or(min).max(min);
    let hi = match (interval.hi, span.max) {
        (Some(hi), Some(max)) => hi.min(max),
        (Some(hi), None) => hi,
        (None, Some(max)) => max,
        (None, None) => {
            let width = i128::from(period).checked_sub(1).unwrap_or(0);
            lo.checked_add(width).unwrap_or(lo)
        }
    };
    let mut best: Option<i128> = None;
    let consider = |candidate: i128, best: &mut Option<i128>| {
        if atoms
            .iter()
            .zip(&class.vector)
            .all(|(atom, expected)| holds(candidate, atom) == *expected)
        {
            *best = Some(match *best {
                Some(previous)
                    if previous.abs() < candidate.abs()
                        || (previous.abs() == candidate.abs() && previous > candidate) =>
                {
                    previous
                }
                _ => candidate,
            });
        }
    };
    for residue in &class.residues {
        if let Some(candidate) = first_congruent(lo.max(0), hi, *residue, period) {
            consider(candidate, &mut best);
        }
        if let Some(candidate) = last_congruent(lo, hi.min(-1), *residue, period) {
            consider(candidate, &mut best);
        }
    }
    best
}

fn first_congruent(lo: i128, hi: i128, residue: i64, modulus: i64) -> Option<i128> {
    if modulus <= 0 || lo > hi {
        return None;
    }
    let modulus = i128::from(modulus);
    let mut residue = i128::from(residue).checked_rem(modulus)?;
    if residue < 0 {
        residue = residue.checked_add(modulus)?;
    }
    let delta = residue.checked_sub(lo)?.rem_euclid(modulus);
    let start = lo.checked_add(delta)?;
    (start <= hi).then_some(start)
}

/// The largest member of a residue class inside `[lo, hi]`.
fn last_congruent(lo: i128, hi: i128, residue: i64, modulus: i64) -> Option<i128> {
    let first = first_congruent(lo, hi, residue, modulus)?;
    let modulus = i128::from(modulus);
    let steps = hi.checked_sub(first)?.checked_div(modulus)?;
    first.checked_add(steps.checked_mul(modulus)?)
}

/// The arithmetic-progression form of a remainder class, when it
/// says more than "some integer": one `{period}k` term per residue.
/// For truncating remainders a residue can hold on one sign only;
/// the term then carries its range of `k`. A class covering every
/// residue on both signs, or too many residues to list, has no
/// useful form.
fn rem_family(class: &RemClass, atoms: &[RemAtom], period: i64) -> Option<String> {
    if period <= 1 || class.residues.len() > 4 {
        return None;
    }
    let side_holds = |value: i128| {
        atoms
            .iter()
            .zip(&class.vector)
            .all(|(atom, expected)| holds(value, atom) == *expected)
    };
    let mut terms = Vec::new();
    let mut all_unrestricted = true;
    for residue in &class.residues {
        let positive = side_holds(i128::from(*residue));
        let negative = i128::from(*residue)
            .checked_sub(i128::from(period))
            .is_some_and(&side_holds);
        let term = if *residue == 0 {
            format!("{period}k")
        } else {
            format!("{period}k + {residue}")
        };
        match (positive, negative) {
            (true, true) => terms.push(term),
            (true, false) => {
                all_unrestricted = false;
                terms.push(format!("{term} (k >= 0)"));
            }
            (false, true) => {
                all_unrestricted = false;
                terms.push(format!("{term} (k <= -1)"));
            }
            (false, false) => return None,
        }
    }
    if all_unrestricted && terms.len() == usize::try_from(period).unwrap_or(usize::MAX) {
        return None;
    }
    Some(terms.join(" or "))
}

fn rem_classes(atoms: &[RemAtom]) -> Result<Vec<RemClass>, Limit> {
    let period = lcm_of(atoms)?;
    // Divisibility (`% m == 0` / `!= 0`) and pure Euclidean remainders
    // agree on `0..period`. A nonzero truncating residue does not hold
    // for a negative dividend, so those classes are sampled on both signs.
    let divisibility = atoms
        .iter()
        .all(|atom| atom.kind == RemKind::Trunc && atom.residue == 0);
    let all_euclid = atoms.iter().all(|atom| atom.kind == RemKind::Euclid);
    let signed = !divisibility && !all_euclid;
    let start = if signed {
        1_i64.checked_sub(period).unwrap_or(0)
    } else {
        0
    };
    let end = period.checked_sub(1).unwrap_or(0);
    let mut groups: BTreeMap<Vec<bool>, Vec<i64>> = BTreeMap::new();
    let mut sample = start;
    loop {
        let vector: Vec<bool> = atoms
            .iter()
            .map(|atom| holds(i128::from(sample), atom))
            .collect();
        groups
            .entry(vector)
            .or_default()
            .push(normalize_residue(sample, period));
        if sample == end {
            break;
        }
        let Some(next) = sample.checked_add(1) else {
            break;
        };
        sample = next;
    }
    let mut classes: Vec<RemClass> = groups
        .into_iter()
        .map(|(vector, mut residues)| {
            residues.sort_unstable();
            residues.dedup();
            RemClass { vector, residues }
        })
        .collect();
    classes.sort_by(|left, right| left.vector.cmp(&right.vector));
    Ok(classes)
}

fn normalize_residue(residue: i64, period: i64) -> i64 {
    if period <= 0 {
        return residue;
    }
    let Some(mut reduced) = residue.checked_rem(period) else {
        return residue;
    };
    if reduced < 0 {
        reduced = reduced.saturating_add(period);
    }
    reduced
}

fn holds(value: i128, atom: &RemAtom) -> bool {
    if atom.modulus <= 0 {
        return false;
    }
    let modulus = i128::from(atom.modulus);
    let residue = i128::from(atom.residue);
    match atom.kind {
        RemKind::Trunc => value.checked_rem(modulus) == Some(residue),
        RemKind::Euclid => value.rem_euclid(modulus) == residue,
    }
}

fn lcm_of(atoms: &[RemAtom]) -> Result<i64, Limit> {
    let mut period = 1_i64;
    for atom in atoms {
        period = lcm(period, atom.modulus).ok_or_else(|| {
            Limit::Undetermined(format!(
                "the remainder period exceeds {LCM_CAP}, so the cells were not built"
            ))
        })?;
        if period > LCM_CAP {
            return Err(Limit::Undetermined(format!(
                "the remainder period exceeds {LCM_CAP}, so the cells were not built"
            )));
        }
    }
    Ok(period)
}

fn lcm(left: i64, right: i64) -> Option<i64> {
    if left <= 0 || right <= 0 {
        return None;
    }
    let divisor = gcd(left, right);
    left.checked_div(divisor)?.checked_mul(right)
}

fn gcd(mut left: i64, mut right: i64) -> i64 {
    while right != 0 {
        let Some(reduced) = left.checked_rem(right) else {
            return 1;
        };
        left = right;
        right = reduced;
    }
    left
}

fn slice_axes(
    signature: &Signature,
    index: usize,
    name: &str,
    collected: &Collected,
    plans: &[IndexPlan],
    origin: usize,
) -> Result<Vec<Axis>, Limit> {
    let mut axes = Vec::new();
    let local: Vec<&IndexPlan> = plans.iter().filter(|plan| plan.param == index).collect();
    let floor = local
        .iter()
        .filter(|plan| plan.unguarded)
        .map(|plan| plan.reach)
        .max();
    if let Some(axis) = length_axis(index, name, collected, floor, !local.is_empty())? {
        axes.push(axis);
    }
    if collected.sorted.contains(&index) {
        let label = format!("{name}.is_sorted()");
        axes.push(bool_factor(
            label.clone(),
            AxisSource::Sorted(index),
            &label,
        ));
    }
    let mut keys = collected.contains.get(&index).cloned().unwrap_or_default();
    keys.sort();
    keys.dedup();
    for key in keys {
        let label = format!("{name}.contains(&{})", key.render());
        axes.push(bool_factor(
            label.clone(),
            AxisSource::Contains { param: index, key },
            &label,
        ));
    }
    for (param, kind, pred) in &collected.quants {
        if *param == index {
            axes.push(quant_axis(name, index, *kind, pred));
        }
    }
    let mut relations: Vec<usize> = collected
        .relations
        .iter()
        .filter(|(slice, _)| *slice == index)
        .map(|(_, key)| *key)
        .collect();
    relations.sort_unstable();
    relations.dedup();
    for key in relations {
        let key_name = signature.params().get(key).map_or("_", String::as_str);
        let label = format!("{name}.contains(&{key_name})");
        axes.push(bool_factor(
            label.clone(),
            AxisSource::Relation { slice: index, key },
            &label,
        ));
    }
    if !local.is_empty() {
        let length_at = origin;
        let elem = slice_element(signature, index)?;
        let live_sets = {
            let Some(length) = axes.first() else {
                return Err(Limit::Undetermined(
                    "a literal index has no length axis".into(),
                ));
            };
            if !matches!(length.source, AxisSource::Length(param) if param == index) {
                return Err(Limit::Undetermined(
                    "a literal index has no length axis".into(),
                ));
            }
            let mut sets = Vec::new();
            for plan in &local {
                sets.push(live_length_cells(length, plan.reach)?);
            }
            sets
        };
        for (plan, live) in local.iter().zip(live_sets) {
            let guard = AxisGuard {
                axis: length_at,
                cells: live,
            };
            axes.push(index_axis(name, collected, plan, elem, guard)?);
        }
    }
    Ok(axes)
}

fn slice_element(signature: &Signature, index: usize) -> Result<&Ty, Limit> {
    match signature.param_types().get(index) {
        Some(Ty::Slice { elem, .. }) => Ok(elem),
        _ => Err(Limit::Extraction(
            "a literal index is only read on a slice parameter".into(),
        )),
    }
}

fn length_axis(
    index: usize,
    name: &str,
    collected: &Collected,
    floor: Option<i128>,
    force: bool,
) -> Result<Option<Axis>, Limit> {
    let mut flips: Vec<i128> = collected
        .lengths
        .iter()
        .filter(|(param, _)| *param == index)
        .map(|(_, flip)| *flip)
        .collect();
    if flips.is_empty() && floor.is_none() && !force {
        return Ok(None);
    }
    flips.sort_unstable();
    flips.dedup();
    let span = crate::ir::IntSpan {
        min: floor.unwrap_or(0),
        max: None,
        stated: floor.is_some(),
    };
    let raw = if flips.is_empty() {
        vec![Interval { lo: None, hi: None }]
    } else {
        intervals_from_flips(&flips)
    };
    let intervals = clip_intervals(&raw, span);
    let axis_name = format!("{name}.len()");
    let cells = int_cells(&axis_name, span, &intervals, &[], &[])?;
    Ok(Some(Axis {
        name: axis_name,
        source: AxisSource::Length(index),
        cells,
        rem_atoms: Vec::new(),
        span: Some(span),
        guard: None,
    }))
}

/// Length cells on which an index of reach `reach` is live throughout.
fn live_length_cells(length: &Axis, reach: i128) -> Result<Vec<usize>, Limit> {
    let mut live = Vec::new();
    for (index, cell) in length.cells.iter().enumerate() {
        let AxisKind::Integer { interval, .. } = &cell.kind else {
            return Err(Limit::Undetermined(
                "the index axis is not uniform on a length cell".into(),
            ));
        };
        let lo = interval.lo.unwrap_or(0).max(0);
        if interval.hi.is_some_and(|hi| hi < reach) {
            continue;
        }
        if lo >= reach {
            live.push(index);
        } else {
            return Err(Limit::Undetermined(
                "the index axis is not uniform on a length cell".into(),
            ));
        }
    }
    Ok(live)
}

fn index_axis(
    slice_name: &str,
    collected: &Collected,
    plan: &IndexPlan,
    elem: &Ty,
    guard: AxisGuard,
) -> Result<Axis, Limit> {
    let name = format!("{slice_name}[{}]", plan.index);
    let key = (plan.param, plan.index);
    if collected.index_finite.contains(&key) || !elem.is_int() {
        return Ok(finite_index_axis(name, plan, elem, guard));
    }
    let Some(span) = elem.anchor_span() else {
        let type_name = elem.unclaimed_type_name().unwrap_or("integer");
        return Err(Limit::Extraction(crate::ir::unclaimed_bound_reason(
            &name, type_name,
        )));
    };
    let mut flips = collected.index_flips.get(&key).cloned().unwrap_or_default();
    flips.sort_unstable();
    flips.dedup();
    let intervals = clip_intervals(&intervals_from_flips(&flips), span);
    let cells = int_cells(&name, span, &intervals, &[], &[])?;
    Ok(Axis {
        name,
        source: AxisSource::Index {
            param: plan.param,
            index: plan.index,
        },
        cells,
        rem_atoms: Vec::new(),
        span: Some(span),
        guard: Some(guard),
    })
}

fn finite_index_axis(name: String, plan: &IndexPlan, elem: &Ty, guard: AxisGuard) -> Axis {
    let values = if elem.is_bool() {
        vec![Value::Bool(false), Value::Bool(true)]
    } else {
        elem.values()
    };
    let cells = if values.is_empty() {
        vec![AxisCell {
            label: format!("{name} (any)"),
            representative: Value::Int(0),
            kind: AxisKind::Any,
        }]
    } else {
        values
            .into_iter()
            .map(|value| AxisCell {
                label: format!("{name} = {}", value.render()),
                representative: value,
                kind: AxisKind::Discrete,
            })
            .collect()
    };
    Axis {
        name,
        source: AxisSource::Index {
            param: plan.param,
            index: plan.index,
        },
        cells,
        rem_atoms: Vec::new(),
        span: None,
        guard: Some(guard),
    }
}

fn bool_factor(name: String, source: AxisSource, positive: &str) -> Axis {
    Axis {
        name,
        source,
        cells: vec![
            AxisCell {
                label: format!("!{positive}"),
                representative: Value::Bool(false),
                kind: AxisKind::Discrete,
            },
            AxisCell {
                label: positive.to_owned(),
                representative: Value::Bool(true),
                kind: AxisKind::Discrete,
            },
        ],
        rem_atoms: Vec::new(),
        span: None,
        guard: None,
    }
}

fn quant_axis(slice_name: &str, index: usize, kind: QuantKind, pred: &ElementPred) -> Axis {
    let word = match kind {
        QuantKind::All => "all",
        QuantKind::Any => "any",
    };
    let name = format!(
        "{slice_name}.iter().{word}(|x| {})",
        render_element_pred(pred)
    );
    let (empty, positive, negative) = match kind {
        QuantKind::All => (
            format!("{name} is empty"),
            format!("{name} holds for every element"),
            format!("{name} fails for an element"),
        ),
        QuantKind::Any => (
            format!("{name} is empty"),
            format!("{name} holds for an element"),
            format!("{name} fails for every element"),
        ),
    };
    Axis {
        name,
        source: AxisSource::Quant {
            param: index,
            kind,
            pred: pred.clone(),
        },
        cells: vec![
            discrete_code(empty, QuantState::Empty),
            discrete_code(positive, QuantState::Positive),
            discrete_code(negative, QuantState::Negative),
        ],
        rem_atoms: Vec::new(),
        span: None,
        guard: None,
    }
}

fn discrete_code(label: String, state: QuantState) -> AxisCell {
    AxisCell {
        label,
        representative: Value::Int(state.code()),
        kind: AxisKind::Discrete,
    }
}

fn build_sum_axes(
    origin: usize,
    index: usize,
    name: &str,
    ty: &Ty,
    collected: &Collected,
) -> Result<Vec<Axis>, Limit> {
    let observed = sum_observed(collected, index);
    if !observed {
        return Ok(vec![whole_axis(index, name, ty)]);
    }
    if ty.is_nested_option_int() {
        return build_nested_int_axes(origin, index, name, ty, collected);
    }
    let (kinds, err_unit) = match ty {
        Ty::Option(_) => (vec![TagKind::None, TagKind::Some], false),
        Ty::Result { err, .. } => (
            vec![TagKind::Ok, TagKind::Err],
            matches!(err.as_ref(), Ty::Unit),
        ),
        _ => {
            return Err(Limit::Extraction(
                "only Option<integer> and Result are dependent sums".into(),
            ));
        }
    };
    let mut axes = vec![tag_axis(index, name, ty, &kinds, err_unit)];
    let tag_at = origin;
    match ty {
        Ty::Option(inner) if payload_observed(collected, index, PayloadSide::Some) => {
            axes.push(payload_axis(
                index,
                name,
                inner,
                PayloadSide::Some,
                AxisGuard {
                    axis: tag_at,
                    cells: vec![1],
                },
                collected,
            )?);
        }
        Ty::Result { ok, err } => {
            if payload_observed(collected, index, PayloadSide::Ok) {
                axes.push(payload_axis(
                    index,
                    name,
                    ok,
                    PayloadSide::Ok,
                    AxisGuard {
                        axis: tag_at,
                        cells: vec![0],
                    },
                    collected,
                )?);
            }
            if payload_observed(collected, index, PayloadSide::Err)
                && !matches!(err.as_ref(), Ty::Unit)
            {
                axes.push(payload_axis(
                    index,
                    name,
                    err,
                    PayloadSide::Err,
                    AxisGuard {
                        axis: tag_at,
                        cells: vec![1],
                    },
                    collected,
                )?);
            }
        }
        _ => {}
    }
    Ok(axes)
}

/// Outer tag, then the inner tag guarded by outer `Some`, then the integer payload guarded by inner `Some`.
fn build_nested_int_axes(
    origin: usize,
    index: usize,
    name: &str,
    ty: &Ty,
    collected: &Collected,
) -> Result<Vec<Axis>, Limit> {
    let kinds = [TagKind::None, TagKind::Some];
    let mut axes = vec![tag_axis(index, name, ty, &kinds, false)];
    if !payload_observed(collected, index, PayloadSide::Some) {
        return Ok(axes);
    }
    let inner_at = origin.saturating_add(1);
    axes.push(inner_tag_axis(
        index,
        name,
        AxisGuard {
            axis: origin,
            cells: vec![1],
        },
    ));
    let Ty::Option(mid) = ty else {
        return Err(Limit::Extraction(
            "Option<Option<integer>> is the only nested integer option".into(),
        ));
    };
    let Ty::Option(payload) = mid.as_ref() else {
        return Err(Limit::Extraction(
            "Option<Option<integer>> is the only nested integer option".into(),
        ));
    };
    axes.push(integer_payload_axis(
        index,
        name,
        payload,
        PayloadSide::Some,
        AxisGuard {
            axis: inner_at,
            cells: vec![1],
        },
        collected,
    )?);
    Ok(axes)
}

fn inner_tag_axis(index: usize, name: &str, guard: AxisGuard) -> Axis {
    Axis {
        name: name.to_owned(),
        source: AxisSource::Inner { param: index },
        cells: vec![
            AxisCell {
                label: format!("{name} = Some(None)"),
                representative: Value::OptionInt(None),
                kind: AxisKind::Tag {
                    kind: TagKind::None,
                },
            },
            AxisCell {
                label: format!("{name} = Some(Some(_))"),
                representative: Value::OptionInt(Some(0)),
                kind: AxisKind::Tag {
                    kind: TagKind::Some,
                },
            },
        ],
        rem_atoms: Vec::new(),
        span: None,
        guard: Some(guard),
    }
}

fn sum_observed(collected: &Collected, index: usize) -> bool {
    collected.tags.iter().any(|(param, _)| *param == index)
        || collected
            .payload_flips
            .keys()
            .any(|(param, _)| *param == index)
        || collected
            .payload_finite
            .iter()
            .any(|(param, _)| *param == index)
        || collected
            .payload_strings
            .keys()
            .any(|(param, _)| *param == index)
        || collected
            .payload_read
            .iter()
            .any(|(param, _)| *param == index)
}

/// A payload axis is added only for fields the body reads.
///
/// A nested read counts: `n > 0` inside `Tok::Num(n)` never names the
/// outer field by itself, and dropping that read would leave only the
/// variant axis.
fn enum_payload_observed(ty: &Ty, index: usize, collected: &Collected) -> bool {
    if !matches!(ty, Ty::Enum { .. }) {
        return false;
    }
    let on_enum = |side: PayloadSide| matches!(side, PayloadSide::Enum { .. });
    collected
        .payload_flips
        .keys()
        .any(|(param, side)| *param == index && on_enum(*side))
        || collected
            .payload_finite
            .iter()
            .any(|(param, side)| *param == index && on_enum(*side))
        || collected
            .payload_strings
            .keys()
            .any(|(param, side)| *param == index && on_enum(*side))
        || collected
            .payload_read
            .iter()
            .any(|(param, side)| *param == index && on_enum(*side))
}

/// The variant axis, one guarded axis per observed field, then field-equality axes.
fn build_enum_axes(
    origin: usize,
    index: usize,
    name: &str,
    ty: &Ty,
    collected: &Collected,
) -> Result<Vec<Axis>, Limit> {
    let Ty::Enum { variants, .. } = ty else {
        return Err(Limit::Extraction(
            "only an enum parameter has variant payload axes".into(),
        ));
    };
    let mut axes = vec![discrete_axis(index, name, ty.values())];
    for (ordinal, variant) in variants.iter().enumerate() {
        let Ok(side_index) = u8::try_from(ordinal) else {
            continue;
        };
        for (field, payload) in variant.payload.iter().enumerate() {
            let Ok(field_index) = u8::try_from(field) else {
                continue;
            };
            if !field_observed(collected, index, side_index, field_index) {
                continue;
            }
            let guard = AxisGuard {
                axis: origin,
                cells: vec![ordinal],
            };
            let ctx = PayloadAxisCtx {
                index,
                param: name,
                variant,
                field,
                field_index,
                side_index,
                collected,
            };
            if let Ty::Enum {
                variants: inner, ..
            } = payload
            {
                push_enum_payload_axes(&mut axes, &ctx, inner, payload, guard)?;
                continue;
            }
            if let Ty::Record {
                fields,
                form: RecordForm::Struct,
                ..
            } = payload
            {
                push_struct_payload_axes(&mut axes, &ctx, fields, &guard)?;
                continue;
            }
            let side = PayloadSide::enum_field(side_index, field_index);
            if !payload_observed(collected, index, side) {
                continue;
            }
            let axis_name = payload_axis_name(name, &variant.name, variant.payload.len(), field);
            axes.push(scalar_payload_axis(
                index, &axis_name, payload, side, guard, collected,
            )?);
        }
    }
    for &(param, left, right) in &collected.payload_relations {
        if param != index {
            continue;
        }
        let Some(relation) = payload_relation_axis(name, variants, origin, param, left, right)
        else {
            continue;
        };
        axes.push(relation);
    }
    Ok(axes)
}

fn field_observed(collected: &Collected, index: usize, variant: u8, field: u8) -> bool {
    let on_field = |side: PayloadSide| {
        matches!(
            side,
            PayloadSide::Enum {
                variant: found,
                field: found_field,
                ..
            } if found == variant && found_field == field
        )
    };
    collected
        .payload_flips
        .keys()
        .any(|(param, side)| *param == index && on_field(*side))
        || collected
            .payload_finite
            .iter()
            .any(|(param, side)| *param == index && on_field(*side))
        || collected
            .payload_strings
            .keys()
            .any(|(param, side)| *param == index && on_field(*side))
        || collected
            .payload_read
            .iter()
            .any(|(param, side)| *param == index && on_field(*side))
}

fn scalar_payload_axis(
    index: usize,
    name: &str,
    payload: &Ty,
    side: PayloadSide,
    guard: AxisGuard,
    collected: &Collected,
) -> Result<Axis, Limit> {
    if payload.is_int() {
        integer_payload_axis(index, name, payload, side, guard, collected)
    } else if payload.is_char() {
        char_payload_axis(index, name, side, guard, collected)
    } else if payload.is_str_carrier() {
        Ok(string_payload_axis(index, name, side, guard, collected))
    } else {
        Ok(finite_payload_axis(index, name, payload, side, guard))
    }
}

/// One outer payload field while its axes are built.
struct PayloadAxisCtx<'a> {
    index: usize,
    param: &'a str,
    variant: &'a crate::ir::EnumVariant,
    field: usize,
    field_index: u8,
    side_index: u8,
    collected: &'a Collected,
}

/// The inner enum's variant axis, then one axis per inner field the body reads.
fn push_enum_payload_axes(
    axes: &mut Vec<Axis>,
    ctx: &PayloadAxisCtx<'_>,
    inner: &[crate::ir::EnumVariant],
    payload: &Ty,
    guard: AxisGuard,
) -> Result<(), Limit> {
    let axis_name = payload_axis_name(
        ctx.param,
        &ctx.variant.name,
        ctx.variant.payload.len(),
        ctx.field,
    );
    let side = PayloadSide::enum_field(ctx.side_index, ctx.field_index);
    let variant_axis = axes.len();
    axes.push(finite_payload_axis(
        ctx.index, &axis_name, payload, side, guard,
    ));
    for (ordinal, inner_variant) in inner.iter().enumerate() {
        let Ok(inner_index) = u8::try_from(ordinal) else {
            continue;
        };
        for (inner_field, inner_ty) in inner_variant.payload.iter().enumerate() {
            let Ok(inner_field_index) = u8::try_from(inner_field) else {
                continue;
            };
            let nested = side.with_nest(PayloadNest::Enum {
                variant: inner_index,
                field: inner_field_index,
            });
            if !payload_observed(ctx.collected, ctx.index, nested) {
                continue;
            }
            let nested_name = nested_enum_axis_name(
                &axis_name,
                &inner_variant.name,
                inner_variant.payload.len(),
                inner_field,
            );
            let inner_guard = AxisGuard {
                axis: variant_axis,
                cells: vec![ordinal],
            };
            axes.push(scalar_payload_axis(
                ctx.index,
                &nested_name,
                inner_ty,
                nested,
                inner_guard,
                ctx.collected,
            )?);
        }
    }
    Ok(())
}

fn nested_enum_axis_name(base: &str, variant: &str, fields: usize, field: usize) -> String {
    if fields == 1 {
        format!("{base}.{variant}")
    } else {
        format!("{base}.{variant}.{field}")
    }
}

/// One axis per struct field the body reads, under the outer variant.
fn push_struct_payload_axes(
    axes: &mut Vec<Axis>,
    ctx: &PayloadAxisCtx<'_>,
    fields: &[(String, Ty)],
    guard: &AxisGuard,
) -> Result<(), Limit> {
    let side = PayloadSide::enum_field(ctx.side_index, ctx.field_index);
    for (struct_index, (field_name, field_ty)) in fields.iter().enumerate() {
        let Ok(struct_field) = u8::try_from(struct_index) else {
            continue;
        };
        let nested = side.with_nest(PayloadNest::Struct(struct_field));
        if !payload_observed(ctx.collected, ctx.index, nested) {
            continue;
        }
        let axis_name = format!("{}.{field_name}", payload_axis_name_base(ctx));
        axes.push(scalar_payload_axis(
            ctx.index,
            &axis_name,
            field_ty,
            nested,
            AxisGuard {
                axis: guard.axis,
                cells: guard.cells.clone(),
            },
            ctx.collected,
        )?);
    }
    Ok(())
}

fn payload_axis_name_base(ctx: &PayloadAxisCtx<'_>) -> String {
    payload_axis_name(
        ctx.param,
        &ctx.variant.name,
        ctx.variant.payload.len(),
        ctx.field,
    )
}

/// A single field keeps `{param}.{variant}`. Later fields are numbered.
fn payload_axis_name(param: &str, variant: &str, fields: usize, field: usize) -> String {
    if fields == 1 {
        format!("{param}.{variant}")
    } else {
        format!("{param}.{variant}.{field}")
    }
}

fn string_payload_axis(
    index: usize,
    name: &str,
    side: PayloadSide,
    guard: AxisGuard,
    collected: &Collected,
) -> Axis {
    let literals = collected
        .payload_strings
        .get(&(index, side))
        .cloned()
        .unwrap_or_default();
    Axis {
        name: name.to_owned(),
        source: AxisSource::Payload { param: index, side },
        cells: string_cells(name, literals),
        rem_atoms: Vec::new(),
        span: None,
        guard: Some(guard),
    }
}

/// Equal versus not equal, live only inside the variant that owns both fields.
fn payload_relation_axis(
    param_name: &str,
    variants: &[crate::ir::EnumVariant],
    origin: usize,
    param: usize,
    left: PayloadSide,
    right: PayloadSide,
) -> Option<Axis> {
    let PayloadSide::Enum {
        variant,
        field: left_field,
        nest: None,
    } = left
    else {
        return None;
    };
    let PayloadSide::Enum {
        variant: right_variant,
        field: right_field,
        nest: None,
    } = right
    else {
        return None;
    };
    if variant != right_variant {
        return None;
    }
    let declared = variants.get(usize::from(variant))?;
    let left_name = payload_axis_name(
        param_name,
        &declared.name,
        declared.payload.len(),
        usize::from(left_field),
    );
    let right_name = payload_axis_name(
        param_name,
        &declared.name,
        declared.payload.len(),
        usize::from(right_field),
    );
    let equal = format!("{left_name} == {right_name}");
    let differ = format!("{left_name} != {right_name}");
    Some(Axis {
        name: equal.clone(),
        source: AxisSource::PayloadRel { param, left, right },
        cells: vec![
            AxisCell {
                label: differ,
                representative: Value::Bool(false),
                kind: AxisKind::Discrete,
            },
            AxisCell {
                label: equal,
                representative: Value::Bool(true),
                kind: AxisKind::Discrete,
            },
        ],
        rem_atoms: Vec::new(),
        span: None,
        guard: Some(AxisGuard {
            axis: origin,
            cells: vec![usize::from(variant)],
        }),
    })
}

/// `char` payload on the code-point axis, live only inside its variant.
fn char_payload_axis(
    index: usize,
    name: &str,
    side: PayloadSide,
    guard: AxisGuard,
    collected: &Collected,
) -> Result<Axis, Limit> {
    let span = crate::ir::char_span();
    let mut flips = collected
        .payload_flips
        .get(&(index, side))
        .cloned()
        .unwrap_or_default();
    flips.sort_unstable();
    flips.dedup();
    let intervals = clip_intervals(&intervals_from_flips(&flips), span);
    let mut cells = Vec::new();
    for interval in intervals {
        let Some(representative) = char_representative(interval, span) else {
            continue;
        };
        let order_index = cells.len();
        cells.push(AxisCell {
            label: render_char_interval(name, interval),
            representative: Value::Char(representative),
            kind: AxisKind::Integer {
                interval,
                order_index,
                rem_vector: None,
                family: None,
            },
        });
    }
    if cells.is_empty() {
        return Err(Limit::Extraction(
            "the char payload decomposition contained no Unicode scalar".into(),
        ));
    }
    Ok(Axis {
        name: name.to_owned(),
        source: AxisSource::Payload { param: index, side },
        cells,
        rem_atoms: Vec::new(),
        span: Some(span),
        guard: Some(guard),
    })
}

fn payload_observed(collected: &Collected, index: usize, side: PayloadSide) -> bool {
    collected.payload_flips.contains_key(&(index, side))
        || collected.payload_finite.contains(&(index, side))
        || collected.payload_strings.contains_key(&(index, side))
        || collected.payload_read.contains(&(index, side))
}

fn whole_axis(index: usize, name: &str, ty: &Ty) -> Axis {
    Axis {
        name: name.to_owned(),
        source: AxisSource::Param(index),
        cells: vec![AxisCell {
            label: format!("{name} (any)"),
            representative: default_sum(ty, None),
            kind: AxisKind::Any,
        }],
        rem_atoms: Vec::new(),
        span: None,
        guard: None,
    }
}

fn tag_axis(index: usize, name: &str, ty: &Ty, kinds: &[TagKind], err_unit: bool) -> Axis {
    let cells = kinds
        .iter()
        .map(|kind| AxisCell {
            label: tag_label(name, *kind, err_unit),
            representative: default_sum(ty, Some(*kind)),
            kind: AxisKind::Tag { kind: *kind },
        })
        .collect();
    Axis {
        name: name.to_owned(),
        source: AxisSource::Param(index),
        cells,
        rem_atoms: Vec::new(),
        span: None,
        guard: None,
    }
}

fn tag_label(name: &str, kind: TagKind, err_unit: bool) -> String {
    match kind {
        TagKind::None => format!("{name} = None"),
        TagKind::Some => format!("{name} = Some(_)"),
        TagKind::Ok => format!("{name} = Ok(_)"),
        TagKind::Err if err_unit => format!("{name} = Err(())"),
        TagKind::Err => format!("{name} = Err(_)"),
    }
}

fn payload_axis(
    index: usize,
    name: &str,
    payload: &Ty,
    side: PayloadSide,
    guard: AxisGuard,
    collected: &Collected,
) -> Result<Axis, Limit> {
    if payload.is_int() {
        return integer_payload_axis(index, name, payload, side, guard, collected);
    }
    Ok(finite_payload_axis(index, name, payload, side, guard))
}

fn integer_payload_axis(
    index: usize,
    name: &str,
    payload: &Ty,
    side: PayloadSide,
    guard: AxisGuard,
    collected: &Collected,
) -> Result<Axis, Limit> {
    let Some(span) = payload.anchor_span() else {
        let type_name = payload.unclaimed_type_name().unwrap_or("integer");
        return Err(Limit::Extraction(crate::ir::unclaimed_bound_reason(
            name, type_name,
        )));
    };
    let mut flips = collected
        .payload_flips
        .get(&(index, side))
        .cloned()
        .unwrap_or_default();
    flips.sort_unstable();
    flips.dedup();
    let intervals = clip_intervals(&intervals_from_flips(&flips), span);
    let cells = int_cells(name, span, &intervals, &[], &[])?;
    Ok(Axis {
        name: name.to_owned(),
        source: AxisSource::Payload { param: index, side },
        cells,
        rem_atoms: Vec::new(),
        span: Some(span),
        guard: Some(guard),
    })
}

fn finite_payload_axis(
    index: usize,
    name: &str,
    payload: &Ty,
    side: PayloadSide,
    guard: AxisGuard,
) -> Axis {
    let values = payload.values();
    let cells = values
        .into_iter()
        .map(|value| AxisCell {
            label: format!("{name} = {}", value.render()),
            representative: value,
            kind: AxisKind::Discrete,
        })
        .collect();
    Axis {
        name: name.to_owned(),
        source: AxisSource::Payload { param: index, side },
        cells,
        rem_atoms: Vec::new(),
        span: None,
        guard: Some(guard),
    }
}

fn default_sum(ty: &Ty, kind: Option<TagKind>) -> Value {
    if ty.is_nested_option_int() {
        return match kind {
            Some(TagKind::Some) => Value::NestInt(Some(None)),
            _ => Value::NestInt(None),
        };
    }
    match (ty, kind) {
        (Ty::Option(_), Some(TagKind::None) | None) => Value::OptionInt(None),
        (Ty::Option(inner), Some(TagKind::Some)) => Value::OptionInt(Some(default_integer(inner))),
        (Ty::Result { ok, .. }, Some(TagKind::Ok) | None) => {
            Value::Ok(Box::new(default_payload(ok)))
        }
        (Ty::Result { err, .. }, Some(TagKind::Err)) => Value::Err(Box::new(default_payload(err))),
        _ => Value::Unit,
    }
}

fn default_payload(ty: &Ty) -> Value {
    match ty {
        Ty::Bool => Value::Bool(false),
        Ty::Int { .. } => Value::Int(default_integer(ty)),
        Ty::Option(_) => Value::Option(None),
        Ty::Enum { name, variants } => {
            let variant = variants
                .first()
                .map_or("_", |variant| variant.name.as_str());
            Value::Variant(format!("{name}::{variant}"))
        }
        Ty::Str | Ty::String => Value::Str(String::new()),
        Ty::Char => Value::Char('\0'),
        Ty::Float { width } => Value::Float(FloatPoint::zero(*width)),
        Ty::Record { name, fields, form } => Value::Record {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(field_name, field_ty)| (field_name.clone(), default_payload(field_ty)))
                .collect(),
            form: *form,
        },
        Ty::Unit | Ty::Slice { .. } | Ty::Result { .. } => Value::Unit,
    }
}

fn default_integer(ty: &Ty) -> i128 {
    let Ty::Int { name, .. } = ty else {
        return 0;
    };
    let Some(limits) = crate::ir::integer_type_bounds(name) else {
        return 0;
    };
    if limits.contains(0) { 0 } else { limits.min }
}

/// Wraps a payload representative.
fn wrap_payload_for(ty: Option<&Ty>, side: PayloadSide, value: &Value) -> Value {
    if matches!(side, PayloadSide::Some) && ty.is_some_and(Ty::is_nested_option_int) {
        let Value::Int(number) = value else {
            return Value::NestInt(Some(None));
        };
        return Value::NestInt(Some(Some(*number)));
    }
    match side {
        PayloadSide::Some => match value {
            Value::Int(number) => Value::OptionInt(Some(*number)),
            _ => Value::OptionInt(None),
        },
        PayloadSide::Ok => Value::Ok(Box::new(value.clone())),
        PayloadSide::Err => Value::Err(Box::new(value.clone())),
        PayloadSide::Enum {
            variant,
            field,
            nest: None,
        } => fresh_enum_payload(ty, variant, field, value),
        PayloadSide::Enum { nest: Some(_), .. } => value.clone(),
    }
}

/// Writes one field of an enum value, keeping sibling fields already chosen.
fn place_payload(slot: &mut Option<Value>, ty: Option<&Ty>, side: PayloadSide, value: &Value) {
    let PayloadSide::Enum {
        variant,
        field,
        nest,
    } = side
    else {
        *slot = Some(wrap_payload_for(ty, side, value));
        return;
    };
    match nest {
        None => place_enum_field(slot, ty, variant, field, value),
        Some(PayloadNest::Struct(index)) => {
            place_struct_field(slot, ty, variant, field, index, value);
        }
        Some(PayloadNest::Enum {
            variant: inner,
            field: inner_field,
        }) => place_inner_enum(slot, ty, variant, field, inner, inner_field, value),
    }
}

fn place_enum_field(
    slot: &mut Option<Value>,
    ty: Option<&Ty>,
    variant: u8,
    field: u8,
    value: &Value,
) {
    let Some((path, defaults)) = enum_shell(ty, variant) else {
        *slot = Some(value.clone());
        return;
    };
    let mut payloads = take_payloads(slot, &path, defaults.len()).unwrap_or(defaults);
    let stored = store_field(ty, variant, field, value);
    if let Some(place) = payloads.get_mut(usize::from(field)) {
        *place = stored;
    }
    *slot = Some(Value::WithPayload { path, payloads });
}

fn place_struct_field(
    slot: &mut Option<Value>,
    ty: Option<&Ty>,
    variant: u8,
    field: u8,
    index: u8,
    value: &Value,
) {
    let Some((path, defaults)) = enum_shell(ty, variant) else {
        *slot = Some(value.clone());
        return;
    };
    let mut payloads = take_payloads(slot, &path, defaults.len()).unwrap_or(defaults);
    let field_ty =
        enum_field_ty(ty, variant, field).and_then(|record| record_field_ty(record, index));
    let stored = coerce_stored(field_ty, value);
    if let Some(Value::Record { fields, .. }) = payloads.get_mut(usize::from(field))
        && let Some((_, field_value)) = fields.get_mut(usize::from(index))
    {
        *field_value = stored;
    }
    *slot = Some(Value::WithPayload { path, payloads });
}

fn place_inner_enum(
    slot: &mut Option<Value>,
    ty: Option<&Ty>,
    variant: u8,
    field: u8,
    inner_variant: u8,
    inner_field: u8,
    value: &Value,
) {
    let Some((path, defaults)) = enum_shell(ty, variant) else {
        *slot = Some(value.clone());
        return;
    };
    let mut payloads = take_payloads(slot, &path, defaults.len()).unwrap_or(defaults);
    let inner_ty = enum_field_ty(ty, variant, field);
    let Some((inner_path, inner_defaults)) = enum_shell(inner_ty, inner_variant) else {
        *slot = Some(Value::WithPayload { path, payloads });
        return;
    };
    let mut inner_payloads = match payloads.get(usize::from(field)) {
        Some(Value::WithPayload {
            path: held,
            payloads: inner,
        }) if held == &inner_path && inner.len() == inner_defaults.len() => inner.clone(),
        _ => inner_defaults,
    };
    let stored = coerce_stored(enum_field_ty(inner_ty, inner_variant, inner_field), value);
    if let Some(place) = inner_payloads.get_mut(usize::from(inner_field)) {
        *place = stored;
    }
    if let Some(place) = payloads.get_mut(usize::from(field)) {
        *place = Value::WithPayload {
            path: inner_path,
            payloads: inner_payloads,
        };
    }
    *slot = Some(Value::WithPayload { path, payloads });
}

fn take_payloads(slot: &mut Option<Value>, path: &str, len: usize) -> Option<Vec<Value>> {
    match slot.take() {
        Some(Value::WithPayload {
            path: held,
            payloads,
        }) if held == path && payloads.len() == len => Some(payloads),
        _ => None,
    }
}

fn record_field_ty(ty: &Ty, index: u8) -> Option<&Ty> {
    let Ty::Record { fields, .. } = ty else {
        return None;
    };
    fields.get(usize::from(index)).map(|(_, field_ty)| field_ty)
}

fn coerce_stored(field_ty: Option<&Ty>, value: &Value) -> Value {
    match (field_ty, value) {
        (Some(Ty::Char), Value::Int(code)) => {
            crate::ir::scalar_char(*code).map_or_else(|| value.clone(), Value::Char)
        }
        _ => value.clone(),
    }
}

/// A fresh tuple variant whose `field` holds `value` and the others hold defaults.
fn fresh_enum_payload(ty: Option<&Ty>, variant: u8, field: u8, value: &Value) -> Value {
    let Some((path, mut payloads)) = enum_shell(ty, variant) else {
        return value.clone();
    };
    let stored = store_field(ty, variant, field, value);
    if let Some(place) = payloads.get_mut(usize::from(field)) {
        *place = stored;
    }
    Value::WithPayload { path, payloads }
}

fn enum_shell(ty: Option<&Ty>, variant: u8) -> Option<(String, Vec<Value>)> {
    let Ty::Enum { name, variants } = ty? else {
        return None;
    };
    let declared = variants.get(usize::from(variant))?;
    let path = format!("{name}::{}", declared.name);
    let payloads = declared.payload.iter().map(default_payload).collect();
    Some((path, payloads))
}

fn store_field(ty: Option<&Ty>, variant: u8, field: u8, value: &Value) -> Value {
    let field_ty = enum_field_ty(ty, variant, field);
    match (field_ty, value) {
        (Some(Ty::Char), Value::Int(code)) => {
            crate::ir::scalar_char(*code).map_or_else(|| value.clone(), Value::Char)
        }
        _ => value.clone(),
    }
}

fn enum_field_ty(ty: Option<&Ty>, variant: u8, field: u8) -> Option<&Ty> {
    let Ty::Enum { variants, .. } = ty? else {
        return None;
    };
    variants
        .get(usize::from(variant))?
        .payload
        .get(usize::from(field))
}

/// Moves the right-hand field so the two fields agree with `want_equal`.
///
/// Field axes of an unbounded integer both represent `0`, so the not-equal
/// cell would otherwise be labeled with two equal fields.
fn adjust_payload_relation(
    slot: &mut Option<Value>,
    left: PayloadSide,
    right: PayloadSide,
    want_equal: bool,
) {
    let (
        PayloadSide::Enum {
            field: left_field,
            nest: None,
            ..
        },
        PayloadSide::Enum {
            field: right_field,
            nest: None,
            ..
        },
    ) = (left, right)
    else {
        return;
    };
    let Some(Value::WithPayload { payloads, .. }) = slot else {
        return;
    };
    let Some(left_value) = payloads.get(usize::from(left_field)).cloned() else {
        return;
    };
    let Some(right_value) = payloads.get(usize::from(right_field)).cloned() else {
        return;
    };
    if (left_value == right_value) == want_equal {
        return;
    }
    let Some(adjusted) = distinct_value(&right_value) else {
        return;
    };
    if let Some(place) = payloads.get_mut(usize::from(right_field)) {
        *place = adjusted;
    }
}

/// A nearby value different from `current`. Stays inside an open integer cell.
fn distinct_value(current: &Value) -> Option<Value> {
    match current {
        Value::Int(number) => {
            let next = number.checked_add(1).or_else(|| number.checked_sub(1))?;
            Some(Value::Int(next))
        }
        Value::Bool(flag) => Some(Value::Bool(!flag)),
        Value::Char(ch) => {
            let code = crate::ir::code_point(*ch);
            let next = code.checked_add(1).or_else(|| code.checked_sub(1))?;
            crate::ir::scalar_char(next).map(Value::Char)
        }
        Value::Str(text) => {
            let mut next = text.clone();
            next.push('_');
            Some(Value::Str(next))
        }
        Value::Option(_)
        | Value::Variant(_)
        | Value::WithPayload { .. }
        | Value::Slice(_)
        | Value::OptionInt(_)
        | Value::Ok(_)
        | Value::Err(_)
        | Value::Unit
        | Value::Float(_)
        | Value::Fin(_)
        | Value::NestInt(_)
        | Value::Record { .. }
        | Value::Panic => None,
    }
}

fn product(
    signature: &Signature,
    body: &Body,
    axes: &[Axis],
    classes: &[Vec<usize>],
    cache: &mut BehaviorCache,
) -> Result<Vec<ProductCell>, Limit> {
    if axes.iter().any(|axis| axis.guard.is_some()) {
        return dependent_product(signature, body, axes, classes, cache);
    }
    let sliced = signature
        .param_types()
        .iter()
        .any(|ty| matches!(ty, Ty::Slice { .. }))
        || !signature.absorbed.is_empty();
    let zoned = axes
        .iter()
        .any(|axis| matches!(axis.source, AxisSource::Zone { .. }));
    if sliced || zoned {
        return project_product(signature, body, axes, classes, cache);
    }
    let mut count: usize = 1;
    for axis in axes {
        count = count
            .checked_mul(axis.cells.len())
            .filter(|count| *count <= CELL_CAP)
            .ok_or_else(|| {
                Limit::Undetermined(format!(
                    "the cell product exceeds {CELL_CAP}, so the cells were not built"
                ))
            })?;
    }
    let mut partials: Vec<(Vec<usize>, Vec<Value>, Vec<String>)> =
        vec![(Vec::new(), Vec::new(), Vec::new())];
    for axis in axes {
        let mut next = Vec::new();
        for (indices, values, labels) in &partials {
            for (index, cell) in axis.cells.iter().enumerate() {
                let mut indices = indices.clone();
                let mut values = values.clone();
                let mut labels = labels.clone();
                indices.push(index);
                values.push(cell.representative.clone());
                labels.push(cell.label.clone());
                next.push((indices, values, labels));
            }
        }
        partials = next;
    }
    let mut cells = Vec::new();
    for (axis_index, representative, labels) in partials {
        if let Some(precondition) = signature.precondition()
            && !eval(precondition, &representative)
        {
            continue;
        }
        let behavior = cached_behavior(
            cache,
            classes,
            &axis_index,
            body,
            &representative,
            signature.params(),
        );
        let label = if labels.is_empty() {
            "the only point".to_owned()
        } else {
            labels.join(", ")
        };
        cells.push(ProductCell {
            label,
            representative,
            axis_index,
            behavior,
        });
    }
    Ok(cells)
}

fn project_product(
    signature: &Signature,
    body: &Body,
    axes: &[Axis],
    classes: &[Vec<usize>],
    cache: &mut BehaviorCache,
) -> Result<Vec<ProductCell>, Limit> {
    let mut count: usize = 1;
    for axis in axes {
        count = count
            .checked_mul(axis.cells.len())
            .filter(|count| *count <= CELL_CAP)
            .ok_or_else(|| {
                Limit::Undetermined(format!(
                    "the cell product exceeds {CELL_CAP}, so the cells were not built"
                ))
            })?;
    }
    let mut partials: Vec<Vec<usize>> = vec![Vec::new()];
    for axis in axes {
        let mut next = Vec::new();
        for indices in &partials {
            for index in 0..axis.cells.len() {
                let mut indices = indices.clone();
                indices.push(index);
                next.push(indices);
            }
        }
        partials = next;
    }
    let mut cells = Vec::new();
    for axis_index in partials {
        let Some(representative) = realize(signature, axes, &axis_index)? else {
            continue;
        };
        if let Some(precondition) = signature.precondition()
            && !eval(precondition, &representative)
        {
            continue;
        }
        let behavior = cached_behavior(
            cache,
            classes,
            &axis_index,
            body,
            &representative,
            signature.params(),
        );
        cells.push(ProductCell {
            label: cell_labels(axes, &axis_index).join(", "),
            representative,
            axis_index,
            behavior,
        });
    }
    Ok(cells)
}

fn dependent_product(
    signature: &Signature,
    body: &Body,
    axes: &[Axis],
    classes: &[Vec<usize>],
    cache: &mut BehaviorCache,
) -> Result<Vec<ProductCell>, Limit> {
    let mut cells = Vec::new();
    let mut choices = Vec::new();
    walk_sum(
        signature,
        body,
        axes,
        classes,
        cache,
        &mut choices,
        &mut cells,
    )?;
    Ok(cells)
}

fn walk_sum(
    signature: &Signature,
    body: &Body,
    axes: &[Axis],
    classes: &[Vec<usize>],
    cache: &mut BehaviorCache,
    choices: &mut Vec<usize>,
    cells: &mut Vec<ProductCell>,
) -> Result<(), Limit> {
    if choices.len() == axes.len() {
        if cells.len() >= CELL_CAP {
            return Err(Limit::Undetermined(format!(
                "the cell product exceeds {CELL_CAP}, so the cells were not built"
            )));
        }
        let Some(representative) = realize(signature, axes, choices)? else {
            return Ok(());
        };
        if let Some(precondition) = signature.precondition()
            && !eval(precondition, &representative)
        {
            return Ok(());
        }
        let behavior = cached_behavior(
            cache,
            classes,
            choices,
            body,
            &representative,
            signature.params(),
        );
        cells.push(ProductCell {
            label: cell_labels(axes, choices).join(", "),
            representative,
            axis_index: choices.clone(),
            behavior,
        });
        return Ok(());
    }
    let position = choices.len();
    let Some(factor) = axes.get(position) else {
        return Ok(());
    };
    let live = factor.guard.as_ref().is_none_or(|guard| {
        choices
            .get(guard.axis)
            .is_some_and(|choice| *choice != INACTIVE && guard.cells.contains(choice))
    });
    if !live {
        choices.push(INACTIVE);
        walk_sum(signature, body, axes, classes, cache, choices, cells)?;
        choices.pop();
        return Ok(());
    }
    for index in 0..factor.cells.len() {
        choices.push(index);
        walk_sum(signature, body, axes, classes, cache, choices, cells)?;
        choices.pop();
    }
    Ok(())
}

fn cell_labels(axes: &[Axis], axis_index: &[usize]) -> Vec<String> {
    let mut labels = Vec::new();
    for (position, index) in axis_index.iter().enumerate() {
        if *index == INACTIVE {
            continue;
        }
        let Some(label) = axes
            .get(position)
            .and_then(|axis| axis.cells.get(*index))
            .map(|cell| cell.label.clone())
        else {
            continue;
        };
        labels.push(label);
    }
    labels
}

/// Builds the declared input vector for one product cell.
fn realize(
    signature: &Signature,
    axes: &[Axis],
    axis_index: &[usize],
) -> Result<Option<Vec<Value>>, Limit> {
    let mut slots = vec![None; signature.arity()];
    for (position, chosen) in axis_index.iter().enumerate() {
        if *chosen == INACTIVE {
            continue;
        }
        let Some(factor) = axes.get(position) else {
            continue;
        };
        let Some(cell) = factor.cells.get(*chosen) else {
            continue;
        };
        match &factor.source {
            AxisSource::Param(param) => {
                if let Some(slot) = slots.get_mut(*param)
                    && slot.is_none()
                {
                    *slot = Some(cell.representative.clone());
                }
            }
            AxisSource::Inner { param } => {
                if let Some(slot) = slots.get_mut(*param) {
                    let inner = match &cell.representative {
                        Value::OptionInt(inner) => *inner,
                        _ => None,
                    };
                    *slot = Some(Value::NestInt(Some(inner)));
                }
            }
            AxisSource::Payload { param, side } => {
                if let Some(slot) = slots.get_mut(*param) {
                    place_payload(
                        slot,
                        signature.param_types().get(*param),
                        *side,
                        &cell.representative,
                    );
                }
            }
            AxisSource::PayloadRel { param, left, right } => {
                if let Some(slot) = slots.get_mut(*param) {
                    let want_equal = matches!(cell.representative, Value::Bool(true));
                    adjust_payload_relation(slot, *left, *right, want_equal);
                }
            }
            AxisSource::Zone { params, .. } => {
                let AxisKind::Zone { values, .. } = &cell.kind else {
                    continue;
                };
                for (param, value) in params.iter().zip(values) {
                    if let Some(slot) = slots.get_mut(*param)
                        && slot.is_none()
                    {
                        *slot = Some(Value::Int(*value));
                    }
                }
            }
            AxisSource::Length(_)
            | AxisSource::Sorted(_)
            | AxisSource::Contains { .. }
            | AxisSource::Quant { .. }
            | AxisSource::Relation { .. }
            | AxisSource::Index { .. } => {}
        }
    }
    for (param, ty) in signature.param_types().iter().enumerate() {
        let Ty::Slice { elem, .. } = ty else {
            continue;
        };
        let mut projection = projection_of(axes, axis_index, param);
        apply_relations(
            signature,
            axes,
            axis_index,
            param,
            &mut slots,
            &mut projection,
        )?;
        let witness = slice::witness_slice(elem, &projection).map_err(Limit::Undetermined)?;
        let Some(mut elements) = witness else {
            return Ok(None);
        };
        polish_relation_miss(elem, &projection, &mut elements);
        if let Some(slot) = slots.get_mut(param) {
            *slot = Some(Value::Slice(elements));
        }
    }
    let mut inputs = Vec::with_capacity(slots.len());
    for slot in slots {
        let Some(value) = slot else {
            return Err(Limit::Undetermined(
                "emptiness did not close for a slice cell".into(),
            ));
        };
        inputs.push(value);
    }
    Ok(Some(inputs))
}

fn projection_of(axes: &[Axis], axis_index: &[usize], param: usize) -> SliceProjection {
    let mut projection = SliceProjection::unconstrained();
    for (position, chosen) in axis_index.iter().enumerate() {
        if *chosen == INACTIVE {
            continue;
        }
        let Some(factor) = axes.get(position) else {
            continue;
        };
        let Some(cell) = factor.cells.get(*chosen) else {
            continue;
        };
        match &factor.source {
            AxisSource::Length(source) if *source == param => {
                if let AxisKind::Integer { interval, .. } = &cell.kind {
                    projection.length = Some(LenRange {
                        lo: interval.lo.unwrap_or(0).max(0),
                        hi: interval.hi,
                    });
                }
            }
            AxisSource::Sorted(source) if *source == param => {
                projection.sorted = Some(matches!(cell.representative, Value::Bool(true)));
            }
            AxisSource::Contains { param: source, key } if *source == param => {
                record_contains(&mut projection, key, contains_holds(cell));
            }
            AxisSource::Quant {
                param: source,
                kind,
                pred,
            } if *source == param => {
                if let Value::Int(code) = &cell.representative
                    && let Some(state) = QuantState::from_code(*code)
                {
                    projection.quant = Some(QuantNeed {
                        kind: *kind,
                        pred: pred.clone(),
                        state,
                    });
                }
            }
            AxisSource::Index {
                param: source,
                index,
            } if *source == param => {
                projection
                    .index_pins
                    .push((*index, cell.representative.clone()));
            }
            AxisSource::Param(_)
            | AxisSource::Length(_)
            | AxisSource::Sorted(_)
            | AxisSource::Contains { .. }
            | AxisSource::Quant { .. }
            | AxisSource::Relation { .. }
            | AxisSource::Payload { .. }
            | AxisSource::PayloadRel { .. }
            | AxisSource::Index { .. }
            | AxisSource::Inner { .. }
            | AxisSource::Zone { .. } => {}
        }
    }
    projection
}

fn contains_holds(cell: &AxisCell) -> bool {
    matches!(cell.representative, Value::Bool(true))
}

fn record_contains(projection: &mut SliceProjection, key: &Value, holds: bool) {
    let bucket = if holds {
        &mut projection.contains_true
    } else {
        &mut projection.contains_false
    };
    if !bucket.contains(key) {
        bucket.push(key.clone());
    }
}

fn apply_relations(
    signature: &Signature,
    axes: &[Axis],
    axis_index: &[usize],
    param: usize,
    slots: &mut [Option<Value>],
    projection: &mut SliceProjection,
) -> Result<(), Limit> {
    for (position, chosen) in axis_index.iter().enumerate() {
        let Some(factor) = axes.get(position) else {
            continue;
        };
        let AxisSource::Relation { slice, key } = factor.source else {
            continue;
        };
        if slice != param {
            continue;
        }
        let Some(cell) = factor.cells.get(*chosen) else {
            continue;
        };
        let Some(key_ty) = signature.param_types().get(key) else {
            return Err(Limit::Undetermined(
                "emptiness did not close for a slice cell".into(),
            ));
        };
        let hit = contains_holds(cell);
        let Some(key_value) = relation_key_value(key_ty, hit) else {
            return Err(Limit::Undetermined(
                "emptiness did not close for a slice cell".into(),
            ));
        };
        if let Some(slot) = slots.get_mut(key) {
            *slot = Some(key_value.clone());
        }
        record_contains(projection, &key_value, hit);
        if !hit && canonical_miss(projection) {
            projection.length = Some(LenRange { lo: 1, hi: Some(1) });
        }
    }
    Ok(())
}

/// A relation miss with no other element constraint.
fn canonical_miss(projection: &SliceProjection) -> bool {
    projection.sorted.is_none()
        && projection.quant.is_none()
        && projection.contains_true.is_empty()
        && projection.contains_false.len() == 1
        && projection.length.is_none()
}

fn relation_key_value(ty: &Ty, hit: bool) -> Option<Value> {
    match ty {
        Ty::Bool => Some(Value::Bool(true)),
        Ty::Int { name, .. } => {
            let limits = crate::ir::integer_type_bounds(name)?;
            let hit_key = if limits.contains(1) { 1 } else { limits.min };
            if hit {
                return Some(Value::Int(hit_key));
            }
            let miss = if hit_key != 2 && limits.contains(2) {
                2
            } else {
                hit_key
                    .checked_add(1)
                    .filter(|value| limits.contains(*value))?
            };
            Some(Value::Int(miss))
        }
        Ty::Option(_)
        | Ty::Enum { .. }
        | Ty::Str
        | Ty::String
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Slice { .. }
        | Ty::Result { .. }
        | Ty::Unit
        | Ty::Record { .. } => None,
    }
}

fn polish_relation_miss(elem: &Ty, projection: &SliceProjection, elements: &mut [Value]) {
    let canonical = projection.sorted.is_none()
        && projection.quant.is_none()
        && projection.contains_true.is_empty()
        && projection.contains_false.len() == 1
        && projection.length == Some(LenRange { lo: 1, hi: Some(1) });
    if !canonical || elements.len() != 1 {
        return;
    }
    let Some(key) = projection.contains_false.first() else {
        return;
    };
    let Some(preferred) = preferred_miss_fill(elem, key) else {
        return;
    };
    let Some(slot) = elements.first_mut() else {
        return;
    };
    if slot != key && *slot == zero_fill(elem) {
        *slot = preferred;
    }
}

fn preferred_miss_fill(elem: &Ty, key: &Value) -> Option<Value> {
    match (elem, key) {
        (Ty::Bool, Value::Bool(true)) => Some(Value::Bool(false)),
        (Ty::Bool, Value::Bool(false)) => Some(Value::Bool(true)),
        (Ty::Int { name, .. }, Value::Int(key_value)) => {
            let limits = crate::ir::integer_type_bounds(name)?;
            for candidate in [1_i128, 0, limits.min] {
                if candidate != *key_value && limits.contains(candidate) {
                    return Some(Value::Int(candidate));
                }
            }
            None
        }
        _ => None,
    }
}

fn zero_fill(elem: &Ty) -> Value {
    match elem {
        Ty::Bool => Value::Bool(false),
        Ty::Int { name, .. } => {
            let fill = crate::ir::integer_type_bounds(name)
                .map_or(0, |limits| if limits.contains(0) { 0 } else { limits.min });
            Value::Int(fill)
        }
        Ty::Option(_)
        | Ty::Enum { .. }
        | Ty::Str
        | Ty::String
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Slice { .. }
        | Ty::Result { .. }
        | Ty::Unit
        | Ty::Record { .. } => Value::Int(0),
    }
}

fn behavior_at(body: &Body, inputs: &[Value], params: &[String]) -> Behavior {
    match body {
        Body::Bool(expr) => Behavior::Constant(Value::Bool(eval(expr, inputs))),
        Body::Valued(expr) => value_behavior(expr, inputs, params),
    }
}

/// Behaviors already computed for an equivalence class.
///
/// A product stays within [`CELL_CAP`], so a linear lookup is enough.
struct BehaviorCache {
    entries: Vec<(Vec<usize>, Behavior)>,
    #[cfg(test)]
    evaluations: usize,
}

impl BehaviorCache {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            #[cfg(test)]
            evaluations: 0,
        }
    }
}

/// Class id per axis. An inactive dependent axis stays [`INACTIVE`].
fn class_key(classes: &[Vec<usize>], axis_index: &[usize]) -> Vec<usize> {
    axis_index
        .iter()
        .enumerate()
        .map(|(position, chosen)| {
            if *chosen == INACTIVE {
                INACTIVE
            } else {
                classes
                    .get(position)
                    .and_then(|row| row.get(*chosen).copied())
                    .unwrap_or(*chosen)
            }
        })
        .collect()
}

/// Evaluates `body` once per equivalence class and reuses that behavior.
fn cached_behavior(
    cache: &mut BehaviorCache,
    classes: &[Vec<usize>],
    axis_index: &[usize],
    body: &Body,
    inputs: &[Value],
    params: &[String],
) -> Behavior {
    let key = class_key(classes, axis_index);
    if let Some((_, behavior)) = cache.entries.iter().find(|(held, _)| *held == key) {
        return behavior.clone();
    }
    let behavior = behavior_at(body, inputs, params);
    #[cfg(test)]
    {
        cache.evaluations = cache.evaluations.saturating_add(1);
    }
    cache.entries.push((key, behavior.clone()));
    behavior
}

fn value_behavior(expr: &ValueExpr, inputs: &[Value], params: &[String]) -> Behavior {
    match expr {
        ValueExpr::Const(value) => Behavior::Constant(value.clone()),
        ValueExpr::Param(index) => Behavior::Varying(
            params
                .get(*index)
                .cloned()
                .unwrap_or_else(|| format!("param {index}")),
        ),
        ValueExpr::Arith(arith) => arith_behavior(arith, inputs, params),
        ValueExpr::If(condition, then_branch, else_branch) => {
            if eval(condition, inputs) {
                value_behavior(then_branch, inputs, params)
            } else {
                value_behavior(else_branch, inputs, params)
            }
        }
        ValueExpr::Seq(elements) => seq_behavior(elements, inputs, params),
        ValueExpr::Record { name, fields, form } => {
            record_behavior(name, fields, *form, inputs, params)
        }
        ValueExpr::Ctor {
            ctor,
            payload_ty,
            payload,
        } => match value_behavior(payload, inputs, params) {
            Behavior::Constant(value) => Behavior::Constant(ctor.apply(payload_ty, value)),
            Behavior::Varying(text) => Behavior::Varying(format!("{}({text})", ctor.name())),
            Behavior::Panics => Behavior::Panics,
        },
        ValueExpr::EnumCtor { path, payloads } => {
            let mut rendered = Vec::with_capacity(payloads.len());
            let mut values = Vec::with_capacity(payloads.len());
            let mut constant = true;
            let mut panics = false;
            for payload in payloads {
                match value_behavior(payload, inputs, params) {
                    Behavior::Constant(value) => {
                        rendered.push(value.render());
                        values.push(value);
                    }
                    Behavior::Varying(text) => {
                        constant = false;
                        rendered.push(text);
                    }
                    Behavior::Panics => panics = true,
                }
            }
            if panics {
                Behavior::Panics
            } else if constant {
                Behavior::Constant(Value::WithPayload {
                    path: path.clone(),
                    payloads: values,
                })
            } else {
                Behavior::Varying(format!("{path}({})", rendered.join(", ")))
            }
        }
        ValueExpr::Panic => Behavior::Panics,
        ValueExpr::Payload { shape, .. } => Behavior::Varying(shape.clone()),
        ValueExpr::Unread(reason) => Behavior::Varying(reason.clone()),
    }
}

/// One sequence literal. Every element constant means the cell holds that sequence.
fn seq_behavior(elements: &[ValueExpr], inputs: &[Value], params: &[String]) -> Behavior {
    let mut rendered = Vec::with_capacity(elements.len());
    let mut values = Vec::with_capacity(elements.len());
    let mut constant = true;
    for element in elements {
        match value_behavior(element, inputs, params) {
            Behavior::Constant(value) => {
                rendered.push(value.render());
                values.push(value);
            }
            Behavior::Varying(text) => {
                constant = false;
                rendered.push(text);
            }
            Behavior::Panics => return Behavior::Panics,
        }
    }
    if constant {
        Behavior::Constant(Value::Slice(values))
    } else {
        Behavior::Varying(format!("vec![{}]", rendered.join(", ")))
    }
}

/// One record. Every field constant means the cell holds that record.
fn record_behavior(
    name: &str,
    fields: &[(String, ValueExpr)],
    form: RecordForm,
    inputs: &[Value],
    params: &[String],
) -> Behavior {
    let mut rendered = Vec::with_capacity(fields.len());
    let mut values = Vec::with_capacity(fields.len());
    let mut constant = true;
    for (field, expr) in fields {
        match value_behavior(expr, inputs, params) {
            Behavior::Constant(value) => {
                rendered.push(render_part(field, &value.render(), form));
                values.push((field.clone(), value));
            }
            Behavior::Varying(text) => {
                constant = false;
                rendered.push(render_part(field, &text, form));
            }
            Behavior::Panics => return Behavior::Panics,
        }
    }
    if constant {
        Behavior::Constant(Value::Record {
            name: name.to_owned(),
            fields: values,
            form,
        })
    } else {
        Behavior::Varying(join_record(name, &rendered, form))
    }
}

/// One part of a varying record.
fn render_part(field: &str, text: &str, form: RecordForm) -> String {
    match form {
        RecordForm::Struct => format!("{field}: {text}"),
        RecordForm::Tuple => text.to_owned(),
    }
}

fn join_record(name: &str, parts: &[String], form: RecordForm) -> String {
    let inner = parts.join(", ");
    match form {
        RecordForm::Struct => format!("{name} {{ {inner} }}"),
        RecordForm::Tuple => format!("({inner})"),
    }
}

fn arith_behavior(arith: &Arith, inputs: &[Value], params: &[String]) -> Behavior {
    if arith_is_constant(arith) {
        match crate::semantics::eval_arith(arith, inputs) {
            Ok(value) => Behavior::Constant(Value::Int(value)),
            Err(reason) => Behavior::Varying(reason),
        }
    } else {
        Behavior::Varying(render_arith(arith, params))
    }
}

/// Whether unwitnessed cells receive a suggested input.
#[derive(Clone, Copy)]
enum Suggestions {
    /// The checks did not reach a fixed labeling.
    Omit,
    /// Suggest one input for each cell no test visits.
    Unwitnessed,
}

fn judge(
    signature: &Signature,
    model: &Model,
    tests: &[TestCase],
    gate: SuiteGate,
    bool_return: bool,
    scope: PartitionScope,
) -> Diagnosis {
    let placed = place_tests(model, tests);
    let witnessed = witnessed_of(model, tests, &placed);
    if placed.iter().any(Option::is_none) {
        let decomposition = fixed_decomposition(signature, model, &witnessed, Suggestions::Omit);
        let check = RawCheck::unknown(
            ReasonTag::Undetermined,
            "a test input did not fall in any cell of the decomposition",
        );
        return branched(bool_return, scope, decomposition, check.clone(), check);
    }
    let located = located_tests(tests, &placed);
    match gate {
        SuiteGate::Unreadable { reason } => {
            let decomposition =
                fixed_decomposition(signature, model, &witnessed, Suggestions::Omit);
            let check = RawCheck::unknown(ReasonTag::Undetermined, reason);
            return branched(bool_return, scope, decomposition, check.clone(), check);
        }
        SuiteGate::Inconsistent => {
            let decomposition =
                fixed_decomposition(signature, model, &witnessed, Suggestions::Omit);
            let check = RawCheck::unknown(
                ReasonTag::Undetermined,
                "the tests are inconsistent, so the anchored checks are not meaningful",
            );
            return branched(bool_return, scope, decomposition, check.clone(), check);
        }
        SuiteGate::Ready => {}
    }
    let feasibility = feasibility_check(model, &located, bool_return);
    let suggestions = if feasibility.status == DiagnosticStatus::Violated {
        Suggestions::Omit
    } else {
        Suggestions::Unwitnessed
    };
    let decomposition = fixed_decomposition(signature, model, &witnessed, suggestions);
    let feasibility_violated = feasibility.status == DiagnosticStatus::Violated;
    let cells = decomposition.cells.as_deref().unwrap_or(&[]);
    if bool_return {
        let type_determination = type_check(model, cells, feasibility_violated);
        let coordinate_determination =
            coordinate_check(signature, model, &located, feasibility_violated);
        Diagnosis {
            decomposition,
            feasibility,
            type_determination: Some(type_determination),
            coordinate_determination: Some(coordinate_determination),
            partition_determination: None,
            kind_mismatch: None,
        }
    } else {
        let partition = partition_check(
            signature,
            model,
            &located,
            cells,
            feasibility_violated,
            scope,
        );
        Diagnosis {
            decomposition,
            feasibility,
            type_determination: None,
            coordinate_determination: None,
            partition_determination: Some(partition),
            kind_mismatch: None,
        }
    }
}

fn place_tests(model: &Model, tests: &[TestCase]) -> Vec<Option<usize>> {
    tests
        .iter()
        .map(|test| locate(model, &test.inputs))
        .collect()
}

fn witnessed_of(model: &Model, tests: &[TestCase], placed: &[Option<usize>]) -> Vec<bool> {
    let mut witnessed = vec![false; model.cells.len()];
    for (test, index) in tests.iter().zip(placed) {
        let Some(index) = index else {
            continue;
        };
        let Some(cell) = model.cells.get(*index) else {
            continue;
        };
        if !same_outcome(&cell.behavior, test) {
            continue;
        }
        if let Some(slot) = witnessed.get_mut(*index) {
            *slot = true;
        }
    }
    witnessed
}

/// Tests whose claimed result is the other kind from the cell they fall in.
fn kind_mismatch_reason(
    signature: &Signature,
    model: &Model,
    tests: &[TestCase],
) -> Option<String> {
    let mut mismatches = Vec::new();
    for test in tests {
        let Some(index) = locate(model, &test.inputs) else {
            continue;
        };
        let Some(cell) = model.cells.get(index) else {
            continue;
        };
        if same_outcome(&cell.behavior, test) {
            continue;
        }
        let rendered = call_text(signature, &test.inputs);
        if cell_panics(&cell.behavior) {
            mismatches.push(format!(
                "{rendered} asserts a value in a cell whose result is panics"
            ));
        } else {
            mismatches.push(format!(
                "{rendered} expects a panic in a cell that returns a value"
            ));
        }
    }
    if mismatches.is_empty() {
        None
    } else {
        Some(format!(
            "Some tests disagree with the cell's panic result: {}.",
            mismatches.join("; ")
        ))
    }
}

fn located_tests<'a>(
    tests: &'a [TestCase],
    placed: &[Option<usize>],
) -> Vec<(usize, &'a TestCase)> {
    let mut located = Vec::new();
    for (index, test) in placed.iter().zip(tests) {
        if let Some(index) = index {
            located.push((*index, test));
        }
    }
    located
}

fn fixed_decomposition(
    signature: &Signature,
    model: &Model,
    witnessed: &[bool],
    suggestions: Suggestions,
) -> Decomposition {
    Decomposition {
        complete: true,
        cell_count: Some(model.cells.len()),
        notes: Vec::new(),
        axes: Some(decomposition_axes(signature, model)),
        cells: Some(decomposition_cells(
            signature,
            model,
            witnessed,
            suggestions,
        )),
    }
}

fn decomposition_axes(_signature: &Signature, model: &Model) -> Vec<DecompositionAxis> {
    model
        .axes
        .iter()
        .map(|axis| DecompositionAxis {
            parameter: axis.name.clone(),
            segments: axis
                .cells
                .iter()
                .map(|cell| DecompositionSegment {
                    label: cell.label.clone(),
                })
                .collect(),
        })
        .collect()
}

fn decomposition_cells(
    signature: &Signature,
    model: &Model,
    witnessed: &[bool],
    suggestions: Suggestions,
) -> Vec<DecompositionCell> {
    model
        .cells
        .iter()
        .zip(witnessed)
        .map(|(cell, seen)| DecompositionCell {
            segments: cell.axis_index.clone(),
            witnessed: *seen,
            label: Some(behavior_label(&cell.behavior)),
            suggestion: cell_suggestion(model, signature, cell, *seen, suggestions),
        })
        .collect()
}

fn behavior_label(behavior: &Behavior) -> String {
    match behavior {
        Behavior::Constant(value) => value.render(),
        Behavior::Varying(shape) => shape.clone(),
        Behavior::Panics => "panics".to_owned(),
    }
}

/// Whether `test` is a `#[should_panic]` witness.
fn expects_panic(test: &TestCase) -> bool {
    matches!(test.expected, Value::Panic)
}

/// Whether the cell's result is `panics`.
fn cell_panics(behavior: &Behavior) -> bool {
    matches!(behavior, Behavior::Panics)
}

/// A witness counts only when it claims the cell's kind of result.
fn same_outcome(behavior: &Behavior, test: &TestCase) -> bool {
    cell_panics(behavior) == expects_panic(test)
}

fn cell_suggestion(
    model: &Model,
    signature: &Signature,
    cell: &ProductCell,
    witnessed: bool,
    suggestions: Suggestions,
) -> Option<String> {
    match suggestions {
        Suggestions::Unwitnessed if !witnessed => {
            use std::fmt::Write as _;
            let mut text = call_text(signature, &cell.representative);
            if cell_panics(&cell.behavior) {
                text = format!("#[should_panic] {text};");
            }
            // A remainder class on an axis is a family, not a point:
            // state its progression next to the suggested member,
            // so the reader can pick a member of their own.
            for (position, chosen) in cell.axis_index.iter().enumerate() {
                let Some(axis) = model.axes.get(position) else {
                    continue;
                };
                let Some(axis_cell) = axis.cells.get(*chosen) else {
                    continue;
                };
                let AxisKind::Integer {
                    family: Some(family),
                    ..
                } = &axis_cell.kind
                else {
                    continue;
                };
                if family.contains("(k ") {
                    let _ = write!(text, " ({} = {family})", axis.name);
                } else {
                    let _ = write!(text, " ({} = {family} for any integer k)", axis.name);
                }
            }
            Some(text)
        }
        Suggestions::Omit | Suggestions::Unwitnessed => None,
    }
}

/// The `Unwitnessed cell` / `Suggested input` pairs.
///
/// Cells in one equivalence class share a pair. A class of one cell
/// keeps the historical two lines. A larger class names its first cell
/// and lists the rest. Witnesses stay per cell, so a witnessed member
/// is absent from the list and does not cover the others.
fn unwitnessed_lines(model: &Model, cells: &[DecompositionCell]) -> Vec<String> {
    let mut groups: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();
    for (index, (cell, report)) in model.cells.iter().zip(cells).enumerate() {
        if report.suggestion.is_none() {
            continue;
        }
        let key = class_key(&model.classes, &cell.axis_index);
        if let Some((_, members)) = groups.iter_mut().find(|(held, _)| *held == key) {
            members.push(index);
        } else {
            groups.push((key, vec![index]));
        }
    }
    let mut lines = Vec::new();
    for (_, members) in groups {
        let Some(first_index) = members.first().copied() else {
            continue;
        };
        let (Some(cell), Some(suggestion)) = (
            model.cells.get(first_index),
            cells
                .get(first_index)
                .and_then(|report| report.suggestion.as_deref()),
        ) else {
            continue;
        };
        if members.len() == 1 {
            lines.push(format!("Unwitnessed cell: {}", cell.label));
        } else {
            let count = members.len();
            let labels = joined_labels(model, &members);
            lines.push(format!(
                "Unwitnessed cell: {} ({count} equivalent variants: {labels})",
                cell.label
            ));
        }
        lines.push(format!("Suggested input: {suggestion}"));
    }
    lines
}

fn joined_labels(model: &Model, members: &[usize]) -> String {
    let mut labels = Vec::new();
    for index in members {
        if let Some(cell) = model.cells.get(*index) {
            labels.push(cell.label.as_str());
        }
    }
    labels.join(", ")
}

fn locate(model: &Model, inputs: &[Value]) -> Option<usize> {
    model.cells.iter().position(|cell| {
        cell.axis_index
            .iter()
            .enumerate()
            .all(|(position, chosen)| choice_holds(&model.axes, position, *chosen, inputs))
    })
}

/// An inactive choice matches when the guard is false, even if the index happens to exist at this particular length.
fn choice_holds(axes: &[Axis], position: usize, chosen: usize, inputs: &[Value]) -> bool {
    let Some(factor) = axes.get(position) else {
        return false;
    };
    let active = guard_holds(axes, factor, inputs);
    if chosen == INACTIVE {
        return !active;
    }
    if !active {
        return false;
    }
    let Some(cell) = factor.cells.get(chosen) else {
        return false;
    };
    if matches!(factor.source, AxisSource::Zone { .. }) {
        return zone_contains(factor, cell, inputs);
    }
    let Some(value) = project_value(factor, inputs) else {
        return false;
    };
    axis_contains(factor, cell, &value)
}

/// Whether `inputs` sits in this difference-constraint region.
fn zone_contains(axis: &Axis, cell: &AxisCell, inputs: &[Value]) -> bool {
    let AxisSource::Zone {
        params,
        spans,
        pairs,
        ..
    } = &axis.source
    else {
        return false;
    };
    let AxisKind::Zone {
        signs, intervals, ..
    } = &cell.kind
    else {
        return false;
    };
    let mut numbers = Vec::with_capacity(params.len());
    for (param, span) in params.iter().zip(spans) {
        let Some(Value::Int(number)) = inputs.get(*param) else {
            return false;
        };
        numbers.push((*number, *span));
    }
    for (interval, (number, span)) in intervals.iter().zip(&numbers) {
        if !interval_contains(*interval, *number, *span) {
            return false;
        }
    }
    for (sign, (left, right)) in signs.iter().zip(pairs) {
        let Some((left_value, _)) = numbers.get(*left) else {
            return false;
        };
        let Some((right_value, _)) = numbers.get(*right) else {
            return false;
        };
        let actual = left_value.cmp(right_value);
        let want = match sign {
            -1 => std::cmp::Ordering::Less,
            0 => std::cmp::Ordering::Equal,
            1 => std::cmp::Ordering::Greater,
            _ => return false,
        };
        if actual != want {
            return false;
        }
    }
    true
}

fn guard_holds(axes: &[Axis], factor: &Axis, inputs: &[Value]) -> bool {
    let Some(guard) = &factor.guard else {
        return true;
    };
    let Some(guard_axis) = axes.get(guard.axis) else {
        return false;
    };
    let Some(value) = project_value(guard_axis, inputs) else {
        return false;
    };
    guard.cells.iter().any(|index| {
        guard_axis
            .cells
            .get(*index)
            .is_some_and(|cell| axis_contains(guard_axis, cell, &value))
    })
}

fn project_value(axis: &Axis, inputs: &[Value]) -> Option<Value> {
    match &axis.source {
        AxisSource::Param(index) => inputs.get(*index).cloned(),
        AxisSource::Payload { param, side } => payload_projection(inputs.get(*param)?, *side),
        AxisSource::PayloadRel { param, left, right } => {
            let value = inputs.get(*param)?;
            let left_value = payload_projection(value, *left)?;
            let right_value = payload_projection(value, *right)?;
            Some(Value::Bool(left_value == right_value))
        }
        AxisSource::Inner { param } => match inputs.get(*param)? {
            Value::NestInt(Some(inner)) => Some(Value::OptionInt(*inner)),
            Value::Bool(_)
            | Value::Option(_)
            | Value::OptionInt(_)
            | Value::Ok(_)
            | Value::Err(_)
            | Value::Unit
            | Value::Variant(_)
            | Value::WithPayload { .. }
            | Value::Int(_)
            | Value::Str(_)
            | Value::Slice(_)
            | Value::Char(_)
            | Value::Fin(_)
            | Value::NestInt(_)
            | Value::Float(_)
            | Value::Record { .. }
            | Value::Panic => None,
        },
        AxisSource::Index { param, index } => {
            let Value::Slice(elements) = inputs.get(*param)? else {
                return None;
            };
            let position = usize::try_from(*index).ok()?;
            elements.get(position).cloned()
        }
        AxisSource::Length(index) => {
            let Value::Slice(elements) = inputs.get(*index)? else {
                return None;
            };
            Some(Value::Int(i128::try_from(elements.len()).ok()?))
        }
        AxisSource::Sorted(index) => {
            let Value::Slice(elements) = inputs.get(*index)? else {
                return None;
            };
            Some(Value::Bool(slice::is_sorted(elements)))
        }
        AxisSource::Contains { param, key } => {
            let Value::Slice(elements) = inputs.get(*param)? else {
                return None;
            };
            Some(Value::Bool(elements.contains(key)))
        }
        AxisSource::Relation { slice, key } => {
            let Value::Slice(elements) = inputs.get(*slice)? else {
                return None;
            };
            let key_value = inputs.get(*key)?;
            Some(Value::Bool(elements.contains(key_value)))
        }
        AxisSource::Quant { param, kind, pred } => {
            let Value::Slice(elements) = inputs.get(*param)? else {
                return None;
            };
            Some(Value::Int(slice::quant_code(elements, *kind, pred)))
        }
        AxisSource::Zone { .. } => None,
    }
}

fn payload_projection(value: &Value, side: PayloadSide) -> Option<Value> {
    match (side, value) {
        (
            PayloadSide::Some,
            Value::OptionInt(Some(number)) | Value::NestInt(Some(Some(number))),
        ) => Some(Value::Int(*number)),
        (PayloadSide::Ok, Value::Ok(payload)) | (PayloadSide::Err, Value::Err(payload)) => {
            Some(payload.as_ref().clone())
        }
        (PayloadSide::Enum { field, nest, .. }, Value::WithPayload { .. }) => {
            enum_field_value(value, field, nest).cloned()
        }
        _ => None,
    }
}

fn coordinate_of(axis: &Axis, inputs: &[Value]) -> Option<i128> {
    match &axis.source {
        AxisSource::Param(index) => match inputs.get(*index)? {
            Value::Int(value) => Some(*value),
            Value::Char(ch) => Some(crate::ir::code_point(*ch)),
            Value::Bool(_)
            | Value::Option(_)
            | Value::OptionInt(_)
            | Value::Ok(_)
            | Value::Err(_)
            | Value::Unit
            | Value::Variant(_)
            | Value::WithPayload { .. }
            | Value::Str(_)
            | Value::Slice(_)
            | Value::Fin(_)
            | Value::NestInt(_)
            | Value::Float(_)
            | Value::Record { .. }
            | Value::Panic => None,
        },
        AxisSource::Payload { param, side } => {
            match payload_projection(inputs.get(*param)?, *side)? {
                Value::Int(number) => Some(number),
                Value::Char(ch) => Some(crate::ir::code_point(ch)),
                Value::Bool(_)
                | Value::Option(_)
                | Value::OptionInt(_)
                | Value::Ok(_)
                | Value::Err(_)
                | Value::Unit
                | Value::Variant(_)
                | Value::WithPayload { .. }
                | Value::Str(_)
                | Value::Slice(_)
                | Value::Fin(_)
                | Value::NestInt(_)
                | Value::Float(_)
                | Value::Record { .. }
                | Value::Panic => None,
            }
        }
        AxisSource::Index { param, index } => {
            let Value::Slice(elements) = inputs.get(*param)? else {
                return None;
            };
            let position = usize::try_from(*index).ok()?;
            match elements.get(position)? {
                Value::Int(number) => Some(*number),
                Value::Char(ch) => Some(crate::ir::code_point(*ch)),
                Value::Bool(_)
                | Value::Option(_)
                | Value::OptionInt(_)
                | Value::Ok(_)
                | Value::Err(_)
                | Value::Unit
                | Value::Variant(_)
                | Value::WithPayload { .. }
                | Value::Str(_)
                | Value::Slice(_)
                | Value::Fin(_)
                | Value::NestInt(_)
                | Value::Float(_)
                | Value::Record { .. }
                | Value::Panic => None,
            }
        }
        AxisSource::Length(index) => match inputs.get(*index)? {
            Value::Slice(elements) => i128::try_from(elements.len()).ok(),
            Value::Bool(_)
            | Value::Option(_)
            | Value::OptionInt(_)
            | Value::Ok(_)
            | Value::Err(_)
            | Value::Unit
            | Value::Variant(_)
            | Value::WithPayload { .. }
            | Value::Int(_)
            | Value::Str(_)
            | Value::Char(_)
            | Value::Fin(_)
            | Value::NestInt(_)
            | Value::Float(_)
            | Value::Record { .. }
            | Value::Panic => None,
        },
        AxisSource::Inner { .. }
        | AxisSource::Sorted(_)
        | AxisSource::Contains { .. }
        | AxisSource::Quant { .. }
        | AxisSource::Relation { .. }
        | AxisSource::PayloadRel { .. }
        | AxisSource::Zone { .. } => None,
    }
}

fn axis_contains(axis: &Axis, cell: &AxisCell, value: &Value) -> bool {
    match &cell.kind {
        AxisKind::Discrete => cell.representative.covers(value),
        AxisKind::StringOther { excluded } => match value {
            Value::Str(text) => excluded.iter().all(|literal| literal != text),
            _ => false,
        },
        AxisKind::FloatOther { excluded } => match value {
            Value::Float(point) => !excluded.contains(point),
            _ => false,
        },
        AxisKind::Integer {
            interval,
            rem_vector,
            ..
        } => {
            let number = match value {
                Value::Int(number) => *number,
                Value::Char(ch) => crate::ir::code_point(*ch),
                Value::Bool(_)
                | Value::Option(_)
                | Value::OptionInt(_)
                | Value::Ok(_)
                | Value::Err(_)
                | Value::Unit
                | Value::Variant(_)
                | Value::WithPayload { .. }
                | Value::Str(_)
                | Value::Slice(_)
                | Value::Fin(_)
                | Value::NestInt(_)
                | Value::Float(_)
                | Value::Record { .. }
                | Value::Panic => return false,
            };
            let Some(span) = axis.span else {
                return false;
            };
            if !interval_contains(*interval, number, span) {
                return false;
            }
            match rem_vector {
                None => true,
                Some(vector) => {
                    let actual: Vec<bool> = axis
                        .rem_atoms
                        .iter()
                        .map(|atom| holds(number, atom))
                        .collect();
                    actual == *vector
                }
            }
        }
        AxisKind::Tag { kind } => tag_matches(value, *kind),
        AxisKind::Any => true,
        // A zone region is a relation on the whole input, not one projected value.
        AxisKind::Zone { .. } => false,
    }
}

fn tag_matches(value: &Value, kind: TagKind) -> bool {
    matches!(
        (value, kind),
        (
            Value::Option(None) | Value::OptionInt(None) | Value::NestInt(None) | Value::Fin(None),
            TagKind::None
        ) | (
            Value::Option(Some(_))
                | Value::OptionInt(Some(_))
                | Value::NestInt(Some(_))
                | Value::Fin(Some(_)),
            TagKind::Some
        ) | (Value::Ok(_), TagKind::Ok)
            | (Value::Err(_), TagKind::Err)
    )
}

fn interval_contains(interval: Interval, value: i128, span: crate::ir::IntSpan) -> bool {
    if value < span.min {
        return false;
    }
    if span.max.is_some_and(|max| value > max) {
        return false;
    }
    if let Some(lo) = interval.lo
        && value < lo
    {
        return false;
    }
    if let Some(hi) = interval.hi
        && value > hi
    {
        return false;
    }
    true
}

struct Allowance {
    required: BTreeSet<Value>,
    excluded: BTreeSet<Value>,
    conflict: bool,
}

impl Allowance {
    fn new() -> Self {
        Self {
            required: BTreeSet::new(),
            excluded: BTreeSet::new(),
            conflict: false,
        }
    }

    fn observe(&mut self, test: &TestCase, bool_domain: bool) {
        if test.negative && bool_domain {
            let Value::Bool(excluded) = &test.expected else {
                self.conflict = true;
                return;
            };
            self.require(Value::Bool(!excluded));
            return;
        }
        if test.negative {
            if self.required.contains(&test.expected) {
                self.conflict = true;
            }
            self.excluded.insert(test.expected.clone());
            return;
        }
        self.require(test.expected.clone());
    }

    fn require(&mut self, value: Value) {
        if self.excluded.contains(&value) {
            self.conflict = true;
        }
        self.required.insert(value);
        if self.required.len() > 1 {
            self.conflict = true;
        }
    }

    fn describe(&self) -> String {
        let mut parts: Vec<String> = self.required.iter().map(Value::render).collect();
        for value in &self.excluded {
            parts.push(format!("not {}", value.render()));
        }
        parts.join(" and ")
    }
}

fn feasibility_check(model: &Model, located: &[(usize, &TestCase)], bool_return: bool) -> RawCheck {
    let mut lines = Vec::new();
    for (index, cell) in model.cells.iter().enumerate() {
        if !matches!(cell.behavior, Behavior::Constant(_)) {
            continue;
        }
        let mut allowance = Allowance::new();
        for (at, test) in located {
            if *at == index && same_outcome(&cell.behavior, test) {
                allowance.observe(test, bool_return);
            }
        }
        if allowance.conflict {
            lines.push(format!(
                "Tests in cell {} require incompatible values ({}). The cause may be the tests, or an intent finer than this decomposition.",
                cell.label,
                allowance.describe()
            ));
        }
    }
    if lines.is_empty() {
        RawCheck::satisfied(lines)
    } else {
        RawCheck::violated(lines)
    }
}

fn type_check(model: &Model, cells: &[DecompositionCell], feasibility_violated: bool) -> RawCheck {
    if feasibility_violated {
        return RawCheck::unknown(
            ReasonTag::Undetermined,
            "anchored feasibility failed, so no single labeling of the cells is fixed",
        );
    }
    let lines = unwitnessed_lines(model, cells);
    if lines.is_empty() {
        RawCheck::satisfied(lines)
    } else {
        RawCheck::violated(lines)
    }
}

/// Where a suggested age is written into a call.
enum SuggestWrite {
    /// Replace the integer in this declared slot.
    IntSlot(usize),
    /// Rebuild the slice at this declared slot for an exact length.
    Length { param: usize, base: SliceProjection },
    /// Replace the slice with a one-element slice holding the age.
    Element { param: usize },
    /// Replace the integer payload inside `Some`, `Ok`, or `Err`.
    Payload { param: usize, side: PayloadSide },
    /// Replace one literal element of the slice.
    Index { param: usize, index: u32 },
}

struct Boundary {
    name: String,
    pivot: i128,
    lo: i128,
    hi: i128,
    template: Vec<Value>,
    write: SuggestWrite,
    /// The suggested points sit in a cell whose result is `panics`.
    panics: bool,
}

fn coordinate_check(
    signature: &Signature,
    model: &Model,
    located: &[(usize, &TestCase)],
    feasibility_violated: bool,
) -> RawCheck {
    let found = match with_element_boundaries(signature, model, located) {
        Ok(found) => found,
        Err(limit) => return RawCheck::unknown(limit.tag(), limit.detail()),
    };
    if feasibility_violated && found.is_empty() {
        return RawCheck::unknown(
            ReasonTag::Undetermined,
            "anchored feasibility failed, and no clean boundary has undetermined points",
        );
    }
    let mut check = render_boundaries(signature, &found);
    check.undetermined = undetermined_parameters(&found);
    check
}

fn partition_check(
    signature: &Signature,
    model: &Model,
    located: &[(usize, &TestCase)],
    cells: &[DecompositionCell],
    feasibility_violated: bool,
    scope: PartitionScope,
) -> RawCheck {
    let boundaries = match with_element_boundaries(signature, model, located) {
        Ok(found) => found,
        Err(limit) => return RawCheck::unknown(limit.tag(), limit.detail()),
    };
    let mut lines = Vec::new();
    if !feasibility_violated {
        lines.extend(unwitnessed_lines(model, cells));
    }
    let mut rendered = render_boundaries(signature, &boundaries);
    lines.append(&mut rendered.lines);
    lines.push(partition_sentence(scope).to_owned());
    if feasibility_violated && boundaries.is_empty() {
        let mut check = RawCheck::unknown(
            ReasonTag::Undetermined,
            "anchored feasibility failed, so the partition is not fixed",
        );
        check.lines = lines;
        return check;
    }
    if lines
        .iter()
        .any(|line| line.starts_with("Unwitnessed") || line.starts_with("Boundary"))
    {
        RawCheck::violated(lines)
    } else {
        RawCheck::satisfied(lines)
    }
}

fn render_boundaries(signature: &Signature, boundaries: &[Boundary]) -> RawCheck {
    let mut lines = Vec::new();
    for boundary in boundaries {
        lines.push(format!(
            "Boundary at {} on {}: {}.",
            format_pivot(boundary),
            boundary.name,
            point_phrase(boundary.lo, boundary.hi)
        ));
        let suggestions = suggest_ages(boundary.lo, boundary.hi, boundary.pivot);
        let rendered = suggestions
            .iter()
            .filter_map(|age| {
                let text = suggestion_text(signature, boundary, *age)?;
                Some(if boundary.panics {
                    format!("#[should_panic] {text};")
                } else {
                    text
                })
            })
            .collect::<Vec<_>>()
            .join(", ");
        if rendered.is_empty() {
            continue;
        }
        let label = if suggestions.len() == 1 {
            "Suggested input:"
        } else {
            "Suggested inputs:"
        };
        lines.push(format!("{label} {rendered}"));
    }
    if boundaries.is_empty() {
        RawCheck::satisfied(lines)
    } else {
        RawCheck::violated(lines)
    }
}

fn format_pivot(boundary: &Boundary) -> String {
    if boundary
        .template
        .iter()
        .any(|value| matches!(value, Value::Char(_)))
        && let Some(ch) = crate::ir::scalar_char(boundary.pivot)
    {
        return format!("{ch:?}");
    }
    boundary.pivot.to_string()
}

fn suggestion_text(signature: &Signature, boundary: &Boundary, age: i128) -> Option<String> {
    match &boundary.write {
        SuggestWrite::IntSlot(index) => {
            let mut inputs = boundary.template.clone();
            match inputs.get_mut(*index) {
                Some(Value::Int(slot)) => *slot = age,
                Some(Value::Char(slot)) => *slot = crate::ir::scalar_char(age)?,
                _ => return None,
            }
            Some(call_text(signature, &inputs))
        }
        SuggestWrite::Length { param, base } => {
            let elements = length_suggestion(signature, *param, base, age)?;
            let mut inputs = boundary.template.clone();
            let slot = inputs.get_mut(*param)?;
            *slot = Value::Slice(elements);
            Some(call_text(signature, &inputs))
        }
        SuggestWrite::Element { param } => {
            let mut inputs = boundary.template.clone();
            let slot = inputs.get_mut(*param)?;
            *slot = Value::Slice(vec![Value::Int(age)]);
            Some(call_text(signature, &inputs))
        }
        SuggestWrite::Payload { param, side } => {
            let mut inputs = boundary.template.clone();
            let slot = inputs.get_mut(*param)?;
            let mut held = Some(std::mem::replace(slot, Value::Unit));
            place_payload(
                &mut held,
                signature.param_types().get(*param),
                *side,
                &Value::Int(age),
            );
            if let Some(next) = held {
                *slot = next;
            }
            Some(call_text(signature, &inputs))
        }
        SuggestWrite::Index { param, index } => {
            let mut inputs = boundary.template.clone();
            let Value::Slice(elements) = inputs.get_mut(*param)? else {
                return None;
            };
            let position = usize::try_from(*index).ok()?;
            let slot = elements.get_mut(position)?;
            *slot = Value::Int(age);
            Some(call_text(signature, &inputs))
        }
    }
}

fn length_suggestion(
    signature: &Signature,
    param: usize,
    base: &SliceProjection,
    age: i128,
) -> Option<Vec<Value>> {
    let Ty::Slice { elem, .. } = signature.param_types().get(param)? else {
        return None;
    };
    let len = usize::try_from(age).ok()?;
    if base.elements_free() {
        slice::length_fill(elem, len)
    } else {
        slice::witness_at_len(elem, base, len)
    }
}

/// The same inclusive ends `point_phrase` describes, grouped by parameter.
fn undetermined_parameters(boundaries: &[Boundary]) -> Vec<UndeterminedParameter> {
    let mut spans: Vec<UndeterminedParameter> = Vec::new();
    for boundary in boundaries {
        let range = UndeterminedRange {
            from: Some(boundary.lo),
            to: Some(boundary.hi),
        };
        if let Some(last) = spans.last_mut()
            && last.parameter == boundary.name
        {
            last.ranges.push(range);
        } else {
            spans.push(UndeterminedParameter {
                parameter: boundary.name.clone(),
                ranges: vec![range],
            });
        }
    }
    spans
}

fn with_element_boundaries(
    signature: &Signature,
    model: &Model,
    located: &[(usize, &TestCase)],
) -> Result<Vec<Boundary>, Limit> {
    let mut found = boundaries(model, located);
    found.extend(element_boundaries(signature, model, located)?);
    Ok(found)
}

fn boundaries(model: &Model, located: &[(usize, &TestCase)]) -> Vec<Boundary> {
    let mut found = Vec::new();
    for (param, axis) in model.axes.iter().enumerate() {
        let max_order = axis
            .cells
            .iter()
            .filter_map(|cell| match &cell.kind {
                AxisKind::Integer { order_index, .. } => Some(*order_index),
                AxisKind::Discrete
                | AxisKind::StringOther { .. }
                | AxisKind::FloatOther { .. }
                | AxisKind::Tag { .. }
                | AxisKind::Any
                | AxisKind::Zone { .. } => None,
            })
            .max();
        let Some(max_order) = max_order else {
            continue;
        };
        let mut left_index = 0_usize;
        while left_index < max_order {
            if let Some(boundary) = one_boundary(param, left_index, model, located) {
                found.push(boundary);
            }
            left_index = left_index.saturating_add(1);
        }
    }
    found.extend(zone_literal_boundaries(model, located));
    found
}

/// Literal cuts inside a difference-constraint cluster.
///
/// Sign changes are cells, not coordinate gaps. Only an interval split
/// of one cluster variable can leave slack.
fn zone_literal_boundaries(model: &Model, located: &[(usize, &TestCase)]) -> Vec<Boundary> {
    let mut found = Vec::new();
    for (axis_at, axis) in model.axes.iter().enumerate() {
        let AxisSource::Zone { params, .. } = &axis.source else {
            continue;
        };
        for var in 0..params.len() {
            let Some(max_order) = zone_max_order(axis, var) else {
                continue;
            };
            let mut left_index = 0_usize;
            while left_index < max_order {
                if let Some(boundary) = one_zone_boundary(axis_at, var, left_index, model, located)
                {
                    found.push(boundary);
                }
                left_index = left_index.saturating_add(1);
            }
        }
    }
    found
}

fn zone_max_order(axis: &Axis, var: usize) -> Option<usize> {
    axis.cells
        .iter()
        .filter_map(|cell| {
            let AxisKind::Zone { orders, .. } = &cell.kind else {
                return None;
            };
            orders.get(var).copied()
        })
        .max()
}

fn one_zone_boundary(
    axis_at: usize,
    var: usize,
    order_index: usize,
    model: &Model,
    located: &[(usize, &TestCase)],
) -> Option<Boundary> {
    let mut acc: Option<(i128, i128)> = None;
    let mut pivot = None;
    let mut template = None;
    let mut template_panics = false;
    let mut saw = false;
    for (left_at, left) in model.cells.iter().enumerate() {
        for (right_at, right) in model.cells.iter().enumerate() {
            if !zone_adjacent(model, left, right, axis_at, var, order_index) {
                continue;
            }
            if left.behavior == right.behavior {
                continue;
            }
            if !cell_is_clean(left_at, &left.behavior, located)
                || !cell_is_clean(right_at, &right.behavior, located)
            {
                continue;
            }
            let Some(last_left) = zone_extreme(model, located, left_at, axis_at, var, true) else {
                continue;
            };
            let Some(first_right) = zone_extreme(model, located, right_at, axis_at, var, false)
            else {
                continue;
            };
            let Some(lo) = last_left.checked_add(1) else {
                continue;
            };
            let Some(hi) = first_right.checked_sub(1) else {
                continue;
            };
            saw = true;
            if lo > hi {
                return None;
            }
            acc = Some(match acc {
                None => (lo, hi),
                Some((acc_lo, acc_hi)) => (acc_lo.max(lo), acc_hi.min(hi)),
            });
            if pivot.is_none() {
                pivot = zone_right_bound(model, right, axis_at, var);
                template = Some(right.representative.clone());
                template_panics = cell_panics(&right.behavior);
            }
        }
    }
    if !saw {
        return None;
    }
    let (lo, hi) = acc?;
    if lo > hi {
        return None;
    }
    let pivot = pivot?;
    let template = template?;
    let axis = model.axes.get(axis_at)?;
    let AxisSource::Zone { params, names, .. } = &axis.source else {
        return None;
    };
    let param = *params.get(var)?;
    let name = names.get(var).cloned().unwrap_or_else(|| axis.name.clone());
    Some(Boundary {
        name,
        pivot,
        lo,
        hi,
        template,
        write: SuggestWrite::IntSlot(param),
        panics: template_panics,
    })
}

fn zone_adjacent(
    model: &Model,
    left: &ProductCell,
    right: &ProductCell,
    axis_at: usize,
    var: usize,
    order_index: usize,
) -> bool {
    for (index, axis) in model.axes.iter().enumerate() {
        let Some(left_index) = left.axis_index.get(index).copied() else {
            return false;
        };
        let Some(right_index) = right.axis_index.get(index).copied() else {
            return false;
        };
        if index != axis_at {
            if left_index != right_index {
                return false;
            }
            continue;
        }
        let Some(left_cell) = axis.cells.get(left_index) else {
            return false;
        };
        let Some(right_cell) = axis.cells.get(right_index) else {
            return false;
        };
        let (
            AxisKind::Zone {
                signs: left_signs,
                orders: left_orders,
                ..
            },
            AxisKind::Zone {
                signs: right_signs,
                orders: right_orders,
                ..
            },
        ) = (&left_cell.kind, &right_cell.kind)
        else {
            return false;
        };
        if left_signs != right_signs {
            return false;
        }
        let next = order_index.saturating_add(1);
        for (position, (left_order, right_order)) in
            left_orders.iter().zip(right_orders).enumerate()
        {
            if position == var {
                if *left_order != order_index || *right_order != next {
                    return false;
                }
            } else if left_order != right_order {
                return false;
            }
        }
    }
    true
}

fn zone_right_bound(model: &Model, cell: &ProductCell, axis_at: usize, var: usize) -> Option<i128> {
    let axis = model.axes.get(axis_at)?;
    let index = *cell.axis_index.get(axis_at)?;
    let axis_cell = axis.cells.get(index)?;
    let AxisKind::Zone { intervals, .. } = &axis_cell.kind else {
        return None;
    };
    intervals.get(var)?.lo
}

fn zone_extreme(
    model: &Model,
    located: &[(usize, &TestCase)],
    cell: usize,
    axis_at: usize,
    var: usize,
    maximum: bool,
) -> Option<i128> {
    let axis = model.axes.get(axis_at)?;
    let AxisSource::Zone { params, .. } = &axis.source else {
        return None;
    };
    let param = *params.get(var)?;
    let mut best: Option<i128> = None;
    for (index, test) in located {
        if *index != cell {
            continue;
        }
        let Some(Value::Int(value)) = test.inputs.get(param) else {
            continue;
        };
        best = Some(match best {
            None => *value,
            Some(previous) if maximum => previous.max(*value),
            Some(previous) => previous.min(*value),
        });
    }
    best
}

fn one_boundary(
    param: usize,
    order_index: usize,
    model: &Model,
    located: &[(usize, &TestCase)],
) -> Option<Boundary> {
    let mut acc: Option<(i128, i128)> = None;
    let mut pivot = None;
    let mut template = None;
    let mut template_panics = false;
    let mut saw = false;
    for (left_at, left) in model.cells.iter().enumerate() {
        for (right_at, right) in model.cells.iter().enumerate() {
            if !adjacent(model, left, right, param, order_index) {
                continue;
            }
            if left.behavior == right.behavior {
                continue;
            }
            if !cell_is_clean(left_at, &left.behavior, located)
                || !cell_is_clean(right_at, &right.behavior, located)
            {
                continue;
            }
            let Some(last_left) = extreme(model, located, left_at, param, true) else {
                continue;
            };
            let Some(first_right) = extreme(model, located, right_at, param, false) else {
                continue;
            };
            let Some(lo) = last_left.checked_add(1) else {
                continue;
            };
            let Some(hi) = first_right.checked_sub(1) else {
                continue;
            };
            saw = true;
            // This slice's tests already sit on adjacent points, so the
            // shared cut cannot move.
            if lo > hi {
                return None;
            }
            acc = Some(match acc {
                None => (lo, hi),
                Some((acc_lo, acc_hi)) => (acc_lo.max(lo), acc_hi.min(hi)),
            });
            if pivot.is_none() {
                pivot = right_bound(model, right, param);
                template = Some(right.representative.clone());
                template_panics = cell_panics(&right.behavior);
            }
        }
    }
    if !saw {
        return None;
    }
    let (lo, hi) = acc?;
    if lo > hi {
        return None;
    }
    let pivot = pivot?;
    let template = template?;
    let axis = model.axes.get(param)?;
    // A numeric gap that holds no `char` (the surrogate block) is
    // already pinned: nothing in the gap is a value of the type.
    if axis_is_char(axis) && !crate::ir::scalar_between(lo, hi) {
        return None;
    }
    let write = suggest_write(model, axis, &template)?;
    Some(Boundary {
        name: axis.name.clone(),
        pivot,
        lo,
        hi,
        template,
        write,
        panics: template_panics,
    })
}

fn axis_is_char(axis: &Axis) -> bool {
    axis.cells
        .iter()
        .any(|cell| matches!(cell.representative, Value::Char(_)))
}

fn suggest_write(model: &Model, axis: &Axis, template: &[Value]) -> Option<SuggestWrite> {
    match &axis.source {
        AxisSource::Param(index) => Some(SuggestWrite::IntSlot(*index)),
        AxisSource::Payload { param, side } => Some(SuggestWrite::Payload {
            param: *param,
            side: *side,
        }),
        AxisSource::Index { param, index } => Some(SuggestWrite::Index {
            param: *param,
            index: *index,
        }),
        AxisSource::Length(param) => {
            let base = locate(model, template)
                .and_then(|cell_at| model.cells.get(cell_at))
                .map_or_else(SliceProjection::unconstrained, |cell| {
                    let mut base =
                        projection_with_relations(model, &cell.axis_index, *param, template);
                    base.length = None;
                    base
                });
            Some(SuggestWrite::Length {
                param: *param,
                base,
            })
        }
        AxisSource::Inner { .. }
        | AxisSource::Sorted(_)
        | AxisSource::Contains { .. }
        | AxisSource::Quant { .. }
        | AxisSource::Relation { .. }
        | AxisSource::PayloadRel { .. }
        | AxisSource::Zone { .. } => None,
    }
}

fn projection_with_relations(
    model: &Model,
    axis_index: &[usize],
    param: usize,
    inputs: &[Value],
) -> SliceProjection {
    let mut projection = projection_of(&model.axes, axis_index, param);
    for (position, index) in axis_index.iter().enumerate() {
        let Some(axis) = model.axes.get(position) else {
            continue;
        };
        let AxisSource::Relation { slice, key } = axis.source else {
            continue;
        };
        if slice != param {
            continue;
        }
        let Some(cell) = axis.cells.get(*index) else {
            continue;
        };
        let Some(key_value) = inputs.get(key) else {
            continue;
        };
        record_contains(&mut projection, key_value, contains_holds(cell));
    }
    projection
}

fn cell_is_clean(index: usize, behavior: &Behavior, located: &[(usize, &TestCase)]) -> bool {
    let bool_domain = matches!(behavior, Behavior::Constant(Value::Bool(_)));
    let mut allowance = Allowance::new();
    let mut saw = false;
    for (at, test) in located {
        if *at != index || !same_outcome(behavior, test) {
            continue;
        }
        saw = true;
        allowance.observe(test, bool_domain);
    }
    saw && !allowance.conflict
}

fn adjacent(
    model: &Model,
    left: &ProductCell,
    right: &ProductCell,
    param: usize,
    order_index: usize,
) -> bool {
    for (index, axis) in model.axes.iter().enumerate() {
        let Some(left_index) = left.axis_index.get(index) else {
            return false;
        };
        let Some(right_index) = right.axis_index.get(index) else {
            return false;
        };
        if index != param {
            if left_index != right_index {
                return false;
            }
            continue;
        }
        let Some(left_order) = order_of(axis, *left_index) else {
            return false;
        };
        let Some(right_order) = order_of(axis, *right_index) else {
            return false;
        };
        if left_order != order_index || right_order != order_index.saturating_add(1) {
            return false;
        }
        if rem_of(axis, *left_index) != rem_of(axis, *right_index) {
            return false;
        }
    }
    true
}

fn order_of(axis: &Axis, index: usize) -> Option<usize> {
    match axis.cells.get(index).map(|cell| &cell.kind) {
        Some(AxisKind::Integer { order_index, .. }) => Some(*order_index),
        _ => None,
    }
}

fn rem_of(axis: &Axis, index: usize) -> Option<Vec<bool>> {
    match axis.cells.get(index).map(|cell| &cell.kind) {
        Some(AxisKind::Integer { rem_vector, .. }) => rem_vector.clone(),
        _ => None,
    }
}

fn right_bound(model: &Model, cell: &ProductCell, param: usize) -> Option<i128> {
    let axis = model.axes.get(param)?;
    let index = cell.axis_index.get(param)?;
    let axis_cell = axis.cells.get(*index)?;
    let AxisKind::Integer { interval, .. } = &axis_cell.kind else {
        return None;
    };
    interval.lo
}

fn extreme(
    model: &Model,
    located: &[(usize, &TestCase)],
    cell: usize,
    param: usize,
    maximum: bool,
) -> Option<i128> {
    let axis = model.axes.get(param)?;
    let mut best: Option<i128> = None;
    for (index, test) in located {
        if *index != cell {
            continue;
        }
        let Some(value) = coordinate_of(axis, &test.inputs) else {
            continue;
        };
        best = Some(match best {
            None => value,
            Some(previous) if maximum => previous.max(value),
            Some(previous) => previous.min(value),
        });
    }
    best
}

fn element_boundaries(
    signature: &Signature,
    model: &Model,
    located: &[(usize, &TestCase)],
) -> Result<Vec<Boundary>, Limit> {
    let mut found = Vec::new();
    for axis in &model.axes {
        let AxisSource::Quant { param, kind, pred } = &axis.source else {
            continue;
        };
        let Some(Ty::Slice { elem, .. }) = signature.param_types().get(*param) else {
            continue;
        };
        let Ty::Int { name, .. } = elem.as_ref() else {
            continue;
        };
        let flips = slice::pred_flips(pred);
        if flips.is_empty() {
            continue;
        }
        let limits = crate::ir::integer_type_bounds(name)
            .ok_or_else(|| Limit::Undetermined("the element boundary did not close".into()))?;
        let span = crate::ir::IntSpan {
            min: limits.min,
            max: limits.max,
            stated: false,
        };
        let atoms: Vec<RemAtom> = slice::pred_rems(pred)
            .into_iter()
            .map(|(modulus, residue, kind)| RemAtom {
                modulus,
                residue,
                kind,
            })
            .collect();
        let classes = if atoms.is_empty() {
            Vec::new()
        } else {
            rem_classes(&atoms)?
        };
        let intervals = clip_intervals(&intervals_from_flips(&flips), span);
        let axis_name = format!("x in {}", axis.name);
        let cells = int_cells(&axis_name, span, &intervals, &atoms, &classes)?;
        let synthetic = synthetic_element_model(axis_name, cells, atoms, span, pred);
        let samples = element_samples(located, *param, *kind, pred);
        let tests = synthetic_tests(&synthetic, pred, &samples)?;
        let placed = place_tests(&synthetic, &tests);
        let located_samples = located_tests(&tests, &placed);
        let template = element_template(model, located, *param);
        for mut boundary in boundaries(&synthetic, &located_samples) {
            boundary.write = SuggestWrite::Element { param: *param };
            boundary.template.clone_from(&template);
            found.push(boundary);
        }
    }
    Ok(found)
}

fn synthetic_element_model(
    name: String,
    cells: Vec<AxisCell>,
    atoms: Vec<RemAtom>,
    span: crate::ir::IntSpan,
    pred: &ElementPred,
) -> Model {
    let axis = Axis {
        name,
        source: AxisSource::Param(0),
        cells,
        rem_atoms: atoms,
        span: Some(span),
        guard: None,
    };
    let product_cells = axis
        .cells
        .iter()
        .enumerate()
        .filter_map(|(index, cell)| {
            let Value::Int(representative) = &cell.representative else {
                return None;
            };
            let holds = slice::pred_holds(pred, &Value::Int(*representative));
            Some(ProductCell {
                label: cell.label.clone(),
                representative: vec![Value::Int(*representative)],
                axis_index: vec![index],
                behavior: Behavior::Constant(Value::Bool(holds)),
            })
        })
        .collect();
    let classes = vec![(0..axis.cells.len()).collect::<Vec<_>>()];
    Model {
        axes: vec![axis],
        classes,
        cells: product_cells,
        #[cfg(test)]
        behavior_evaluations: 0,
    }
}

fn element_samples(
    located: &[(usize, &TestCase)],
    param: usize,
    kind: QuantKind,
    pred: &ElementPred,
) -> Vec<i128> {
    let mut samples = Vec::new();
    for (_, test) in located {
        let Some(returned) = observed_bool(test) else {
            continue;
        };
        let Some(Value::Slice(elements)) = test.inputs.get(param) else {
            continue;
        };
        if elements.is_empty() {
            continue;
        }
        for element in elements {
            let Value::Int(value) = element else {
                continue;
            };
            let holds = slice::pred_holds(pred, element);
            let keep = match (kind, returned) {
                (QuantKind::All | QuantKind::Any, true) => holds,
                (QuantKind::All | QuantKind::Any, false) => !holds,
            };
            if keep {
                samples.push(*value);
            }
        }
    }
    samples
}

fn observed_bool(test: &TestCase) -> Option<bool> {
    let Value::Bool(value) = test.expected else {
        return None;
    };
    Some(if test.negative { !value } else { value })
}

fn synthetic_tests(
    model: &Model,
    pred: &ElementPred,
    samples: &[i128],
) -> Result<Vec<TestCase>, Limit> {
    let mut tests = Vec::new();
    for sample in samples {
        let inputs = vec![Value::Int(*sample)];
        let Some(at) = locate(model, &inputs) else {
            return Err(Limit::Undetermined(
                "the element boundary did not close".into(),
            ));
        };
        let Some(cell) = model.cells.get(at) else {
            return Err(Limit::Undetermined(
                "the element boundary did not close".into(),
            ));
        };
        let Some(Value::Int(representative)) = cell.representative.first() else {
            return Err(Limit::Undetermined(
                "the element boundary did not close".into(),
            ));
        };
        if slice::pred_holds(pred, &Value::Int(*sample))
            != slice::pred_holds(pred, &Value::Int(*representative))
        {
            return Err(Limit::Undetermined(
                "the element boundary did not close".into(),
            ));
        }
        tests.push(TestCase {
            inputs,
            expected: Value::Bool(slice::pred_holds(pred, &Value::Int(*sample))),
            negative: false,
        });
    }
    Ok(tests)
}

fn element_template(model: &Model, located: &[(usize, &TestCase)], param: usize) -> Vec<Value> {
    for (_, test) in located {
        if test
            .inputs
            .get(param)
            .is_some_and(|value| matches!(value, Value::Slice(_)))
        {
            return test.inputs.clone();
        }
    }
    model
        .cells
        .first()
        .map(|cell| cell.representative.clone())
        .unwrap_or_default()
}

fn point_phrase(lo: i128, hi: i128) -> String {
    let count = inclusive_count(lo, hi);
    if count > 8 {
        return format!("{count} undetermined points");
    }
    let mut values = Vec::new();
    let mut cursor = lo;
    loop {
        values.push(cursor.to_string());
        if cursor == hi {
            break;
        }
        let Some(next) = cursor.checked_add(1) else {
            break;
        };
        cursor = next;
    }
    let noun = if count == 1 { "point" } else { "points" };
    format!("{count} undetermined {noun} {{{}}}", values.join(", "))
}

fn inclusive_count(lo: i128, hi: i128) -> u128 {
    if hi < lo {
        return 0;
    }
    let Some(diff) = hi.checked_sub(lo) else {
        return u128::MAX;
    };
    u128::try_from(diff.saturating_add(1)).unwrap_or(u128::MAX)
}

fn suggest_ages(lo: i128, hi: i128, pivot: i128) -> Vec<i128> {
    let mut ages = Vec::new();
    let mut distance = 0_i128;
    loop {
        if ages.len() == 5 {
            break;
        }
        let mut candidates = Vec::new();
        if distance == 0 {
            candidates.push(pivot);
        } else {
            if let Some(left) = pivot.checked_sub(distance) {
                candidates.push(left);
            }
            if let Some(right) = pivot.checked_add(distance) {
                candidates.push(right);
            }
        }
        for candidate in candidates {
            if (lo..=hi).contains(&candidate) && !ages.contains(&candidate) {
                ages.push(candidate);
            }
            if ages.len() == 5 {
                return ages;
            }
        }
        let span = hi.saturating_sub(lo);
        if distance > span {
            break;
        }
        let Some(next) = distance.checked_add(1) else {
            break;
        };
        distance = next;
    }
    ages
}

fn input_text(ty: &Ty, value: &Value) -> String {
    if ty.is_string()
        && let Value::Str(text) = value
    {
        return format!("String::from({text:?})");
    }
    if let (Ty::Slice { form, .. }, Value::Slice(elements)) = (ty, value) {
        return render_sequence(elements, *form);
    }
    value.render()
}

fn call_text(signature: &Signature, inputs: &[Value]) -> String {
    // Field paths and array indices are not positional slots. Name
    // them so a suggestion for `p.x` or `p[0]` is not printed as a
    // bare integer in argument order. A signature without either
    // keeps the positional form, so existing reports stay
    // byte-for-byte the same. Owned strings are written
    // `String::from(...)`. A sequence uses the parameter's spelling
    // (`&[1, 0]`, `vec![1, 0]`, or `&vec![1, 0]`). Other values keep
    // [`Value::render`].
    let named = signature
        .params()
        .iter()
        .any(|name| name.contains('.') || name.contains('['));
    let mut parts = Vec::new();
    for (index, value) in inputs.iter().enumerate() {
        let text = signature
            .param_types()
            .get(index)
            .map_or_else(|| value.render(), |ty| input_text(ty, value));
        if named {
            let name = signature.params().get(index).map_or("_", String::as_str);
            parts.push(format!("{name}: {text}"));
        } else {
            parts.push(text);
        }
    }
    let rendered = parts.join(", ");
    format!("{}({rendered})", signature.name())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn truncating_divisibility_agrees_on_both_signs() {
        for modulus in [4_i64, 100, 400] {
            assert_eq!((-modulus).checked_rem(modulus), Some(0), "{modulus}");
            assert_eq!(modulus.checked_rem(modulus), Some(0), "{modulus}");
        }
        assert_ne!((-1_i64).checked_rem(4), Some(1));
    }

    #[test]
    fn teen_cuts_leave_thirteen_and_the_upper_pair() {
        let flips = {
            let mut flips = cmp_flips(CmpOp::Ge, 13);
            flips.extend(cmp_flips(CmpOp::Le, 19));
            flips.sort_unstable();
            flips.dedup();
            flips
        };
        let intervals = intervals_from_flips(&flips);
        assert_eq!(intervals.len(), 3);
        assert_eq!(intervals[1].lo, Some(13));
        assert_eq!(intervals[1].hi, Some(19));
        assert_eq!(intervals[2].lo, Some(20));
    }

    #[test]
    fn undistinguished_enum_variants_share_one_evaluation() {
        let source =
            include_str!("../tests/fixtures/phase41-wishlist/undistinguished-variants/impl.rs");
        let implementation = crate::frontend::parse_implementation(source, "is_operator")
            .expect("the phase 41 fixture parses");
        let body = implementation
            .body
            .as_ref()
            .expect("the fixture body lowers");
        let model = build_model(&implementation.signature, body)
            .unwrap_or_else(|limit| panic!("the decomposition builds: {}", limit.detail()));
        assert_eq!(model.cells.len(), 47);
        assert_eq!(model.behavior_evaluations, 3);
    }
}
