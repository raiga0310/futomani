//! Witnesses and emptiness for slice projections.
//!
//! A slice is not a new interval algebra. Length uses the integer
//! axis, and the other projections are Boolean or three-state
//! factors. This module only decides which of those cells are
//! inhabited and what concrete slice stands for one.

use crate::ir::{
    CmpOp, ElementPred, IntLimits, Polarity, QuantKind, RemKind, Ty, Value, integer_type_bounds,
};

/// Longest slice this module will allocate while looking for a witness.
///
/// A longer feasible length is reported as an emptiness that did not
/// close, rather than allocated.
const WITNESS_LEN_CAP: usize = 4096;

/// How far around a cut to look for a remainder that the cut itself misses.
const REM_SCAN: i128 = 128;

/// Inclusive length bounds of one slice cell.
///
/// `hi` is `None` when the cell has no upper bound. `lo` is already
/// clipped to zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct LenRange {
    /// Smallest length in the cell.
    pub lo: i128,
    /// Largest length in the cell, when the cell has one.
    pub hi: Option<i128>,
}

/// Which of the three quantifier states a cell asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum QuantState {
    /// The slice is empty.
    Empty,
    /// `all` holds for every element, or `any` holds for one.
    Positive,
    /// `all` fails for an element, or `any` fails for every element.
    Negative,
}

impl QuantState {
    /// The discrete code stored on the quantifier axis.
    #[must_use]
    pub(crate) fn code(self) -> i128 {
        match self {
            Self::Empty => 0,
            Self::Positive => 1,
            Self::Negative => 2,
        }
    }

    /// The state named by [`QuantState::code`].
    #[must_use]
    pub(crate) fn from_code(code: i128) -> Option<Self> {
        match code {
            0 => Some(Self::Empty),
            1 => Some(Self::Positive),
            2 => Some(Self::Negative),
            _ => None,
        }
    }
}

/// One quantifier observation a cell must satisfy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct QuantNeed {
    /// `all` or `any`.
    pub kind: QuantKind,
    /// Element predicate.
    pub pred: ElementPred,
    /// Which of the three states this cell is.
    pub state: QuantState,
}

/// The projections one product cell imposes on one slice.
///
/// `length` is `None` when the body never compared the length: every
/// length from zero up is still open.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SliceProjection {
    /// Length interval, when the body compared `len`.
    pub length: Option<LenRange>,
    /// `Some(true)` when the cell requires sorted order.
    pub sorted: Option<bool>,
    /// Literals the slice must contain.
    pub contains_true: Vec<Value>,
    /// Literals the slice must not contain.
    pub contains_false: Vec<Value>,
    /// Quantifier state, when the body has one `all` or `any`.
    pub quant: Option<QuantNeed>,
    /// Literal indices pinned to a representative element.
    ///
    /// Applied after the other projections. An index past the length
    /// makes that length impossible.
    pub index_pins: Vec<(u32, Value)>,
}

impl SliceProjection {
    /// No observation: the empty slice is a witness.
    #[must_use]
    pub(crate) fn unconstrained() -> Self {
        Self {
            length: None,
            sorted: None,
            contains_true: Vec::new(),
            contains_false: Vec::new(),
            quant: None,
            index_pins: Vec::new(),
        }
    }

    /// Whether nothing but length constrains the elements.
    #[must_use]
    pub(crate) fn elements_free(&self) -> bool {
        self.sorted.is_none()
            && self.contains_true.is_empty()
            && self.contains_false.is_empty()
            && self.quant.is_none()
            && self.index_pins.is_empty()
    }
}

/// A concrete slice for `projection`, or `Ok(None)` when every length
/// in the cell is impossible.
///
/// # Errors
///
/// Returns an error when the cell is not proved empty and no witness
/// was found. The message says that emptiness did not close.
pub(crate) fn witness_slice(
    elem: &Ty,
    projection: &SliceProjection,
) -> Result<Option<Vec<Value>>, String> {
    let Some((lo, hi)) = feasible_range(projection)? else {
        return Ok(None);
    };
    let lengths = lengths_to_try(lo, hi)?;
    let mut saw_undecided = false;
    for len in lengths {
        match build_at(elem, projection, len) {
            Build::Found(elements) => return Ok(Some(elements)),
            Build::Impossible => {}
            Build::Undecided => saw_undecided = true,
        }
    }
    if saw_undecided || !range_fully_tried(lo, hi) {
        return Err(emptiness_reason());
    }
    Ok(None)
}

/// A slice of exactly `len` elements satisfying `projection`.
///
/// The length interval in `projection` is ignored. `None` means this
/// length cannot be built, including when the search does not close.
#[must_use]
pub(crate) fn witness_at_len(
    elem: &Ty,
    projection: &SliceProjection,
    len: usize,
) -> Option<Vec<Value>> {
    let Ok(len_i) = i128::try_from(len) else {
        return None;
    };
    let mut forced = projection.clone();
    forced.length = Some(LenRange {
        lo: len_i,
        hi: Some(len_i),
    });
    witness_slice(elem, &forced).unwrap_or_default()
}

/// `len` copies of a zero element (`false` for `bool`).
///
/// Used for length suggestions that carry no other projection.
#[must_use]
pub(crate) fn length_fill(elem: &Ty, len: usize) -> Option<Vec<Value>> {
    if len > WITNESS_LEN_CAP {
        return None;
    }
    let fill = zero_element(elem)?;
    Some(vec![fill; len])
}

/// Whether `elements` is sorted in the element type's standard order.
///
/// The order is non-decreasing `<=`. Duplicates count as sorted.
/// An empty slice and a one-element slice are sorted.
#[must_use]
pub(crate) fn is_sorted(elements: &[Value]) -> bool {
    elements.windows(2).all(|pair| {
        let Some(left) = pair.first() else {
            return true;
        };
        let Some(right) = pair.get(1) else {
            return true;
        };
        left <= right
    })
}

/// The quantifier's discrete state for this slice: `0` empty, `1`
/// positive, `2` negative.
#[must_use]
pub(crate) fn quant_code(elements: &[Value], kind: QuantKind, pred: &ElementPred) -> i128 {
    if elements.is_empty() {
        return QuantState::Empty.code();
    }
    let positive = match kind {
        QuantKind::All => elements.iter().all(|element| pred_holds(pred, element)),
        QuantKind::Any => elements.iter().any(|element| pred_holds(pred, element)),
    };
    if positive {
        QuantState::Positive.code()
    } else {
        QuantState::Negative.code()
    }
}

/// Whether `pred` holds of one element.
#[must_use]
pub(crate) fn pred_holds(pred: &ElementPred, value: &Value) -> bool {
    match pred {
        ElementPred::BoolIdent(Polarity::Positive) => matches!(value, Value::Bool(true)),
        ElementPred::BoolIdent(Polarity::Negative) => matches!(value, Value::Bool(false)),
        ElementPred::Cmp(op, literal) => {
            let Value::Int(value) = value else {
                return false;
            };
            op.apply(*value, *literal)
        }
        ElementPred::Eq(literal) => matches!(value, Value::Int(value) if *value == *literal),
        ElementPred::Rem {
            modulus,
            residue,
            kind,
        } => {
            let Value::Int(value) = value else {
                return false;
            };
            remainder(*value, *modulus, *kind) == Some(i128::from(*residue))
        }
        ElementPred::Not(inner) => !pred_holds(inner, value),
        ElementPred::And(left, right) => pred_holds(left, value) && pred_holds(right, value),
        ElementPred::Or(left, right) => pred_holds(left, value) || pred_holds(right, value),
    }
}

/// Order cuts of an element predicate, in the same sense as an
/// integer parameter's comparison flips.
#[must_use]
pub(crate) fn pred_flips(pred: &ElementPred) -> Vec<i128> {
    let mut flips = Vec::new();
    collect_flips(pred, &mut flips);
    flips.sort_unstable();
    flips.dedup();
    flips
}

/// Remainder atoms in an element predicate.
#[must_use]
pub(crate) fn pred_rems(pred: &ElementPred) -> Vec<(i64, i64, RemKind)> {
    let mut atoms = Vec::new();
    collect_rems(pred, &mut atoms);
    atoms.sort_unstable_by(|left, right| {
        (left.0, left.1, rem_ord(left.2)).cmp(&(right.0, right.1, rem_ord(right.2)))
    });
    atoms.dedup();
    atoms
}

/// Whether the predicate mentions a remainder. Those are not constant
/// between order cuts, so a failed witness search stays undecided.
#[must_use]
pub(crate) fn pred_has_rem(pred: &ElementPred) -> bool {
    match pred {
        ElementPred::Rem { .. } => true,
        ElementPred::Not(inner) => pred_has_rem(inner),
        ElementPred::And(left, right) | ElementPred::Or(left, right) => {
            pred_has_rem(left) || pred_has_rem(right)
        }
        ElementPred::BoolIdent(_) | ElementPred::Cmp(..) | ElementPred::Eq(_) => false,
    }
}

fn rem_ord(kind: RemKind) -> u8 {
    match kind {
        RemKind::Trunc => 0,
        RemKind::Euclid => 1,
    }
}

fn collect_flips(pred: &ElementPred, flips: &mut Vec<i128>) {
    match pred {
        ElementPred::Cmp(op, value) => flips.extend(order_flips(*op, *value)),
        ElementPred::Eq(value) => {
            flips.push(*value);
            if let Some(next) = value.checked_add(1) {
                flips.push(next);
            }
        }
        ElementPred::Not(inner) => collect_flips(inner, flips),
        ElementPred::And(left, right) | ElementPred::Or(left, right) => {
            collect_flips(left, flips);
            collect_flips(right, flips);
        }
        ElementPred::BoolIdent(_) | ElementPred::Rem { .. } => {}
    }
}

fn order_flips(op: CmpOp, value: i128) -> Vec<i128> {
    match op {
        CmpOp::Lt | CmpOp::Ge => vec![value],
        CmpOp::Le | CmpOp::Gt => value.checked_add(1).into_iter().collect(),
    }
}

fn collect_rems(pred: &ElementPred, atoms: &mut Vec<(i64, i64, RemKind)>) {
    match pred {
        ElementPred::Rem {
            modulus,
            residue,
            kind,
        } => atoms.push((*modulus, *residue, *kind)),
        ElementPred::Not(inner) => collect_rems(inner, atoms),
        ElementPred::And(left, right) | ElementPred::Or(left, right) => {
            collect_rems(left, atoms);
            collect_rems(right, atoms);
        }
        ElementPred::BoolIdent(_) | ElementPred::Cmp(..) | ElementPred::Eq(_) => {}
    }
}

fn remainder(value: i128, modulus: i64, kind: RemKind) -> Option<i128> {
    if modulus <= 0 {
        return None;
    }
    let modulus = i128::from(modulus);
    match kind {
        RemKind::Trunc => value.checked_rem(modulus),
        RemKind::Euclid => Some(value.rem_euclid(modulus)),
    }
}

fn emptiness_reason() -> String {
    "emptiness did not close for a slice cell".to_owned()
}

/// `Ok(None)` means every length is impossible.
fn feasible_range(projection: &SliceProjection) -> Result<Option<(i128, Option<i128>)>, String> {
    let (mut lo, hi) = match projection.length {
        None => (0, None),
        Some(range) => (range.lo.max(0), range.hi),
    };
    if let Some(limit) = hi
        && lo > limit
    {
        return Ok(None);
    }
    let distinct = distinct_count(&projection.contains_true);
    if let Some(need) = &projection.quant
        && need.state == QuantState::Empty
    {
        if !length_contains(lo, hi, 0) {
            return Ok(None);
        }
        if projection.sorted == Some(false) || distinct > 0 {
            return Ok(None);
        }
        return Ok(Some((0, Some(0))));
    }
    if distinct > 0
        || projection
            .quant
            .as_ref()
            .is_some_and(|need| need.state != QuantState::Empty)
    {
        lo = lo.max(1);
    }
    if projection.sorted == Some(false) {
        lo = lo.max(2);
    }
    if let Some(limit) = hi {
        let Ok(limit_count) = usize::try_from(limit) else {
            return Err(emptiness_reason());
        };
        if distinct > limit_count {
            return Ok(None);
        }
    }
    let Ok(distinct_len) = i128::try_from(distinct) else {
        return Err(emptiness_reason());
    };
    lo = lo.max(distinct_len);
    if let Some(need) = &projection.quant {
        lo = bump_for_quant(lo, distinct_len, need, &projection.contains_true);
    }
    if let Some(limit) = hi
        && lo > limit
    {
        return Ok(None);
    }
    if keys_conflict(projection) || quant_keys_conflict(projection) {
        return Ok(None);
    }
    Ok(Some((lo, hi)))
}

fn quant_keys_conflict(projection: &SliceProjection) -> bool {
    let Some(need) = &projection.quant else {
        return false;
    };
    match (need.kind, need.state) {
        (QuantKind::All, QuantState::Positive) => projection
            .contains_true
            .iter()
            .any(|key| !pred_holds(&need.pred, key)),
        (QuantKind::Any, QuantState::Negative) => projection
            .contains_true
            .iter()
            .any(|key| pred_holds(&need.pred, key)),
        _ => false,
    }
}

fn bump_for_quant(lo: i128, distinct_len: i128, need: &QuantNeed, required: &[Value]) -> i128 {
    match (need.kind, need.state) {
        (QuantKind::All, QuantState::Negative)
            if !required.is_empty() && required.iter().all(|key| pred_holds(&need.pred, key)) =>
        {
            distinct_len.saturating_add(1).max(lo)
        }
        (QuantKind::Any, QuantState::Positive)
            if required.iter().all(|key| !pred_holds(&need.pred, key)) =>
        {
            distinct_len.max(1).max(lo)
        }
        _ => lo,
    }
}

fn keys_conflict(projection: &SliceProjection) -> bool {
    projection.contains_true.iter().any(|key| {
        projection
            .contains_false
            .iter()
            .any(|forbidden| forbidden == key)
    })
}

fn distinct_count(keys: &[Value]) -> usize {
    let mut seen = Vec::new();
    for key in keys {
        if !seen.contains(key) {
            seen.push(key.clone());
        }
    }
    seen.len()
}

fn length_contains(lo: i128, hi: Option<i128>, value: i128) -> bool {
    value >= lo && hi.is_none_or(|limit| value <= limit)
}

fn lengths_to_try(lo: i128, hi: Option<i128>) -> Result<Vec<usize>, String> {
    let mut lengths = Vec::new();
    push_len(&mut lengths, lo);
    if let Some(next) = lo.checked_add(1)
        && hi.is_none_or(|limit| next <= limit)
    {
        push_len(&mut lengths, next);
    }
    if let Some(limit) = hi {
        push_len(&mut lengths, limit);
    }
    if lengths.is_empty() {
        return Err(emptiness_reason());
    }
    Ok(lengths)
}

fn push_len(lengths: &mut Vec<usize>, value: i128) {
    let Ok(len) = usize::try_from(value) else {
        return;
    };
    if len <= WITNESS_LEN_CAP && !lengths.contains(&len) {
        lengths.push(len);
    }
}

/// `lo` and `lo + 1` and `hi` cover the whole interval when it has at
/// most three lengths, or when it is a single open-ended attempt that
/// later fails for a reason that longer slices cannot repair.
fn range_fully_tried(lo: i128, hi: Option<i128>) -> bool {
    let Some(limit) = hi else {
        return true;
    };
    let Some(span) = limit.checked_sub(lo) else {
        return false;
    };
    span <= 2
}

enum Build {
    Found(Vec<Value>),
    Impossible,
    Undecided,
}

fn build_at(elem: &Ty, projection: &SliceProjection, len: usize) -> Build {
    if len > WITNESS_LEN_CAP {
        return Build::Undecided;
    }
    if let Some(need) = &projection.quant
        && need.state == QuantState::Empty
    {
        return if len == 0
            && projection.sorted != Some(false)
            && projection.contains_true.is_empty()
        {
            Build::Found(Vec::new())
        } else {
            Build::Impossible
        };
    }
    if len == 0 {
        if !projection.index_pins.is_empty() {
            return Build::Impossible;
        }
        return if projection.sorted == Some(false) || !projection.contains_true.is_empty() {
            Build::Impossible
        } else {
            Build::Found(Vec::new())
        };
    }
    if projection.index_pins.iter().any(|(index, _)| {
        usize::try_from(*index)
            .ok()
            .is_none_or(|position| position >= len)
    }) {
        return Build::Impossible;
    }
    let pool = match element_pool(elem, projection) {
        Ok(pool) => pool,
        Err(PoolError::Impossible) => return Build::Impossible,
        Err(PoolError::Undecided) => return Build::Undecided,
    };
    let Some(mut elements) = place_required(projection, &pool, len) else {
        return if pool.undecided {
            Build::Undecided
        } else {
            Build::Impossible
        };
    };
    if projection.sorted == Some(true) {
        elements.sort();
    }
    if projection.sorted == Some(false) && !make_unsorted(&mut elements, &pool.allowed) {
        return Build::Impossible;
    }
    for (index, value) in &projection.index_pins {
        let Some(position) = usize::try_from(*index).ok() else {
            return Build::Impossible;
        };
        let Some(slot) = elements.get_mut(position) else {
            return Build::Impossible;
        };
        *slot = value.clone();
    }
    if !satisfies(projection, &elements) {
        return if pool.undecided {
            Build::Undecided
        } else {
            Build::Impossible
        };
    }
    Build::Found(elements)
}

struct Pool {
    allowed: Vec<Value>,
    hold: Vec<Value>,
    fail: Vec<Value>,
    undecided: bool,
}

enum PoolError {
    Impossible,
    Undecided,
}

fn element_pool(elem: &Ty, projection: &SliceProjection) -> Result<Pool, PoolError> {
    let pred = projection.quant.as_ref().map(|need| &need.pred);
    let mut allowed = candidates(elem, pred).map_err(|undecided| {
        if undecided {
            PoolError::Undecided
        } else {
            PoolError::Impossible
        }
    })?;
    for key in &projection.contains_true {
        if !allowed.contains(key) {
            allowed.push(key.clone());
        }
    }
    allowed.retain(|value| !projection.contains_false.contains(value));
    if allowed.is_empty() && !projection.contains_true.is_empty() {
        return Err(PoolError::Impossible);
    }
    sort_values(&mut allowed);
    let (hold, fail) = match pred {
        None => (allowed.clone(), Vec::new()),
        Some(pred) => {
            let hold: Vec<Value> = allowed
                .iter()
                .filter(|value| pred_holds(pred, value))
                .cloned()
                .collect();
            let fail: Vec<Value> = allowed
                .iter()
                .filter(|value| !pred_holds(pred, value))
                .cloned()
                .collect();
            (hold, fail)
        }
    };
    let mut hold = hold;
    let mut fail = fail;
    sort_values(&mut hold);
    sort_values(&mut fail);
    let undecided = pred.is_some_and(pred_has_rem)
        && match projection.quant.as_ref().map(|need| need.state) {
            Some(QuantState::Positive | QuantState::Negative) => hold.is_empty() || fail.is_empty(),
            _ => false,
        };
    Ok(Pool {
        allowed,
        hold,
        fail,
        undecided,
    })
}

fn candidates(elem: &Ty, pred: Option<&ElementPred>) -> Result<Vec<Value>, bool> {
    match elem {
        Ty::Bool => Ok(vec![Value::Bool(false), Value::Bool(true)]),
        Ty::Int { name, .. } => {
            let Some(limits) = integer_type_bounds(name) else {
                return Err(true);
            };
            let mut numbers = Vec::new();
            for value in -8..=8 {
                numbers.push(value);
            }
            numbers.push(limits.min);
            if let Some(max) = limits.max {
                numbers.push(max);
            }
            if let Some(pred) = pred {
                for flip in pred_flips(pred) {
                    numbers.push(flip);
                    if let Some(prev) = flip.checked_sub(1) {
                        numbers.push(prev);
                    }
                }
                collect_residues(pred, &mut numbers);
                if pred_has_rem(pred) {
                    let seeds = pred_flips(pred);
                    for seed in seeds.into_iter().chain(std::iter::once(0)) {
                        scan_around(seed, limits, &mut numbers);
                    }
                }
            }
            numbers.retain(|value| limits.contains(*value));
            numbers.sort_unstable();
            numbers.dedup();
            Ok(numbers.into_iter().map(Value::Int).collect())
        }
        Ty::Slice { .. }
        | Ty::Option(_)
        | Ty::Enum { .. }
        | Ty::Str
        | Ty::String
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Result { .. }
        | Ty::Unit
        | Ty::Record { .. } => Err(false),
    }
}

fn scan_around(seed: i128, limits: IntLimits, numbers: &mut Vec<i128>) {
    let mut delta = 0_i128;
    while delta <= REM_SCAN {
        if let Some(value) = seed.checked_add(delta)
            && limits.contains(value)
        {
            numbers.push(value);
        }
        if delta != 0
            && let Some(value) = seed.checked_sub(delta)
            && limits.contains(value)
        {
            numbers.push(value);
        }
        let Some(next) = delta.checked_add(1) else {
            break;
        };
        delta = next;
    }
}

fn collect_residues(pred: &ElementPred, numbers: &mut Vec<i128>) {
    match pred {
        ElementPred::Rem {
            residue, modulus, ..
        } => {
            numbers.push(i128::from(*residue));
            if *modulus > 0 {
                numbers.push(i128::from(*residue).saturating_add(i128::from(*modulus)));
            }
        }
        ElementPred::Not(inner) => collect_residues(inner, numbers),
        ElementPred::And(left, right) | ElementPred::Or(left, right) => {
            collect_residues(left, numbers);
            collect_residues(right, numbers);
        }
        ElementPred::BoolIdent(_) | ElementPred::Cmp(..) | ElementPred::Eq(_) => {}
    }
}

fn place_required(projection: &SliceProjection, pool: &Pool, len: usize) -> Option<Vec<Value>> {
    let mut required = Vec::new();
    for key in &projection.contains_true {
        if projection.contains_false.contains(key) {
            return None;
        }
        if !required.contains(key) {
            required.push(key.clone());
        }
    }
    if required.len() > len {
        return None;
    }
    let filler = choose_filler(projection, pool, &required)?;
    let mut elements = required;
    while elements.len() < len {
        elements.push(filler.clone());
    }
    // A negative `all` needs a failing element when every required key holds.
    if let Some(need) = &projection.quant
        && need.kind == QuantKind::All
        && need.state == QuantState::Negative
        && elements
            .iter()
            .all(|element| pred_holds(&need.pred, element))
    {
        let fail = pool
            .fail
            .iter()
            .find(|value| !required_contains(&elements, value))?
            .clone();
        let index = elements
            .iter()
            .position(|element| !projection.contains_true.contains(element))?;
        let slot = elements.get_mut(index)?;
        *slot = fail;
    }
    if let Some(need) = &projection.quant
        && need.kind == QuantKind::Any
        && need.state == QuantState::Positive
        && elements
            .iter()
            .all(|element| !pred_holds(&need.pred, element))
    {
        let hold = pool.hold.first()?.clone();
        let index = elements
            .iter()
            .position(|element| !projection.contains_true.contains(element))?;
        let slot = elements.get_mut(index)?;
        *slot = hold;
    }
    Some(elements)
}

fn required_contains(elements: &[Value], value: &Value) -> bool {
    elements.iter().any(|element| element == value)
}

fn choose_filler(projection: &SliceProjection, pool: &Pool, required: &[Value]) -> Option<Value> {
    let source = match &projection.quant {
        None => &pool.allowed,
        Some(need) => match (need.kind, need.state) {
            (QuantKind::All | QuantKind::Any, QuantState::Positive) => &pool.hold,
            (QuantKind::Any, QuantState::Negative) => &pool.fail,
            (QuantKind::All, QuantState::Negative) => {
                if required.iter().any(|key| !pred_holds(&need.pred, key)) {
                    &pool.allowed
                } else {
                    &pool.fail
                }
            }
            (_, QuantState::Empty) => &pool.allowed,
        },
    };
    source
        .iter()
        .find(|value| !projection.contains_false.contains(value))
        .cloned()
        .or_else(|| required.first().cloned())
}

fn make_unsorted(elements: &mut [Value], allowed: &[Value]) -> bool {
    if elements.len() < 2 {
        return false;
    }
    elements.sort();
    elements.reverse();
    if !is_sorted(elements) {
        return true;
    }
    // Equal elements stay sorted after a reverse. Try a different
    // head, in rank order, until the pair is out of order. A smaller
    // head would still be sorted against the equal tail.
    let Some(current) = elements.first().cloned() else {
        return false;
    };
    for other in allowed {
        if *other == current {
            continue;
        }
        let Some(slot) = elements.first_mut() else {
            return false;
        };
        *slot = other.clone();
        if !is_sorted(elements) {
            return true;
        }
    }
    false
}

fn satisfies(projection: &SliceProjection, elements: &[Value]) -> bool {
    if let Some(sorted) = projection.sorted
        && is_sorted(elements) != sorted
    {
        return false;
    }
    if projection
        .contains_true
        .iter()
        .any(|key| !elements.contains(key))
    {
        return false;
    }
    if projection
        .contains_false
        .iter()
        .any(|key| elements.contains(key))
    {
        return false;
    }
    if let Some(need) = &projection.quant {
        let code = quant_code(elements, need.kind, &need.pred);
        if code != need.state.code() {
            return false;
        }
    }
    let Ok(len) = i128::try_from(elements.len()) else {
        return false;
    };
    match projection.length {
        None => true,
        Some(range) => length_contains(range.lo, range.hi, len),
    }
}

fn sort_values(values: &mut [Value]) {
    values.sort_by_key(value_rank);
}

fn value_rank(value: &Value) -> (u128, u8, i128) {
    match value {
        Value::Bool(false) => (0, 0, 0),
        Value::Bool(true) => (1, 0, 0),
        Value::Int(number) => (number.unsigned_abs(), u8::from(*number < 0), *number),
        Value::Option(_)
        | Value::Variant(_)
        | Value::Str(_)
        | Value::Slice(_)
        | Value::OptionInt(_)
        | Value::Ok(_)
        | Value::Err(_)
        | Value::Unit
        | Value::Char(_)
        | Value::Fin(_)
        | Value::NestInt(_)
        | Value::Float(_)
        | Value::Record { .. } => (u128::MAX, 1, 0),
    }
}

fn zero_element(elem: &Ty) -> Option<Value> {
    match elem {
        Ty::Bool => Some(Value::Bool(false)),
        Ty::Int { name, .. } => {
            let limits = integer_type_bounds(name)?;
            let value = if limits.contains(0) { 0 } else { limits.min };
            Some(Value::Int(value))
        }
        Ty::Slice { .. }
        | Ty::Option(_)
        | Ty::Enum { .. }
        | Ty::Str
        | Ty::String
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Result { .. }
        | Ty::Unit
        | Ty::Record { .. } => None,
    }
}
