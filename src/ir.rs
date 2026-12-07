//! Boolean function signatures and expression trees shared by the parser and evaluator.

use serde::Serialize;

/// Most variants one enum may declare.
///
/// TokenType-scale enums fit under this cap. Each variant is still one
/// cell of a finite axis, so the cell count stays linear in the variant count.
pub(crate) const MAX_ENUM_VARIANTS: usize = 64;

/// Most fields one tuple variant may carry.
///
/// Each bound field is its own axis under that variant, so the product
/// stays small. Five or more fields are refused rather than guessed.
pub(crate) const MAX_TUPLE_PAYLOAD_FIELDS: usize = 4;

/// One variant of a [`Ty::Enum`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumVariant {
    /// Variant name, without the enum qualifier.
    pub name: String,
    /// Tuple payload fields, in source order. Empty for a unit variant.
    ///
    /// A field is an integer, `bool`, `char`, `&str`, `String`, a declared
    /// enum or struct one level down, or `Box` of one of those. `Box` is
    /// not stored: the field keeps the inner type.
    pub payload: Vec<Ty>,
}

impl EnumVariant {
    /// A unit variant named `name`.
    #[must_use]
    pub fn unit(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            payload: Vec::new(),
        }
    }

    /// The variant name.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Whether the variant carries no payload.
    ///
    /// Not `const`: `Vec::is_empty` is only const from Rust 1.87, and the
    /// crate's MSRV is 1.85.
    #[must_use]
    pub fn is_unit(&self) -> bool {
        self.payload.is_empty()
    }
}

/// A type that can appear in a supported signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    /// The Boolean type.
    Bool,
    /// An optional value of the inner type.
    Option(Box<Ty>),
    /// A user-defined enum, variants in declaration order.
    ///
    /// A variant is a symbol on the variant axis. Each tuple field the body
    /// reads is a separate axis that is live only inside that variant.
    /// Discriminant values are not stored: they are not axes.
    Enum {
        /// The enum's name as declared.
        name: String,
        /// Variants in declaration order.
        variants: Vec<EnumVariant>,
    },
    /// An integer type restricted to a domain.
    Int {
        /// The Rust integer type name, such as `i32`.
        name: String,
        /// The domain's values and where they came from.
        domain: IntDomain,
    },
    /// A shared string (`&str`).
    Str,
    /// A sequence of `bool` or integer elements: `&[T]`, `Vec<T>`, or `&Vec<T>`.
    Slice {
        /// Element type. `bool` or an integer.
        elem: Box<Ty>,
        /// Whether the parameter was written `&[T]`, `Vec<T>`, or `&Vec<T>`.
        form: SeqForm,
    },
    /// `Result<T, E>`.
    Result {
        /// The `Ok` payload.
        ok: Box<Ty>,
        /// The `Err` payload.
        err: Box<Ty>,
    },
    /// The unit type `()`.
    Unit,
    /// A Unicode scalar value (`char`).
    Char,
    /// An owned string (`String`).
    String,
    /// A floating-point type, `f32` or `f64`.
    Float {
        /// `f32` or `f64`.
        width: FloatWidth,
    },
    /// A struct or tuple literal.
    Record {
        /// The struct's name as declared. Empty when `form` is a tuple.
        name: String,
        /// Field or element names and types in source order.
        fields: Vec<(String, Ty)>,
        /// Struct literal or tuple expression.
        form: RecordForm,
    },
}

/// Whether a [`Ty::Record`] was written as a struct or a tuple.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RecordForm {
    /// A named-field struct literal.
    Struct,
    /// A parenthesized tuple of two to four scalars.
    Tuple,
}

/// How a sequence parameter was written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SeqForm {
    /// A shared slice `&[T]`.
    Slice,
    /// An owned vector `Vec<T>`.
    Vec,
    /// A shared reference to an owned vector, `&Vec<T>`.
    RefVec,
}

/// Width of a [`Ty::Float`] parameter or return.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatWidth {
    /// The 32-bit type `f32`.
    F32,
    /// The 64-bit type `f64`.
    F64,
}

impl FloatWidth {
    /// The Rust type name, `f32` or `f64`.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }

    /// The width named by `name`, when it is `f32` or `f64`.
    #[must_use]
    pub(crate) fn from_name(name: &str) -> Option<Self> {
        match name {
            "f32" => Some(Self::F32),
            "f64" => Some(Self::F64),
            _ => None,
        }
    }
}

/// One finite floating-point point, identified by its canonical bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FloatPoint {
    width: FloatWidth,
    bits: u64,
}

impl FloatPoint {
    /// A finite `f32`, or `None` when `value` is NaN or infinite.
    #[must_use]
    pub fn try_from_f32(value: f32) -> Option<Self> {
        if !value.is_finite() {
            return None;
        }
        let bits = if value.to_bits() == (-0.0f32).to_bits() {
            0
        } else {
            u64::from(value.to_bits())
        };
        Some(Self {
            width: FloatWidth::F32,
            bits,
        })
    }

    /// A finite `f64`, or `None` when `value` is NaN or infinite.
    #[must_use]
    pub fn try_from_f64(value: f64) -> Option<Self> {
        if !value.is_finite() {
            return None;
        }
        let bits = if value.to_bits() == (-0.0f64).to_bits() {
            0
        } else {
            value.to_bits()
        };
        Some(Self {
            width: FloatWidth::F64,
            bits,
        })
    }

    /// Positive zero of `width`.
    #[must_use]
    pub(crate) fn zero(width: FloatWidth) -> Self {
        Self { width, bits: 0 }
    }

    /// `f32` or `f64`.
    #[must_use]
    pub fn width(self) -> FloatWidth {
        self.width
    }

    /// Canonical Rust literal of this point (`1.0`, never `1` or `-0.0`).
    #[must_use]
    pub fn literal(self) -> String {
        match self.width {
            FloatWidth::F32 => {
                let bits = u32::try_from(self.bits).unwrap_or(0);
                format!("{:?}", f32::from_bits(bits))
            }
            FloatWidth::F64 => format!("{:?}", f64::from_bits(self.bits)),
        }
    }

    /// This point with its sign flipped. Zero stays positive zero.
    #[must_use]
    pub(crate) fn negated(self) -> Option<Self> {
        match self.width {
            FloatWidth::F32 => {
                let Ok(bits) = u32::try_from(self.bits) else {
                    return None;
                };
                Self::try_from_f32(-f32::from_bits(bits))
            }
            FloatWidth::F64 => Self::try_from_f64(-f64::from_bits(self.bits)),
        }
    }

    /// Parses harness or `Debug` text at `width`.
    #[must_use]
    pub(crate) fn parse_finite(text: &str, width: FloatWidth) -> Option<Self> {
        match width {
            FloatWidth::F32 => text.parse::<f32>().ok().and_then(Self::try_from_f32),
            FloatWidth::F64 => text.parse::<f64>().ok().and_then(Self::try_from_f64),
        }
    }

    /// The "other" representative: `1.0`, then `2.0`, and so on, at `width`, skipping points already named.
    #[must_use]
    pub(crate) fn other_than(width: FloatWidth, taken: &[Self]) -> Self {
        /// Largest integer every `f32` value of `n.0` spells exactly.
        const F32_EXACT_MAX: u32 = 16_777_216;
        let mut n = 1u32;
        loop {
            if let Some(point) = Self::from_exact_u32(width, n)
                && !taken.contains(&point)
            {
                return point;
            }
            if n == u32::MAX {
                break;
            }
            n = n.saturating_add(1);
            if matches!(width, FloatWidth::F32) && n > F32_EXACT_MAX {
                break;
            }
        }
        for token in ["0.5", "-1.0", "0.25"] {
            if let Some(point) = Self::parse_finite(token, width)
                && !taken.contains(&point)
            {
                return point;
            }
        }
        Self::zero(width)
    }

    /// `n.0` when that integer is exact at `width`.
    fn from_exact_u32(width: FloatWidth, n: u32) -> Option<Self> {
        match width {
            FloatWidth::F64 => Self::try_from_f64(f64::from(n)),
            FloatWidth::F32 => {
                if let Ok(narrow) = u16::try_from(n) {
                    return Self::try_from_f32(f32::from(narrow));
                }
                let token = format!("{n}.0");
                let point = Self::parse_finite(&token, FloatWidth::F32)?;
                (point.literal() == token).then_some(point)
            }
        }
    }
}

/// Inclusive integer bounds used by the anchored decomposition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntSpan {
    /// Smallest value the parameter can take.
    pub min: i128,
    /// Largest value the parameter can take, when one is claimed.
    pub max: Option<i128>,
    /// Whether a precondition guard closed both ends.
    pub stated: bool,
}

/// Inclusive limits of one supported integer type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct IntLimits {
    /// Smallest value of the type.
    pub min: i128,
    /// Largest value of the type, when this tool claims one.
    pub max: Option<i128>,
}

impl IntLimits {
    /// Whether `value` lies inside these limits.
    #[must_use]
    pub(crate) fn contains(self, value: i128) -> bool {
        value >= self.min && self.max.is_none_or(|max| value <= max)
    }
}

/// The value range of a supported integer type name.
///
/// `isize` uses the `i64` range and `usize` uses the `u64` range. That
/// 64-bit width is a model choice (D70): the carrier is `i128`, and a
/// 32-bit target is not modeled separately.
#[must_use]
pub(crate) fn integer_type_bounds(name: &str) -> Option<IntLimits> {
    let closed = |min: i128, max: i128| IntLimits {
        min,
        max: Some(max),
    };
    Some(match name {
        "i8" => closed(i128::from(i8::MIN), i128::from(i8::MAX)),
        "i16" => closed(i128::from(i16::MIN), i128::from(i16::MAX)),
        "i32" => closed(i128::from(i32::MIN), i128::from(i32::MAX)),
        // `isize` is the 64-bit range, the same model choice as `usize`.
        "i64" | "isize" => closed(i128::from(i64::MIN), i128::from(i64::MAX)),
        "u8" => closed(0, i128::from(u8::MAX)),
        "u16" => closed(0, i128::from(u16::MAX)),
        "u32" => closed(0, i128::from(u32::MAX)),
        // `usize` is the 64-bit range, the same model choice as `isize`.
        "u64" | "usize" => closed(0, i128::from(u64::MAX)),
        _ => return None,
    })
}

/// Lowest code point of `char` (U+0000).
pub(crate) const CHAR_MIN: i128 = 0;

/// Highest code point of `char` (U+10FFFF).
pub(crate) const CHAR_MAX: i128 = 0x10_FFFF;

/// First UTF-16 surrogate code point. Not a `char`.
pub(crate) const SURROGATE_START: i128 = 0xD800;

/// Last UTF-16 surrogate code point. Not a `char`.
pub(crate) const SURROGATE_END: i128 = 0xDFFF;

/// Deepest `Option` nest flattened onto one discrete axis.
pub(crate) const MAX_OPTION_DEPTH: u8 = 3;

/// The unstated span of `char`: `U+0000..=U+10FFFF`.
#[must_use]
pub(crate) fn char_span() -> IntSpan {
    IntSpan {
        min: CHAR_MIN,
        max: Some(CHAR_MAX),
        stated: false,
    }
}

/// The scalar value at `code`, when `code` is a `char`.
#[must_use]
pub(crate) fn scalar_char(code: i128) -> Option<char> {
    let code = u32::try_from(code).ok()?;
    char::from_u32(code)
}

/// The code point of `ch` in the integer carrier.
#[must_use]
pub(crate) fn code_point(ch: char) -> i128 {
    i128::from(u32::from(ch))
}

/// Whether `[lo, hi]` contains at least one Unicode scalar.
#[must_use]
pub(crate) fn scalar_between(lo: i128, hi: i128) -> bool {
    if lo > hi {
        return false;
    }
    let lo = lo.max(CHAR_MIN);
    let hi = hi.min(CHAR_MAX);
    if lo > hi {
        return false;
    }
    !(lo >= SURROGATE_START && hi <= SURROGATE_END)
}

/// A Unicode scalar inside `[lo, hi]`, preferring `preferred` and then the nearest scalar.
#[must_use]
pub(crate) fn nearest_scalar(preferred: i128, lo: i128, hi: i128) -> Option<char> {
    if lo > hi {
        return None;
    }
    let mut delta = 0_i128;
    loop {
        let mut found = None;
        if let Some(left) = preferred.checked_sub(delta)
            && (lo..=hi).contains(&left)
            && let Some(ch) = scalar_char(left)
        {
            found = Some(ch);
        }
        if delta != 0
            && let Some(right) = preferred.checked_add(delta)
            && (lo..=hi).contains(&right)
            && let Some(ch) = scalar_char(right)
            && found.is_none()
        {
            found = Some(ch);
        }
        if let Some(ch) = found {
            return Some(ch);
        }
        let covered_below = preferred.saturating_sub(delta) <= lo;
        let covered_above = preferred.saturating_add(delta) >= hi;
        if covered_below && covered_above {
            return None;
        }
        delta = delta.checked_add(1)?;
    }
}

/// The first scalar at or above `start`, inside `char`'s span.
#[must_use]
pub(crate) fn first_scalar_from(start: i128) -> Option<char> {
    let start = start.max(CHAR_MIN);
    if start > CHAR_MAX {
        return None;
    }
    nearest_scalar(start, start, CHAR_MAX)
}

/// The last scalar at or below `end`, inside `char`'s span.
#[must_use]
pub(crate) fn last_scalar_through(end: i128) -> Option<char> {
    let end = end.min(CHAR_MAX);
    if end < CHAR_MIN {
        return None;
    }
    nearest_scalar(end, CHAR_MIN, end)
}

/// `u128` and `i128` cannot be carried: a cut at the maximum has no successor inside `i128`.
#[must_use]
pub(crate) fn integer_carrier_gap(name: &str) -> bool {
    matches!(name, "u128" | "i128")
}

/// Why [`integer_carrier_gap`] rejects `name`.
#[must_use]
pub(crate) fn integer_carrier_reason(name: &str) -> String {
    format!(
        "integer type `{name}` is unsupported: the successor of a cut at its maximum does not fit in i128"
    )
}

/// Why an integer parameter has no span the decomposition can use.
#[must_use]
pub(crate) fn unclaimed_bound_reason(parameter: &str, type_name: &str) -> String {
    format!(
        "parameter `{parameter}` is `{type_name}`, whose upper bound this tool does not claim, and no precondition or literal bounds it"
    )
}

/// The domain of an integer parameter: the values the analysis ranges over, and where they came from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntDomain {
    /// A span stated by a precondition guard in the function body.
    Stated {
        /// Smallest value in the span.
        min: i128,
        /// Largest value in the span.
        max: i128,
        /// Cut points (the literals) in ascending order.
        cuts: Vec<i128>,
        /// Row values in ascending order: the cut points and one representative of each non-empty interval between them.
        rows: Vec<i128>,
    },
    /// A domain inferred from the literals the body compares against the parameter and the literals the tests use, partitioned over the type's own range.
    Inferred {
        /// Cut points (the literals) in ascending order.
        cuts: Vec<i128>,
        /// Row values in ascending order: the cut points and one representative of each non-empty interval between them.
        rows: Vec<i128>,
    },
}

impl IntDomain {
    /// A domain stated by a precondition guard: the span `min..=max`, partitioned by the given cut points.
    #[must_use]
    pub fn stated(min: i128, max: i128, cuts: &[i128]) -> Self {
        let mut all = cuts.to_vec();
        all.push(min);
        all.push(max);
        let (cuts, rows) = partition(min, Some(max), &all);
        Self::Stated {
            min,
            max,
            cuts,
            rows,
        }
    }

    /// A domain inferred from literals, partitioned over the type's own range `type_min..=type_max`.
    #[must_use]
    pub fn inferred(type_min: i128, type_max: i128, cuts: &[i128]) -> Self {
        let (cuts, rows) = partition(type_min, Some(type_max), cuts);
        Self::Inferred { cuts, rows }
    }

    /// A domain inferred from literals over `type_min..`, with no claimed upper bound.
    #[must_use]
    pub fn inferred_open(type_min: i128, cuts: &[i128]) -> Self {
        let (cuts, rows) = partition(type_min, None, cuts);
        Self::Inferred { cuts, rows }
    }

    /// An inferred domain over [`IntLimits`], open at the top when the type claims no maximum.
    #[must_use]
    pub(crate) fn from_limits(limits: IntLimits, cuts: &[i128]) -> Self {
        match limits.max {
            Some(max) => Self::inferred(limits.min, max, cuts),
            None => Self::inferred_open(limits.min, cuts),
        }
    }

    /// The cut points that split this domain into intervals, in ascending order.
    #[must_use]
    pub fn cuts(&self) -> &[i128] {
        match self {
            Self::Stated { cuts, .. } | Self::Inferred { cuts, .. } => cuts,
        }
    }

    /// The row values the analysis ranges over, in ascending order: the cut points and the interval representatives.
    #[must_use]
    pub fn rows(&self) -> &[i128] {
        match self {
            Self::Stated { rows, .. } | Self::Inferred { rows, .. } => rows,
        }
    }

    /// Whether a value belongs to this domain: inside the span for a stated domain, one of the rows for an inferred one.
    #[must_use]
    pub fn contains(&self, value: i128) -> bool {
        match self {
            Self::Stated { min, max, .. } => (*min..=*max).contains(&value),
            Self::Inferred { rows, .. } => rows.binary_search(&value).is_ok(),
        }
    }
}

/// Splits `lower..=upper` at the given cut points and samples it.
fn partition(lower: i128, upper: Option<i128>, cuts: &[i128]) -> (Vec<i128>, Vec<i128>) {
    let mut cuts: Vec<i128> = cuts
        .iter()
        .copied()
        .filter(|cut| *cut >= lower && upper.is_none_or(|upper| *cut <= upper))
        .collect();
    cuts.sort_unstable();
    cuts.dedup();
    if cuts.is_empty() {
        let Some(upper) = upper else {
            return (cuts, Vec::new());
        };
        let mut rows = vec![lower];
        if upper != lower {
            rows.push(upper);
        }
        return (cuts, rows);
    }
    let mut rows = Vec::new();
    let mut previous: Option<i128> = None;
    for &cut in &cuts {
        match previous {
            // The outer interval `lower..cut`: its largest value
            // stands for it, when it is non-empty.
            None => {
                if let Some(rep) = cut.checked_sub(1).filter(|rep| *rep >= lower) {
                    rows.push(rep);
                }
            }
            // The open interval `(previous, cut)`: its smallest
            // value stands for it, when it is non-empty.
            Some(before) => {
                if let Some(rep) = before.checked_add(1).filter(|rep| *rep < cut) {
                    rows.push(rep);
                }
            }
        }
        rows.push(cut);
        previous = Some(cut);
    }
    // The outer interval above the largest cut point. With no
    // claimed maximum the successor is still a row, so the open
    // ray has a sample, and the type maximum is never invented.
    if let Some(&last) = cuts.last()
        && let Some(rep) = last.checked_add(1)
        && upper.is_none_or(|upper| rep <= upper)
    {
        rows.push(rep);
    }
    (cuts, rows)
}

impl Ty {
    /// Whether this type and another name the same type, ignoring an integer type's domain: a parameter and a return type written with the same integer type name are the same type for passthrough, whatever domains they carry.
    #[must_use]
    pub fn same_type(&self, other: &Ty) -> bool {
        match (self, other) {
            (Ty::Bool, Ty::Bool)
            | (Ty::Str, Ty::Str)
            | (Ty::String, Ty::String)
            | (Ty::Char, Ty::Char)
            | (Ty::Unit, Ty::Unit) => true,
            (Ty::Float { width: left }, Ty::Float { width: right }) => left == right,
            (Ty::Option(left), Ty::Option(right)) => left.same_type(right),
            (
                Ty::Slice {
                    elem: left,
                    form: left_form,
                },
                Ty::Slice {
                    elem: right,
                    form: right_form,
                },
            ) => left_form == right_form && left.same_type(right),
            (
                Ty::Result {
                    ok: left_ok,
                    err: left_err,
                },
                Ty::Result {
                    ok: right_ok,
                    err: right_err,
                },
            ) => left_ok.same_type(right_ok) && left_err.same_type(right_err),
            (Ty::Enum { name: left, .. }, Ty::Enum { name: right, .. })
            | (Ty::Int { name: left, .. }, Ty::Int { name: right, .. }) => left == right,
            (
                Ty::Record {
                    name: left_name,
                    fields: left_fields,
                    form: left_form,
                },
                Ty::Record {
                    name: right_name,
                    fields: right_fields,
                    form: right_form,
                },
            ) => {
                left_form == right_form
                    && left_name == right_name
                    && left_fields.len() == right_fields.len()
                    && left_fields.iter().zip(right_fields).all(
                        |((left_field, left_ty), (right_field, right_ty))| {
                            left_field == right_field && left_ty.same_type(right_ty)
                        },
                    )
            }
            _ => false,
        }
    }

    /// Whether this is `Option<bool>`, the finite optional the flat discrete axis already decomposes.
    #[must_use]
    pub fn is_option_bool(&self) -> bool {
        matches!(self, Self::Option(inner) if inner.is_bool())
    }

    /// Whether this is `Option` of an integer, one dependent sum.
    #[must_use]
    pub(crate) fn is_option_int(&self) -> bool {
        matches!(self, Self::Option(inner) if inner.is_int())
    }

    /// Whether this is `Option<Option<integer>>`, two dependent sums.
    #[must_use]
    pub(crate) fn is_nested_option_int(&self) -> bool {
        matches!(self, Self::Option(inner) if inner.is_option_int())
    }

    /// How many `Option` wrappers this type has. A bare payload is 0.
    #[must_use]
    pub(crate) fn option_depth(&self) -> u8 {
        match self {
            Self::Option(inner) => inner.option_depth().saturating_add(1),
            _ => 0,
        }
    }

    /// A payload a finite `Option` may wrap: `bool`, `()`, a same-file enum, or an `Option` of those.
    #[must_use]
    pub(crate) fn is_flat_payload(&self) -> bool {
        match self {
            Self::Bool | Self::Unit | Self::Enum { .. } => true,
            Self::Option(inner) => inner.is_flat_payload(),
            _ => false,
        }
    }

    /// An `Option` of a finite payload other than bare `Option<bool>`, at most [`MAX_OPTION_DEPTH`] wrappers deep.
    #[must_use]
    pub(crate) fn is_flat_option(&self) -> bool {
        let Self::Option(inner) = self else {
            return false;
        };
        if inner.is_bool() {
            return false;
        }
        inner.is_flat_payload() && self.option_depth() <= MAX_OPTION_DEPTH
    }

    /// Whether this type is `char`.
    #[must_use]
    pub(crate) fn is_char(&self) -> bool {
        matches!(self, Self::Char)
    }

    /// Whether this type is an owned `String`.
    #[must_use]
    pub(crate) fn is_string(&self) -> bool {
        matches!(self, Self::String)
    }

    /// Whether this type is `&str` or `String`, the shared string lattice.
    #[must_use]
    pub(crate) fn is_str_carrier(&self) -> bool {
        matches!(self, Self::Str | Self::String)
    }

    /// Whether this type is `f32` or `f64`.
    #[must_use]
    pub(crate) fn is_float(&self) -> bool {
        matches!(self, Self::Float { .. })
    }

    /// The float width when this type is `f32` or `f64`.
    #[must_use]
    pub(crate) fn float_width(&self) -> Option<FloatWidth> {
        match self {
            Self::Float { width } => Some(*width),
            _ => None,
        }
    }

    /// Whether this type is a struct or tuple returned as one record.
    #[must_use]
    pub(crate) fn is_record(&self) -> bool {
        matches!(self, Self::Record { .. })
    }

    /// Whether this return is a tuple carried by [`Ty::Record`].
    #[must_use]
    pub(crate) fn is_tuple(&self) -> bool {
        matches!(
            self,
            Self::Record {
                form: RecordForm::Tuple,
                ..
            }
        )
    }

    /// Renders this type as it is written in a Rust signature.
    #[must_use]
    pub fn rust_source(&self) -> String {
        match self {
            Self::Bool => "bool".to_owned(),
            Self::Option(inner) => format!("Option<{}>", inner.rust_source()),
            Self::Enum { name, .. } | Self::Int { name, .. } => name.clone(),
            Self::Record { name, fields, form } => match form {
                RecordForm::Struct => name.clone(),
                RecordForm::Tuple => render_tuple_types(fields),
            },
            Self::Str => "&str".to_owned(),
            Self::String => "String".to_owned(),
            Self::Char => "char".to_owned(),
            Self::Float { width } => width.name().to_owned(),
            Self::Slice { elem, form } => match form {
                SeqForm::Slice => format!("&[{}]", elem.rust_source()),
                SeqForm::Vec => format!("Vec<{}>", elem.rust_source()),
                SeqForm::RefVec => format!("&Vec<{}>", elem.rust_source()),
            },
            Self::Result { ok, err } => {
                format!("Result<{}, {}>", ok.rust_source(), err.rust_source())
            }
            Self::Unit => "()".to_owned(),
        }
    }

    /// Counts this type's rows without enumerating them.
    #[must_use]
    pub fn domain_len(&self) -> u64 {
        match self {
            Self::Bool => 2,
            Self::Unit => 1,
            Self::Option(inner) if inner.is_bool() => 3,
            Self::Option(_) if self.is_flat_option() => self.flat_point_count(),
            Self::Enum { variants, .. } => u64::try_from(variants.len()).unwrap_or(u64::MAX),
            Self::Int { domain, .. } => u64::try_from(domain.rows().len()).unwrap_or(u64::MAX),
            // Strings, `char`, slices, integer options, and results are
            // not row-enumerated. `u64::MAX` makes the candidate product
            // exceed the row cap before any value list is built.
            Self::Str
            | Self::String
            | Self::Char
            | Self::Float { .. }
            | Self::Slice { .. }
            | Self::Option(_)
            | Self::Result { .. }
            | Self::Record { .. } => u64::MAX,
        }
    }

    /// Enumerates this type's rows in domain order: `false` before `true`, `None` before the `Some` values in inner order, enum variants in declaration order, and an integer's partition rows in ascending order.
    ///
    /// # Panics
    ///
    /// Panics for a nesting the frontend allowlist never builds, such
    /// as `Option` of an integer, whose values are not a finite list.
    #[must_use]
    pub fn values(&self) -> Vec<Value> {
        match self {
            Self::Bool => vec![Value::Bool(false), Value::Bool(true)],
            Self::Option(inner) if inner.is_bool() => vec![
                Value::Option(None),
                Value::Option(Some(false)),
                Value::Option(Some(true)),
            ],
            Self::Option(inner) if self.is_flat_option() => {
                let mut values = vec![Value::Fin(None)];
                for payload in inner.values() {
                    values.push(Value::Fin(Some(Box::new(payload))));
                }
                values
            }
            Self::Option(_) => {
                panic!("only Option<bool> and finite Option nests can be enumerated");
            }
            Self::Enum { name, variants } => variants
                .iter()
                .map(|variant| Value::Variant(format!("{name}::{}", variant.name)))
                .collect(),
            Self::Int { domain, .. } => domain.rows().iter().copied().map(Value::Int).collect(),
            Self::Unit => vec![Value::Unit],
            Self::Str
            | Self::String
            | Self::Char
            | Self::Float { .. }
            | Self::Slice { .. }
            | Self::Result { .. }
            | Self::Record { .. } => Vec::new(),
        }
    }

    /// How many points a finite type has.
    fn flat_point_count(&self) -> u64 {
        match self {
            Self::Bool => 2,
            Self::Unit => 1,
            Self::Enum { variants, .. } => u64::try_from(variants.len()).unwrap_or(u64::MAX),
            Self::Option(inner) if inner.is_bool() => 3,
            Self::Option(inner) if self.is_flat_option() => {
                1_u64.saturating_add(inner.flat_point_count())
            }
            Self::Int { .. }
            | Self::Str
            | Self::String
            | Self::Char
            | Self::Float { .. }
            | Self::Slice { .. }
            | Self::Option(_)
            | Self::Result { .. }
            | Self::Record { .. } => u64::MAX,
        }
    }

    /// The constants the candidate grammar may compare a parameter of this type against in a point or ordering predicate.
    #[must_use]
    pub fn predicate_constants(&self) -> Vec<Value> {
        match self {
            Self::Int { domain, .. } => domain.cuts().iter().copied().map(Value::Int).collect(),
            Self::Str
            | Self::String
            | Self::Char
            | Self::Float { .. }
            | Self::Slice { .. }
            | Self::Result { .. }
            | Self::Record { .. } => Vec::new(),
            Self::Option(_) if self.is_flat_option() => self.values(),
            Self::Option(inner) if !inner.is_bool() => Vec::new(),
            _ => self.values(),
        }
    }

    /// Whether an `Option` of this shape is stored as [`Value::Fin`].
    ///
    /// `Option<bool>`, `Option` of an integer, and `Option<Option<integer>>`
    /// use their own variants. Every other `Option`, including a finite
    /// parameter nest and a return payload such as `String` or `Vec`, uses `Fin`.
    fn stores_fin(&self) -> bool {
        let Self::Option(inner) = self else {
            return false;
        };
        !inner.is_bool() && !inner.is_int() && !self.is_nested_option_int()
    }

    /// Whether a value belongs to this type's domain: for an integer, membership in its [`IntDomain`]; for the finite types, holding a value of the type at all.
    #[must_use]
    pub fn contains_value(&self, value: &Value) -> bool {
        match (self, value) {
            (Self::Bool, Value::Bool(_))
            | (Self::Str | Self::String, Value::Str(_))
            | (Self::Char, Value::Char(_))
            | (Self::Unit, Value::Unit) => true,
            (Self::Float { width }, Value::Float(point)) => point.width() == *width,
            (Self::Option(inner), Value::Option(_)) => inner.is_bool(),
            (Self::Option(_), Value::Fin(None)) => self.stores_fin(),
            (Self::Option(inner), Value::Fin(Some(payload))) => {
                self.stores_fin() && payload_in_carrier(inner, payload)
            }
            (Self::Option(inner), Value::NestInt(None | Some(None))) => {
                self.is_nested_option_int() && inner.is_option_int()
            }
            (Self::Option(inner), Value::NestInt(Some(Some(value)))) => {
                let Self::Option(payload) = inner.as_ref() else {
                    return false;
                };
                // Same rule as `Option<integer>`: an inferred domain's
                // rows are samples, and any integer inside the type
                // still belongs to the parameter.
                match payload.as_ref() {
                    Self::Int { name, .. } => {
                        integer_type_bounds(name).is_some_and(|limits| limits.contains(*value))
                    }
                    _ => false,
                }
            }
            (Self::Option(inner), Value::OptionInt(None)) => inner.is_int(),
            (Self::Option(inner), Value::OptionInt(Some(value))) => match inner.as_ref() {
                Self::Int { name, .. } => {
                    integer_type_bounds(name).is_some_and(|limits| limits.contains(*value))
                }
                _ => false,
            },
            (Self::Result { ok, .. }, Value::Ok(payload)) => payload_in_carrier(ok, payload),
            (Self::Result { err, .. }, Value::Err(payload)) => payload_in_carrier(err, payload),
            (Self::Enum { name, variants }, Value::Variant(path)) => variants
                .iter()
                .any(|variant| *path == format!("{name}::{}", variant.name)),
            (Self::Enum { name, variants }, Value::WithPayload { path, payloads }) => {
                variants.iter().any(|variant| {
                    *path == format!("{name}::{}", variant.name)
                        && variant.payload.len() == payloads.len()
                        && variant
                            .payload
                            .iter()
                            .zip(payloads)
                            .all(|(ty, value)| payload_in_carrier(ty, value))
                })
            }
            (Self::Int { domain, .. }, Value::Int(value)) => domain.contains(*value),
            (Self::Slice { elem, .. }, Value::Slice(elements)) => {
                elements.iter().all(|element| elem_in_limits(elem, element))
            }
            (
                Self::Record { name, fields, form },
                Value::Record {
                    name: value_name,
                    fields: value_fields,
                    form: value_form,
                },
            ) => {
                form == value_form
                    && name == value_name
                    && fields.len() == value_fields.len()
                    && fields.iter().zip(value_fields).all(
                        |((field_name, field_ty), (value_field, value))| {
                            field_name == value_field && payload_in_carrier(field_ty, value)
                        },
                    )
            }
            _ => false,
        }
    }

    /// Whether this type is `bool`.
    #[must_use]
    pub fn is_bool(&self) -> bool {
        matches!(self, Self::Bool)
    }

    /// Whether this type is an integer type.
    #[must_use]
    pub fn is_int(&self) -> bool {
        matches!(self, Self::Int { .. })
    }

    /// Whether parameters of this type take part in the candidate grammar through `==` / `!=` point predicates against their values.
    #[must_use]
    pub fn supports_point_predicates(&self) -> bool {
        self.is_option_bool()
            || self.is_flat_option()
            || matches!(
                self,
                Self::Enum { .. }
                    | Self::Int { .. }
                    | Self::Str
                    | Self::String
                    | Self::Char
                    | Self::Float { .. }
            )
    }

    /// The constants a valued candidate may use for this return type without looking at the tests or the body: every value of a finite type.
    #[must_use]
    pub fn enumerated_constants(&self) -> Option<Vec<Value>> {
        match self {
            Self::Int { .. }
            | Self::Str
            | Self::String
            | Self::Char
            | Self::Float { .. }
            | Self::Slice { .. }
            | Self::Result { .. }
            | Self::Record { .. } => None,
            Self::Option(_) if self.is_flat_option() => Some(self.values()),
            Self::Option(inner) if !inner.is_bool() => None,
            _ => Some(self.values()),
        }
    }

    /// Bounds the anchored decomposition uses for an integer parameter: the stated precondition span, or the type's own range when the domain was inferred.
    #[must_use]
    pub fn anchor_span(&self) -> Option<IntSpan> {
        let Self::Int { name, domain } = self else {
            return None;
        };
        match domain {
            IntDomain::Stated { min, max, .. } => Some(IntSpan {
                min: *min,
                max: Some(*max),
                stated: true,
            }),
            IntDomain::Inferred { cuts, .. } => {
                let limits = integer_type_bounds(name)?;
                if limits.max.is_none() && cuts.is_empty() {
                    return None;
                }
                Some(IntSpan {
                    min: limits.min,
                    max: limits.max,
                    stated: false,
                })
            }
        }
    }

    /// The integer type name when this parameter is an integer with no span.
    #[must_use]
    pub(crate) fn unclaimed_type_name(&self) -> Option<&str> {
        match self {
            Self::Int { name, .. } if self.anchor_span().is_none() => Some(name),
            _ => None,
        }
    }

    /// The stated (guard-given) domain of an integer type, as `(min, max)`; `None` for other types and for inferred domains.
    #[must_use]
    pub fn stated_domain(&self) -> Option<(i128, i128)> {
        match self {
            Self::Int {
                domain: IntDomain::Stated { min, max, .. },
                ..
            } => Some((*min, *max)),
            _ => None,
        }
    }

    /// The inferred domain of an integer type, as its cut points and its rows; `None` for other types, for stated domains, and for an inferred domain that has no rows.
    #[must_use]
    pub fn inferred_domain(&self) -> Option<(&[i128], &[i128])> {
        match self {
            Self::Int {
                domain: IntDomain::Inferred { cuts, rows },
                ..
            } if !rows.is_empty() => Some((cuts, rows)),
            _ => None,
        }
    }
}

/// Whether `value` belongs to `ty` over the type's carrier.
fn payload_in_carrier(ty: &Ty, value: &Value) -> bool {
    match (ty, value) {
        (Ty::Int { name, .. }, Value::Int(value)) => {
            integer_type_bounds(name).is_some_and(|limits| limits.contains(*value))
        }
        _ => ty.contains_value(value),
    }
}

/// Whether `value` is an element of `elem` over the element's full carrier, not over an inferred row set.
fn elem_in_limits(elem: &Ty, value: &Value) -> bool {
    match (elem, value) {
        (Ty::Bool, Value::Bool(_)) => true,
        (Ty::Int { name, .. }, Value::Int(value)) => {
            integer_type_bounds(name).is_some_and(|limits| limits.contains(*value))
        }
        _ => false,
    }
}

/// Writes `value` as a JSON number when it fits in `i64`, and as a decimal string otherwise.
pub(crate) fn serialize_int<S: serde::Serializer>(
    value: &i128,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    match i64::try_from(*value) {
        Ok(narrow) => serializer.serialize_i64(narrow),
        Err(_) => serializer.serialize_str(&value.to_string()),
    }
}

/// [`serialize_int`] for an optional endpoint.
#[expect(
    clippy::ref_option,
    reason = "serde serialize_with requires a shared reference to the field"
)]
pub(crate) fn serialize_optional_int<S: serde::Serializer>(
    value: &Option<i128>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    match value {
        None => serializer.serialize_none(),
        Some(value) => serialize_int(value, serializer),
    }
}

/// [`serialize_int`] for a sequence of carrier values.
pub(crate) fn serialize_ints<S: serde::Serializer>(
    values: &[i128],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    use serde::ser::SerializeSeq;
    let mut seq = serializer.serialize_seq(Some(values.len()))?;
    for value in values {
        seq.serialize_element(&JsonInt(*value))?;
    }
    seq.end()
}

struct JsonInt(i128);

impl Serialize for JsonInt {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serialize_int(&self.0, serializer)
    }
}

/// A concrete argument value of a supported type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    /// A Boolean argument.
    Bool(bool),
    /// An `Option<bool>` argument.
    Option(Option<bool>),
    /// An enum variant with no payload, rendered in full as `Enum::Variant`.
    ///
    /// Also the symbol of a payload variant. Matching treats it as every
    /// payload of that variant. It is not a concrete payload.
    Variant(String),
    /// A tuple variant and its payloads, rendered as `Enum::Variant(a, b)`.
    WithPayload {
        /// `Enum::Variant`.
        path: String,
        /// Payload fields in source order.
        payloads: Vec<Value>,
    },
    /// An integer argument within its parameter's domain.
    Int(i128),
    /// A string argument.
    Str(String),
    /// A slice argument, elements in source order.
    Slice(Vec<Value>),
    /// An `Option` of an integer.
    OptionInt(Option<i128>),
    /// The `Ok` payload of a `Result` argument.
    Ok(Box<Value>),
    /// The `Err` payload of a `Result` argument.
    Err(Box<Value>),
    /// The unit value `()`.
    Unit,
    /// A `char` argument, rendered as a character literal.
    Char(char),
    /// A finite `f32` or `f64` argument.
    Float(FloatPoint),
    /// A finite `Option` other than `Option<bool>`, or an `Option` return whose payload is not an integer nest: `None`, or `Some` of a payload this value can already hold.
    Fin(Option<Box<Value>>),
    /// `Option<Option<integer>>`.
    NestInt(Option<Option<i128>>),
    /// A struct or tuple value, parts in source order.
    Record {
        /// The struct's name. Empty for a tuple.
        name: String,
        /// Field or element names and values in source order.
        fields: Vec<(String, Value)>,
        /// Struct literal or tuple expression.
        form: RecordForm,
    },
    /// The cell result `panics`. Rendered as the outcome word, not a Rust expression.
    Panic,
}

impl Value {
    /// Renders this value as it is written in Rust source.
    #[must_use]
    pub fn render(&self) -> String {
        match self {
            Self::Bool(value) => value.to_string(),
            Self::Option(None) | Self::OptionInt(None) | Self::Fin(None) | Self::NestInt(None) => {
                "None".to_owned()
            }
            Self::Option(Some(value)) => format!("Some({value})"),
            Self::OptionInt(Some(value)) => format!("Some({value})"),
            Self::Fin(Some(value)) => format!("Some({})", value.render()),
            Self::NestInt(Some(None)) => "Some(None)".to_owned(),
            Self::NestInt(Some(Some(value))) => format!("Some(Some({value}))"),
            Self::Variant(path) => path.clone(),
            Self::WithPayload { path, payloads } => {
                let inner = payloads
                    .iter()
                    .map(Self::render)
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{path}({inner})")
            }
            Self::Int(value) => value.to_string(),
            Self::Char(value) => format!("{value:?}"),
            Self::Float(point) => point.literal(),
            Self::Str(value) => format!("{value:?}"),
            Self::Slice(elements) => render_sequence(elements, SeqForm::Slice),
            Self::Ok(value) => format!("Ok({})", value.render()),
            Self::Err(value) => format!("Err({})", value.render()),
            Self::Unit => "()".to_owned(),
            Self::Record { name, fields, form } => render_record_value(name, fields, *form),
            Self::Panic => "panics".to_owned(),
        }
    }

    /// Whether `actual` is the point this value names.
    ///
    /// A variant written without a payload matches every payload of that
    /// same path. Every other value matches only by ordinary equality.
    /// Equality itself stays exact, so `Tok::Num(1)` is not `Tok::Num(2)`.
    #[must_use]
    pub(crate) fn covers(&self, actual: &Self) -> bool {
        match (self, actual) {
            (Self::Variant(path), Self::Variant(other) | Self::WithPayload { path: other, .. }) => {
                path == other
            }
            (
                Self::WithPayload { path, payloads },
                Self::WithPayload {
                    path: other,
                    payloads: got,
                },
            ) => path == other && payloads == got,
            (Self::Variant(_) | Self::WithPayload { .. }, _) => false,
            _ => self == actual,
        }
    }
}

/// Renders a record in the spelling of `form`.
fn render_record_value(name: &str, fields: &[(String, Value)], form: RecordForm) -> String {
    match form {
        RecordForm::Struct => {
            let inner = fields
                .iter()
                .map(|(field, value)| format!("{field}: {}", value.render()))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{name} {{ {inner} }}")
        }
        RecordForm::Tuple => {
            let inner = fields
                .iter()
                .map(|(_, value)| value.render())
                .collect::<Vec<_>>()
                .join(", ");
            format!("({inner})")
        }
    }
}

/// Renders tuple element types as `(i32, bool)`.
fn render_tuple_types(fields: &[(String, Ty)]) -> String {
    let inner = fields
        .iter()
        .map(|(_, ty)| ty.rust_source())
        .collect::<Vec<_>>()
        .join(", ");
    format!("({inner})")
}

/// Renders a sequence in the spelling of `form`.
#[must_use]
pub(crate) fn render_sequence(elements: &[Value], form: SeqForm) -> String {
    let (open, close) = match form {
        SeqForm::Slice => ("&[", "]"),
        SeqForm::Vec => ("vec![", "]"),
        SeqForm::RefVec => ("&vec![", "]"),
    };
    if elements.is_empty() {
        return format!("{open}{close}");
    }
    let repeated = elements.len() >= 2
        && elements
            .iter()
            .skip(1)
            .all(|element| elements.first().is_some_and(|first| first == element));
    if repeated {
        let Some(first) = elements.first() else {
            return format!("{open}{close}");
        };
        return format!("{open}{}; {}{close}", first.render(), elements.len());
    }
    let inner = elements
        .iter()
        .map(Value::render)
        .collect::<Vec<_>>()
        .join(", ");
    format!("{open}{inner}{close}")
}

impl Serialize for Value {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // Booleans keep their plain JSON form so existing reports are
        // unchanged; other values use their Rust rendering as a string.
        match self {
            Self::Bool(value) => serializer.serialize_bool(*value),
            Self::Int(value) => serialize_int(value, serializer),
            Self::Str(value) => serializer.serialize_str(value),
            // A float is the canonical literal, not a JSON number,
            // so `1.0` is not reserialized as `1`.
            Self::Float(point) => serializer.serialize_str(&point.literal()),
            Self::Option(_)
            | Self::Variant(_)
            | Self::WithPayload { .. }
            | Self::Slice(_)
            | Self::OptionInt(_)
            | Self::Ok(_)
            | Self::Err(_)
            | Self::Unit
            | Self::Char(_)
            | Self::Fin(_)
            | Self::NestInt(_)
            | Self::Record { .. }
            | Self::Panic => serializer.serialize_str(&self.render()),
        }
    }
}

/// How one declared argument lines up with the analysis parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ArgShape {
    /// One analysis parameter.
    Leaf,
    /// A named-field struct.
    Struct {
        /// The struct's declared name.
        name: String,
        /// Fields in declaration order.
        fields: Vec<(String, ArgShape)>,
    },
    /// A tuple, elements in source order.
    Tuple(Vec<ArgShape>),
    /// A fixed-length array, one leaf per element.
    Array(Vec<ArgShape>),
    /// A shared reference peeled before analysis.
    Ref(Box<ArgShape>),
    /// A shared slice. One declared argument and one analysis value.
    Slice,
}

impl ArgShape {
    /// Whether this shape, or anything nested in it, is a struct.
    pub(crate) fn contains_struct(&self) -> bool {
        match self {
            Self::Leaf | Self::Slice => false,
            Self::Struct { .. } => true,
            Self::Tuple(elements) | Self::Array(elements) => {
                elements.iter().any(Self::contains_struct)
            }
            Self::Ref(inner) => inner.contains_struct(),
        }
    }
}

/// A parsed signature with zero to four declared parameters.
#[derive(Debug, PartialEq, Eq)]
pub struct Signature {
    pub(crate) name: String,
    pub(crate) params: Vec<String>,
    pub(crate) param_types: Vec<Ty>,
    pub(crate) return_ty: Ty,
    pub(crate) precondition: Option<Expr>,
    /// Declaration text kept when parameters were expanded or peeled.
    pub(crate) source_header: Option<String>,
    /// Declared argument shapes. Empty when nothing was expanded.
    pub(crate) arg_shapes: Vec<ArgShape>,
    /// Parameters absorbed into a whole-input relation (`xs.contains(&key)`).
    pub(crate) absorbed: Vec<usize>,
}

impl Signature {
    /// Returns the target identifier as it appeared in the declaration.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns parameter names in declaration order, matching expression variable indices.
    #[must_use]
    pub fn params(&self) -> &[String] {
        &self.params
    }

    /// Returns parameter types in declaration order, parallel to [`Signature::params`].
    #[must_use]
    pub fn param_types(&self) -> &[Ty] {
        &self.param_types
    }

    /// Renders a Rust function header for use in diagnostic witnesses.
    #[must_use]
    pub fn rust_source(&self) -> String {
        if let Some(header) = &self.source_header {
            return header.clone();
        }
        let params = self
            .params()
            .iter()
            .zip(self.param_types())
            .map(|(name, ty)| format!("{name}: {}", ty.rust_source()))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "fn {}({params}) -> {}",
            self.name(),
            self.return_ty.rust_source()
        )
    }

    /// Returns the function's return type.
    #[must_use]
    pub fn return_ty(&self) -> &Ty {
        &self.return_ty
    }

    /// Returns the precondition read from the body's leading assert guards, when one was present.
    #[must_use]
    pub fn precondition(&self) -> Option<&Expr> {
        self.precondition.as_ref()
    }

    /// Returns the number of arguments, which determines the input domain.
    #[must_use]
    pub fn arity(&self) -> usize {
        self.params.len()
    }
}

/// A Boolean declaration and its single tail expression.
#[derive(Debug, PartialEq, Eq)]
pub struct Function {
    /// Declaration that supplies the names and positions referenced by the body.
    pub signature: Signature,
    /// Expression over the declared parameters.
    pub body: Expr,
}

/// An expression in the supported Boolean grammar, with grouping captured by the tree.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum Expr {
    /// A constant result independent of the input assignment.
    Lit(bool),
    /// Parameter index in signature order, so evaluation needs no name lookup.
    Var(usize),
    /// Point predicate: the parameter at this index equals the given value.
    Is(usize, Value),
    /// Ordering predicate: the integer parameter at this index compares to the literal by the given operator.
    Cmp(usize, CmpOp, i128),
    /// Comparison of two integer parameters, in the order the source wrote them.
    Rel(usize, RelOp, usize),
    /// Negation of its operand.
    Not(Box<Expr>),
    /// Conjunction evaluated from left to right with short-circuiting.
    And(Box<Expr>, Box<Expr>),
    /// Disjunction evaluated from left to right with short-circuiting.
    Or(Box<Expr>, Box<Expr>),
    /// Remainder predicate: the parameter leaves remainder `residue`
    Rem {
        /// Parameter index in signature order.
        param: usize,
        /// Positive modulus.
        modulus: i64,
        /// Expected remainder.
        residue: i64,
        /// Which remainder the source wrote.
        kind: RemKind,
    },
    /// `xs.len()` compared with an integer literal.
    LenCmp {
        /// Slice parameter index.
        param: usize,
        /// Comparison operator.
        op: CmpOp,
        /// Literal length.
        value: i128,
    },
    /// `xs.len() == literal`. `xs.is_empty()` is equality with zero.
    LenEq {
        /// Slice parameter index.
        param: usize,
        /// Literal length.
        value: i128,
    },
    /// `xs.is_sorted()`, including `is_sorted_by` of the standard order.
    Sorted(usize),
    /// `xs.contains(&literal)`.
    Contains {
        /// Slice parameter index.
        param: usize,
        /// Literal element.
        key: Value,
    },
    /// `xs.contains(&key)` when `key` is another parameter.
    ContainsParam {
        /// Slice parameter index.
        slice: usize,
        /// Key parameter index.
        key: usize,
    },
    /// `xs.iter().all(|x| P)` or `xs.iter().any(|x| P)`.
    Quant {
        /// Slice parameter index.
        param: usize,
        /// Whether every element or some element is tested.
        kind: QuantKind,
        /// Predicate on one element.
        pred: ElementPred,
    },
    /// The parameter has this `Option` or `Result` tag.
    Tag {
        /// Parameter index in signature order.
        param: usize,
        /// The tag the predicate requires.
        kind: TagKind,
    },
    /// Ordering on an integer payload.
    PayloadCmp {
        /// Parameter index in signature order.
        param: usize,
        /// Which payload is read.
        side: PayloadSide,
        /// Comparison operator.
        op: CmpOp,
        /// Literal bound.
        value: i128,
    },
    /// Equality with an integer payload. False when the tag differs.
    PayloadEq {
        /// Parameter index in signature order.
        param: usize,
        /// Which payload is read.
        side: PayloadSide,
        /// Literal payload.
        value: i128,
    },
    /// Equality with a finite payload (`bool`, `char`, a string, an enum, or `()`).
    PayloadIs {
        /// Parameter index in signature order.
        param: usize,
        /// Which payload is read.
        side: PayloadSide,
        /// Literal payload.
        value: Value,
    },
    /// Equality of two payloads of the same parameter.
    ///
    /// False when either value is not that tag. `!=` sets [`Self::PayloadSame::negate`].
    PayloadSame {
        /// Parameter index in signature order.
        param: usize,
        /// Left payload.
        left: PayloadSide,
        /// Right payload.
        right: PayloadSide,
        /// Whether the source wrote `!=`.
        negate: bool,
    },
    /// `xs[index]` compared with an integer literal.
    IndexCmp {
        /// Slice parameter index.
        param: usize,
        /// Literal index.
        index: u32,
        /// Comparison operator.
        op: CmpOp,
        /// Literal element.
        value: i128,
    },
    /// `xs[index] == literal`.
    IndexEq {
        /// Slice parameter index.
        param: usize,
        /// Literal index.
        index: u32,
        /// Literal element.
        value: Value,
    },
}

/// Whether a quantifier demands every element or some element.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum QuantKind {
    /// Every element satisfies the predicate. An empty slice does.
    All,
    /// Some element satisfies the predicate. An empty slice does not.
    Any,
}

/// Whether a Boolean element is used as itself or negated.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Polarity {
    /// The element itself.
    Positive,
    /// The element negated.
    Negative,
}

/// A predicate on one slice element.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum ElementPred {
    /// The Boolean element, or its negation.
    BoolIdent(Polarity),
    /// Ordering against an integer literal.
    Cmp(CmpOp, i128),
    /// Equality with an integer literal.
    Eq(i128),
    /// Remainder against an integer literal.
    Rem {
        /// Positive modulus.
        modulus: i64,
        /// Expected remainder.
        residue: i64,
        /// Which remainder the source wrote.
        kind: RemKind,
    },
    /// Negation of an element predicate.
    Not(Box<ElementPred>),
    /// Conjunction of element predicates.
    And(Box<ElementPred>, Box<ElementPred>),
    /// Disjunction of element predicates.
    Or(Box<ElementPred>, Box<ElementPred>),
}

/// How a remainder predicate divides.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum RemKind {
    /// Rust `%`: the remainder has the sign of the dividend.
    Trunc,
    /// [`i128::rem_euclid`]: the remainder is non-negative.
    Euclid,
}

/// Which tag of an `Option` or `Result` a predicate names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum TagKind {
    /// The value is `None`.
    None,
    /// The value is `Some`.
    Some,
    /// The value is `Ok`.
    Ok,
    /// The value is `Err`.
    Err,
}

/// One step inside a declared enum or struct payload.
///
/// Declared payloads nest one level. This step is that level: a field of
/// a struct payload, or a field of one variant of an enum payload.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum PayloadNest {
    /// Field of a declared struct payload, in declaration order.
    Struct(u8),
    /// Field of one variant of a declared enum payload.
    Enum {
        /// Inner variant index in declaration order.
        variant: u8,
        /// Field index inside that inner variant.
        field: u8,
    },
}

/// Which payload of an `Option`, a `Result`, or an enum variant a predicate reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum PayloadSide {
    /// The `Some` payload of an `Option`.
    Some,
    /// The `Ok` payload of a `Result`.
    Ok,
    /// The `Err` payload of a `Result`.
    Err,
    /// One field of the enum variant at this declaration index.
    Enum {
        /// Variant index in declaration order.
        variant: u8,
        /// Field index inside that variant.
        field: u8,
        /// A step inside a declared payload. `None` is the field itself.
        nest: Option<PayloadNest>,
    },
}

impl PayloadSide {
    /// The field of an enum variant, with no further step.
    #[must_use]
    pub(crate) fn enum_field(variant: u8, field: u8) -> Self {
        Self::Enum {
            variant,
            field,
            nest: None,
        }
    }

    /// This side, stepped into a declared payload.
    ///
    /// A side that is not an enum field is returned unchanged.
    #[must_use]
    pub(crate) fn with_nest(self, nest: PayloadNest) -> Self {
        match self {
            Self::Enum { variant, field, .. } => Self::Enum {
                variant,
                field,
                nest: Some(nest),
            },
            other => other,
        }
    }
}

/// The value named by one enum-payload side.
///
/// `None` when `value` is not that variant, or the nest names a field the
/// value does not carry.
#[must_use]
pub(crate) fn enum_field_value(
    value: &Value,
    field: u8,
    nest: Option<PayloadNest>,
) -> Option<&Value> {
    let Value::WithPayload { payloads, .. } = value else {
        return None;
    };
    let outer = payloads.get(usize::from(field))?;
    match nest {
        None => Some(outer),
        Some(PayloadNest::Struct(index)) => {
            let Value::Record { fields, .. } = outer else {
                return None;
            };
            fields
                .get(usize::from(index))
                .map(|(_, field_value)| field_value)
        }
        Some(PayloadNest::Enum { field: inner, .. }) => {
            let Value::WithPayload { payloads, .. } = outer else {
                return None;
            };
            payloads.get(usize::from(inner))
        }
    }
}

/// An ordering comparison between an integer parameter and a literal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum CmpOp {
    /// Less than (`<`).
    Lt,
    /// Less than or equal (`<=`).
    Le,
    /// Greater than (`>`).
    Gt,
    /// Greater than or equal (`>=`).
    Ge,
}

impl CmpOp {
    /// Renders the operator as written in Rust.
    #[must_use]
    pub fn rust_source(&self) -> &'static str {
        match self {
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }

    /// Applies the comparison to two integer values.
    #[must_use]
    pub fn apply(&self, left: i128, right: i128) -> bool {
        match self {
            Self::Lt => left < right,
            Self::Le => left <= right,
            Self::Gt => left > right,
            Self::Ge => left >= right,
        }
    }

    /// The operator with the operands swapped, for a literal written on the left of the comparison.
    #[must_use]
    pub fn flipped(&self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
        }
    }
}

/// A comparison between two integer parameters.
///
/// Equality and inequality are included. A literal comparison stays a [`CmpOp`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum RelOp {
    /// Less than (`<`).
    Lt,
    /// Less than or equal (`<=`).
    Le,
    /// Equal (`==`).
    Eq,
    /// Not equal (`!=`).
    Ne,
    /// Greater than or equal (`>=`).
    Ge,
    /// Greater than (`>`).
    Gt,
}

impl RelOp {
    /// Renders the operator as written in Rust.
    #[must_use]
    pub fn rust_source(&self) -> &'static str {
        match self {
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Ge => ">=",
            Self::Gt => ">",
        }
    }

    /// Applies the comparison to two integer values.
    #[must_use]
    pub fn apply(&self, left: i128, right: i128) -> bool {
        match self {
            Self::Lt => left < right,
            Self::Le => left <= right,
            Self::Eq => left == right,
            Self::Ne => left != right,
            Self::Ge => left >= right,
            Self::Gt => left > right,
        }
    }
}

/// Leaves count as one node. Each operator adds one to the size of its operands.
#[must_use]
pub fn node_count(expr: &Expr) -> usize {
    match expr {
        Expr::Lit(_) | Expr::Var(_) | Expr::Sorted(_) => 1,
        // Parameter, literal, and the comparison or equality itself.
        Expr::Is(..)
        | Expr::Cmp(..)
        | Expr::Rel(..)
        | Expr::LenCmp { .. }
        | Expr::LenEq { .. }
        | Expr::Contains { .. }
        | Expr::ContainsParam { .. }
        | Expr::Tag { .. }
        | Expr::PayloadCmp { .. }
        | Expr::PayloadEq { .. }
        | Expr::PayloadIs { .. }
        | Expr::PayloadSame { .. }
        | Expr::IndexCmp { .. }
        | Expr::IndexEq { .. } => 3,
        // Parameter, modulus, remainder operator, residue, equality.
        Expr::Rem { .. } => 5,
        Expr::Quant { pred, .. } => element_node_count(pred).saturating_add(2),
        Expr::Not(child) => node_count(child).saturating_add(1),
        Expr::And(left, right) | Expr::Or(left, right) => node_count(left)
            .saturating_add(node_count(right))
            .saturating_add(1),
    }
}

fn element_node_count(pred: &ElementPred) -> usize {
    match pred {
        ElementPred::BoolIdent(_) | ElementPred::Cmp(..) | ElementPred::Eq(_) => 1,
        ElementPred::Rem { .. } => 3,
        ElementPred::Not(inner) => element_node_count(inner).saturating_add(1),
        ElementPred::And(left, right) | ElementPred::Or(left, right) => element_node_count(left)
            .saturating_add(element_node_count(right))
            .saturating_add(1),
    }
}

/// Render an expression with explicit grouping and names from the target signature.
///
/// # Panics
///
/// Panics if a variable index is outside the supplied parameter names.
#[must_use]
pub fn render_expr(expr: &Expr, params: &[String]) -> String {
    let mut body = String::new();
    write_expr(&mut body, expr, params);
    body
}

fn write_expr(out: &mut String, expr: &Expr, params: &[String]) {
    match expr {
        Expr::Lit(value) => out.push_str(if *value { "true" } else { "false" }),
        Expr::Var(index) => out.push_str(param_name(params, *index)),
        Expr::Is(index, value) => write_eq(out, param_name(params, *index), &value.render()),
        Expr::Cmp(index, op, value) => {
            write_order(out, param_name(params, *index), *op, *value);
        }
        Expr::Rel(left, op, right) => {
            write_rel(
                out,
                param_name(params, *left),
                *op,
                param_name(params, *right),
            );
        }
        Expr::Rem {
            param,
            modulus,
            residue,
            kind,
        } => write_rem(out, param_name(params, *param), *modulus, *residue, *kind),
        Expr::LenCmp { .. }
        | Expr::LenEq { .. }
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
        | Expr::IndexEq { .. } => write_projection(out, expr, params),
        Expr::Not(child) => {
            out.push('!');
            write_expr(out, child, params);
        }
        Expr::And(left, right) | Expr::Or(left, right) => {
            let joiner = if matches!(expr, Expr::And(..)) {
                " && "
            } else {
                " || "
            };
            out.push('(');
            write_expr(out, left, params);
            out.push_str(joiner);
            write_expr(out, right, params);
            out.push(')');
        }
    }
}

fn write_eq(out: &mut String, name: &str, right: &str) {
    out.push('(');
    out.push_str(name);
    out.push_str(" == ");
    out.push_str(right);
    out.push(')');
}

fn write_order(out: &mut String, name: &str, op: CmpOp, value: i128) {
    out.push('(');
    out.push_str(name);
    out.push(' ');
    out.push_str(op.rust_source());
    out.push(' ');
    out.push_str(&value.to_string());
    out.push(')');
}

fn write_rel(out: &mut String, left: &str, op: RelOp, right: &str) {
    out.push('(');
    out.push_str(left);
    out.push(' ');
    out.push_str(op.rust_source());
    out.push(' ');
    out.push_str(right);
    out.push(')');
}

fn write_rem(out: &mut String, name: &str, modulus: i64, residue: i64, kind: RemKind) {
    let head = match kind {
        RemKind::Trunc => format!("{name} % {modulus}"),
        RemKind::Euclid => format!("{name}.rem_euclid({modulus})"),
    };
    write_eq(out, &head, &residue.to_string());
}

fn write_projection(out: &mut String, expr: &Expr, params: &[String]) {
    match expr {
        Expr::LenCmp { param, op, value } => {
            let head = format!("{}.len()", param_name(params, *param));
            write_order(out, &head, *op, *value);
        }
        Expr::LenEq { param, value } => {
            let head = format!("{}.len()", param_name(params, *param));
            write_eq(out, &head, &value.to_string());
        }
        Expr::Sorted(param) => {
            out.push_str(param_name(params, *param));
            out.push_str(".is_sorted()");
        }
        Expr::Contains { param, key } => {
            out.push_str(param_name(params, *param));
            out.push_str(".contains(&");
            out.push_str(&key.render());
            out.push(')');
        }
        Expr::ContainsParam { slice, key } => {
            out.push_str(param_name(params, *slice));
            out.push_str(".contains(&");
            out.push_str(param_name(params, *key));
            out.push(')');
        }
        Expr::Quant { param, kind, pred } => {
            let word = match kind {
                QuantKind::All => "all",
                QuantKind::Any => "any",
            };
            out.push_str(param_name(params, *param));
            out.push_str(".iter().");
            out.push_str(word);
            out.push_str("(|x| ");
            out.push_str(&render_element_pred(pred));
            out.push(')');
        }
        Expr::Tag { param, kind } => {
            let name = param_name(params, *param);
            let method = match kind {
                TagKind::None => "is_none()",
                TagKind::Some => "is_some()",
                TagKind::Ok => "is_ok()",
                TagKind::Err => "is_err()",
            };
            out.push_str(name);
            out.push('.');
            out.push_str(method);
        }
        Expr::PayloadCmp {
            param,
            side,
            op,
            value,
        } => {
            let head = format!("{} payload", payload_label(params, *param, *side));
            write_order(out, &head, *op, *value);
        }
        Expr::PayloadEq { param, side, value } => {
            let head = format!("{} payload", payload_label(params, *param, *side));
            write_eq(out, &head, &value.to_string());
        }
        Expr::PayloadIs { param, side, value } => {
            let head = format!("{} payload", payload_label(params, *param, *side));
            write_eq(out, &head, &value.render());
        }
        Expr::PayloadSame {
            param,
            left,
            right,
            negate,
        } => write_payload_same(out, params, *param, *left, *right, *negate),
        Expr::IndexCmp {
            param,
            index,
            op,
            value,
        } => {
            let head = format!("{}[{index}]", param_name(params, *param));
            write_order(out, &head, *op, *value);
        }
        Expr::IndexEq {
            param,
            index,
            value,
        } => {
            let head = format!("{}[{index}]", param_name(params, *param));
            write_eq(out, &head, &value.render());
        }
        Expr::Lit(_)
        | Expr::Var(_)
        | Expr::Is(..)
        | Expr::Cmp(..)
        | Expr::Rel(..)
        | Expr::Rem { .. }
        | Expr::Not(_)
        | Expr::And(..)
        | Expr::Or(..) => {}
    }
}

fn write_payload_same(
    out: &mut String,
    params: &[String],
    param: usize,
    left: PayloadSide,
    right: PayloadSide,
    negate: bool,
) {
    let left_label = format!("{} payload", payload_label(params, param, left));
    let right_label = format!("{} payload", payload_label(params, param, right));
    let op = if negate { "!=" } else { "==" };
    out.push_str(&left_label);
    out.push(' ');
    out.push_str(op);
    out.push(' ');
    out.push_str(&right_label);
}

fn payload_label(params: &[String], param: usize, side: PayloadSide) -> String {
    let name = param_name(params, param);
    let tag = match side {
        PayloadSide::Some => "Some".to_owned(),
        PayloadSide::Ok => "Ok".to_owned(),
        PayloadSide::Err => "Err".to_owned(),
        PayloadSide::Enum {
            variant,
            field,
            nest,
        } => match nest {
            None => format!("variant {variant} field {field}"),
            Some(PayloadNest::Struct(index)) => {
                format!("variant {variant} field {field} struct field {index}")
            }
            Some(PayloadNest::Enum {
                variant: inner,
                field: inner_field,
            }) => {
                format!("variant {variant} field {field} inner variant {inner} field {inner_field}")
            }
        },
    };
    format!("{name} {tag}")
}

fn param_name(params: &[String], index: usize) -> &str {
    params.get(index).map_or_else(
        || {
            panic!(
                "variable index {index} must be below parameter count {}",
                params.len()
            )
        },
        String::as_str,
    )
}

/// Renders an element predicate with the binder `x`.
#[must_use]
pub(crate) fn render_element_pred(pred: &ElementPred) -> String {
    match pred {
        ElementPred::BoolIdent(Polarity::Positive) => "x".to_owned(),
        ElementPred::BoolIdent(Polarity::Negative) => "!x".to_owned(),
        ElementPred::Cmp(op, value) => format!("x {} {value}", op.rust_source()),
        ElementPred::Eq(value) => format!("x == {value}"),
        ElementPred::Rem {
            modulus,
            residue,
            kind,
        } => match kind {
            RemKind::Trunc => format!("x % {modulus} == {residue}"),
            RemKind::Euclid => format!("x.rem_euclid({modulus}) == {residue}"),
        },
        ElementPred::Not(inner) => format!("!{}", render_element_atom(inner)),
        ElementPred::And(left, right) => format!(
            "{} && {}",
            render_element_atom(left),
            render_element_atom(right)
        ),
        ElementPred::Or(left, right) => format!(
            "{} || {}",
            render_element_atom(left),
            render_element_atom(right)
        ),
    }
}

fn render_element_atom(pred: &ElementPred) -> String {
    match pred {
        ElementPred::And(..) | ElementPred::Or(..) | ElementPred::Not(_) => {
            format!("({})", render_element_pred(pred))
        }
        _ => render_element_pred(pred),
    }
}

/// An arithmetic operator in a value-producing leaf.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArithOp {
    /// Addition.
    Add,
    /// Subtraction.
    Sub,
    /// Multiplication.
    Mul,
    /// Division.
    Div,
    /// Remainder (`%`).
    Rem,
}

impl ArithOp {
    /// Renders the operator as written in Rust.
    #[must_use]
    pub fn rust_source(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
        }
    }
}

/// Integer arithmetic over literals and integer parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Arith {
    /// An integer literal.
    Lit(i128),
    /// An integer parameter, by signature index.
    Param(usize),
    /// Arithmetic negation.
    Neg(Box<Arith>),
    /// A binary arithmetic operation.
    Bin(ArithOp, Box<Arith>, Box<Arith>),
    /// Carrier arithmetic, rendered and evaluated as the inner expression.
    ///
    /// Method lowering wraps a formula that already stays inside the source
    /// type. The overflow note skips this whole subtree.
    Wide(Box<Arith>),
}

/// Whether the arithmetic mentions no parameter.
#[must_use]
pub fn arith_is_constant(arith: &Arith) -> bool {
    match arith {
        Arith::Lit(_) => true,
        Arith::Param(_) => false,
        Arith::Neg(inner) | Arith::Wide(inner) => arith_is_constant(inner),
        Arith::Bin(_, left, right) => arith_is_constant(left) && arith_is_constant(right),
    }
}

/// Stores an optional payload in the [`Value`] variant already used for `inner`.
///
/// A payload whose variant does not match `inner` is stored as [`Value::Fin`].
/// Callers pass a payload they parsed as `inner`.
#[must_use]
pub(crate) fn pack_option(inner: &Ty, payload: Option<Value>) -> Value {
    match payload {
        None if inner.is_bool() => Value::Option(None),
        Some(Value::Bool(value)) if inner.is_bool() => Value::Option(Some(value)),
        None if inner.is_int() => Value::OptionInt(None),
        Some(Value::Int(value)) if inner.is_int() => Value::OptionInt(Some(value)),
        None if inner.is_option_int() => Value::NestInt(None),
        Some(Value::OptionInt(payload)) if inner.is_option_int() => Value::NestInt(Some(payload)),
        None => Value::Fin(None),
        Some(value) => Value::Fin(Some(Box::new(value))),
    }
}

/// The `None` of an `Option` whose payload type is `inner`.
#[must_use]
pub(crate) fn option_none(inner: &Ty) -> Value {
    pack_option(inner, None)
}

/// A constructor of an `Option` or `Result` value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SumCtor {
    /// `Some`.
    Some,
    /// `Ok`.
    Ok,
    /// `Err`.
    Err,
}

impl SumCtor {
    /// The constructor as written in Rust: `Some`, `Ok`, or `Err`.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Some => "Some",
            Self::Ok => "Ok",
            Self::Err => "Err",
        }
    }

    /// Wraps `value` in this constructor.
    ///
    /// `payload_ty` selects the `Option` variant. `Ok` and `Err` box the payload as themselves.
    #[must_use]
    pub fn apply(self, payload_ty: &Ty, value: Value) -> Value {
        match self {
            Self::Some => pack_option(payload_ty, Some(value)),
            Self::Ok => Value::Ok(Box::new(value)),
            Self::Err => Value::Err(Box::new(value)),
        }
    }
}

/// A value-producing expression for functions with a non-Boolean return type: a constant, a parameter of the return type passed through, a conditional whose condition is a Boolean [`Expr`], integer arithmetic, a sequence or record, or an `Option` / `Result` constructor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValueExpr {
    /// A constant result independent of the input assignment.
    Const(Value),
    /// Parameter index in signature order.
    Param(usize),
    /// Conditional: condition, then-branch, else-branch.
    If(Box<Expr>, Box<ValueExpr>, Box<ValueExpr>),
    /// Integer arithmetic. Candidates never contain it.
    Arith(Arith),
    /// A sequence literal, elements in source order.
    Seq(Vec<ValueExpr>),
    /// A struct or tuple literal. Parts are in source order.
    Record {
        /// The struct's name. Empty for a tuple.
        name: String,
        /// Field or element names and expressions in source order.
        fields: Vec<(String, ValueExpr)>,
        /// Struct literal or tuple expression.
        form: RecordForm,
    },
    /// `Some`, `Ok`, or `Err` around a payload.
    ///
    /// A constant payload is stored as [`ValueExpr::Const`] instead.
    Ctor {
        /// Which constructor.
        ctor: SumCtor,
        /// The payload type, which selects the value variant for `Some`.
        payload_ty: Ty,
        /// The payload expression.
        payload: Box<ValueExpr>,
    },
    /// `Enum::Variant(payloads)` when a payload is not a constant.
    ///
    /// A constructor whose every payload is constant is stored as
    /// [`ValueExpr::Const`] of [`Value::WithPayload`]. A unit variant is
    /// [`ValueExpr::Const`] of [`Value::Variant`].
    EnumCtor {
        /// `Enum::Variant`.
        path: String,
        /// Payload expressions in source order.
        payloads: Vec<ValueExpr>,
    },
    /// The expression panics. The cell that reaches this node has result `panics`.
    Panic,
    /// The payload of a sum parameter on `side`.
    ///
    /// Evaluation yields the inner value. Collection does not mark the
    /// payload as read, so a tag split does not grow an integer payload axis.
    /// `shape` is the text of the value cell (`x.unwrap()`, or the binder).
    Payload {
        /// Parameter index in signature order.
        param: usize,
        /// Which payload.
        side: PayloadSide,
        /// How the value cell is written.
        shape: String,
    },
    /// A branch whose shape could not be read.
    ///
    /// Paired with [`ValueExpr::Panic`] when the panic split is known and
    /// the other branch is not. The string is the extraction reason, and
    /// it is the cell's label.
    Unread(String),
}

/// A lowered function body: a Boolean expression for `bool`
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Body {
    /// Body of a function returning `bool`.
    Bool(Expr),
    /// Body of a function returning a non-Boolean type.
    Valued(ValueExpr),
}

/// Counts nodes in a value expression: leaves count as one, and an `if` adds one to the sizes of its condition and both branches.
#[must_use]
pub fn value_node_count(expr: &ValueExpr) -> usize {
    match expr {
        ValueExpr::If(condition, then_branch, else_branch) => node_count(condition)
            .saturating_add(value_node_count(then_branch))
            .saturating_add(value_node_count(else_branch))
            .saturating_add(1),
        ValueExpr::Arith(arith) => arith_node_count(arith),
        ValueExpr::Seq(elements) => elements.iter().fold(1, |count, element| {
            count.saturating_add(value_node_count(element))
        }),
        ValueExpr::Record { fields, .. } => fields.iter().fold(1, |count, (_, field)| {
            count.saturating_add(value_node_count(field))
        }),
        ValueExpr::Ctor { payload, .. } => value_node_count(payload).saturating_add(1),
        ValueExpr::EnumCtor { payloads, .. } => payloads.iter().fold(1, |count, payload| {
            count.saturating_add(value_node_count(payload))
        }),
        ValueExpr::Const(_)
        | ValueExpr::Param(_)
        | ValueExpr::Panic
        | ValueExpr::Payload { .. }
        | ValueExpr::Unread(_) => 1,
    }
}

fn arith_node_count(arith: &Arith) -> usize {
    match arith {
        Arith::Lit(_) | Arith::Param(_) => 1,
        Arith::Neg(inner) | Arith::Wide(inner) => arith_node_count(inner).saturating_add(1),
        Arith::Bin(_, left, right) => arith_node_count(left)
            .saturating_add(arith_node_count(right))
            .saturating_add(1),
    }
}

/// Render a value expression with names from the target signature.
///
/// # Panics
///
/// Panics if a variable index is outside the supplied parameter names.
#[must_use]
pub fn render_value_expr(expr: &ValueExpr, params: &[String]) -> String {
    match expr {
        ValueExpr::Const(value) => value.render(),
        ValueExpr::Param(index) => {
            let Some(name) = params.get(*index) else {
                panic!(
                    "variable index {index} must be below parameter count {}",
                    params.len()
                );
            };
            name.clone()
        }
        ValueExpr::If(condition, then_branch, else_branch) => format!(
            "if {} {{ {} }} else {{ {} }}",
            render_expr(condition, params),
            render_value_expr(then_branch, params),
            render_value_expr(else_branch, params)
        ),
        ValueExpr::Arith(arith) => render_arith(arith, params),
        ValueExpr::Seq(elements) => {
            let rendered: Vec<String> = elements
                .iter()
                .map(|element| render_value_expr(element, params))
                .collect();
            format!("vec![{}]", rendered.join(", "))
        }
        ValueExpr::Record { name, fields, form } => render_record_expr(name, fields, *form, params),
        ValueExpr::Ctor { ctor, payload, .. } => {
            format!("{}({})", ctor.name(), render_value_expr(payload, params))
        }
        ValueExpr::EnumCtor { path, payloads } => {
            let inner = payloads
                .iter()
                .map(|payload| render_value_expr(payload, params))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{path}({inner})")
        }
        ValueExpr::Panic => "panics".to_owned(),
        ValueExpr::Payload { shape, .. } => shape.clone(),
        ValueExpr::Unread(reason) => reason.clone(),
    }
}

/// Renders a record expression in the spelling of `form`.
fn render_record_expr(
    name: &str,
    fields: &[(String, ValueExpr)],
    form: RecordForm,
    params: &[String],
) -> String {
    match form {
        RecordForm::Struct => {
            let inner = fields
                .iter()
                .map(|(field, expr)| format!("{field}: {}", render_value_expr(expr, params)))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{name} {{ {inner} }}")
        }
        RecordForm::Tuple => {
            let inner = fields
                .iter()
                .map(|(_, expr)| render_value_expr(expr, params))
                .collect::<Vec<_>>()
                .join(", ");
            format!("({inner})")
        }
    }
}

/// Render arithmetic with names from the target signature.
///
/// # Panics
///
/// Panics if a variable index is outside the supplied parameter names.
#[must_use]
pub fn render_arith(arith: &Arith, params: &[String]) -> String {
    match arith {
        Arith::Lit(value) => value.to_string(),
        Arith::Param(index) => {
            let Some(name) = params.get(*index) else {
                panic!(
                    "variable index {index} must be below parameter count {}",
                    params.len()
                );
            };
            name.clone()
        }
        Arith::Neg(inner) => format!("(-{})", render_arith(inner, params)),
        Arith::Bin(op, left, right) => format!(
            "({} {} {})",
            render_arith(left, params),
            op.rust_source(),
            render_arith(right, params)
        ),
        Arith::Wide(inner) => render_arith(inner, params),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partition_samples_each_non_empty_interval() {
        // Cut points 10, 13, 19, 20 over the u32 range: the outer
        // interval below 10 and the intervals (10, 13) and (13, 19)
        // and (20, max] each contribute one representative, while
        // (19, 20) is empty and contributes none.
        let domain = IntDomain::inferred(0, 4_294_967_295, &[10, 13, 19, 20]);
        assert_eq!(domain.cuts(), [10, 13, 19, 20]);
        assert_eq!(domain.rows(), [9, 10, 11, 13, 14, 19, 20, 21]);
    }

    #[test]
    fn partition_without_cut_points_keeps_the_extremes() {
        let domain = IntDomain::inferred(-5, 7, &[]);
        assert!(domain.cuts().is_empty(), "{domain:?}");
        assert_eq!(domain.rows(), [-5, 7]);
    }

    #[test]
    fn partition_never_wraps_at_type_edges() {
        // The space left of i64::MIN and right of i64::MAX is
        // empty, so neither extreme gains a representative beside
        // it; (c, c + 1) is empty too.
        let min = i128::from(i64::MIN);
        let max = i128::from(i64::MAX);
        let domain = IntDomain::inferred(min, max, &[min, 0, max]);
        // The representative of (MIN, 0) hugs its lower cut:
        // MIN + 1, written here as -MAX.
        assert_eq!(domain.rows(), [min, -max, 0, 1, max]);
        let adjacent = IntDomain::inferred(0, 255, &[5, 6]);
        assert_eq!(adjacent.rows(), [4, 5, 6, 7]);
        let unsigned_edges = IntDomain::inferred(0, 255, &[0, 255]);
        assert_eq!(unsigned_edges.rows(), [0, 1, 255]);
    }

    #[test]
    fn stated_partition_clips_cuts_to_the_span_and_cuts_at_the_ends() {
        let domain = IntDomain::stated(0, 3, &[-7, 0, 99]);
        assert_eq!(domain.cuts(), [0, 3]);
        assert_eq!(domain.rows(), [0, 1, 3]);
        assert!(domain.contains(2));
        assert!(!domain.contains(4));
    }

    #[test]
    fn inferred_membership_is_the_row_set_not_a_span() {
        let domain = IntDomain::inferred(0, 100, &[10, 20]);
        assert!(domain.contains(10));
        assert!(domain.contains(11));
        assert!(!domain.contains(12));
        assert!(!domain.contains(15));
    }

    #[test]
    fn open_partition_does_not_invent_an_upper_bound() {
        let open = IntDomain::inferred_open(0, &[]);
        assert!(open.rows().is_empty(), "{open:?}");
        let cut = i128::from(u64::MAX);
        let sampled = IntDomain::inferred_open(0, &[100, cut]);
        assert_eq!(sampled.cuts(), [100, cut]);
        assert_eq!(sampled.rows().last().copied(), Some(cut.saturating_add(1)));
        let closed = IntDomain::inferred(0, cut, &[1_i128 << 63]);
        assert_eq!(
            closed.rows(),
            [(1_i128 << 63) - 1, 1_i128 << 63, (1_i128 << 63) + 1]
        );
    }
}
