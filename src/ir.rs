//! Boolean function signatures and expression trees shared by the parser and evaluator.

use serde::Serialize;

/// A type that can appear in a supported signature.
///
/// The frontend's allowlist decides which variants a signature may
/// actually use, and it rejects everything else before a descriptor
/// is built. Parameters may be `bool`, `Option<bool>`, an enum
/// declared in the same file, an integer type, or `&str`. A named-field
/// struct argument is expanded into those types, one per field path,
/// before the signature exists; `Ty` has no struct variant. The return
/// type may be `bool`, `Option<bool>`, a declared enum, or an integer
/// type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    /// The Boolean type.
    Bool,
    /// An optional value of the inner type.
    Option(Box<Ty>),
    /// A user-defined enum, with variant names in declaration order.
    Enum {
        /// The enum's name as declared.
        name: String,
        /// Unit variant names in declaration order.
        variants: Vec<String>,
    },
    /// An integer type restricted to a domain.
    Int {
        /// The Rust integer type name, such as `i32`.
        name: String,
        /// The domain's values and where they came from.
        domain: IntDomain,
    },
    /// A shared string (`&str`).
    ///
    /// Equality with a string literal is the only supported
    /// predicate. The domain is not enumerated: candidate checks
    /// treat it as larger than their row cap.
    Str,
}

/// Inclusive integer bounds used by the anchored decomposition.
///
/// A stated span comes from a precondition guard. An inferred span
/// is the integer type's own range; open ends stay open in cell
/// descriptions so a full-width cell is not printed as
/// `[i64::MIN, i64::MAX]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntSpan {
    /// Smallest value the parameter can take.
    pub min: i64,
    /// Largest value the parameter can take.
    pub max: i64,
    /// Whether a precondition guard closed both ends.
    pub stated: bool,
}

/// The value range of a supported integer type name.
///
/// `u64` and `usize` are excluded: their values can exceed `i64`.
#[must_use]
pub(crate) fn integer_type_bounds(name: &str) -> Option<(i64, i64)> {
    Some(match name {
        "i8" => (i64::from(i8::MIN), i64::from(i8::MAX)),
        "i16" => (i64::from(i16::MIN), i64::from(i16::MAX)),
        "i32" => (i64::from(i32::MIN), i64::from(i32::MAX)),
        "i64" | "isize" => (i64::MIN, i64::MAX),
        "u8" => (0, i64::from(u8::MAX)),
        "u16" => (0, i64::from(u16::MAX)),
        "u32" => (0, i64::from(u32::MAX)),
        _ => return None,
    })
}

/// The domain of an integer parameter: the values the analysis
/// ranges over, and where they came from.
///
/// A domain is a partition of a range by *cut points* — the
/// literals the tests, the body, and the guards compare against
/// the parameter. The *rows* are the cut points plus one
/// representative of each non-empty interval between them. Every
/// predicate the candidate grammar builds is constant on an
/// interval, so for a Boolean return a row speaks for its whole
/// interval; for a valued return the rows are samples and claim
/// nothing about the values between them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntDomain {
    /// A span stated by a precondition guard in the function body.
    /// Membership is the whole span; the rows partition it.
    Stated {
        /// Smallest value in the span.
        min: i64,
        /// Largest value in the span.
        max: i64,
        /// Cut points inside the span, ascending, span ends
        /// included.
        cuts: Vec<i64>,
        /// Row values in ascending order: the cut points and one
        /// representative of each non-empty interval between them.
        rows: Vec<i64>,
    },
    /// A domain inferred from the literals the body compares
    /// against the parameter and the literals the tests use,
    /// partitioned over the type's own range. Membership is the
    /// row set: an inferred domain claims no span. With no
    /// literals at all there are no cut points and the rows are
    /// the type's two extremes.
    Inferred {
        /// Cut points (the literals) in ascending order.
        cuts: Vec<i64>,
        /// Row values in ascending order: the cut points and one
        /// representative of each non-empty interval between them.
        rows: Vec<i64>,
    },
}

impl IntDomain {
    /// A domain stated by a precondition guard: the span
    /// `min..=max`, partitioned by the given cut points. The span
    /// ends always cut, and cut points outside the span are
    /// dropped.
    #[must_use]
    pub fn stated(min: i64, max: i64, cuts: &[i64]) -> Self {
        let mut all = cuts.to_vec();
        all.push(min);
        all.push(max);
        let (cuts, rows) = partition(min, max, &all);
        Self::Stated {
            min,
            max,
            cuts,
            rows,
        }
    }

    /// A domain inferred from literals, partitioned over the
    /// type's own range `type_min..=type_max`. Cut points outside
    /// the range are dropped.
    #[must_use]
    pub fn inferred(type_min: i64, type_max: i64, cuts: &[i64]) -> Self {
        let (cuts, rows) = partition(type_min, type_max, cuts);
        Self::Inferred { cuts, rows }
    }

    /// The cut points that split this domain into intervals, in
    /// ascending order.
    #[must_use]
    pub fn cuts(&self) -> &[i64] {
        match self {
            Self::Stated { cuts, .. } | Self::Inferred { cuts, .. } => cuts,
        }
    }

    /// The row values the analysis ranges over, in ascending
    /// order: the cut points and the interval representatives.
    #[must_use]
    pub fn rows(&self) -> &[i64] {
        match self {
            Self::Stated { rows, .. } | Self::Inferred { rows, .. } => rows,
        }
    }

    /// Whether a value belongs to this domain: inside the span for
    /// a stated domain, one of the rows for an inferred one.
    #[must_use]
    pub fn contains(&self, value: i64) -> bool {
        match self {
            Self::Stated { min, max, .. } => (*min..=*max).contains(&value),
            Self::Inferred { rows, .. } => rows.binary_search(&value).is_ok(),
        }
    }
}

/// Splits `lower..=upper` at the given cut points and samples it:
/// returns the cut points inside the range, ascending and
/// deduplicated, and the row values — each cut point, plus the
/// value adjacent to a cut on the inside of each non-empty open
/// interval between consecutive cut points and of each outer
/// interval. An interval with no value in it (such as `(c, c + 1)`,
/// or the space beside a type extreme) gets no representative, and
/// representatives are computed with checked arithmetic so they
/// never wrap around a type edge. With no cut points at all, the
/// rows are the range's two extremes.
fn partition(lower: i64, upper: i64, cuts: &[i64]) -> (Vec<i64>, Vec<i64>) {
    let mut cuts: Vec<i64> = cuts
        .iter()
        .copied()
        .filter(|cut| (lower..=upper).contains(cut))
        .collect();
    cuts.sort_unstable();
    cuts.dedup();
    if cuts.is_empty() {
        let mut rows = vec![lower];
        if upper != lower {
            rows.push(upper);
        }
        return (cuts, rows);
    }
    let mut rows = Vec::new();
    let mut previous: Option<i64> = None;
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
    // The outer interval above the largest cut point.
    if let Some(&last) = cuts.last()
        && let Some(rep) = last.checked_add(1).filter(|rep| *rep <= upper)
    {
        rows.push(rep);
    }
    (cuts, rows)
}

impl Ty {
    /// Whether this type and another name the same type, ignoring
    /// an integer type's domain: a parameter and a return type
    /// written with the same integer type name are the same type
    /// for passthrough, whatever domains they carry.
    #[must_use]
    pub fn same_type(&self, other: &Ty) -> bool {
        match (self, other) {
            (Ty::Bool, Ty::Bool) | (Ty::Str, Ty::Str) => true,
            (Ty::Option(left), Ty::Option(right)) => left.same_type(right),
            (Ty::Enum { name: left, .. }, Ty::Enum { name: right, .. })
            | (Ty::Int { name: left, .. }, Ty::Int { name: right, .. }) => left == right,
            _ => false,
        }
    }

    /// Renders this type as it is written in a Rust signature.
    #[must_use]
    pub fn rust_source(&self) -> String {
        match self {
            Self::Bool => "bool".to_owned(),
            Self::Option(inner) => format!("Option<{}>", inner.rust_source()),
            Self::Enum { name, .. } | Self::Int { name, .. } => name.clone(),
            Self::Str => "&str".to_owned(),
        }
    }

    /// Counts this type's rows without enumerating them. For an
    /// integer this is the partition's row count, not the size of
    /// any span the domain came from.
    #[must_use]
    pub fn domain_len(&self) -> u64 {
        match self {
            Self::Bool => 2,
            Self::Option(inner) => inner.domain_len().saturating_add(1),
            Self::Enum { variants, .. } => u64::try_from(variants.len()).unwrap_or(u64::MAX),
            Self::Int { domain, .. } => u64::try_from(domain.rows().len()).unwrap_or(u64::MAX),
            // Strings are not row-enumerated. `u64::MAX` makes the
            // candidate product exceed the row cap before any value
            // list is built.
            Self::Str => u64::MAX,
        }
    }

    /// Enumerates this type's rows in domain order: `false` before
    /// `true`, `None` before the `Some` values in inner order,
    /// enum variants in declaration order, and an integer's
    /// partition rows in ascending order.
    ///
    /// # Panics
    ///
    /// Panics for a nesting the frontend allowlist never builds, such
    /// as `Option<Option<bool>>`, whose values [`Value`] cannot hold.
    #[must_use]
    pub fn values(&self) -> Vec<Value> {
        match self {
            Self::Bool => vec![Value::Bool(false), Value::Bool(true)],
            Self::Option(inner) => {
                let Self::Bool = **inner else {
                    panic!("only Option<bool> values can be enumerated");
                };
                vec![
                    Value::Option(None),
                    Value::Option(Some(false)),
                    Value::Option(Some(true)),
                ]
            }
            Self::Enum { name, variants } => variants
                .iter()
                .map(|variant| Value::Variant(format!("{name}::{variant}")))
                .collect(),
            Self::Int { domain, .. } => domain.rows().iter().copied().map(Value::Int).collect(),
            Self::Str => Vec::new(),
        }
    }

    /// The constants the candidate grammar may compare a parameter
    /// of this type against in a point or ordering predicate. For
    /// an integer these are the domain's cut points only: a row
    /// that merely represents an interval is never a predicate
    /// constant, because `param == representative` is not constant
    /// on the interval the representative stands for. For the
    /// finite types every value is a constant.
    #[must_use]
    pub fn predicate_constants(&self) -> Vec<Value> {
        match self {
            Self::Int { domain, .. } => domain.cuts().iter().copied().map(Value::Int).collect(),
            _ => self.values(),
        }
    }

    /// Whether a value belongs to this type's domain: for an
    /// integer, membership in its [`IntDomain`]; for the finite
    /// types, holding a value of the type at all.
    #[must_use]
    pub fn contains_value(&self, value: &Value) -> bool {
        match (self, value) {
            (Self::Bool, Value::Bool(_))
            | (Self::Option(_), Value::Option(_))
            | (Self::Str, Value::Str(_)) => true,
            (Self::Enum { name, variants }, Value::Variant(path)) => variants
                .iter()
                .any(|variant| *path == format!("{name}::{variant}")),
            (Self::Int { domain, .. }, Value::Int(value)) => domain.contains(*value),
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

    /// Whether parameters of this type take part in the candidate
    /// grammar through `==` / `!=` point predicates against their
    /// values. Boolean parameters are leaves of the grammar instead,
    /// so they are the one form without point predicates.
    #[must_use]
    pub fn supports_point_predicates(&self) -> bool {
        !self.is_bool()
    }

    /// The constants a valued candidate may use for this return
    /// type without looking at the tests or the body: every value
    /// of a finite type. An integer return has no such set; its
    /// constants are the values appearing in the tests and the
    /// body (design R2), so this returns `None` there.
    #[must_use]
    pub fn enumerated_constants(&self) -> Option<Vec<Value>> {
        match self {
            Self::Int { .. } | Self::Str => None,
            _ => Some(self.values()),
        }
    }

    /// Bounds the anchored decomposition uses for an integer
    /// parameter: the stated precondition span, or the type's own
    /// range when the domain was inferred.
    #[must_use]
    pub fn anchor_span(&self) -> Option<IntSpan> {
        let Self::Int { name, domain } = self else {
            return None;
        };
        match domain {
            IntDomain::Stated { min, max, .. } => Some(IntSpan {
                min: *min,
                max: *max,
                stated: true,
            }),
            IntDomain::Inferred { .. } => {
                let (min, max) = integer_type_bounds(name)?;
                Some(IntSpan {
                    min,
                    max,
                    stated: false,
                })
            }
        }
    }

    /// The stated (guard-given) domain of an integer type, as
    /// `(min, max)`; `None` for other types and for inferred
    /// domains.
    #[must_use]
    pub fn stated_domain(&self) -> Option<(i64, i64)> {
        match self {
            Self::Int {
                domain: IntDomain::Stated { min, max, .. },
                ..
            } => Some((*min, *max)),
            _ => None,
        }
    }

    /// The inferred domain of an integer type, as its cut points
    /// and its rows; `None` for other types and for stated
    /// domains.
    #[must_use]
    pub fn inferred_domain(&self) -> Option<(&[i64], &[i64])> {
        match self {
            Self::Int {
                domain: IntDomain::Inferred { cuts, rows },
                ..
            } => Some((cuts, rows)),
            _ => None,
        }
    }
}

/// A concrete argument value of a supported type.
///
/// Values are built only by domain enumeration and by test parsing,
/// so every value belongs to its parameter's [`Ty`] by construction.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    /// A Boolean argument.
    Bool(bool),
    /// An `Option<bool>` argument.
    Option(Option<bool>),
    /// An enum variant, rendered in full as `Enum::Variant`. The enum
    /// name is part of the value, so variants of different enums never
    /// compare equal.
    Variant(String),
    /// An integer argument within its parameter's domain.
    Int(i64),
    /// A string argument.
    Str(String),
}

impl Value {
    /// Renders this value as it is written in Rust source.
    #[must_use]
    pub fn render(&self) -> String {
        match self {
            Self::Bool(value) => value.to_string(),
            Self::Option(None) => "None".to_owned(),
            Self::Option(Some(value)) => format!("Some({value})"),
            Self::Variant(path) => path.clone(),
            Self::Int(value) => value.to_string(),
            Self::Str(value) => format!("{value:?}"),
        }
    }
}

impl Serialize for Value {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // Booleans keep their plain JSON form so existing reports are
        // unchanged; other values use their Rust rendering as a string.
        match self {
            Self::Bool(value) => serializer.serialize_bool(*value),
            Self::Int(value) => serializer.serialize_i64(*value),
            Self::Str(value) => serializer.serialize_str(value),
            Self::Option(_) | Self::Variant(_) => serializer.serialize_str(&self.render()),
        }
    }
}

/// How one declared argument lines up with the analysis parameters.
///
/// A signature that was not expanded leaves this empty: every
/// parameter is then one declared argument. A struct argument lists
/// its fields in declaration order, nested structs included, so a
/// test literal flattens into the same order as [`Signature::params`].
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
}

/// A parsed signature with one to four declared parameters.
///
/// A struct parameter is expanded into one analysis parameter per
/// field path before any check runs. [`Signature::params`] is that
/// expanded list. [`Signature::rust_source`] still renders the
/// declaration, struct types included.
#[derive(Debug, PartialEq, Eq)]
pub struct Signature {
    pub(crate) name: String,
    pub(crate) params: Vec<String>,
    pub(crate) param_types: Vec<Ty>,
    pub(crate) return_ty: Ty,
    pub(crate) precondition: Option<Expr>,
    /// Declaration text kept when parameters were expanded from structs.
    pub(crate) source_header: Option<String>,
    /// Declared argument shapes. Empty when nothing was expanded.
    pub(crate) arg_shapes: Vec<ArgShape>,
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
    ///
    /// An expanded struct signature renders the declaration (`p: Point`),
    /// not the field paths the checks range over.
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

    /// Returns the precondition read from the body's leading assert
    /// guards, when one was present. The analysis domain is the set of
    /// inputs satisfying it.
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
    ///
    /// Produced only for non-Boolean parameters compared against a
    /// literal, in bodies and in generated candidates alike.
    Is(usize, Value),
    /// Ordering predicate: the integer parameter at this index
    /// compares to the literal by the given operator.
    ///
    /// Produced only when lowering precondition guards, where a
    /// one-sided bound is kept as a condition instead of completing
    /// a domain. Candidates never contain it.
    Cmp(usize, CmpOp, i64),
    /// Negation of its operand.
    Not(Box<Expr>),
    /// Conjunction evaluated from left to right with short-circuiting.
    And(Box<Expr>, Box<Expr>),
    /// Disjunction evaluated from left to right with short-circuiting.
    Or(Box<Expr>, Box<Expr>),
    /// Remainder predicate: the parameter leaves remainder `residue`
    /// with `modulus`. This is the `==` form; `!=` is [`Expr::Not`]
    /// of it. Candidates never contain it.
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
}

/// How a remainder predicate divides.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum RemKind {
    /// Rust `%`: the remainder has the sign of the dividend.
    Trunc,
    /// [`i64::rem_euclid`]: the remainder is non-negative.
    Euclid,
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
    pub fn apply(&self, left: i64, right: i64) -> bool {
        match self {
            Self::Lt => left < right,
            Self::Le => left <= right,
            Self::Gt => left > right,
            Self::Ge => left >= right,
        }
    }

    /// The operator with the operands swapped, for a literal written
    /// on the left of the comparison.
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

/// Leaves count as one node. Each operator adds one to the size of its operands.
///
/// Counts saturate at `usize::MAX`, which still exceeds the small node limits
/// used for bounded exploration.
#[must_use]
pub fn node_count(expr: &Expr) -> usize {
    match expr {
        Expr::Lit(_) | Expr::Var(_) => 1,
        // Parameter, literal, and the equality itself: three nodes.
        Expr::Is(..) | Expr::Cmp(..) => 3,
        // Parameter, modulus, remainder operator, residue, equality.
        Expr::Rem { .. } => 5,
        Expr::Not(child) => node_count(child).saturating_add(1),
        Expr::And(left, right) | Expr::Or(left, right) => node_count(left)
            .saturating_add(node_count(right))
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
    fn write_expr(out: &mut String, expr: &Expr, params: &[String]) {
        match expr {
            Expr::Lit(value) => out.push_str(if *value { "true" } else { "false" }),
            Expr::Var(index) => {
                let Some(name) = params.get(*index) else {
                    panic!(
                        "variable index {index} must be below parameter count {}",
                        params.len()
                    );
                };
                out.push_str(name);
            }
            Expr::Is(index, value) => {
                let Some(name) = params.get(*index) else {
                    panic!(
                        "variable index {index} must be below parameter count {}",
                        params.len()
                    );
                };
                out.push('(');
                out.push_str(name);
                out.push_str(" == ");
                out.push_str(&value.render());
                out.push(')');
            }
            Expr::Cmp(index, op, value) => {
                let Some(name) = params.get(*index) else {
                    panic!(
                        "variable index {index} must be below parameter count {}",
                        params.len()
                    );
                };
                out.push('(');
                out.push_str(name);
                out.push(' ');
                out.push_str(op.rust_source());
                out.push(' ');
                out.push_str(&value.to_string());
                out.push(')');
            }
            Expr::Rem {
                param,
                modulus,
                residue,
                kind,
            } => {
                let Some(name) = params.get(*param) else {
                    panic!(
                        "variable index {param} must be below parameter count {}",
                        params.len()
                    );
                };
                let head = match kind {
                    RemKind::Trunc => format!("{name} % {modulus}"),
                    RemKind::Euclid => format!("{name}.rem_euclid({modulus})"),
                };
                out.push('(');
                out.push_str(&head);
                out.push_str(" == ");
                out.push_str(&residue.to_string());
                out.push(')');
            }
            Expr::Not(child) => {
                out.push('!');
                write_expr(out, child, params);
            }
            Expr::And(left, right) | Expr::Or(left, right) => {
                out.push('(');
                write_expr(out, left, params);
                out.push_str(if matches!(expr, Expr::And(..)) {
                    " && "
                } else {
                    " || "
                });
                write_expr(out, right, params);
                out.push(')');
            }
        }
    }

    let mut body = String::new();
    write_expr(&mut body, expr, params);
    body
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
///
/// Candidates never contain it. A leaf with no parameter is a
/// constant; a leaf that mentions a parameter varies inside a cell.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Arith {
    /// An integer literal.
    Lit(i64),
    /// An integer parameter, by signature index.
    Param(usize),
    /// Arithmetic negation.
    Neg(Box<Arith>),
    /// A binary arithmetic operation.
    Bin(ArithOp, Box<Arith>, Box<Arith>),
}

/// Whether the arithmetic mentions no parameter.
#[must_use]
pub fn arith_is_constant(arith: &Arith) -> bool {
    match arith {
        Arith::Lit(_) => true,
        Arith::Param(_) => false,
        Arith::Neg(inner) => arith_is_constant(inner),
        Arith::Bin(_, left, right) => arith_is_constant(left) && arith_is_constant(right),
    }
}

/// A value-producing expression for functions with a non-Boolean
/// return type: a constant, a parameter of the return type passed
/// through, a conditional whose condition is a Boolean [`Expr`], or
/// integer arithmetic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValueExpr {
    /// A constant result independent of the input assignment.
    Const(Value),
    /// Parameter index in signature order; the parameter's type is
    /// the function's return type.
    Param(usize),
    /// Conditional: condition, then-branch, else-branch.
    If(Box<Expr>, Box<ValueExpr>, Box<ValueExpr>),
    /// Integer arithmetic. Candidates never contain it.
    Arith(Arith),
}

/// A lowered function body: a Boolean expression for `bool`
/// returns, a value expression otherwise.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Body {
    /// Body of a function returning `bool`.
    Bool(Expr),
    /// Body of a function returning a non-Boolean type.
    Valued(ValueExpr),
}

/// Counts nodes in a value expression: leaves count as one, and an
/// `if` adds one to the sizes of its condition and both branches.
#[must_use]
pub fn value_node_count(expr: &ValueExpr) -> usize {
    match expr {
        ValueExpr::Const(_) | ValueExpr::Param(_) => 1,
        ValueExpr::If(condition, then_branch, else_branch) => node_count(condition)
            .saturating_add(value_node_count(then_branch))
            .saturating_add(value_node_count(else_branch))
            .saturating_add(1),
        ValueExpr::Arith(arith) => arith_node_count(arith),
    }
}

fn arith_node_count(arith: &Arith) -> usize {
    match arith {
        Arith::Lit(_) | Arith::Param(_) => 1,
        Arith::Neg(inner) => arith_node_count(inner).saturating_add(1),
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
        let domain = IntDomain::inferred(i64::MIN, i64::MAX, &[i64::MIN, 0, i64::MAX]);
        // The representative of (MIN, 0) hugs its lower cut:
        // MIN + 1, written here as -MAX.
        assert_eq!(domain.rows(), [i64::MIN, -i64::MAX, 0, 1, i64::MAX]);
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
}
