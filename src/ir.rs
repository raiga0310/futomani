//! Boolean function signatures and expression trees shared by the parser and evaluator.

use serde::Serialize;

/// A type that can appear in a supported signature.
///
/// The frontend's allowlist decides which variants a signature may
/// actually use, and it rejects everything else before a descriptor
/// is built. Today that is `bool`, `Option<bool>`, and enums declared
/// in the same file, with a `bool` return.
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
}

/// The domain of an integer parameter: which values the analysis
/// ranges over, and where they came from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntDomain {
    /// A span stated by a precondition guard in the function body.
    Stated {
        /// Smallest value in the span.
        min: i64,
        /// Largest value in the span.
        max: i64,
    },
    /// A point set inferred from the literals the body compares
    /// against the parameter and the literals the tests use, plus
    /// one representative value. Within the candidate grammar a
    /// value equal to no literal is indistinguishable from the
    /// representative, so the set is complete for soundness and
    /// sufficiency while claiming nothing about a span.
    Inferred {
        /// The points in ascending order, representative included.
        points: Vec<i64>,
        /// The point standing for every value equal to no literal,
        /// or `None` when the literal set left none to stand for
        /// (including the no-literals case, whose points are the
        /// type's two extremes).
        representative: Option<i64>,
    },
}

impl IntDomain {
    /// Whether a value belongs to this domain: inside the span for
    /// a stated domain, one of the points for an inferred one.
    #[must_use]
    pub fn contains(&self, value: i64) -> bool {
        match self {
            Self::Stated { min, max } => (*min..=*max).contains(&value),
            Self::Inferred { points, .. } => points.contains(&value),
        }
    }
}

impl Ty {
    /// Whether this type and another name the same type, ignoring
    /// an integer type's domain: a parameter and a return type
    /// written with the same integer type name are the same type
    /// for passthrough, whatever domains they carry.
    #[must_use]
    pub fn same_type(&self, other: &Ty) -> bool {
        match (self, other) {
            (Ty::Bool, Ty::Bool) => true,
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
        }
    }

    /// Counts this type's values without enumerating them.
    #[must_use]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "The span is computed in i128 over i64 bounds, so it cannot overflow: the widest possible span is 2^64."
    )]
    pub fn domain_len(&self) -> u64 {
        match self {
            Self::Bool => 2,
            Self::Option(inner) => inner.domain_len().saturating_add(1),
            Self::Enum { variants, .. } => u64::try_from(variants.len()).unwrap_or(u64::MAX),
            Self::Int {
                domain: IntDomain::Stated { min, max },
                ..
            } => {
                // The full i64 range has 2^64 values, one more than
                // u64 can hold; saturate there. Callers only compare
                // against the 64-assignment cap.
                let span = i128::from(*max) - i128::from(*min) + 1;
                u64::try_from(span).unwrap_or(u64::MAX)
            }
            Self::Int {
                domain: IntDomain::Inferred { points, .. },
                ..
            } => u64::try_from(points.len()).unwrap_or(u64::MAX),
        }
    }

    /// Enumerates this type's values in domain order: `false` before
    /// `true`, `None` before the `Some` values in inner order, and
    /// enum variants in declaration order.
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
            Self::Int {
                domain: IntDomain::Stated { min, max },
                ..
            } => (*min..=*max).map(Value::Int).collect(),
            Self::Int {
                domain: IntDomain::Inferred { points, .. },
                ..
            } => points.iter().copied().map(Value::Int).collect(),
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
            Self::Int { .. } => None,
            _ => Some(self.values()),
        }
    }

    /// The stated (guard-given) domain of an integer type, as
    /// `(min, max)`; `None` for other types and for inferred
    /// domains.
    #[must_use]
    pub fn stated_domain(&self) -> Option<(i64, i64)> {
        match self {
            Self::Int {
                domain: IntDomain::Stated { min, max },
                ..
            } => Some((*min, *max)),
            _ => None,
        }
    }

    /// The inferred point set of an integer type, as the points
    /// and the representative; `None` for other types and for
    /// stated domains.
    #[must_use]
    pub fn inferred_domain(&self) -> Option<(&[i64], Option<i64>)> {
        match self {
            Self::Int {
                domain:
                    IntDomain::Inferred {
                        points,
                        representative,
                    },
                ..
            } => Some((points, *representative)),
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
            Self::Option(_) | Self::Variant(_) => serializer.serialize_str(&self.render()),
        }
    }
}

/// A parsed Boolean signature with one to four distinct named parameters.
#[derive(Debug, PartialEq, Eq)]
pub struct Signature {
    pub(crate) name: String,
    pub(crate) params: Vec<String>,
    pub(crate) param_types: Vec<Ty>,
    pub(crate) return_ty: Ty,
    pub(crate) precondition: Option<Expr>,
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

/// A value-producing expression for functions with a non-Boolean
/// return type: a constant, a parameter of the return type passed
/// through, or a conditional whose condition is a Boolean [`Expr`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValueExpr {
    /// A constant result independent of the input assignment.
    Const(Value),
    /// Parameter index in signature order; the parameter's type is
    /// the function's return type.
    Param(usize),
    /// Conditional: condition, then-branch, else-branch.
    If(Box<Expr>, Box<ValueExpr>, Box<ValueExpr>),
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
    }
}
