//! Boolean function signatures and expression trees shared by the parser and evaluator.

use serde::Serialize;

/// A type that can appear in a supported signature.
///
/// Phase 0 of the type expansion only carries `Bool`; the frontend's
/// allowlist decides which variants a signature may actually use, and
/// it rejects everything else before a descriptor is built.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    /// The Boolean type, the only type supported today.
    Bool,
}

impl Ty {
    /// Returns the Rust source name of this type, as written in a signature.
    #[must_use]
    pub fn rust_source(&self) -> &'static str {
        match self {
            Self::Bool => "bool",
        }
    }
}

/// A parsed Boolean signature with one to four distinct named parameters.
#[derive(Debug, PartialEq, Eq)]
pub struct Signature {
    pub(crate) name: String,
    pub(crate) params: Vec<String>,
    pub(crate) param_types: Vec<Ty>,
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
        format!("fn {}({params}) -> bool", self.name())
    }

    /// Returns the number of Boolean arguments, which determines the input domain.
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
    /// Negation of its operand.
    Not(Box<Expr>),
    /// Conjunction evaluated from left to right with short-circuiting.
    And(Box<Expr>, Box<Expr>),
    /// Disjunction evaluated from left to right with short-circuiting.
    Or(Box<Expr>, Box<Expr>),
}

/// Leaves count as one node. Each operator adds one to the size of its operands.
///
/// Counts saturate at `usize::MAX`, which still exceeds the small node limits
/// used for bounded exploration.
#[must_use]
pub fn node_count(expr: &Expr) -> usize {
    match expr {
        Expr::Lit(_) | Expr::Var(_) => 1,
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
