//! Parses Rust source and lowers supported functions and tests into Boolean constraints.

use std::{error::Error, fmt};

use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::{
    BinOp, Expr as RustExpr, FnArg, Item, ItemFn, Lit, Macro, MacroDelimiter, Pat, ReturnType,
    Stmt, Token, Type, UnOp,
};

use crate::contract::{TestCase, TestSuite};
use crate::ir::{Expr, Function, Signature};

/// Failure to parse Rust source or lower it into the supported Boolean subset.
#[derive(Debug)]
pub enum FrontendError {
    /// The source could not be parsed as a Rust file.
    Parse(syn::Error),
    /// The source parsed, but its shape or contents violate a frontend restriction.
    Unsupported(String),
}

impl fmt::Display for FrontendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parse(error) => write!(f, "Parse: {error}"),
            Self::Unsupported(reason) => write!(f, "Unsupported: {reason}"),
        }
    }
}

impl Error for FrontendError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Parse(error) => Some(error),
            Self::Unsupported(_) => None,
        }
    }
}

fn unsupported(reason: impl Into<String>) -> FrontendError {
    FrontendError::Unsupported(reason.into())
}

fn parse_file(source: &str) -> Result<syn::File, FrontendError> {
    let file = syn::parse_file(source).map_err(FrontendError::Parse)?;
    if file.shebang.is_some() || !file.attrs.is_empty() {
        return Err(unsupported("file attributes and shebangs are unsupported"));
    }
    Ok(file)
}

/// Check Rust syntax when there is no target signature to validate tests against.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] if the source is not a parseable Rust file.
pub fn check_syntax(source: &str) -> Result<(), FrontendError> {
    syn::parse_file(source)
        .map(|_| ())
        .map_err(FrontendError::Parse)
}

/// Lower the sole item of a Rust file into a Boolean function.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] for malformed Rust, or [`FrontendError::Unsupported`]
/// for file attributes, shebangs, extra items, or an unsupported signature or body.
pub fn parse_function(source: &str) -> Result<Function, FrontendError> {
    let file = parse_file(source)?;
    let [Item::Fn(function)] = file.items.as_slice() else {
        return Err(unsupported(
            "expected a file containing exactly one function",
        ));
    };
    lower_function(function)
}

/// Lower the uniquely named target in a file of top-level functions.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] for malformed Rust, or [`FrontendError::Unsupported`]
/// for a shebang, file attributes, non-function items, an absent or ambiguous
/// target, or a target outside the supported Boolean grammar.
pub fn parse_implementation(source: &str, target: &str) -> Result<Function, FrontendError> {
    let file = parse_file(source)?;
    let functions = file_functions(&file)?;
    let mut matches = functions
        .into_iter()
        .filter(|function| same_name(&function.sig.ident.to_string(), target));
    match (matches.next(), matches.next()) {
        (Some(function), None) => lower_function(function),
        _ => Err(unsupported(format!(
            "expected exactly one definition of `{target}`"
        ))),
    }
}

/// Lower the sole function or select the `<target>_spec` function from a target/specification pair.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] for malformed Rust, or [`FrontendError::Unsupported`]
/// for a shebang, file attributes, an invalid function set, or a selected
/// function outside the supported Boolean grammar.
pub fn parse_specification(source: &str, target: &str) -> Result<Function, FrontendError> {
    let file = parse_file(source)?;
    let functions = file_functions(&file)?;
    let preferred = format!("{}_spec", target.strip_prefix("r#").unwrap_or(target));
    let named = |function: &ItemFn, name| same_name(&function.sig.ident.to_string(), name);
    match functions.as_slice() {
        [function] => lower_function(function),
        [first, second] if named(first, &preferred) && named(second, target) => {
            lower_function(first)
        }
        [first, second] if named(first, target) && named(second, &preferred) => {
            lower_function(second)
        }
        _ => Err(unsupported(format!(
            "expected one specification function or the pair `{target}` and `{preferred}`"
        ))),
    }
}

fn file_functions(file: &syn::File) -> Result<Vec<&ItemFn>, FrontendError> {
    file.items
        .iter()
        .map(|item| match item {
            Item::Fn(function) => Ok(function),
            _ => Err(unsupported("expected only top-level functions")),
        })
        .collect()
}

fn lower_function(function: &ItemFn) -> Result<Function, FrontendError> {
    check_function_declaration(function)?;
    if !function.attrs.is_empty() {
        return Err(unsupported(
            "attributes on Boolean functions are unsupported",
        ));
    }

    let signature = parse_signature(&function.sig)?;
    let [Stmt::Expr(expression, None)] = function.block.stmts.as_slice() else {
        return Err(unsupported(
            "expected a single tail expression in the function body",
        ));
    };
    let body = parse_expr(expression, signature.params())?;
    Ok(Function { signature, body })
}

fn check_function_declaration(function: &ItemFn) -> Result<(), FrontendError> {
    let signature = &function.sig;
    if signature.constness.is_some()
        || signature.asyncness.is_some()
        || signature.unsafety.is_some()
        || signature.abi.is_some()
        || signature.variadic.is_some()
        || !signature.generics.params.is_empty()
        || signature.generics.where_clause.is_some()
        || signature.generics.lt_token.is_some()
    {
        return Err(unsupported(
            "expected a plain function without qualifiers or generics",
        ));
    }
    Ok(())
}

fn parse_signature(signature: &syn::Signature) -> Result<Signature, FrontendError> {
    if !(1..=4).contains(&signature.inputs.len()) {
        return Err(unsupported("expected one to four bool parameters"));
    }
    if !matches!(&signature.output, ReturnType::Type(_, ty) if is_bool(ty)) {
        return Err(unsupported("expected a bool return type"));
    }
    let mut params = Vec::with_capacity(signature.inputs.len());
    for arg in &signature.inputs {
        let FnArg::Typed(arg) = arg else {
            return Err(unsupported("receiver parameters are unsupported"));
        };
        if !arg.attrs.is_empty() || !is_bool(&arg.ty) {
            return Err(unsupported("expected an unannotated bool parameter"));
        }
        let Pat::Ident(pattern) = arg.pat.as_ref() else {
            return Err(unsupported("expected a parameter name"));
        };
        if !pattern.attrs.is_empty()
            || pattern.by_ref.is_some()
            || pattern.mutability.is_some()
            || pattern.subpat.is_some()
        {
            return Err(unsupported("expected a plain parameter name"));
        }
        let name = pattern.ident.to_string();
        if params.iter().any(|param: &String| same_name(param, &name)) {
            return Err(unsupported(format!("duplicate parameter name `{name}`")));
        }
        params.push(name);
    }
    Ok(Signature {
        name: signature.ident.to_string(),
        params,
    })
}

fn is_bool(ty: &Type) -> bool {
    matches!(ty, Type::Path(ty) if ty.qself.is_none() && ty.path.is_ident("bool"))
}

fn same_name(left: &str, right: &str) -> bool {
    left.strip_prefix("r#").unwrap_or(left) == right.strip_prefix("r#").unwrap_or(right)
}

fn parse_expr(expr: &RustExpr, params: &[String]) -> Result<Expr, FrontendError> {
    match expr {
        RustExpr::Lit(_) => bool_literal(expr).map(Expr::Lit),
        RustExpr::Path(path) if path.attrs.is_empty() && path.qself.is_none() => {
            let ident = path
                .path
                .get_ident()
                .ok_or_else(|| unsupported("expected a parameter name without path qualifiers"))?;
            let name = ident.to_string();
            params
                .iter()
                .position(|param| same_name(param, &name))
                .map(Expr::Var)
                .ok_or_else(|| unsupported(format!("unknown parameter `{name}`")))
        }
        RustExpr::Paren(paren) if paren.attrs.is_empty() => parse_expr(&paren.expr, params),
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Not(_)) => {
            Ok(Expr::Not(Box::new(parse_expr(&unary.expr, params)?)))
        }
        RustExpr::Binary(binary) if binary.attrs.is_empty() => {
            let operator = match binary.op {
                BinOp::And(_) => Expr::And,
                BinOp::Or(_) => Expr::Or,
                _ => return Err(unsupported("only && and || are supported binary operators")),
            };
            Ok(operator(
                Box::new(parse_expr(&binary.left, params)?),
                Box::new(parse_expr(&binary.right, params)?),
            ))
        }
        _ => Err(unsupported(
            "expected a parameter, Boolean literal, !, &&, ||, or parentheses",
        )),
    }
}

fn bool_literal(expr: &RustExpr) -> Result<bool, FrontendError> {
    if let RustExpr::Lit(expr) = expr
        && expr.attrs.is_empty()
        && let Lit::Bool(value) = &expr.lit
    {
        return Ok(value.value);
    }
    Err(unsupported("expected a literal bool"))
}

/// Extract literal input/output constraints in source order for the target signature.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] for malformed Rust, or [`FrontendError::Unsupported`]
/// for a shebang, file attributes, unsupported test declarations, or assertions
/// other than `assert_eq!` with a matching target call and literal Boolean values.
pub fn parse_tests(source: &str, target: &Signature) -> Result<TestSuite, FrontendError> {
    let file = parse_file(source)?;
    let mut cases = Vec::new();
    for item in &file.items {
        let Item::Fn(function) = item else {
            return Err(unsupported(
                "expected only #[test] functions in the tests file",
            ));
        };
        check_function_declaration(function)?;
        if !matches!(function.attrs.as_slice(), [attr]
            if matches!(attr.style, syn::AttrStyle::Outer)
                && matches!(&attr.meta, syn::Meta::Path(path) if path.is_ident("test")))
            || !function.sig.inputs.is_empty()
            || !matches!(function.sig.output, ReturnType::Default)
        {
            return Err(unsupported(
                "expected a #[test] function with no parameters or return annotation",
            ));
        }
        for statement in &function.block.stmts {
            let assertion = match statement {
                Stmt::Macro(statement) if statement.attrs.is_empty() => &statement.mac,
                Stmt::Expr(RustExpr::Macro(expr), _) if expr.attrs.is_empty() => &expr.mac,
                _ => return Err(unsupported("expected an assert_eq! in the test body")),
            };
            cases.push(parse_assertion(assertion, target)?);
        }
    }
    Ok(cases)
}

fn parse_assertion(assertion: &Macro, target: &Signature) -> Result<TestCase, FrontendError> {
    if !assertion.path.is_ident("assert_eq")
        || !matches!(assertion.delimiter, MacroDelimiter::Paren(_))
    {
        return Err(unsupported("expected a parenthesized assert_eq!"));
    }
    let args = Punctuated::<RustExpr, Token![,]>::parse_terminated
        .parse2(assertion.tokens.clone())
        .map_err(|error| unsupported(format!("invalid assert_eq! arguments: {error}")))?;
    let mut args = args.iter();
    let (Some(RustExpr::Call(call)), Some(expected), None) =
        (args.next(), args.next(), args.next())
    else {
        return Err(unsupported("expected assert_eq!(target(...), expected)"));
    };
    let RustExpr::Path(callee) = call.func.as_ref() else {
        return Err(unsupported("expected a direct call to the target function"));
    };
    if !call.attrs.is_empty()
        || !callee.attrs.is_empty()
        || callee.qself.is_some()
        || !callee
            .path
            .get_ident()
            .is_some_and(|name| same_name(&name.to_string(), target.name()))
    {
        return Err(unsupported(format!(
            "expected a call to `{}`",
            target.name()
        )));
    }
    if call.args.len() != target.arity() {
        return Err(unsupported(format!(
            "expected {} arguments in the test call",
            target.arity()
        )));
    }
    Ok(TestCase {
        inputs: call
            .args
            .iter()
            .map(bool_literal)
            .collect::<Result<_, _>>()?,
        expected: bool_literal(expected)?,
    })
}
