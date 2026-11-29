//! Parses Rust source and lowers supported functions and tests into Boolean constraints.

use std::{error::Error, fmt};

use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::{
    BinOp, Expr as RustExpr, Fields, FnArg, Item, ItemEnum, ItemFn, Lit, Macro, MacroDelimiter,
    Pat, ReturnType, Stmt, Token, Type, UnOp, Visibility,
};

use crate::contract::{TestCase, TestSuite};
use crate::ir::{Expr, Function, Signature, Ty, Value};

/// Caps delimiter nesting before syn parses, since debug builds were measured
/// overflowing the stack in syn at roughly 550–600 nested parentheses.
const MAX_NESTING_DEPTH: usize = 256;

/// Failure to parse Rust source or lower it into the supported Boolean subset.
#[derive(Debug)]
pub enum FrontendError {
    /// The source could not be parsed as a Rust file.
    Parse(syn::Error),
    /// The source violates a frontend restriction.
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
    if exceeds_nesting_limit(source) {
        return Err(unsupported(format!(
            "nesting depth exceeds the maximum of {MAX_NESTING_DEPTH}"
        )));
    }
    let file = syn::parse_file(source).map_err(FrontendError::Parse)?;
    if file.shebang.is_some() || !file.attrs.is_empty() {
        return Err(unsupported("file attributes and shebangs are unsupported"));
    }
    Ok(file)
}

// Count delimiters outside comments and literals in the raw source. This is a
// conservative screen for delimiter nesting. It leaves delimiter matching to
// syn and does not measure recursion from syntax without delimiters.
fn exceeds_nesting_limit(mut source: &str) -> bool {
    source = source.strip_prefix('\u{feff}').unwrap_or(source);
    if let Some(rest) = source.strip_prefix("#!") {
        // Like syn, treat the first line as a shebang unless #! introduces
        // an inner attribute. Quotes in a shebang have no Rust meaning.
        if !before_inner_attribute(rest) {
            source = after_line_comment(source);
        }
    }
    let mut depth = 0_usize;
    loop {
        let mut chars = source.chars();
        let Some(ch) = chars.next() else {
            return false;
        };
        let rest = chars.as_str();
        source = if source.starts_with("//") {
            after_line_comment(rest)
        } else if let Some(comment) = source.strip_prefix("/*") {
            after_block_comment(comment)
        } else if let Some(tail) = after_raw_string(source) {
            tail
        } else {
            match ch {
                '"' => {
                    while let Some(ch) = chars.next() {
                        match ch {
                            '\\' => {
                                chars.next();
                            }
                            '"' => break,
                            _ => {}
                        }
                    }
                    chars.as_str()
                }
                '\'' => after_char_literal(rest).unwrap_or(rest),
                '(' | '[' | '{' => {
                    depth = depth.saturating_add(1);
                    if depth > MAX_NESTING_DEPTH {
                        return true;
                    }
                    rest
                }
                ')' | ']' | '}' => {
                    depth = depth.saturating_sub(1);
                    rest
                }
                // Consume identifier and literal suffix text together so an
                // embedded r does not start a raw string.
                ch if ch.is_alphanumeric() || ch == '_' => {
                    rest.trim_start_matches(|ch: char| ch.is_alphanumeric() || ch == '_')
                }
                _ => rest,
            }
        };
    }
}

fn before_inner_attribute(mut source: &str) -> bool {
    loop {
        source = source.trim_start_matches(|ch: char| {
            ch.is_whitespace() || matches!(ch, '\u{200e}' | '\u{200f}')
        });
        if source.starts_with("//")
            && (!source.starts_with("///") || source.starts_with("////"))
            && !source.starts_with("//!")
        {
            source = after_line_comment(source);
        } else if let Some(tail) = source.strip_prefix("/**/") {
            source = tail;
        } else if let Some(comment) = source.strip_prefix("/*") {
            if comment.starts_with('!') || (comment.starts_with('*') && !comment.starts_with("**"))
            {
                return false;
            }
            source = after_block_comment(comment);
        } else {
            return source.starts_with('[');
        }
    }
}

fn after_line_comment(source: &str) -> &str {
    source.split_once('\n').map_or("", |(_, tail)| tail)
}

fn after_block_comment(source: &str) -> &str {
    let mut chars = source.chars();
    let mut depth = 1_usize;
    while let Some(ch) = chars.next() {
        match ch {
            '/' if chars.as_str().starts_with('*') => {
                chars.next();
                depth = depth.saturating_add(1);
            }
            '*' if chars.as_str().starts_with('/') => {
                chars.next();
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    break;
                }
            }
            _ => {}
        }
    }
    chars.as_str()
}

fn after_raw_string(source: &str) -> Option<&str> {
    let opener = source
        .strip_prefix('r')
        .or_else(|| source.strip_prefix("br"))
        .or_else(|| source.strip_prefix("cr"))?;
    let quote = opener.trim_start_matches('#');
    let mut body = quote.strip_prefix('"')?;
    let hashes = opener.get(..opener.len().saturating_sub(quote.len()))?;
    while let Some((_, rest)) = body.split_once('"') {
        if let Some(tail) = rest.strip_prefix(hashes) {
            return Some(tail);
        }
        body = rest;
    }
    Some("")
}

fn after_char_literal(source: &str) -> Option<&str> {
    // Require a closing apostrophe so a lifetime or label stays visible.
    let tail = if let Some(escape) = source.strip_prefix('\\') {
        if let Some(hex) = escape.strip_prefix('x') {
            hex.get(2..)?
        } else if let Some(hex) = escape.strip_prefix("u{") {
            hex.trim_start_matches(|ch: char| ch.is_ascii_hexdigit() || ch == '_')
                .strip_prefix('}')?
        } else {
            let mut chars = escape.chars();
            chars.next()?;
            chars.as_str()
        }
    } else {
        let mut chars = source.chars();
        chars.next()?;
        chars.as_str()
    };
    tail.strip_prefix('\'')
}

/// Lower the sole item of a Rust file into a Boolean function.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] for malformed Rust, or [`FrontendError::Unsupported`]
/// for excessive nesting, file attributes, shebangs, extra items, or an unsupported
/// signature or body.
pub fn parse_function(source: &str) -> Result<Function, FrontendError> {
    let file = parse_file(source)?;
    let [Item::Fn(function)] = file.items.as_slice() else {
        return Err(unsupported(
            "expected a file containing exactly one function",
        ));
    };
    lower_function(function)
}

/// A target signature and the result of lowering its implementation body.
#[derive(Debug)]
pub struct ParsedImplementation {
    /// Signature used to interpret tests and generate candidates.
    pub signature: Signature,
    /// Lowered expression or the reason the body is unsupported.
    pub body: Result<Expr, FrontendError>,
}

/// Extract the uniquely named target signature and attempt to lower its body.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] for malformed Rust, or [`FrontendError::Unsupported`]
/// for excessive nesting, a shebang, file attributes, items other than functions and enum
/// declarations, an absent or ambiguous target, or an unsupported target declaration or signature.
pub fn parse_implementation(
    source: &str,
    target: &str,
    domains: &[(String, i64, i64)],
) -> Result<ParsedImplementation, FrontendError> {
    let file = parse_file(source)?;
    let enums = file_enums(&file)?;
    let functions = file_functions(&file)?;
    let mut matches = functions
        .into_iter()
        .filter(|function| same_name(&function.sig.ident.to_string(), target));
    let (Some(function), None) = (matches.next(), matches.next()) else {
        return Err(unsupported(format!(
            "expected exactly one definition of `{target}`"
        )));
    };
    let signature = lower_signature(function, &enums, domains)?;
    for (name, _, _) in domains {
        let consumed = signature
            .params()
            .iter()
            .zip(signature.param_types())
            .any(|(param, ty)| param == name && matches!(ty, Ty::Int { .. }));
        if !consumed {
            return Err(unsupported(format!(
                "domain declared for `{name}`, which is not an integer parameter of `{target}`"
            )));
        }
    }
    let body = lower_body(function, &signature);
    Ok(ParsedImplementation { signature, body })
}

fn file_functions(file: &syn::File) -> Result<Vec<&ItemFn>, FrontendError> {
    file.items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(function) => Some(Ok(function)),
            Item::Enum(_) => None,
            _ => Some(Err(unsupported(
                "expected only top-level functions and enum declarations",
            ))),
        })
        .collect()
}

/// Collects the file's enum declarations as type descriptors.
///
/// Only plain enums qualify: no attributes, visibility, generics, or
/// discriminants, and one to eight unit variants in declaration order.
fn file_enums(file: &syn::File) -> Result<Vec<Ty>, FrontendError> {
    let mut enums: Vec<Ty> = Vec::new();
    for item in &file.items {
        let Item::Enum(declaration) = item else {
            continue;
        };
        let ty = lower_enum(declaration)?;
        let Ty::Enum { name, .. } = &ty else {
            unreachable!("lower_enum only builds enum descriptors");
        };
        if enums
            .iter()
            .any(|other| matches!(other, Ty::Enum { name: other, .. } if other == name))
        {
            return Err(unsupported(format!("duplicate enum definition `{name}`")));
        }
        enums.push(ty);
    }
    Ok(enums)
}

fn lower_enum(declaration: &ItemEnum) -> Result<Ty, FrontendError> {
    if !declaration.attrs.is_empty()
        || !matches!(declaration.vis, Visibility::Inherited)
        || !declaration.generics.params.is_empty()
        || declaration.generics.where_clause.is_some()
    {
        return Err(unsupported(
            "expected a plain enum declaration without attributes, visibility, or generics",
        ));
    }
    if declaration.variants.is_empty() || declaration.variants.len() > 8 {
        return Err(unsupported("expected an enum with one to eight variants"));
    }
    let mut variants: Vec<String> = Vec::with_capacity(declaration.variants.len());
    for variant in &declaration.variants {
        if !variant.attrs.is_empty()
            || !matches!(variant.fields, Fields::Unit)
            || variant.discriminant.is_some()
        {
            return Err(unsupported(
                "expected unit variants without attributes or discriminants",
            ));
        }
        let name = variant.ident.to_string();
        if variants.iter().any(|other| same_name(other, &name)) {
            return Err(unsupported(format!("duplicate variant name `{name}`")));
        }
        variants.push(name);
    }
    Ok(Ty::Enum {
        name: declaration.ident.to_string(),
        variants,
    })
}

fn lower_function(function: &ItemFn) -> Result<Function, FrontendError> {
    let signature = lower_signature(function, &[], &[])?;
    let body = lower_body(function, &signature)?;
    Ok(Function { signature, body })
}

fn lower_signature(
    function: &ItemFn,
    enums: &[Ty],
    domains: &[(String, i64, i64)],
) -> Result<Signature, FrontendError> {
    check_function_declaration(function)?;
    if !function.attrs.is_empty() {
        return Err(unsupported(
            "attributes on Boolean functions are unsupported",
        ));
    }

    parse_signature(&function.sig, enums, domains)
}

fn lower_body(function: &ItemFn, signature: &Signature) -> Result<Expr, FrontendError> {
    let [Stmt::Expr(expression, None)] = function.block.stmts.as_slice() else {
        return Err(unsupported(
            "expected a single tail expression in the function body",
        ));
    };
    parse_expr(expression, signature)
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

fn parse_signature(
    signature: &syn::Signature,
    enums: &[Ty],
    domains: &[(String, i64, i64)],
) -> Result<Signature, FrontendError> {
    if !(1..=4).contains(&signature.inputs.len()) {
        return Err(unsupported("expected one to four parameters"));
    }
    if !matches!(&signature.output, ReturnType::Type(_, ty) if is_bool(ty)) {
        return Err(unsupported("expected a bool return type"));
    }
    let mut params = Vec::with_capacity(signature.inputs.len());
    let mut param_types = Vec::with_capacity(signature.inputs.len());
    for arg in &signature.inputs {
        let FnArg::Typed(arg) = arg else {
            return Err(unsupported("receiver parameters are unsupported"));
        };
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
        if !arg.attrs.is_empty() {
            return Err(unsupported(
                "expected an unannotated bool, Option<bool>, declared enum, or integer parameter",
            ));
        }
        let ty = parse_type(&arg.ty, &name, enums, domains)?;
        params.push(name);
        param_types.push(ty);
    }
    let domain_size = param_types
        .iter()
        .try_fold(1_u64, |size, ty| size.checked_mul(ty.domain_len()));
    if domain_size.is_none_or(|size| size > 64) {
        return Err(unsupported(
            "input domain exceeds the maximum of 64 assignments",
        ));
    }
    Ok(Signature {
        name: signature.ident.to_string(),
        params,
        param_types,
    })
}

/// The value range of a supported integer type name, if it is one.
/// `u64` and `usize` are excluded: their values can exceed `i64`.
fn int_type_range(name: &str) -> Option<(i64, i64)> {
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

/// Maps a source type to its descriptor, for the types the allowlist
/// accepts today: `bool`, `Option<bool>`, an enum declared in the same
/// file, and an integer type with a declared domain for this parameter.
fn parse_type(
    ty: &Type,
    param: &str,
    enums: &[Ty],
    domains: &[(String, i64, i64)],
) -> Result<Ty, FrontendError> {
    if is_bool(ty) {
        return Ok(Ty::Bool);
    }
    let Type::Path(path) = ty else {
        return Err(unsupported(
            "expected an unannotated bool, Option<bool>, declared enum, or integer parameter",
        ));
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return Err(unsupported(
            "expected an unannotated bool, Option<bool>, declared enum, or integer parameter",
        ));
    }
    let Some(segment) = path.path.segments.last() else {
        return Err(unsupported(
            "expected an unannotated bool, Option<bool>, declared enum, or integer parameter",
        ));
    };
    if segment.ident == "Option" {
        let syn::PathArguments::AngleBracketed(arguments) = &segment.arguments else {
            return Err(unsupported("expected Option<bool> with one type argument"));
        };
        if arguments.args.len() != 1 {
            return Err(unsupported("expected Option<bool> with one type argument"));
        }
        let Some(syn::GenericArgument::Type(inner)) = arguments.args.first() else {
            return Err(unsupported("expected Option<bool> with one type argument"));
        };
        if !is_bool(inner) {
            return Err(unsupported("expected Option<bool>"));
        }
        return Ok(Ty::Option(Box::new(Ty::Bool)));
    }
    if !matches!(segment.arguments, syn::PathArguments::None) {
        return Err(unsupported(
            "expected an unannotated bool, Option<bool>, declared enum, or integer parameter",
        ));
    }
    let name = segment.ident.to_string();
    if let Some(ty) = enums
        .iter()
        .find(|ty| matches!(ty, Ty::Enum { name: other, .. } if *other == name))
    {
        return Ok(ty.clone());
    }
    if let Some((type_min, type_max)) = int_type_range(&name) {
        let Some(&(_, min, max)) = domains.iter().find(|(declared, _, _)| declared == param) else {
            return Err(unsupported(format!(
                "integer parameter `{param}` has no declared domain"
            )));
        };
        if min > max || min < type_min || max > type_max {
            return Err(unsupported(format!(
                "declared domain {min}..={max} for parameter `{param}` is outside the range of {name}"
            )));
        }
        return Ok(Ty::Int { name, min, max });
    }
    Err(unsupported(
        "expected an unannotated bool, Option<bool>, declared enum, or integer parameter",
    ))
}

fn is_bool(ty: &Type) -> bool {
    matches!(ty, Type::Path(ty) if ty.qself.is_none() && ty.path.is_ident("bool"))
}

fn same_name(left: &str, right: &str) -> bool {
    left.strip_prefix("r#").unwrap_or(left) == right.strip_prefix("r#").unwrap_or(right)
}

fn parse_expr(expr: &RustExpr, signature: &Signature) -> Result<Expr, FrontendError> {
    match expr {
        RustExpr::Lit(_) => bool_literal(expr).map(Expr::Lit),
        RustExpr::Path(path) if path.attrs.is_empty() && path.qself.is_none() => {
            let ident = path
                .path
                .get_ident()
                .ok_or_else(|| unsupported("expected a parameter name without path qualifiers"))?;
            let name = ident.to_string();
            signature
                .params()
                .iter()
                .position(|param| same_name(param, &name))
                .map(Expr::Var)
                .ok_or_else(|| unsupported(format!("unknown parameter `{name}`")))
        }
        RustExpr::Paren(paren) if paren.attrs.is_empty() => parse_expr(&paren.expr, signature),
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Not(_)) => {
            Ok(Expr::Not(Box::new(parse_expr(&unary.expr, signature)?)))
        }
        RustExpr::Binary(binary) if binary.attrs.is_empty() => match binary.op {
            BinOp::And(_) => Ok(Expr::And(
                Box::new(parse_expr(&binary.left, signature)?),
                Box::new(parse_expr(&binary.right, signature)?),
            )),
            BinOp::Or(_) => Ok(Expr::Or(
                Box::new(parse_expr(&binary.left, signature)?),
                Box::new(parse_expr(&binary.right, signature)?),
            )),
            BinOp::Eq(_) => parse_point_predicate(&binary.left, &binary.right, signature, false),
            BinOp::Ne(_) => parse_point_predicate(&binary.left, &binary.right, signature, true),
            _ => Err(unsupported("only && and || are supported binary operators")),
        },
        _ => Err(unsupported(
            "expected a parameter, Boolean literal, !, &&, ||, or parentheses",
        )),
    }
}

/// Lowers `param == literal` (or `!=`) for a non-Boolean parameter
/// to a point predicate. Either side may hold the parameter.
fn parse_point_predicate(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Expr, FrontendError> {
    for (parameter, literal) in [(left, right), (right, left)] {
        let RustExpr::Path(path) = parameter else {
            continue;
        };
        if !path.attrs.is_empty() || path.qself.is_some() {
            continue;
        }
        let Some(ident) = path.path.get_ident() else {
            continue;
        };
        let name = ident.to_string();
        let Some(index) = signature
            .params()
            .iter()
            .position(|param| same_name(param, &name))
        else {
            continue;
        };
        let Some(ty) = signature.param_types().get(index) else {
            continue;
        };
        if matches!(ty, Ty::Bool) {
            continue;
        }
        let Some(value) = literal_value(literal, ty) else {
            continue;
        };
        let predicate = Expr::Is(index, value);
        return Ok(if negate {
            Expr::Not(Box::new(predicate))
        } else {
            predicate
        });
    }
    Err(unsupported("only && and || are supported binary operators"))
}

/// Reads a literal of the given parameter type, in body or test position.
fn literal_value(expr: &RustExpr, ty: &Ty) -> Option<Value> {
    match ty {
        Ty::Bool => bool_literal(expr).ok().map(Value::Bool),
        Ty::Option(_) => option_literal(expr),
        Ty::Enum { .. } => enum_literal(expr, ty),
        Ty::Int { min, max, .. } => int_literal(expr, ty)
            .filter(|value| (*min..=*max).contains(value))
            .map(Value::Int),
    }
}

/// Reads an integer literal, optionally negated, with no suffix or a
/// suffix naming the parameter's integer type.
fn int_literal(expr: &RustExpr, ty: &Ty) -> Option<i64> {
    let Ty::Int { name, .. } = ty else {
        return None;
    };
    match expr {
        RustExpr::Lit(lit) if lit.attrs.is_empty() => {
            let Lit::Int(value) = &lit.lit else {
                return None;
            };
            let suffix = value.suffix();
            if !suffix.is_empty() && suffix != name {
                return None;
            }
            value.base10_parse().ok()
        }
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Neg(_)) => {
            int_literal(&unary.expr, ty)?.checked_neg()
        }
        _ => None,
    }
}

/// Reads an enum variant literal, written in full as `Enum::Variant`.
fn enum_literal(expr: &RustExpr, ty: &Ty) -> Option<Value> {
    let Ty::Enum { name, variants } = ty else {
        return None;
    };
    let RustExpr::Path(path) = expr else {
        return None;
    };
    if !path.attrs.is_empty() || path.qself.is_some() || path.path.segments.len() != 2 {
        return None;
    }
    let mut segments = path.path.segments.iter();
    let (Some(qualifier), Some(variant)) = (segments.next(), segments.next()) else {
        return None;
    };
    if !matches!(qualifier.arguments, syn::PathArguments::None)
        || !matches!(variant.arguments, syn::PathArguments::None)
    {
        return None;
    }
    let variant = variant.ident.to_string();
    (qualifier.ident == *name && variants.contains(&variant))
        .then(|| Value::Variant(format!("{name}::{variant}")))
}

/// Reads an `Option<bool>` literal: `None` or `Some(true)` / `Some(false)`.
fn option_literal(expr: &RustExpr) -> Option<Value> {
    match expr {
        RustExpr::Path(path)
            if path.attrs.is_empty() && path.qself.is_none() && path.path.is_ident("None") =>
        {
            Some(Value::Option(None))
        }
        RustExpr::Call(call) if call.attrs.is_empty() => {
            let RustExpr::Path(callee) = call.func.as_ref() else {
                return None;
            };
            if !callee.attrs.is_empty() || callee.qself.is_some() || !callee.path.is_ident("Some") {
                return None;
            }
            if call.args.len() != 1 {
                return None;
            }
            let argument = call.args.first()?;
            bool_literal(argument)
                .ok()
                .map(|value| Value::Option(Some(value)))
        }
        _ => None,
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
/// for excessive nesting, a shebang, file attributes, unsupported test declarations, or assertions
/// other than `assert_eq!` with a matching target call and literal values.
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
    let inputs = call
        .args
        .iter()
        .zip(target.params())
        .zip(target.param_types())
        .map(|((argument, param), ty)| match ty {
            Ty::Bool => bool_literal(argument).map(Value::Bool),
            Ty::Option(_) => option_literal(argument).ok_or_else(|| {
                unsupported("expected None or Some(bool) for an Option<bool> argument")
            }),
            Ty::Enum { name, .. } => enum_literal(argument, ty)
                .ok_or_else(|| unsupported(format!("expected a variant of enum `{name}`"))),
            Ty::Int { min, max, .. } => {
                let value = int_literal(argument, ty).ok_or_else(|| {
                    unsupported(format!(
                        "expected an integer literal for parameter `{param}`"
                    ))
                })?;
                // A test outside the declared domain rejects the whole
                // run: silently dropping it would falsify soundness.
                if (*min..=*max).contains(&value) {
                    Ok(Value::Int(value))
                } else {
                    Err(unsupported(format!(
                        "test input {value} for parameter `{param}` is outside its declared domain {min}..={max}"
                    )))
                }
            }
        })
        .collect::<Result<_, _>>()?;
    Ok(TestCase {
        inputs,
        expected: bool_literal(expected)?,
    })
}
