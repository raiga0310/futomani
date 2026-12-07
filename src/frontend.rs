//! Parses Rust source and lowers supported functions and tests into Boolean constraints.

use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::{error::Error, fmt};

use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::visit::Visit;
use syn::visit_mut::VisitMut;
use syn::{
    BinOp, Expr as RustExpr, ExprCall, Fields, FnArg, GenericArgument, GenericParam, Item,
    ItemEnum, ItemFn, ItemStruct, Lit, Macro, Pat, PathArguments, ReturnType, Stmt, Token, Type,
    TypeParamBound, UnOp, WherePredicate,
};

use crate::contract::{ParsedTests, SkippedReason, SkippedTest, TestCase};
use crate::ir::{
    ArgShape, Arith, ArithOp, Body, CmpOp, ElementPred, EnumVariant, Expr, FloatPoint, FloatWidth,
    Function, IntDomain, MAX_ENUM_VARIANTS, MAX_TUPLE_PAYLOAD_FIELDS, PayloadNest, PayloadSide,
    Polarity, QuantKind, RecordForm, RelOp, RemKind, SeqForm, Signature, SumCtor, TagKind, Ty,
    Value, ValueExpr, integer_carrier_gap, integer_carrier_reason, integer_type_bounds,
    option_none, pack_option, unclaimed_bound_reason,
};
use crate::modules::{CrateIndex, Resolve, ambiguous_module_reason};
use crate::semantics::eval;

/// Caps delimiter nesting before syn parses, since debug builds were measured overflowing the stack in syn at roughly 550–600 nested parentheses.
const MAX_NESTING_DEPTH: usize = 256;
/// Caps the size of a body after sequential `let` bindings are expanded.
const MAX_LET_EXPANSION_NODES: usize = 256;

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
    // A shebang is ignored. It does not change the items. The reason
    // text still names shebangs: that is the historical wording for
    // every file attribute this frontend does not ignore.
    if file.attrs.iter().any(|attr| !ignored_file_attribute(attr)) {
        return Err(unsupported("file attributes and shebangs are unsupported"));
    }
    Ok(file)
}

/// File attributes that carry no meaning for this frontend.
fn ignored_file_attribute(attr: &syn::Attribute) -> bool {
    if !matches!(attr.style, syn::AttrStyle::Inner(_)) {
        return false;
    }
    match &attr.meta {
        syn::Meta::NameValue(meta) if meta.path.is_ident("doc") => true,
        syn::Meta::List(meta) if is_lint_level(&meta.path) => true,
        _ => false,
    }
}

/// Attributes on a function or enum variant that carry no meaning
/// for this frontend: documentation, lint levels, and inert markers
/// (`must_use`, `inline`, `track_caller`). Anything that can change
/// what the item is or does — `cfg`, `cfg_attr`, procedural
/// attributes — is not ignored.
fn ignored_item_attribute(attr: &syn::Attribute) -> bool {
    if matches!(attr.style, syn::AttrStyle::Inner(_)) {
        return false;
    }
    match &attr.meta {
        syn::Meta::NameValue(meta) => meta.path.is_ident("doc"),
        syn::Meta::List(meta) => {
            meta.path.is_ident("doc")
                || is_lint_level(&meta.path)
                || meta.path.is_ident("must_use")
                || meta.path.is_ident("inline")
        }
        syn::Meta::Path(path) => {
            path.is_ident("must_use") || path.is_ident("inline") || path.is_ident("track_caller")
        }
    }
}

/// `#![allow(...)]`, `#![warn(...)]`, `#![deny(...)]`, or `#![forbid(...)]`.
fn is_lint_level(path: &syn::Path) -> bool {
    path.is_ident("allow")
        || path.is_ident("warn")
        || path.is_ident("deny")
        || path.is_ident("forbid")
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

/// The constants available to valued candidates for a signature:
#[must_use]
pub fn return_constants(
    signature: &Signature,
    tests: &[TestCase],
    body: &Result<Body, FrontendError>,
) -> Vec<Value> {
    if let Some(values) = signature.return_ty().enumerated_constants() {
        return values;
    }
    let mut values: Vec<Value> = tests.iter().map(|test| test.expected.clone()).collect();
    if let Ok(Body::Valued(expression)) = body {
        collect_body_constants(expression, &mut values);
    }
    values.sort();
    values.dedup();
    values
}

fn collect_body_constants(expr: &ValueExpr, values: &mut Vec<Value>) {
    match expr {
        ValueExpr::Const(value) => values.push(value.clone()),
        ValueExpr::Param(_)
        | ValueExpr::Panic
        | ValueExpr::Payload { .. }
        | ValueExpr::Unread(_) => {}
        ValueExpr::If(_, then_branch, else_branch) => {
            collect_body_constants(then_branch, values);
            collect_body_constants(else_branch, values);
        }
        ValueExpr::Arith(arith) => collect_arith_constants(arith, values),
        ValueExpr::Seq(elements) => {
            if let Some(value) = constant_seq(expr) {
                values.push(value);
            }
            for element in elements {
                if matches!(
                    element,
                    ValueExpr::If(..)
                        | ValueExpr::Record { .. }
                        | ValueExpr::Seq(_)
                        | ValueExpr::Ctor { .. }
                        | ValueExpr::EnumCtor { .. }
                ) {
                    collect_body_constants(element, values);
                }
            }
        }
        ValueExpr::Record { fields, .. } => {
            if let Some(value) = constant_record(expr) {
                values.push(value);
            }
            for (_, field) in fields {
                if matches!(
                    field,
                    ValueExpr::If(..)
                        | ValueExpr::Record { .. }
                        | ValueExpr::Ctor { .. }
                        | ValueExpr::EnumCtor { .. }
                ) {
                    collect_body_constants(field, values);
                }
            }
        }
        ValueExpr::Ctor { payload, .. } => collect_body_constants(payload, values),
        ValueExpr::EnumCtor { payloads, .. } => {
            for payload in payloads {
                collect_body_constants(payload, values);
            }
        }
    }
}

/// The sequence, when every element is a constant.
fn constant_seq(expr: &ValueExpr) -> Option<Value> {
    let ValueExpr::Seq(elements) = expr else {
        return None;
    };
    let mut values = Vec::with_capacity(elements.len());
    for element in elements {
        let ValueExpr::Const(value) = element else {
            return None;
        };
        values.push(value.clone());
    }
    Some(Value::Slice(values))
}

/// The record, when every field is a constant.
fn constant_record(expr: &ValueExpr) -> Option<Value> {
    let ValueExpr::Record { name, fields, form } = expr else {
        return None;
    };
    let mut values = Vec::with_capacity(fields.len());
    for (field, inner) in fields {
        let ValueExpr::Const(value) = inner else {
            return None;
        };
        values.push((field.clone(), value.clone()));
    }
    Some(Value::Record {
        name: name.clone(),
        fields: values,
        form: *form,
    })
}

fn collect_arith_constants(arith: &Arith, values: &mut Vec<Value>) {
    match arith {
        Arith::Lit(value) => values.push(Value::Int(*value)),
        Arith::Param(_) => {}
        Arith::Neg(inner) | Arith::Wide(inner) => collect_arith_constants(inner, values),
        Arith::Bin(_, left, right) => {
            collect_arith_constants(left, values);
            collect_arith_constants(right, values);
        }
    }
}

/// Lower the sole function of a Rust file into a Boolean function.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] for malformed Rust, or [`FrontendError::Unsupported`]
/// for excessive nesting, any other file attribute, an item other than that
/// function and `use` items, or an unsupported signature or body.
pub fn parse_function(source: &str) -> Result<Function, FrontendError> {
    let file = parse_file(source)?;
    let mut items = file
        .items
        .iter()
        .filter(|item| !matches!(item, Item::Use(_)));
    let (Some(Item::Fn(function)), None) = (items.next(), items.next()) else {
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
    /// Lowered body or the reason the body is unsupported.
    pub body: Result<Body, FrontendError>,
    /// Integer literals the body compares against each parameter, by parameter position: the seed material for inferred domains, kept so `finalize_domains` can rebuild each point set from the true literal union instead of from a provisional set that may hold placeholder extremes.
    pub(crate) body_literals: Vec<Vec<i128>>,
}

impl ParsedImplementation {
    /// Completes the integer domains with the literals the tests use: every test literal becomes a cut point of its parameter's partition, so a test input inside the domain is always one of the analysis rows.
    ///
    /// # Errors
    ///
    /// This step does not fail; the result type is kept for
    /// symmetry with the other frontend entry points.
    pub fn finalize_domains(&mut self, tests: &[TestCase]) -> Result<(), FrontendError> {
        for (index, ty) in self.signature.param_types.iter_mut().enumerate() {
            let Ty::Int { name, domain } = ty else {
                continue;
            };
            let test_literals = tests
                .iter()
                .filter_map(|test| match test.inputs.get(index) {
                    Some(Value::Int(value)) => Some(*value),
                    _ => None,
                });
            match domain {
                IntDomain::Stated { min, max, cuts, .. } => {
                    let mut all: Vec<i128> = std::mem::take(cuts);
                    all.extend(test_literals);
                    *domain = IntDomain::stated(*min, *max, &all);
                }
                IntDomain::Inferred { .. } => {
                    let Some(limits) = integer_type_bounds(name) else {
                        continue;
                    };
                    let mut literals: Vec<i128> =
                        self.body_literals.get(index).cloned().unwrap_or_default();
                    literals.extend(test_literals);
                    *domain = IntDomain::from_limits(limits, &literals);
                }
            }
        }
        Ok(())
    }
}

/// Extract the uniquely named target signature and attempt to lower its body.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] for malformed Rust, or [`FrontendError::Unsupported`]
/// for excessive nesting, a file attribute other than inner documentation or a
/// crate-level lint level, items other than functions, `use` items, `impl`
/// blocks, enum declarations, and named-field struct declarations, an absent or
/// ambiguous target, or an unsupported target declaration or signature.
///
/// An enum or struct in the file is lowered only when the target references
/// it. A declaration nothing references does not make the target unavailable;
/// one that is referenced and cannot be lowered fails with that declaration's
/// own reason.
pub fn parse_implementation(
    source: &str,
    target: &str,
) -> Result<ParsedImplementation, FrontendError> {
    let file = parse_file(source)?;
    let mut decls = DeclEnv::from_file(&file);
    let function = find_target(&file, target)?;
    lower_function_with(function, &file, &mut decls)
}

/// The concrete signature diagnosed for a generic target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Instantiation {
    /// Source declaration, including type parameters.
    pub generic_signature: String,
    /// Signature after those parameters were replaced.
    pub concrete_signature: String,
}

/// A lowered target, plus the instantiation when the target was generic.
#[derive(Debug)]
pub struct Instantiated {
    /// Signature and body passed to the ordinary pipeline.
    pub implementation: ParsedImplementation,
    /// Present only when the target declared type parameters.
    pub instantiation: Option<Instantiation>,
}

/// Lower `target`, instantiating type parameters from `tests` when it has any.
///
/// # Errors
///
/// Returns the same failures as [`parse_implementation`] for a
/// non-generic target. A generic target is [`FrontendError::Unsupported`]
/// when a parameter cannot be instantiated, the calls disagree, or the
/// concrete types fall outside the signature allowlist. A declaration
/// the target or a test literal references fails with that declaration's
/// own reason.
pub fn parse_instantiated(
    implementation: &str,
    tests: &str,
    target: &str,
) -> Result<Instantiated, FrontendError> {
    instantiate_free(implementation, tests, target, None)
}

/// Like [`parse_instantiated`], resolving declarations across the crate at `project_root`.
///
/// `module_file` is the source file that defines `target`. Names introduced
/// by `use`, including `pub use` chains, are visible. A name removed by
/// `#[cfg]`, or hidden behind a predicate this tool cannot evaluate, fails
/// because the name is indeterminate. File mode stays on [`parse_instantiated`].
///
/// # Errors
///
/// Returns the same failures as [`parse_instantiated`]. A module that matches
/// both `name.rs` and `name/mod.rs` fails instead of choosing a file.
pub fn parse_instantiated_project(
    implementation: &str,
    tests: &str,
    target: &str,
    project_root: &Path,
    module_file: &Path,
) -> Result<Instantiated, FrontendError> {
    instantiate_free(
        implementation,
        tests,
        target,
        Some(ProjectDecls {
            root: project_root,
            module_file,
        }),
    )
}

fn instantiate_free(
    implementation: &str,
    tests: &str,
    target: &str,
    project: Option<ProjectDecls<'_>>,
) -> Result<Instantiated, FrontendError> {
    let file = parse_file(implementation)?;
    let mut decls = DeclEnv::from_file(&file);
    decls.attach_project(project);
    let function = find_target(&file, target)?;
    let original = match lower_function_with(function, &file, &mut decls) {
        Ok(parsed) => {
            // Test literals can name a declaration the function never uses.
            decls.demand_tests(tests, implementation)?;
            return Ok(Instantiated {
                implementation: parsed,
                instantiation: None,
            });
        }
        Err(error) => error,
    };
    // The old eager tables aborted this retry and kept the first error.
    // A declaration the function itself references is that failure:
    // `original` is already its reason.
    lower_with_generics(function, &file, &mut decls, tests, implementation, original)
}

/// The crate a project-mode declaration lookup reads.
struct ProjectDecls<'a> {
    root: &'a Path,
    module_file: &'a Path,
}

/// Lower `target` as an associated function of an inherent impl, instantiating type parameters from `tests` when the function or its impl declares any.
///
/// The function has no receiver. Its impl is not a trait impl and names its self type with a single path segment. An impl with type or lifetime parameters is instantiated from `tests` first. `Self` in the signature and the body is read as that self type. `type_filter` chooses the self type when several types define `target`.
///
/// A function-level type parameter uses the same instantiation as [`parse_instantiated`]. An impl-level parameter the tests do not determine fails with that reason.
///
/// # Errors
///
/// Returns the same failures as [`parse_instantiated`] for the lowered function. Also fails when no such function matches, when several types match and `type_filter` does not choose one, or when the signature names `Self` and the self type is not a struct or enum declared in the same file.
pub fn parse_instantiated_assoc(
    implementation: &str,
    tests: &str,
    target: &str,
    type_filter: Option<&str>,
) -> Result<Instantiated, FrontendError> {
    instantiate_assoc(implementation, tests, target, type_filter, None)
}

/// Like [`parse_instantiated_assoc`], resolving declarations across the crate at `project_root`.
///
/// `module_file` is the source file that defines the impl. See
/// [`parse_instantiated_project`] for what project mode resolves.
///
/// # Errors
///
/// Returns the same failures as [`parse_instantiated_assoc`].
pub fn parse_instantiated_assoc_project(
    implementation: &str,
    tests: &str,
    target: &str,
    type_filter: Option<&str>,
    project_root: &Path,
    module_file: &Path,
) -> Result<Instantiated, FrontendError> {
    instantiate_assoc(
        implementation,
        tests,
        target,
        type_filter,
        Some(ProjectDecls {
            root: project_root,
            module_file,
        }),
    )
}

fn instantiate_assoc(
    implementation: &str,
    tests: &str,
    target: &str,
    type_filter: Option<&str>,
    project: Option<ProjectDecls<'_>>,
) -> Result<Instantiated, FrontendError> {
    let parsed = parse_file(implementation)?;
    let type_name = one_assoc_type(&parsed, target, type_filter)?;
    let file = specialize_named_type(&parsed, &type_name, tests)?;
    let mut decls = DeclEnv::from_file(&file);
    decls.attach_project(project);
    let function = select_associated(&file, target, Some(&type_name))?;
    let lowered = match lower_function_with(&function, &file, &mut decls) {
        Ok(parsed) => {
            decls.demand_tests(tests, implementation)?;
            return Ok(Instantiated {
                implementation: parsed,
                instantiation: None,
            });
        }
        Err(error) => error,
    };
    // Same retry rule as [`parse_instantiated`]: a declaration the
    // function itself references keeps the first error.
    lower_with_generics(&function, &file, &mut decls, tests, implementation, lowered)
}

/// Self-type names, in source order, of inherent impls that define `target` as an associated function with no receiver.
///
/// Trait impls are omitted. An impl with type or lifetime parameters is included; those parameters are decided from the tests when the function is lowered. An impl with only const parameters, only a where clause, or a self type that is not one path segment is omitted. A source that does not parse yields an empty list.
#[must_use]
pub fn associated_types(source: &str, target: &str) -> Vec<String> {
    let Ok(file) = parse_file(source) else {
        return Vec::new();
    };
    let mut names = Vec::new();
    for (type_name, _) in assoc_refs(&file, target) {
        let name = type_name.to_string();
        if !names.iter().any(|seen: &String| same_name(seen, &name)) {
            names.push(name);
        }
    }
    names
}

/// Lower `target` as an `&self` method, with `self` as the leading argument.
///
/// The impl is not a trait impl. An impl with type or lifetime parameters is
/// instantiated from `tests` first. The self type is a struct or enum
/// declared in the same file, and it is not a state type (a struct with a
/// `HashMap` or `BTreeMap` field stays on the state route). `self` keeps
/// that name, so `self.field` and `match self` are read as uses of the new
/// argument. `type_filter` chooses the self type when several types define
/// `target`.
///
/// # Errors
///
/// Returns the same failures as [`parse_instantiated`] for the lowered
/// function. Also fails when no such method matches, or when several types
/// match and `type_filter` does not choose one.
pub fn parse_instantiated_method(
    implementation: &str,
    tests: &str,
    target: &str,
    type_filter: Option<&str>,
) -> Result<Instantiated, FrontendError> {
    instantiate_method(implementation, tests, target, type_filter, None)
}

/// Like [`parse_instantiated_method`], resolving declarations across the crate at `project_root`.
///
/// `module_file` is the source file that defines the impl. See
/// [`parse_instantiated_project`] for what project mode resolves.
///
/// # Errors
///
/// Returns the same failures as [`parse_instantiated_method`].
pub fn parse_instantiated_method_project(
    implementation: &str,
    tests: &str,
    target: &str,
    type_filter: Option<&str>,
    project_root: &Path,
    module_file: &Path,
) -> Result<Instantiated, FrontendError> {
    instantiate_method(
        implementation,
        tests,
        target,
        type_filter,
        Some(ProjectDecls {
            root: project_root,
            module_file,
        }),
    )
}

fn instantiate_method(
    implementation: &str,
    tests: &str,
    target: &str,
    type_filter: Option<&str>,
    project: Option<ProjectDecls<'_>>,
) -> Result<Instantiated, FrontendError> {
    let parsed = parse_file(implementation)?;
    let type_name = one_method_type(&parsed, target, type_filter)?;
    let file = specialize_named_type(&parsed, &type_name, tests)?;
    let mut decls = DeclEnv::from_file(&file);
    decls.attach_project(project);
    let function = select_method(&file, target, Some(&type_name))?;
    let lowered = match lower_function_with(&function, &file, &mut decls) {
        Ok(parsed) => {
            decls.demand_tests(tests, implementation)?;
            return Ok(Instantiated {
                implementation: parsed,
                instantiation: None,
            });
        }
        Err(error) => error,
    };
    lower_with_generics(&function, &file, &mut decls, tests, implementation, lowered)
}

/// Self-type names, in source order, of inherent `&self` methods named `target`.
///
/// A map-field struct is omitted so the state route keeps it. Trait impls are omitted. An impl with type or lifetime parameters is included when its self type is a struct or enum in the same file. An impl with only const parameters, only a where clause, or a self type outside the file is omitted. A source that does not parse yields an empty list.
#[must_use]
pub fn method_types(source: &str, target: &str) -> Vec<String> {
    let Ok(file) = parse_file(source) else {
        return Vec::new();
    };
    let mut names = Vec::new();
    for (type_name, _) in method_refs(&file, target) {
        let name = type_name.to_string();
        if !names.iter().any(|seen: &String| same_name(seen, &name)) {
            names.push(name);
        }
    }
    names
}

/// Why `target` is a receiver method this diagnosis does not read.
///
/// `Some` when an inherent impl on a same-file struct or enum defines
/// `target` with `&mut self` or `self` by value, and no eligible `&self`
/// method of that name is selected by `type_filter`. Map-field structs are
/// omitted. A struct with no fields says so: it is not a state type, which
/// is the route that would have read `&mut self`. `None` when the source
/// does not parse or no such method exists.
#[must_use]
pub fn receiver_out_of_scope(
    source: &str,
    target: &str,
    type_filter: Option<&str>,
) -> Option<String> {
    let file = parse_file(source).ok()?;
    if method_refs(&file, target)
        .into_iter()
        .any(|(type_name, _)| {
            type_filter.is_none_or(|wanted| same_name(&type_name.to_string(), wanted))
        })
    {
        return None;
    }
    let mut fieldless = Vec::new();
    let mut mutable = Vec::new();
    let mut by_value = Vec::new();
    for (type_name, form) in out_of_scope_receivers(&file, target, type_filter) {
        let name = type_name.to_string();
        if is_fieldless_struct(&file, type_name) {
            if !fieldless.iter().any(|seen: &String| same_name(seen, &name)) {
                fieldless.push(name);
            }
            continue;
        }
        let names = match form {
            ReceiverForm::Mut => &mut mutable,
            ReceiverForm::Value => &mut by_value,
            ReceiverForm::Shared | ReceiverForm::None => continue,
        };
        if !names.iter().any(|seen: &String| same_name(seen, &name)) {
            names.push(name);
        }
    }
    let mut parts = Vec::new();
    if !fieldless.is_empty() {
        parts.push(fieldless_reason(&fieldless));
    }
    if !mutable.is_empty() {
        parts.push(boundary_reason("&mut self", "&mut self", target, &mutable));
    }
    if !by_value.is_empty() {
        parts.push(boundary_reason(
            "by-value self",
            "self by value",
            target,
            &by_value,
        ));
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join(" "))
    }
}

fn fieldless_reason(types: &[String]) -> String {
    match types {
        [only] => format!("a type with no fields is not a state type; `{only}` has no fields"),
        _ => format!(
            "a type with no fields is not a state type ({})",
            types
                .iter()
                .map(|name| format!("`{name}`"))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

/// A unit struct, an empty struct, or an empty tuple struct.
fn is_fieldless_struct(file: &syn::File, name: &syn::Ident) -> bool {
    file.items.iter().any(|item| {
        let Item::Struct(declaration) = item else {
            return false;
        };
        if declaration.ident != *name {
            return false;
        }
        match &declaration.fields {
            Fields::Unit => true,
            Fields::Named(fields) => fields.named.is_empty(),
            Fields::Unnamed(fields) => fields.unnamed.is_empty(),
        }
    })
}

fn boundary_reason(kind: &str, takes: &str, target: &str, types: &[String]) -> String {
    let who = match types {
        [only] => format!("{only}::{target}"),
        _ => target.to_owned(),
    };
    let on = if types.len() > 1 {
        format!(" on {}", types.join(", "))
    } else {
        String::new()
    };
    format!("`{kind}` methods are outside this diagnosis; `{who}` takes `{takes}`{on}")
}

fn find_target<'a>(file: &'a syn::File, target: &str) -> Result<&'a ItemFn, FrontendError> {
    let functions = file_functions(file)?;
    let mut matches = functions
        .into_iter()
        .filter(|function| same_name(&function.sig.ident.to_string(), target));
    let (Some(function), None) = (matches.next(), matches.next()) else {
        return Err(unsupported(format!(
            "expected exactly one definition of `{target}`"
        )));
    };
    Ok(function)
}

fn lower_function_with(
    function: &ItemFn,
    file: &syn::File,
    decls: &mut DeclEnv<'_>,
) -> Result<ParsedImplementation, FrontendError> {
    // A same-file or same-crate helper is substituted before the body is
    // read, so comparison cuts come from the expanded expression. A body
    // with no call is not cloned and does not open the crate map.
    // Inlining runs before path rewrite: the call is resolved from the
    // path the programmer wrote, and a type path inside the helper is
    // rewritten afterwards.
    if crate::inline::contains_call(function) {
        let mut owned = function.clone();
        crate::inline::apply(
            &mut owned,
            file,
            decls.index.as_ref(),
            decls.module_file.as_deref(),
        );
        return lower_resolved(&owned, decls);
    }
    lower_resolved(function, decls)
}

/// Rewrites project paths, demands the declarations they name, and lowers.
fn lower_resolved(
    function: &ItemFn,
    decls: &mut DeclEnv<'_>,
) -> Result<ParsedImplementation, FrontendError> {
    // Referenced declarations are lowered before the generic-function
    // check, as the old file-wide tables were. A declaration the target
    // uses then fails with its own reason.
    //
    // Project mode rewrites `crate::Tok::Word` to the enum's own name
    // before that demand. A path of one segment stays put: the demand
    // pulls it, and a function that only names vocabulary types never
    // opens the module tree.
    if decls.index.is_some() && function_needs_rewrite(function) {
        let mut owned = function.clone();
        rewrite_paths(&mut owned, decls)?;
        decls.demand_function(&owned)?;
        return lower_prepared(&owned, decls);
    }
    decls.demand_function(function)?;
    lower_prepared(function, decls)
}

fn lower_prepared(
    function: &ItemFn,
    decls: &mut DeclEnv<'_>,
) -> Result<ParsedImplementation, FrontendError> {
    // Integer domains come from the body's precondition guards: the
    // guards are read first, and the domains they determine are what
    // the signature is built with. There is no other source.
    let (guards, _) = split_guards(function)?;
    let mut bool_atoms: Vec<TaggedAtom> = Vec::new();
    let mut guard_domains: Vec<(String, i128, i128)> = Vec::new();
    if !guards.is_empty() {
        let int_params = int_params_of(function);
        let outcome = analyze_guards(&guards, &int_params)?;
        bool_atoms = outcome.bool_atoms;
        guard_domains = outcome.domains;
    }
    let (mut signature, body_literals) = lower_signature(function, decls, &guard_domains)?;
    let valued = !signature.return_ty().is_bool();
    let mut panic_atoms = Vec::new();
    let mut precondition_atoms = Vec::new();
    for atom in bool_atoms {
        // A partial `assert!` on a valued return is a panic cell.
        // `debug_assert!` stays a precondition: it does not panic in
        // release, and a closed `contains` range is a stated domain,
        // not an atom, for either macro.
        if valued && !atom.debug {
            panic_atoms.push(atom.expr);
        } else {
            precondition_atoms.push(atom.expr);
        }
    }
    if let Some((first, rest)) = precondition_atoms.split_first() {
        let lower = |atom: &RustExpr| {
            parse_condition(atom, &signature, true).map_err(|error| match error {
                FrontendError::Unsupported(reason) => {
                    unsupported(format!("could not read the precondition guard: {reason}"))
                }
                FrontendError::Parse(_) => error,
            })
        };
        let mut precondition = lower(first)?;
        for atom in rest {
            let lowered = lower(atom)?;
            precondition = Expr::And(Box::new(precondition), Box::new(lowered));
        }
        signature.precondition = Some(precondition);
    }
    let mut body = if signature.return_ty().is_bool() {
        lower_body(function, &signature).map(Body::Bool)
    } else {
        wrap_panic_asserts(
            lower_value_body(function, &signature),
            &panic_atoms,
            &signature,
        )
        .map(Body::Valued)
    };
    if let Ok(Body::Bool(expr)) = &body {
        match relation_key(expr, signature.precondition.as_ref()) {
            Ok(Some(key)) => signature.absorbed.push(key),
            Ok(None) => {}
            Err(error) => body = Err(error),
        }
    }
    Ok(ParsedImplementation {
        signature,
        body,
        body_literals,
    })
}

/// Retries a function the first lowering rejected, once referenced declarations are known.
///
/// A declaration the function names keeps that declaration's error. Otherwise
/// type parameters are instantiated, a where clause with no parameters is
/// dropped, and lifetime parameters whose every use annotates a borrow of a
/// vocabulary type are erased and read as the borrowed value.
fn lower_with_generics(
    function: &ItemFn,
    file: &syn::File,
    decls: &mut DeclEnv<'_>,
    tests: &str,
    implementation: &str,
    original: FrontendError,
) -> Result<Instantiated, FrontendError> {
    if decls.demand_function(function).is_err() {
        return Err(original);
    }
    decls.demand_tests(tests, implementation)?;
    let mut function = function.clone();
    let erased = try_erase_borrow_lifetimes(&mut function, decls)?;
    match classify_generics(&function.sig) {
        GenericsClass::Plain => {
            if !erased {
                return Err(original);
            }
            Ok(Instantiated {
                implementation: lower_function_with(&function, file, decls)?,
                instantiation: None,
            })
        }
        GenericsClass::Rejected(error) => Err(error),
        GenericsClass::WhereOnly => {
            function.sig.generics = syn::Generics::default();
            Ok(Instantiated {
                implementation: lower_function_with(&function, file, decls)?,
                instantiation: None,
            })
        }
        GenericsClass::Params(names) => {
            instantiate(&function, file, tests, implementation, &names, decls)
        }
    }
}

/// Drops lifetime parameters that only annotate borrows of vocabulary types.
///
/// `Ok(false)` when the signature declares no lifetime parameter.
/// `Ok(true)` when those parameters were removed and the borrows rewritten:
/// an argument `&'a T` or `&'a mut T` becomes `&T` (and `&'a str` stays a
/// string), and a returned `&'a T` other than `str` becomes `T`.
///
/// # Errors
///
/// A lifetime used as anything other than such a borrow, a lifetime bound on
/// the parameter, or a where clause that mentions a lifetime, keeps the
/// reason for that boundary.
fn try_erase_borrow_lifetimes(
    function: &mut ItemFn,
    decls: &DeclEnv<'_>,
) -> Result<bool, FrontendError> {
    let names = lifetime_parameter_names(&function.sig)?;
    if names.is_empty() {
        return Ok(false);
    }
    let mut uses = LifetimeUses {
        names: &names,
        decls,
        path_name: None,
        error: None,
    };
    for input in &function.sig.inputs {
        uses.visit_fn_arg(input);
    }
    uses.visit_return_type(&function.sig.output);
    uses.visit_block(&function.block);
    if let Some(error) = uses.error {
        return Err(error);
    }
    if function
        .sig
        .generics
        .where_clause
        .as_ref()
        .is_some_and(where_mentions_lifetime)
    {
        return Err(unsupported(
            "where clauses that mention lifetimes are unsupported",
        ));
    }
    erase_lifetime_parameters(function, &names);
    Ok(true)
}

/// Lifetime parameter names, in declaration order.
///
/// A bound on the parameter is not a borrow annotation.
fn lifetime_parameter_names(signature: &syn::Signature) -> Result<Vec<String>, FrontendError> {
    let mut names = Vec::new();
    for param in &signature.generics.params {
        let GenericParam::Lifetime(lifetime) = param else {
            continue;
        };
        if !lifetime.bounds.is_empty() || !lifetime.attrs.is_empty() {
            return Err(unsupported("lifetime parameters are unsupported"));
        }
        names.push(lifetime.lifetime.ident.to_string());
    }
    Ok(names)
}

/// Uses of the function's lifetime parameters outside a vocabulary borrow.
struct LifetimeUses<'a, 'src> {
    names: &'a [String],
    decls: &'a DeclEnv<'src>,
    /// Path segment currently being visited, for a lifetime argument.
    path_name: Option<String>,
    error: Option<FrontendError>,
}

impl LifetimeUses<'_, '_> {
    fn owns(&self, lifetime: &syn::Lifetime) -> bool {
        self.names
            .iter()
            .any(|name| name == &lifetime.ident.to_string())
    }

    fn argument_reason(&self) -> FrontendError {
        if let Some(name) = &self.path_name
            && self.decls.declaration_has_lifetime(name)
        {
            return unsupported(format!(
                "a declared type with a lifetime parameter is outside this diagnosis; `{name}` has a lifetime parameter"
            ));
        }
        unsupported("lifetime parameters are unsupported")
    }
}

impl<'ast> Visit<'ast> for LifetimeUses<'_, '_> {
    fn visit_type(&mut self, ty: &'ast Type) {
        if self.error.is_some() {
            return;
        }
        let ty = peel_type(ty);
        if let Type::Reference(reference) = ty {
            if let Some(lifetime) = &reference.lifetime
                && self.owns(lifetime)
                && !is_borrowed_value(&reference.elem, self.decls)
            {
                self.error = Some(unsupported("lifetime parameters are unsupported"));
                return;
            }
            self.visit_type(&reference.elem);
            return;
        }
        syn::visit::visit_type(self, ty);
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        if self.error.is_some() {
            return;
        }
        let previous = self.path_name.clone();
        self.path_name = path
            .segments
            .last()
            .map(|segment| segment.ident.to_string());
        syn::visit::visit_path(self, path);
        self.path_name = previous;
    }

    fn visit_generic_argument(&mut self, argument: &'ast GenericArgument) {
        if self.error.is_some() {
            return;
        }
        if let GenericArgument::Lifetime(lifetime) = argument
            && self.owns(lifetime)
        {
            self.error = Some(self.argument_reason());
            return;
        }
        syn::visit::visit_generic_argument(self, argument);
    }

    fn visit_lifetime(&mut self, lifetime: &'ast syn::Lifetime) {
        if self.error.is_some() {
            return;
        }
        if self.owns(lifetime) {
            self.error = Some(unsupported("lifetime parameters are unsupported"));
        }
    }

    fn visit_label(&mut self, _label: &'ast syn::Label) {}
}

/// `str`, a scalar, `String`, or a same-file enum or struct that does not itself carry a lifetime.
fn is_borrowed_value(ty: &Type, decls: &DeclEnv<'_>) -> bool {
    let ty = peel_type(ty);
    if is_str_path(ty) || is_bool(ty) || is_string_type(ty) {
        return true;
    }
    if matches!(
        ty,
        Type::Reference(_)
            | Type::Slice(_)
            | Type::Array(_)
            | Type::Tuple(_)
            | Type::Ptr(_)
            | Type::BareFn(_)
            | Type::TraitObject(_)
    ) {
        return false;
    }
    let Some(name) = plain_type_ident(ty) else {
        return false;
    };
    if name == "char" || integer_type_bounds(&name).is_some() {
        return true;
    }
    decls.names_a_decl(&name) && !decls.declaration_has_lifetime(&name)
}

fn is_str_path(ty: &Type) -> bool {
    matches!(peel_type(ty), Type::Path(path) if path.qself.is_none() && path.path.is_ident("str"))
}

/// Removes the lifetime parameters and rewrites the borrows they annotated.
fn erase_lifetime_parameters(function: &mut ItemFn, names: &[String]) {
    let mut kept = Punctuated::new();
    for param in function.sig.generics.params.iter().cloned() {
        if !matches!(param, GenericParam::Lifetime(_)) {
            kept.push(param);
        }
    }
    function.sig.generics.params = kept;
    if function.sig.generics.params.is_empty() {
        function.sig.generics.lt_token = None;
        function.sig.generics.gt_token = None;
    }
    for input in &mut function.sig.inputs {
        let FnArg::Typed(typed) = input else {
            continue;
        };
        erase_reference_lifetime(&mut typed.ty, names, false);
    }
    if let ReturnType::Type(_, ty) = &mut function.sig.output {
        erase_reference_lifetime(ty, names, true);
    }
}

fn lifetime_is_parameter(lifetime: &syn::Lifetime, names: &[String]) -> bool {
    names.iter().any(|name| name == &lifetime.ident.to_string())
}

/// An argument borrow keeps the shared reference. A returned borrow of
/// anything other than `str` becomes the borrowed type itself.
fn erase_reference_lifetime(ty: &mut Type, names: &[String], return_position: bool) {
    let collapse = match &*ty {
        Type::Reference(reference) => {
            reference
                .lifetime
                .as_ref()
                .is_some_and(|lifetime| lifetime_is_parameter(lifetime, names))
                && return_position
                && !is_str_path(&reference.elem)
        }
        _ => false,
    };
    if collapse {
        let Some(inner) = reference_elem(ty) else {
            return;
        };
        let mut inner = inner;
        erase_reference_lifetime(&mut inner, names, true);
        *ty = inner;
        return;
    }
    match ty {
        Type::Paren(inner) => erase_reference_lifetime(&mut inner.elem, names, return_position),
        Type::Group(group) => erase_reference_lifetime(&mut group.elem, names, return_position),
        Type::Reference(reference) => {
            if reference
                .lifetime
                .as_ref()
                .is_some_and(|lifetime| lifetime_is_parameter(lifetime, names))
            {
                reference.lifetime = None;
                reference.mutability = None;
            }
            erase_reference_lifetime(reference.elem.as_mut(), names, return_position);
        }
        Type::Tuple(tuple) => {
            for element in &mut tuple.elems {
                erase_reference_lifetime(element, names, return_position);
            }
        }
        Type::Slice(slice) => {
            erase_reference_lifetime(&mut slice.elem, names, return_position);
        }
        Type::Array(array) => {
            erase_reference_lifetime(&mut array.elem, names, return_position);
        }
        Type::Path(path) => erase_path_lifetimes(&mut path.path, names, return_position),
        _ => {}
    }
}

fn reference_elem(ty: &Type) -> Option<Type> {
    let Type::Reference(reference) = ty else {
        return None;
    };
    Some(reference.elem.as_ref().clone())
}

fn erase_path_lifetimes(path: &mut syn::Path, names: &[String], return_position: bool) {
    for segment in &mut path.segments {
        let PathArguments::AngleBracketed(arguments) = &mut segment.arguments else {
            continue;
        };
        for argument in &mut arguments.args {
            if let GenericArgument::Type(ty) = argument {
                erase_reference_lifetime(ty, names, return_position);
            }
        }
    }
}

/// What `parse_instantiated` should do with a signature `parse_implementation` rejected.
enum GenericsClass {
    /// No generic syntax. The original error stands.
    Plain,
    /// Lifetime parameters, const generics, qualifiers, or a lifetime in a where clause.
    Rejected(FrontendError),
    /// A where clause and nothing else. Drop it and lower the function as written.
    WhereOnly,
    /// Type-parameter names in declaration order. Bounds are ignored.
    Params(Vec<String>),
}

fn classify_generics(signature: &syn::Signature) -> GenericsClass {
    let generics = &signature.generics;
    let has_generic_syntax = !generics.params.is_empty()
        || generics.where_clause.is_some()
        || generics.lt_token.is_some();
    if !has_generic_syntax {
        return GenericsClass::Plain;
    }
    if signature.constness.is_some()
        || signature.asyncness.is_some()
        || signature.unsafety.is_some()
        || signature.abi.is_some()
        || signature.variadic.is_some()
    {
        return GenericsClass::Rejected(unsupported(
            "expected a plain function without qualifiers or generics",
        ));
    }
    let mut names = Vec::new();
    for param in &generics.params {
        match param {
            GenericParam::Lifetime(_) => {
                return GenericsClass::Rejected(unsupported("lifetime parameters are unsupported"));
            }
            GenericParam::Const(_) => {
                return GenericsClass::Rejected(unsupported("const generics are unsupported"));
            }
            GenericParam::Type(param) => names.push(param.ident.to_string()),
        }
    }
    if generics
        .where_clause
        .as_ref()
        .is_some_and(where_mentions_lifetime)
    {
        return GenericsClass::Rejected(unsupported(
            "where clauses that mention lifetimes are unsupported",
        ));
    }
    if names.is_empty() {
        GenericsClass::WhereOnly
    } else {
        GenericsClass::Params(names)
    }
}

fn where_mentions_lifetime(clause: &syn::WhereClause) -> bool {
    clause.predicates.iter().any(|predicate| match predicate {
        WherePredicate::Lifetime(_) => true,
        WherePredicate::Type(predicate) => {
            predicate.lifetimes.is_some() || predicate.bounds.iter().any(bound_mentions_lifetime)
        }
        _ => false,
    })
}

fn bound_mentions_lifetime(bound: &TypeParamBound) -> bool {
    match bound {
        TypeParamBound::Lifetime(_) => true,
        TypeParamBound::Trait(trait_bound) => {
            trait_bound.lifetimes.is_some() || path_mentions_lifetime(&trait_bound.path)
        }
        _ => false,
    }
}

fn path_mentions_lifetime(path: &syn::Path) -> bool {
    path.segments
        .iter()
        .any(|segment| match &segment.arguments {
            PathArguments::AngleBracketed(args) => {
                args.args.iter().any(generic_arg_mentions_lifetime)
            }
            PathArguments::Parenthesized(args) => {
                args.inputs.iter().any(type_mentions_lifetime)
                    || match &args.output {
                        ReturnType::Type(_, ty) => type_mentions_lifetime(ty),
                        ReturnType::Default => false,
                    }
            }
            PathArguments::None => false,
        })
}

fn generic_arg_mentions_lifetime(arg: &GenericArgument) -> bool {
    match arg {
        GenericArgument::Lifetime(_) => true,
        GenericArgument::Type(ty) => type_mentions_lifetime(ty),
        GenericArgument::Constraint(constraint) => {
            constraint.bounds.iter().any(bound_mentions_lifetime)
        }
        _ => false,
    }
}

fn type_mentions_lifetime(ty: &Type) -> bool {
    match ty {
        Type::Reference(reference) => {
            reference.lifetime.is_some() || type_mentions_lifetime(&reference.elem)
        }
        Type::Path(path) => path_mentions_lifetime(&path.path),
        Type::Paren(inner) => type_mentions_lifetime(&inner.elem),
        Type::Tuple(tuple) => tuple.elems.iter().any(type_mentions_lifetime),
        Type::Slice(slice) => type_mentions_lifetime(&slice.elem),
        _ => false,
    }
}

fn instantiate(
    function: &ItemFn,
    file: &syn::File,
    tests: &str,
    implementation: &str,
    names: &[String],
    decls: &mut DeclEnv<'_>,
) -> Result<Instantiated, FrontendError> {
    let open_params = open_parameters(function, names);
    let target_name = function.sig.ident.to_string();
    let found = {
        let mut infer = Infer {
            target: &target_name,
            names,
            open_params: &open_params,
            env: decls,
            evidence: vec![Vec::new(); names.len()],
        };
        infer.scan(tests, Scan::Tests)?;
        infer.scan(implementation, Scan::Embedded)?;
        infer.evidence
    };
    let mut substitution = HashMap::new();
    for (name, evidence) in names.iter().zip(&found) {
        substitution.insert(
            name.clone(),
            parse_canonical(&resolve_param(name, evidence)?)?,
        );
    }
    let generic_signature = render_signature(&function.sig);
    let mut concrete = function.clone();
    apply_substitution(&mut concrete, &substitution);
    // The concrete type can name a struct the generic signature never
    // mentioned. Lower it first, so an expansion error keeps the field
    // wording instead of the allowlist wrapper.
    for ty in substitution.values() {
        for name in names_in_type(ty) {
            decls.demand_name(&name)?;
        }
    }
    let struct_argument = substitution
        .values()
        .any(|ty| names_known_struct(ty, decls));
    let parsed = lower_function_with(&concrete, file, decls).map_err(|error| match error {
        FrontendError::Unsupported(reason) if struct_argument => unsupported(reason),
        FrontendError::Unsupported(reason) => unsupported(format!(
            "instantiated type is outside the supported subset: {reason}"
        )),
        parse @ FrontendError::Parse(_) => parse,
    })?;
    let concrete_signature = parsed.signature.rust_source();
    Ok(Instantiated {
        implementation: parsed,
        instantiation: Some(Instantiation {
            generic_signature,
            concrete_signature,
        }),
    })
}

fn parse_canonical(name: &str) -> Result<Type, FrontendError> {
    syn::parse_str(name)
        .map_err(|_| unsupported(format!("instantiated type `{name}` could not be parsed")))
}

/// A type in the signature before type parameters are replaced.
#[derive(Clone)]
enum OpenTy {
    /// This position is a type parameter.
    Param(String),
    /// `Option<inner>`.
    Option(Box<OpenTy>),
    /// A struct (or other named type) applied to type arguments, one of which still contains a type parameter.
    Apply {
        /// The type constructor's name (`Wrap`, `Result`).
        name: String,
        /// Type arguments in source order.
        args: Vec<OpenTy>,
    },
    /// No type parameter here.
    Concrete,
    /// A type parameter under a constructor the argument shapes do not open (`Vec<T>` with a lifetime argument, for example).
    Opaque,
}

fn open_parameters(function: &ItemFn, names: &[String]) -> Vec<OpenTy> {
    function
        .sig
        .inputs
        .iter()
        .map(|arg| match arg {
            FnArg::Typed(arg) => open_ty(&arg.ty, names),
            FnArg::Receiver(_) => OpenTy::Concrete,
        })
        .collect()
}

fn open_ty(ty: &Type, names: &[String]) -> OpenTy {
    match ty {
        Type::Paren(inner) => open_ty(&inner.elem, names),
        Type::Group(group) => open_ty(&group.elem, names),
        Type::Path(path) => open_path(path, names),
        _ => {
            if type_contains_param(ty, names) {
                OpenTy::Opaque
            } else {
                OpenTy::Concrete
            }
        }
    }
}

fn open_path(path: &syn::TypePath, names: &[String]) -> OpenTy {
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return if path_contains_param(&path.path, names) {
            OpenTy::Opaque
        } else {
            OpenTy::Concrete
        };
    }
    let Some(segment) = path.path.segments.last() else {
        return OpenTy::Concrete;
    };
    let name = segment.ident.to_string();
    if names.iter().any(|param| param == &name) && matches!(segment.arguments, PathArguments::None)
    {
        return OpenTy::Param(name);
    }
    if segment.ident == "Option"
        && let PathArguments::AngleBracketed(args) = &segment.arguments
        && args.args.len() == 1
        && let Some(GenericArgument::Type(inner)) = args.args.first()
    {
        return OpenTy::Option(Box::new(open_ty(inner, names)));
    }
    if let PathArguments::AngleBracketed(args) = &segment.arguments {
        return open_application(&name, args, names);
    }
    if path_contains_param(&path.path, names) {
        OpenTy::Opaque
    } else {
        OpenTy::Concrete
    }
}

/// A generic application other than `Option`.
fn open_application(
    name: &str,
    args: &syn::AngleBracketedGenericArguments,
    names: &[String],
) -> OpenTy {
    let mut opened = Vec::new();
    for arg in &args.args {
        match arg {
            GenericArgument::Type(ty) => opened.push(open_ty(ty, names)),
            _ => return OpenTy::Opaque,
        }
    }
    if opened.iter().all(|ty| matches!(ty, OpenTy::Concrete)) {
        OpenTy::Concrete
    } else {
        OpenTy::Apply {
            name: name.to_owned(),
            args: opened,
        }
    }
}

/// Opens a struct field type, replacing the struct's own type parameters with the arguments of this application.
fn open_in_struct(ty: &Type, params: &[String], args: &[OpenTy], fn_names: &[String]) -> OpenTy {
    let ty = peel_type(ty);
    if let Some(ident) = plain_type_ident(ty)
        && let Some(index) = params.iter().position(|param| param == &ident)
    {
        return args.get(index).cloned().unwrap_or(OpenTy::Opaque);
    }
    match ty {
        Type::Path(path) => open_path_in_struct(path, params, args, fn_names),
        _ => open_ty(ty, fn_names),
    }
}

fn open_path_in_struct(
    path: &syn::TypePath,
    params: &[String],
    args: &[OpenTy],
    fn_names: &[String],
) -> OpenTy {
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return OpenTy::Opaque;
    }
    let Some(segment) = path.path.segments.last() else {
        return OpenTy::Concrete;
    };
    let name = segment.ident.to_string();
    if matches!(segment.arguments, PathArguments::None)
        && let Some(index) = params.iter().position(|param| param == &name)
    {
        return args.get(index).cloned().unwrap_or(OpenTy::Opaque);
    }
    if fn_names.iter().any(|param| param == &name)
        && matches!(segment.arguments, PathArguments::None)
    {
        return OpenTy::Param(name);
    }
    if segment.ident == "Option"
        && let PathArguments::AngleBracketed(generic) = &segment.arguments
        && generic.args.len() == 1
        && let Some(GenericArgument::Type(inner)) = generic.args.first()
    {
        return OpenTy::Option(Box::new(open_in_struct(inner, params, args, fn_names)));
    }
    if let PathArguments::AngleBracketed(generic) = &segment.arguments {
        let mut opened = Vec::new();
        for arg in &generic.args {
            match arg {
                GenericArgument::Type(ty) => {
                    opened.push(open_in_struct(ty, params, args, fn_names));
                }
                _ => return OpenTy::Opaque,
            }
        }
        if opened.iter().all(|ty| matches!(ty, OpenTy::Concrete)) {
            OpenTy::Concrete
        } else {
            OpenTy::Apply { name, args: opened }
        }
    } else if path_contains_param(&path.path, fn_names) {
        OpenTy::Opaque
    } else {
        OpenTy::Concrete
    }
}

fn path_contains_param(path: &syn::Path, names: &[String]) -> bool {
    path.segments.iter().any(|segment| {
        names.iter().any(|name| segment.ident == name)
            || match &segment.arguments {
                PathArguments::AngleBracketed(args) => args.args.iter().any(|arg| match arg {
                    GenericArgument::Type(ty) => type_contains_param(ty, names),
                    _ => false,
                }),
                PathArguments::Parenthesized(args) => {
                    args.inputs.iter().any(|ty| type_contains_param(ty, names))
                        || match &args.output {
                            ReturnType::Type(_, ty) => type_contains_param(ty, names),
                            ReturnType::Default => false,
                        }
                }
                PathArguments::None => false,
            }
    })
}

fn type_contains_param(ty: &Type, names: &[String]) -> bool {
    struct Find<'a> {
        names: &'a [String],
        found: bool,
    }
    impl<'ast> Visit<'ast> for Find<'_> {
        fn visit_type_path(&mut self, path: &'ast syn::TypePath) {
            if path.qself.is_none()
                && let Some(ident) = path.path.get_ident()
                && self.names.iter().any(|name| ident == name)
            {
                self.found = true;
            }
            syn::visit::visit_type_path(self, path);
        }
    }
    let mut find = Find {
        names,
        found: false,
    };
    find.visit_type(ty);
    find.found
}

/// One piece of evidence that a call gave for one type parameter.
#[derive(Clone)]
enum Evidence {
    /// A type written out, such as `i64`, `bool`, `&str`, or `Tier`.
    Fixed(String),
    /// An unsuffixed integer literal, negation included.
    BareInt(i128),
    /// `Option` of an unsuffixed integer literal.
    OptionBareInt(i128),
}

/// The shape of one argument, before it is matched against the signature.
#[derive(Clone)]
enum Shape {
    Bool,
    /// `&str`.
    Str,
    /// A supported integer suffix, such as `u8`.
    IntSuffix(String),
    /// An unsuffixed integer, negation included.
    IntBare(i128),
    /// `Some` or an `Option<...>` ascription.
    Option(Box<Shape>),
    /// `None`. The inner type is not determined.
    None,
    Enum(String),
    /// Some other name (`String`, a type parameter of a helper).
    Named(String),
    /// A named-field struct literal.
    Struct {
        /// The literal's type name.
        name: String,
        /// Named fields in source order.
        fields: Vec<(String, Shape)>,
    },
    /// An integer suffix or integer type name outside the allowlist.
    BadInt(String),
    /// A literal that does not fit in `i128`.
    OutOfRange,
    Unknown,
}

fn resolve_param(name: &str, evidence: &[Evidence]) -> Result<String, FrontendError> {
    if evidence.is_empty() {
        return Err(unsupported(format!(
            "type parameter `{name}` is not determined by the tests"
        )));
    }
    let mut bare = Vec::new();
    let mut option_bare = Vec::new();
    for item in evidence {
        match item {
            Evidence::BareInt(value) => bare.push(*value),
            Evidence::OptionBareInt(value) => option_bare.push(*value),
            Evidence::Fixed(_) => {}
        }
    }
    let bare_ty = widen(name, &bare)?;
    let option_ty = widen(name, &option_bare)?.map(|ty| format!("Option<{ty}>"));
    let mut types = Vec::new();
    let mut push = |ty: &str| {
        if !types.iter().any(|seen: &String| seen == ty) {
            types.push(ty.to_owned());
        }
    };
    let mut bare_emitted = false;
    let mut option_emitted = false;
    for item in evidence {
        match item {
            Evidence::Fixed(ty) => push(ty),
            Evidence::BareInt(_) => {
                if !bare_emitted {
                    if let Some(ty) = &bare_ty {
                        push(ty);
                    }
                    bare_emitted = true;
                }
            }
            Evidence::OptionBareInt(_) => {
                if !option_emitted {
                    if let Some(ty) = &option_ty {
                        push(ty);
                    }
                    option_emitted = true;
                }
            }
        }
    }
    match types.as_slice() {
        [ty] => Ok(ty.clone()),
        [] => Err(unsupported(format!(
            "type parameter `{name}` is not determined by the tests"
        ))),
        _ => Err(unsupported(format!(
            "type parameter `{name}` has multiple instantiations ({})",
            types.join(" and ")
        ))),
    }
}

/// Default an unsuffixed integer to `i32`, widening to `i64` when any value for this parameter sits outside `i32`.
fn widen(name: &str, values: &[i128]) -> Result<Option<String>, FrontendError> {
    if values.is_empty() {
        return Ok(None);
    }
    let i64_min = i128::from(i64::MIN);
    let i64_max = i128::from(i64::MAX);
    if values
        .iter()
        .any(|value| *value < i64_min || *value > i64_max)
    {
        return Err(unsupported(format!(
            "an integer literal for type parameter `{name}` is outside the range of i64"
        )));
    }
    let i32_min = i128::from(i32::MIN);
    let i32_max = i128::from(i32::MAX);
    let widened = if values
        .iter()
        .any(|value| *value < i32_min || *value > i32_max)
    {
        "i64"
    } else {
        "i32"
    };
    Ok(Some(widened.to_owned()))
}

fn evidence_of(shape: &Shape) -> Result<Option<Evidence>, FrontendError> {
    match shape {
        Shape::Unknown | Shape::None => Ok(None),
        // A name, an enum, or a struct literal. The struct's name is a
        // legal instantiation; field paths are expanded afterwards.
        Shape::Named(name) | Shape::Enum(name) | Shape::Struct { name, .. } => {
            Ok(Some(Evidence::Fixed(name.clone())))
        }
        Shape::Bool => Ok(Some(Evidence::Fixed("bool".to_owned()))),
        Shape::Str => Ok(Some(Evidence::Fixed("&str".to_owned()))),
        Shape::IntSuffix(suffix) => {
            if integer_type_bounds(suffix).is_none() {
                return Err(unsupported(format!(
                    "integer suffix `{suffix}` is not a supported integer type"
                )));
            }
            Ok(Some(Evidence::Fixed(suffix.clone())))
        }
        Shape::IntBare(value) => Ok(Some(Evidence::BareInt(*value))),
        Shape::BadInt(suffix) => {
            if integer_carrier_gap(suffix) {
                Err(unsupported(integer_carrier_reason(suffix)))
            } else {
                Err(unsupported(format!(
                    "integer suffix `{suffix}` is not a supported integer type"
                )))
            }
        }
        Shape::OutOfRange => Err(unsupported(
            "an integer literal is outside the range of i128",
        )),
        Shape::Option(inner) => match evidence_of(inner)? {
            Some(Evidence::Fixed(name)) => Ok(Some(Evidence::Fixed(format!("Option<{name}>")))),
            Some(Evidence::BareInt(value)) => Ok(Some(Evidence::OptionBareInt(value))),
            Some(Evidence::OptionBareInt(_)) | None => Ok(None),
        },
    }
}

/// Drops a named type that is one of the target's own parameters.
fn noted(shape: &Shape, names: &[String]) -> Result<Option<Evidence>, FrontendError> {
    if let Shape::Named(name) = shape
        && names.iter().any(|param| param == name)
    {
        return Ok(None);
    }
    evidence_of(shape)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scan {
    /// Every function is test code (the `--tests` file, or a `#[cfg(test)]` module).
    Tests,
    /// Only `#[test]` functions and `#[cfg(test)]` modules.
    Embedded,
}

struct Infer<'a> {
    target: &'a str,
    names: &'a [String],
    open_params: &'a [OpenTy],
    env: &'a DeclEnv<'a>,
    evidence: Vec<Vec<Evidence>>,
}

#[derive(Clone)]
struct Binding {
    /// Present when the `let` or parameter carried a type ascription.
    annotation: Option<Shape>,
    expr: Option<RustExpr>,
}

impl Infer<'_> {
    fn scan(&mut self, source: &str, scan: Scan) -> Result<(), FrontendError> {
        let file = parse_file(source)?;
        self.scan_items(&file.items, scan)
    }

    fn scan_items(&mut self, items: &[Item], scan: Scan) -> Result<(), FrontendError> {
        let mut scope = Scope::default();
        for item in items {
            if let Item::Use(import) = item {
                collect_aliases(&import.tree, &mut scope.aliases);
            }
        }
        for item in items {
            match item {
                Item::Fn(function) if scan == Scan::Tests || is_test_like(function) => {
                    self.scan_function(function, &scope)?;
                }
                Item::Mod(module) => {
                    let Some((_, inner)) = &module.content else {
                        continue;
                    };
                    let inner_scan = if scan == Scan::Tests || is_test_module(module) {
                        Scan::Tests
                    } else {
                        Scan::Embedded
                    };
                    self.scan_items(inner, inner_scan)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn scan_function(&mut self, function: &ItemFn, scope: &Scope) -> Result<(), FrontendError> {
        let mut env = param_bindings(function, self.env.enum_names());
        self.walk_block(&function.block, &mut env, scope)
    }

    fn walk_block(
        &mut self,
        block: &syn::Block,
        env: &mut HashMap<String, Binding>,
        scope: &Scope,
    ) -> Result<(), FrontendError> {
        for statement in &block.stmts {
            self.walk_stmt(statement, env, scope)?;
        }
        Ok(())
    }

    fn walk_stmt(
        &mut self,
        statement: &Stmt,
        env: &mut HashMap<String, Binding>,
        scope: &Scope,
    ) -> Result<(), FrontendError> {
        match statement {
            Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    self.walk_expr(&init.expr, env, scope)?;
                }
                bind_local(local, env, self.env.enum_names());
                Ok(())
            }
            Stmt::Expr(expr, _) => self.walk_expr(expr, env, scope),
            Stmt::Macro(statement) if statement.attrs.is_empty() => {
                self.walk_macro(&statement.mac, env, scope)
            }
            _ => Ok(()),
        }
    }

    fn walk_expr(
        &mut self,
        expr: &RustExpr,
        env: &mut HashMap<String, Binding>,
        scope: &Scope,
    ) -> Result<(), FrontendError> {
        let expr = strip(expr);
        match expr {
            RustExpr::Call(call) => {
                if target_call(call, scope, self.target) {
                    self.note_call(call, env)?;
                }
                for arg in &call.args {
                    self.walk_expr(arg, env, scope)?;
                }
                Ok(())
            }
            RustExpr::Macro(invocation) if invocation.attrs.is_empty() => {
                self.walk_macro(&invocation.mac, env, scope)
            }
            RustExpr::Unary(unary) => self.walk_expr(&unary.expr, env, scope),
            RustExpr::Binary(binary) => {
                self.walk_expr(&binary.left, env, scope)?;
                self.walk_expr(&binary.right, env, scope)
            }
            RustExpr::Assign(assign) => {
                self.walk_expr(&assign.left, env, scope)?;
                self.walk_expr(&assign.right, env, scope)
            }
            RustExpr::Reference(reference) => self.walk_expr(&reference.expr, env, scope),
            RustExpr::Cast(cast) => self.walk_expr(&cast.expr, env, scope),
            RustExpr::Block(block) if block.label.is_none() => {
                let mut inner = env.clone();
                self.walk_block(&block.block, &mut inner, scope)
            }
            RustExpr::If(if_expr) => self.walk_if(if_expr, env, scope),
            RustExpr::While(while_expr) => self.walk_while(while_expr, env, scope),
            RustExpr::Loop(loop_expr) => self.walk_loop(loop_expr, env, scope),
            RustExpr::ForLoop(for_loop) => self.walk_for(for_loop, env, scope),
            RustExpr::Match(match_expr) => self.walk_match(match_expr, env, scope),
            RustExpr::Array(array) => {
                for element in &array.elems {
                    self.walk_expr(element, env, scope)?;
                }
                Ok(())
            }
            RustExpr::Tuple(tuple) => {
                for element in &tuple.elems {
                    self.walk_expr(element, env, scope)?;
                }
                Ok(())
            }
            RustExpr::Index(index) => {
                self.walk_expr(&index.expr, env, scope)?;
                self.walk_expr(&index.index, env, scope)
            }
            RustExpr::Field(field) => self.walk_expr(&field.base, env, scope),
            RustExpr::MethodCall(call) => {
                self.walk_expr(&call.receiver, env, scope)?;
                for arg in &call.args {
                    self.walk_expr(arg, env, scope)?;
                }
                Ok(())
            }
            RustExpr::Range(range) => {
                if let Some(start) = &range.start {
                    self.walk_expr(start, env, scope)?;
                }
                if let Some(end) = &range.end {
                    self.walk_expr(end, env, scope)?;
                }
                Ok(())
            }
            RustExpr::Closure(closure) => self.walk_expr(&closure.body, env, scope),
            RustExpr::Let(let_expr) => self.walk_expr(&let_expr.expr, env, scope),
            RustExpr::Repeat(repeat) => self.walk_expr(&repeat.expr, env, scope),
            RustExpr::Return(ret) => {
                if let Some(value) = &ret.expr {
                    self.walk_expr(value, env, scope)?;
                }
                Ok(())
            }
            RustExpr::Struct(expr) => {
                for field in &expr.fields {
                    self.walk_expr(&field.expr, env, scope)?;
                }
                if let Some(rest) = &expr.rest {
                    self.walk_expr(rest, env, scope)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn walk_if(
        &mut self,
        if_expr: &syn::ExprIf,
        env: &mut HashMap<String, Binding>,
        scope: &Scope,
    ) -> Result<(), FrontendError> {
        self.walk_expr(&if_expr.cond, env, scope)?;
        let mut then_env = env.clone();
        self.walk_block(&if_expr.then_branch, &mut then_env, scope)?;
        if let Some((_, else_branch)) = &if_expr.else_branch {
            let mut else_env = env.clone();
            self.walk_expr(else_branch, &mut else_env, scope)?;
        }
        Ok(())
    }

    fn walk_while(
        &mut self,
        while_expr: &syn::ExprWhile,
        env: &mut HashMap<String, Binding>,
        scope: &Scope,
    ) -> Result<(), FrontendError> {
        self.walk_expr(&while_expr.cond, env, scope)?;
        let mut inner = env.clone();
        self.walk_block(&while_expr.body, &mut inner, scope)
    }

    fn walk_loop(
        &mut self,
        loop_expr: &syn::ExprLoop,
        env: &mut HashMap<String, Binding>,
        scope: &Scope,
    ) -> Result<(), FrontendError> {
        let mut inner = env.clone();
        self.walk_block(&loop_expr.body, &mut inner, scope)
    }

    fn walk_match(
        &mut self,
        match_expr: &syn::ExprMatch,
        env: &mut HashMap<String, Binding>,
        scope: &Scope,
    ) -> Result<(), FrontendError> {
        self.walk_expr(&match_expr.expr, env, scope)?;
        for arm in &match_expr.arms {
            if let Some((_, guard)) = &arm.guard {
                self.walk_expr(guard, env, scope)?;
            }
            self.walk_expr(&arm.body, env, scope)?;
        }
        Ok(())
    }

    fn walk_for(
        &mut self,
        for_loop: &syn::ExprForLoop,
        env: &mut HashMap<String, Binding>,
        scope: &Scope,
    ) -> Result<(), FrontendError> {
        self.walk_expr(&for_loop.expr, env, scope)?;
        let Some(rows) = literal_rows(&for_loop.expr, env, 0) else {
            let mut inner = env.clone();
            return self.walk_block(&for_loop.body, &mut inner, scope);
        };
        for row in rows {
            let mut inner = env.clone();
            bind_pattern(&for_loop.pat, &row, None, &mut inner);
            self.walk_block(&for_loop.body, &mut inner, scope)?;
        }
        Ok(())
    }

    fn walk_macro(
        &mut self,
        mac: &Macro,
        env: &mut HashMap<String, Binding>,
        scope: &Scope,
    ) -> Result<(), FrontendError> {
        let Ok(parsed) =
            Punctuated::<RustExpr, Token![,]>::parse_terminated.parse2(mac.tokens.clone())
        else {
            return Ok(());
        };
        for expr in parsed {
            self.walk_expr(&expr, env, scope)?;
        }
        Ok(())
    }

    fn note_call(
        &mut self,
        call: &ExprCall,
        env: &HashMap<String, Binding>,
    ) -> Result<(), FrontendError> {
        let mut decided = vec![false; self.names.len()];
        if let Some(slots) = turbofish(&call.func, self.names.len(), self.env.enum_names())? {
            for (index, slot) in slots.into_iter().enumerate() {
                let Some(shape) = slot else {
                    continue;
                };
                let Some(evidence) = noted(&shape, self.names)? else {
                    continue;
                };
                if let Some(bucket) = self.evidence.get_mut(index) {
                    bucket.push(evidence);
                }
                if let Some(flag) = decided.get_mut(index) {
                    *flag = true;
                }
            }
        }
        for (arg, open) in call.args.iter().zip(self.open_params.iter()) {
            let shape = shape_of_expr(arg, env, self.env.enum_names(), 0)?;
            self.constrain(open, &shape, &decided)?;
        }
        Ok(())
    }

    fn constrain(
        &mut self,
        open: &OpenTy,
        shape: &Shape,
        decided: &[bool],
    ) -> Result<(), FrontendError> {
        match open {
            OpenTy::Concrete | OpenTy::Opaque => Ok(()),
            OpenTy::Param(name) => {
                let Some(index) = self.names.iter().position(|param| param == name) else {
                    return Ok(());
                };
                if decided.get(index).copied().unwrap_or(false) {
                    return Ok(());
                }
                if let Some(evidence) = noted(shape, self.names)?
                    && let Some(bucket) = self.evidence.get_mut(index)
                {
                    bucket.push(evidence);
                }
                Ok(())
            }
            OpenTy::Option(inner) => match shape {
                Shape::Option(inner_shape) => self.constrain(inner, inner_shape, decided),
                // `None`, and anything that is not an `Option` value, does not
                // determine the inner type.
                _ => Ok(()),
            },
            OpenTy::Apply { name, args } => self.constrain_apply(name, args, shape, decided),
        }
    }

    /// A struct literal's fields determine the struct's type arguments.
    fn constrain_apply(
        &mut self,
        name: &str,
        args: &[OpenTy],
        shape: &Shape,
        decided: &[bool],
    ) -> Result<(), FrontendError> {
        let Shape::Struct {
            name: literal_name,
            fields: literal_fields,
        } = shape
        else {
            return Ok(());
        };
        if literal_name != name {
            return Ok(());
        }
        let Some(decl) = self.env.structs().iter().find(|decl| decl.name == name) else {
            return Ok(());
        };
        if decl.params.len() != args.len() {
            return Ok(());
        }
        for (field_name, field_ty) in &decl.fields {
            let Some((_, field_shape)) = literal_fields
                .iter()
                .find(|(literal_field, _)| literal_field == field_name)
            else {
                continue;
            };
            let opened = open_in_struct(field_ty, &decl.params, args, self.names);
            self.constrain(&opened, field_shape, decided)?;
        }
        Ok(())
    }
}

fn target_call(call: &ExprCall, scope: &Scope, target: &str) -> bool {
    if !call.attrs.is_empty() {
        return false;
    }
    callee_name(&call.func).is_some_and(|name| resolves_to_target(&name, scope, target))
}

fn param_bindings(function: &ItemFn, enums: &[String]) -> HashMap<String, Binding> {
    let mut env = HashMap::new();
    for arg in &function.sig.inputs {
        let FnArg::Typed(arg) = arg else {
            continue;
        };
        let Pat::Ident(pat) = arg.pat.as_ref() else {
            continue;
        };
        let shape = shape_of_type(&arg.ty, enums);
        if matches!(shape, Shape::Unknown) {
            continue;
        }
        env.insert(
            pat.ident.to_string(),
            Binding {
                annotation: Some(shape),
                expr: None,
            },
        );
    }
    env
}

fn bind_local(local: &syn::Local, env: &mut HashMap<String, Binding>, enums: &[String]) {
    let Some(init) = &local.init else {
        return;
    };
    let (pat, annotation) = match &local.pat {
        Pat::Type(pat_ty) => {
            let shape = shape_of_type(&pat_ty.ty, enums);
            let annotation = if matches!(shape, Shape::Unknown) {
                None
            } else {
                Some(shape)
            };
            (pat_ty.pat.as_ref(), annotation)
        }
        other => (other, None),
    };
    bind_pattern(pat, &init.expr, annotation, env);
}

fn bind_pattern(
    pat: &Pat,
    expr: &RustExpr,
    annotation: Option<Shape>,
    env: &mut HashMap<String, Binding>,
) {
    let pat = peel_ref(peel_group(pat));
    if let Some(name) = plain_ident(pat) {
        env.insert(
            name.to_string(),
            Binding {
                annotation,
                expr: Some(expr.clone()),
            },
        );
        return;
    }
    if let Pat::Tuple(tuple) = pat
        && let RustExpr::Tuple(rhs) = strip(expr)
        && tuple.elems.len() == rhs.elems.len()
    {
        for (element_pat, element) in tuple.elems.iter().zip(rhs.elems.iter()) {
            bind_pattern(element_pat, element, None, env);
        }
    }
}

fn literal_rows(
    expr: &RustExpr,
    env: &HashMap<String, Binding>,
    depth: usize,
) -> Option<Vec<RustExpr>> {
    if depth > 8 {
        return None;
    }
    let expr = strip(expr);
    if let Some(rows) = owned_literal_rows(expr) {
        return Some(rows);
    }
    if let Some(inner) = iter_receiver(expr) {
        return literal_rows(inner, env, depth.saturating_add(1));
    }
    let name = simple_ident(expr)?;
    let bound = env.get(&name)?.expr.as_ref()?;
    literal_rows(bound, env, depth.saturating_add(1))
}

fn turbofish(
    func: &RustExpr,
    param_count: usize,
    enums: &[String],
) -> Result<Option<Vec<Option<Shape>>>, FrontendError> {
    let RustExpr::Path(path) = strip(func) else {
        return Ok(None);
    };
    let Some(segment) = path.path.segments.last() else {
        return Ok(None);
    };
    let PathArguments::AngleBracketed(args) = &segment.arguments else {
        return Ok(None);
    };
    if args.args.len() > param_count {
        return Err(unsupported(
            "turbofish supplies more type arguments than the function has type parameters",
        ));
    }
    let mut slots = Vec::new();
    for arg in &args.args {
        match arg {
            GenericArgument::Lifetime(_) => {
                return Err(unsupported("lifetime arguments are unsupported"));
            }
            GenericArgument::Const(_) => {
                return Err(unsupported("const generic arguments are unsupported"));
            }
            GenericArgument::Type(ty) => {
                let shape = shape_of_type(ty, enums);
                slots.push(if matches!(shape, Shape::Unknown) {
                    None
                } else {
                    Some(shape)
                });
            }
            _ => return Err(unsupported("this turbofish argument is unsupported")),
        }
    }
    Ok(Some(slots))
}

fn shape_of_type(ty: &Type, enums: &[String]) -> Shape {
    if is_bool(ty) {
        return Shape::Bool;
    }
    if is_str_ref(ty) {
        return Shape::Str;
    }
    match ty {
        Type::Paren(inner) => shape_of_type(&inner.elem, enums),
        Type::Group(group) => shape_of_type(&group.elem, enums),
        Type::Path(path) => shape_of_type_path(path, enums),
        _ => Shape::Unknown,
    }
}

fn shape_of_type_path(path: &syn::TypePath, enums: &[String]) -> Shape {
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return Shape::Unknown;
    }
    let Some(segment) = path.path.segments.last() else {
        return Shape::Unknown;
    };
    let name = segment.ident.to_string();
    match &segment.arguments {
        PathArguments::None => plain_type_name(&name, enums),
        PathArguments::AngleBracketed(args)
            if segment.ident == "Option" && args.args.len() == 1 =>
        {
            let Some(GenericArgument::Type(inner)) = args.args.first() else {
                return Shape::Unknown;
            };
            Shape::Option(Box::new(shape_of_type(inner, enums)))
        }
        _ => Shape::Unknown,
    }
}

fn plain_type_name(name: &str, enums: &[String]) -> Shape {
    if integer_type_bounds(name).is_some() {
        Shape::IntSuffix(name.to_owned())
    } else if integer_carrier_gap(name) {
        Shape::BadInt(name.to_owned())
    } else if enums.iter().any(|enum_name| enum_name == name) {
        Shape::Enum(name.to_owned())
    } else {
        Shape::Named(name.to_owned())
    }
}

fn shape_of_expr(
    expr: &RustExpr,
    env: &HashMap<String, Binding>,
    enums: &[String],
    depth: usize,
) -> Result<Shape, FrontendError> {
    if depth > 16 {
        return Ok(Shape::Unknown);
    }
    let expr = strip(expr);
    if let Some(name) = simple_ident(expr) {
        let Some(binding) = env.get(&name) else {
            return Ok(Shape::Unknown);
        };
        if let Some(shape) = &binding.annotation {
            return Ok(shape.clone());
        }
        let Some(bound) = &binding.expr else {
            return Ok(Shape::Unknown);
        };
        return shape_of_expr(bound, env, enums, depth.saturating_add(1));
    }
    match expr {
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Neg(_)) => {
            let inner = shape_of_expr(&unary.expr, env, enums, depth.saturating_add(1))?;
            match inner {
                Shape::IntBare(value) => match value.checked_neg() {
                    Some(negated) => Ok(Shape::IntBare(negated)),
                    None => Ok(Shape::OutOfRange),
                },
                other => Ok(other),
            }
        }
        RustExpr::Lit(lit) if lit.attrs.is_empty() => Ok(shape_of_lit(&lit.lit)),
        RustExpr::Path(path) => Ok(shape_of_path_expr(path, enums)),
        RustExpr::Call(call) => shape_of_some(call, env, enums, depth),
        RustExpr::Struct(literal) => struct_shape(literal, env, enums, depth),
        _ => Ok(Shape::Unknown),
    }
}

/// The shape of a named-field struct literal.
fn struct_shape(
    literal: &syn::ExprStruct,
    env: &HashMap<String, Binding>,
    enums: &[String],
    depth: usize,
) -> Result<Shape, FrontendError> {
    if !literal.attrs.is_empty() || literal.qself.is_some() || literal.rest.is_some() {
        return Ok(Shape::Unknown);
    }
    let Some(name) = literal
        .path
        .segments
        .last()
        .map(|segment| segment.ident.to_string())
    else {
        return Ok(Shape::Unknown);
    };
    let mut fields = Vec::new();
    for field in &literal.fields {
        if !field.attrs.is_empty() {
            return Ok(Shape::Unknown);
        }
        let syn::Member::Named(ident) = &field.member else {
            return Ok(Shape::Unknown);
        };
        let shape = shape_of_expr(&field.expr, env, enums, depth.saturating_add(1))?;
        fields.push((ident.to_string(), shape));
    }
    Ok(Shape::Struct { name, fields })
}

fn shape_of_lit(lit: &Lit) -> Shape {
    match lit {
        Lit::Bool(_) => Shape::Bool,
        Lit::Str(_) => Shape::Str,
        Lit::Int(value) => {
            let suffix = value.suffix();
            if suffix.is_empty() {
                return match value.base10_parse::<i128>() {
                    Ok(parsed) => Shape::IntBare(parsed),
                    Err(_) => Shape::OutOfRange,
                };
            }
            if integer_type_bounds(suffix).is_none() {
                return Shape::BadInt(suffix.to_owned());
            }
            Shape::IntSuffix(suffix.to_owned())
        }
        _ => Shape::Unknown,
    }
}

fn shape_of_path_expr(path: &syn::ExprPath, enums: &[String]) -> Shape {
    if !path.attrs.is_empty() || path.qself.is_some() {
        return Shape::Unknown;
    }
    if path.path.is_ident("None") {
        return Shape::None;
    }
    if !path
        .path
        .segments
        .iter()
        .all(|segment| matches!(segment.arguments, PathArguments::None))
    {
        return Shape::Unknown;
    }
    let mut reversed = path.path.segments.iter().rev();
    let (Some(variant), Some(qualifier)) = (reversed.next(), reversed.next()) else {
        return Shape::Unknown;
    };
    let qualifier = qualifier.ident.to_string();
    if qualifier == "Option" && variant.ident == "None" {
        return Shape::None;
    }
    if enums.iter().any(|name| name == &qualifier) {
        return Shape::Enum(qualifier);
    }
    Shape::Unknown
}

fn shape_of_some(
    call: &ExprCall,
    env: &HashMap<String, Binding>,
    enums: &[String],
    depth: usize,
) -> Result<Shape, FrontendError> {
    if !call.attrs.is_empty() {
        return Ok(Shape::Unknown);
    }
    let RustExpr::Path(callee) = call.func.as_ref() else {
        return Ok(Shape::Unknown);
    };
    if callee.qself.is_some() || !callee.path.is_ident("Some") || call.args.len() != 1 {
        return Ok(Shape::Unknown);
    }
    let Some(arg) = call.args.first() else {
        return Ok(Shape::Unknown);
    };
    Ok(Shape::Option(Box::new(shape_of_expr(
        arg,
        env,
        enums,
        depth.saturating_add(1),
    )?)))
}

struct ReplaceParams<'a> {
    types: &'a HashMap<String, Type>,
}

impl VisitMut for ReplaceParams<'_> {
    fn visit_type_mut(&mut self, ty: &mut Type) {
        if let Type::Path(path) = &ty
            && path.qself.is_none()
            && let Some(ident) = path.path.get_ident()
            && let Some(replacement) = self.types.get(&ident.to_string())
        {
            *ty = replacement.clone();
            return;
        }
        syn::visit_mut::visit_type_mut(self, ty);
    }
}

fn apply_substitution(function: &mut ItemFn, types: &HashMap<String, Type>) {
    let mut replacer = ReplaceParams { types };
    for arg in &mut function.sig.inputs {
        replacer.visit_fn_arg_mut(arg);
    }
    replacer.visit_return_type_mut(&mut function.sig.output);
    function.sig.generics = syn::Generics::default();
}

fn render_signature(signature: &syn::Signature) -> String {
    let generics = render_generics(&signature.generics);
    let params = signature
        .inputs
        .iter()
        .map(render_arg)
        .collect::<Vec<_>>()
        .join(", ");
    let output = match &signature.output {
        ReturnType::Default => String::new(),
        ReturnType::Type(_, ty) => format!(" -> {}", render_type(ty)),
    };
    format!("fn {}{generics}({params}){output}", signature.ident)
}

fn render_generics(generics: &syn::Generics) -> String {
    if generics.params.is_empty() {
        return String::new();
    }
    let params = generics
        .params
        .iter()
        .map(render_generic_param)
        .collect::<Vec<_>>()
        .join(", ");
    format!("<{params}>")
}

fn render_generic_param(param: &GenericParam) -> String {
    match param {
        GenericParam::Type(param) => {
            let mut text = param.ident.to_string();
            if !param.bounds.is_empty() {
                let bounds = param
                    .bounds
                    .iter()
                    .map(render_bound)
                    .collect::<Vec<_>>()
                    .join(" + ");
                text = format!("{text}: {bounds}");
            }
            text
        }
        GenericParam::Lifetime(param) => format!("'{}", param.lifetime.ident),
        GenericParam::Const(param) => format!("const {}: {}", param.ident, render_type(&param.ty)),
    }
}

fn render_bound(bound: &TypeParamBound) -> String {
    match bound {
        TypeParamBound::Trait(trait_bound) => render_path(&trait_bound.path),
        TypeParamBound::Lifetime(lifetime) => format!("'{}", lifetime.ident),
        _ => "_".to_owned(),
    }
}

fn render_arg(arg: &FnArg) -> String {
    match arg {
        FnArg::Receiver(receiver) => if receiver.reference.is_some() {
            if receiver.mutability.is_some() {
                "&mut self"
            } else {
                "&self"
            }
        } else if receiver.mutability.is_some() {
            "mut self"
        } else {
            "self"
        }
        .to_owned(),
        FnArg::Typed(pat_ty) => format!("{}: {}", render_pat(&pat_ty.pat), render_type(&pat_ty.ty)),
    }
}

fn render_pat(pat: &Pat) -> String {
    match pat {
        Pat::Ident(ident) => {
            if ident.mutability.is_some() {
                format!("mut {}", ident.ident)
            } else {
                ident.ident.to_string()
            }
        }
        Pat::Type(pat_ty) => render_pat(&pat_ty.pat),
        _ => "_".to_owned(),
    }
}

fn render_type(ty: &Type) -> String {
    match ty {
        Type::Path(path) => render_path(&path.path),
        Type::Reference(reference) => {
            let mut text = String::from("&");
            if let Some(lifetime) = &reference.lifetime {
                text.push('\'');
                text.push_str(&lifetime.ident.to_string());
                text.push(' ');
            }
            if reference.mutability.is_some() {
                text.push_str("mut ");
            }
            text.push_str(&render_type(&reference.elem));
            text
        }
        Type::Paren(inner) => format!("({})", render_type(&inner.elem)),
        Type::Array(array) => format!(
            "[{}; {}]",
            render_type(&array.elem),
            render_array_len(&array.len)
        ),
        Type::Slice(slice) => format!("[{}]", render_type(&slice.elem)),
        Type::Tuple(tuple) => {
            let parts = tuple.elems.iter().map(render_type).collect::<Vec<_>>();
            if parts.len() == 1 {
                format!("({},)", parts.first().map_or("", String::as_str))
            } else {
                format!("({})", parts.join(", "))
            }
        }
        _ => "_".to_owned(),
    }
}

fn render_array_len(expr: &RustExpr) -> String {
    match strip_expr(expr) {
        RustExpr::Lit(lit) => match &lit.lit {
            Lit::Int(value) => value.base10_digits().to_string(),
            _ => "_".to_owned(),
        },
        _ => "_".to_owned(),
    }
}

fn render_path(path: &syn::Path) -> String {
    path.segments
        .iter()
        .map(render_segment)
        .collect::<Vec<_>>()
        .join("::")
}

fn render_segment(segment: &syn::PathSegment) -> String {
    let mut text = segment.ident.to_string();
    if let PathArguments::AngleBracketed(args) = &segment.arguments {
        let rendered = args
            .args
            .iter()
            .map(render_generic_arg)
            .collect::<Vec<_>>()
            .join(", ");
        text.push('<');
        text.push_str(&rendered);
        text.push('>');
    }
    text
}

fn render_generic_arg(arg: &GenericArgument) -> String {
    match arg {
        GenericArgument::Type(ty) => render_type(ty),
        GenericArgument::Lifetime(lifetime) => format!("'{}", lifetime.ident),
        _ => "_".to_owned(),
    }
}

/// The one self type `target` is an associated function on, honouring `type_filter`.
///
/// Mirrors the choice [`select_associated`] makes, so the caller can
/// specialize that type before selecting the function itself.
fn one_assoc_type(
    file: &syn::File,
    target: &str,
    type_filter: Option<&str>,
) -> Result<String, FrontendError> {
    let mut names: Vec<String> = Vec::new();
    for (type_name, _) in assoc_refs(file, target) {
        let name = type_name.to_string();
        if type_filter.is_some_and(|wanted| !same_name(&name, wanted)) {
            continue;
        }
        if !names.iter().any(|seen| same_name(seen, &name)) {
            names.push(name);
        }
    }
    match names.as_slice() {
        [name] => Ok(name.clone()),
        [] => Err(unsupported(format!(
            "expected exactly one definition of `{target}`"
        ))),
        several => Err(unsupported(format!(
            "associated function `{target}` is defined on several types ({}); pass --type to choose",
            several.join(", ")
        ))),
    }
}

fn select_associated(
    file: &syn::File,
    target: &str,
    type_filter: Option<&str>,
) -> Result<ItemFn, FrontendError> {
    let matches: Vec<(&syn::Ident, &syn::ImplItemFn)> = assoc_refs(file, target)
        .into_iter()
        .filter(|(type_name, _)| {
            type_filter.is_none_or(|wanted| same_name(&type_name.to_string(), wanted))
        })
        .collect();
    match matches.as_slice() {
        [(type_name, function)] => prepare_associated(file, type_name, function),
        [] => Err(unsupported(format!(
            "expected exactly one definition of `{target}`"
        ))),
        several => {
            let mut names = Vec::new();
            for (type_name, _) in several {
                let name = type_name.to_string();
                if !names.iter().any(|seen: &String| same_name(seen, &name)) {
                    names.push(name);
                }
            }
            if names.len() > 1 {
                Err(unsupported(format!(
                    "associated function `{target}` is defined on several types ({}); pass --type to choose",
                    names.join(", ")
                )))
            } else {
                Err(unsupported(format!(
                    "expected exactly one definition of `{target}`"
                )))
            }
        }
    }
}

fn assoc_refs<'a>(file: &'a syn::File, target: &str) -> Vec<(&'a syn::Ident, &'a syn::ImplItemFn)> {
    let mut found = Vec::new();
    for item in &file.items {
        let Item::Impl(imp) = item else {
            continue;
        };
        let Some(type_name) = inherent_self_ident(imp) else {
            continue;
        };
        for impl_item in &imp.items {
            let syn::ImplItem::Fn(function) = impl_item else {
                continue;
            };
            if has_receiver(&function.sig) || !same_name(&function.sig.ident.to_string(), target) {
                continue;
            }
            found.push((type_name, function));
        }
    }
    found
}

/// Monomorphizes `type_name` from `tests` and erases impl lifetimes that only borrow.
///
/// An impl with no type or lifetime parameters is returned unchanged. Trait
/// bounds are ignored. A const parameter, a lifetime bound, or a where
/// clause that mentions a lifetime is rejected when the impl otherwise has
/// a type or lifetime parameter. Type parameters the tests do not determine
/// fail with the same reason as a free function.
///
/// # Errors
///
/// Returns [`FrontendError::Unsupported`] when a parameter cannot be
/// instantiated, the tests disagree, or a lifetime is used outside a borrow
/// of a vocabulary type.
pub(crate) fn specialize_named_type(
    file: &syn::File,
    type_name: &str,
    tests: &str,
) -> Result<syn::File, FrontendError> {
    let collected = collect_named_generics(file, type_name);
    if collected.type_params.is_empty() && collected.lifetime_params.is_empty() {
        return Ok(file.clone());
    }
    if collected.saw_const {
        return Err(unsupported("const generics are unsupported"));
    }
    if collected.lifetime_bounds {
        return Err(unsupported("lifetime parameters are unsupported"));
    }
    if collected.where_lifetime {
        return Err(unsupported(
            "where clauses that mention lifetimes are unsupported",
        ));
    }
    if !collected.lifetime_params.is_empty() {
        check_impl_lifetimes(file, type_name, &collected.lifetime_params)?;
    }
    let substitution = if collected.type_params.is_empty() {
        None
    } else {
        Some(infer_impl_arguments(
            file,
            type_name,
            &collected.type_params,
            tests,
        )?)
    };
    Ok(rewrite_named_type(
        file,
        type_name,
        &collected,
        substitution.as_ref(),
    ))
}

struct NamedGenerics {
    type_params: Vec<String>,
    lifetime_params: Vec<String>,
    saw_const: bool,
    lifetime_bounds: bool,
    where_lifetime: bool,
}

fn collect_named_generics(file: &syn::File, type_name: &str) -> NamedGenerics {
    let mut collected = NamedGenerics {
        type_params: Vec::new(),
        lifetime_params: Vec::new(),
        saw_const: false,
        lifetime_bounds: false,
        where_lifetime: false,
    };
    for item in &file.items {
        match item {
            Item::Struct(declaration) if declaration.ident == type_name => {
                absorb_generics(&declaration.generics, &mut collected);
            }
            Item::Impl(imp) if inherent_self_ident(imp).is_some_and(|ident| ident == type_name) => {
                absorb_generics(&imp.generics, &mut collected);
            }
            _ => {}
        }
    }
    collected
}

fn absorb_generics(generics: &syn::Generics, collected: &mut NamedGenerics) {
    for param in &generics.params {
        match param {
            GenericParam::Type(param) => {
                push_unique(&mut collected.type_params, param.ident.to_string());
            }
            GenericParam::Lifetime(param) => {
                if !param.bounds.is_empty() || !param.attrs.is_empty() {
                    collected.lifetime_bounds = true;
                }
                push_unique(
                    &mut collected.lifetime_params,
                    param.lifetime.ident.to_string(),
                );
            }
            GenericParam::Const(_) => collected.saw_const = true,
        }
    }
    if generics
        .where_clause
        .as_ref()
        .is_some_and(where_mentions_lifetime)
    {
        collected.where_lifetime = true;
    }
}

fn push_unique(names: &mut Vec<String>, name: String) {
    if !names.iter().any(|seen| seen == &name) {
        names.push(name);
    }
}

fn rewrite_named_type(
    file: &syn::File,
    type_name: &str,
    collected: &NamedGenerics,
    substitution: Option<&HashMap<String, Type>>,
) -> syn::File {
    let mut rewritten = file.clone();
    let mut indexes = Vec::new();
    for (index, item) in rewritten.items.iter().enumerate() {
        let selected = match item {
            Item::Struct(declaration) => declaration.ident == type_name,
            Item::Impl(imp) => inherent_self_ident(imp).is_some_and(|ident| ident == type_name),
            _ => false,
        };
        if selected {
            indexes.push(index);
        }
    }
    for index in indexes {
        let Some(item) = rewritten.items.get_mut(index) else {
            continue;
        };
        if let Some(types) = substitution {
            ReplaceParams { types }.visit_item_mut(item);
        }
        if !collected.lifetime_params.is_empty() {
            EraseOwnedLifetimes {
                names: &collected.lifetime_params,
            }
            .visit_item_mut(item);
        }
        match item {
            Item::Struct(declaration) => strip_named_generics(&mut declaration.generics, collected),
            Item::Impl(imp) => {
                strip_named_generics(&mut imp.generics, collected);
                *imp.self_ty = bare_path_type(type_name);
            }
            _ => {}
        }
    }
    rewritten
}

fn strip_named_generics(generics: &mut syn::Generics, collected: &NamedGenerics) {
    let mut kept = Punctuated::new();
    for param in generics.params.iter().cloned() {
        let drop_param = match &param {
            GenericParam::Type(param) => collected
                .type_params
                .iter()
                .any(|name| name == &param.ident.to_string()),
            GenericParam::Lifetime(param) => collected
                .lifetime_params
                .iter()
                .any(|name| name == &param.lifetime.ident.to_string()),
            GenericParam::Const(_) => false,
        };
        if !drop_param {
            kept.push(param);
        }
    }
    generics.params = kept;
    generics.where_clause = None;
    if generics.params.is_empty() {
        generics.lt_token = None;
        generics.gt_token = None;
    }
}

fn bare_path_type(name: &str) -> Type {
    Type::Path(syn::TypePath {
        qself: None,
        path: syn::Path::from(syn::Ident::new(name, proc_macro2::Span::call_site())),
    })
}

struct EraseOwnedLifetimes<'a> {
    names: &'a [String],
}

impl EraseOwnedLifetimes<'_> {
    fn owns(&self, lifetime: &syn::Lifetime) -> bool {
        lifetime_is_parameter(lifetime, self.names)
    }

    fn retain_arguments(&mut self, args: &mut syn::AngleBracketedGenericArguments) {
        let mut kept = Punctuated::new();
        for mut argument in std::mem::take(&mut args.args) {
            if let GenericArgument::Lifetime(lifetime) = &argument
                && self.owns(lifetime)
            {
                continue;
            }
            self.visit_generic_argument_mut(&mut argument);
            kept.push(argument);
        }
        args.args = kept;
    }
}

impl VisitMut for EraseOwnedLifetimes<'_> {
    fn visit_type_reference_mut(&mut self, reference: &mut syn::TypeReference) {
        if reference
            .lifetime
            .as_ref()
            .is_some_and(|lifetime| self.owns(lifetime))
        {
            reference.lifetime = None;
        }
        syn::visit_mut::visit_type_reference_mut(self, reference);
    }

    fn visit_path_segment_mut(&mut self, segment: &mut syn::PathSegment) {
        let clear = match &mut segment.arguments {
            PathArguments::AngleBracketed(args) => {
                self.retain_arguments(args);
                args.args.is_empty()
            }
            PathArguments::Parenthesized(args) => {
                syn::visit_mut::visit_parenthesized_generic_arguments_mut(self, args);
                false
            }
            PathArguments::None => false,
        };
        if clear {
            segment.arguments = PathArguments::None;
        }
    }

    fn visit_receiver_mut(&mut self, receiver: &mut syn::Receiver) {
        if let Some((_, lifetime)) = &mut receiver.reference
            && lifetime
                .as_ref()
                .is_some_and(|lifetime| self.owns(lifetime))
        {
            *lifetime = None;
        }
        syn::visit_mut::visit_receiver_mut(self, receiver);
    }
}

fn check_impl_lifetimes(
    file: &syn::File,
    type_name: &str,
    names: &[String],
) -> Result<(), FrontendError> {
    let decls = DeclEnv::from_file(file);
    let mut uses = ImplLifetimeUses {
        type_name,
        names,
        decls: &decls,
        path_name: None,
        error: None,
    };
    for item in &file.items {
        match item {
            Item::Struct(declaration) if declaration.ident == type_name => {
                uses.visit_fields(&declaration.fields);
            }
            Item::Impl(imp) if inherent_self_ident(imp).is_some_and(|ident| ident == type_name) => {
                uses.visit_type(&imp.self_ty);
                for impl_item in &imp.items {
                    let syn::ImplItem::Fn(method) = impl_item else {
                        continue;
                    };
                    for input in &method.sig.inputs {
                        uses.visit_fn_arg(input);
                    }
                    uses.visit_return_type(&method.sig.output);
                    uses.visit_block(&method.block);
                }
            }
            _ => {}
        }
    }
    match uses.error {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

/// Lifetimes of one impl, accepted when every use is a borrow or the impl's own type.
struct ImplLifetimeUses<'a, 'src> {
    type_name: &'a str,
    names: &'a [String],
    decls: &'a DeclEnv<'src>,
    path_name: Option<String>,
    error: Option<FrontendError>,
}

impl ImplLifetimeUses<'_, '_> {
    fn owns(&self, lifetime: &syn::Lifetime) -> bool {
        lifetime_is_parameter(lifetime, self.names)
    }

    fn argument_allowed(&self) -> bool {
        self.path_name
            .as_deref()
            .is_some_and(|name| same_name(name, self.type_name) || name == "Self")
    }

    /// `Self` and the impl's own type are borrows of the type being erased.
    fn borrow_ok(&self, ty: &Type) -> bool {
        if is_borrowed_value(ty, self.decls) {
            return true;
        }
        let Type::Path(path) = peel_type(ty) else {
            return false;
        };
        if path.qself.is_some() || path.path.segments.len() != 1 {
            return false;
        }
        let Some(segment) = path.path.segments.last() else {
            return false;
        };
        if !same_name(&segment.ident.to_string(), self.type_name) && segment.ident != "Self" {
            return false;
        }
        match &segment.arguments {
            PathArguments::None => true,
            PathArguments::AngleBracketed(args) => args.args.iter().all(
                |arg| matches!(arg, GenericArgument::Lifetime(lifetime) if self.owns(lifetime)),
            ),
            PathArguments::Parenthesized(_) => false,
        }
    }

    fn declared_lifetime_reason(name: &str) -> FrontendError {
        unsupported(format!(
            "a declared type with a lifetime parameter is outside this diagnosis; `{name}` has a lifetime parameter"
        ))
    }

    fn argument_reason(&self) -> FrontendError {
        if let Some(name) = &self.path_name
            && self.decls.declaration_has_lifetime(name)
        {
            return Self::declared_lifetime_reason(name);
        }
        unsupported("lifetime parameters are unsupported")
    }

    fn borrow_reason(&self, ty: &Type) -> FrontendError {
        if let Some(name) = plain_type_ident(ty)
            && self.decls.declaration_has_lifetime(&name)
        {
            return Self::declared_lifetime_reason(&name);
        }
        unsupported("lifetime parameters are unsupported")
    }

    fn visit_fields(&mut self, fields: &syn::Fields) {
        match fields {
            syn::Fields::Named(named) => {
                for field in &named.named {
                    self.visit_type(&field.ty);
                }
            }
            syn::Fields::Unnamed(unnamed) => {
                for field in &unnamed.unnamed {
                    self.visit_type(&field.ty);
                }
            }
            syn::Fields::Unit => {}
        }
    }
}

impl<'ast> Visit<'ast> for ImplLifetimeUses<'_, '_> {
    fn visit_receiver(&mut self, receiver: &'ast syn::Receiver) {
        if self.error.is_some() {
            return;
        }
        // syn stores `&'a mut self` again in `ty` as `&'a mut Self`.
        self.visit_type(&receiver.ty);
    }

    fn visit_type(&mut self, ty: &'ast Type) {
        if self.error.is_some() {
            return;
        }
        let ty = peel_type(ty);
        if let Type::Reference(reference) = ty {
            if let Some(lifetime) = &reference.lifetime
                && self.owns(lifetime)
                && !self.borrow_ok(&reference.elem)
            {
                self.error = Some(self.borrow_reason(&reference.elem));
                return;
            }
            self.visit_type(&reference.elem);
            return;
        }
        syn::visit::visit_type(self, ty);
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        if self.error.is_some() {
            return;
        }
        let previous = self.path_name.clone();
        self.path_name = path
            .segments
            .last()
            .map(|segment| segment.ident.to_string());
        syn::visit::visit_path(self, path);
        self.path_name = previous;
    }

    fn visit_generic_argument(&mut self, argument: &'ast GenericArgument) {
        if self.error.is_some() {
            return;
        }
        if let GenericArgument::Lifetime(lifetime) = argument
            && self.owns(lifetime)
        {
            if !self.argument_allowed() {
                self.error = Some(self.argument_reason());
            }
            return;
        }
        syn::visit::visit_generic_argument(self, argument);
    }

    fn visit_lifetime(&mut self, lifetime: &'ast syn::Lifetime) {
        if self.error.is_some() {
            return;
        }
        if self.owns(lifetime) {
            self.error = Some(unsupported("lifetime parameters are unsupported"));
        }
    }

    fn visit_label(&mut self, _label: &'ast syn::Label) {}
}

/// An inherent impl's type parameters, decided the way a free function's are.
fn infer_impl_arguments(
    file: &syn::File,
    type_name: &str,
    params: &[String],
    tests: &str,
) -> Result<HashMap<String, Type>, FrontendError> {
    let mut infer = ImplInfer {
        type_name,
        params,
        explicit: vec![Vec::new(); params.len()],
        inferred: vec![Vec::new(); params.len()],
        methods: method_opens(file, type_name, params),
        structs: local_structs(file),
        enums: enum_names_of(file),
    };
    infer.scan_source(tests, Scan::Tests)?;
    infer.scan_items(&file.items, Scan::Embedded)?;
    infer.finish()
}

fn method_opens(
    file: &syn::File,
    type_name: &str,
    params: &[String],
) -> HashMap<String, MethodOpen> {
    let mut opens = HashMap::new();
    for item in &file.items {
        let Item::Impl(imp) = item else {
            continue;
        };
        let Some(ident) = inherent_self_ident(imp) else {
            continue;
        };
        if ident != type_name {
            continue;
        }
        for impl_item in &imp.items {
            let syn::ImplItem::Fn(method) = impl_item else {
                continue;
            };
            let name = method.sig.ident.to_string();
            if opens.contains_key(&name) {
                continue;
            }
            opens.insert(name, open_method(method, params));
        }
    }
    opens
}

#[derive(Clone)]
struct MethodOpen {
    params: Vec<OpenTy>,
    ret: OpenTy,
}

fn open_method(method: &syn::ImplItemFn, names: &[String]) -> MethodOpen {
    let mut params = Vec::new();
    for input in &method.sig.inputs {
        let FnArg::Typed(typed) = input else {
            continue;
        };
        params.push(open_value(&typed.ty, names));
    }
    let ret = match &method.sig.output {
        ReturnType::Type(_, ty) => open_value(ty, names),
        ReturnType::Default => OpenTy::Concrete,
    };
    MethodOpen { params, ret }
}

fn open_value(ty: &Type, names: &[String]) -> OpenTy {
    open_ty(peel_ref_ty(ty), names)
}

fn peel_ref_ty(ty: &Type) -> &Type {
    match peel_type(ty) {
        Type::Reference(reference) => peel_ref_ty(&reference.elem),
        other => other,
    }
}

#[derive(Clone)]
struct LocalStruct {
    name: String,
    params: Vec<String>,
    fields: Vec<(String, Type)>,
}

fn local_structs(file: &syn::File) -> Vec<LocalStruct> {
    let mut found = Vec::new();
    for item in &file.items {
        let Item::Struct(declaration) = item else {
            continue;
        };
        let syn::Fields::Named(fields) = &declaration.fields else {
            continue;
        };
        let mut params = Vec::new();
        for param in &declaration.generics.params {
            if let GenericParam::Type(param) = param {
                params.push(param.ident.to_string());
            }
        }
        let mut named = Vec::new();
        for field in &fields.named {
            let Some(ident) = &field.ident else {
                continue;
            };
            named.push((ident.to_string(), field.ty.clone()));
        }
        found.push(LocalStruct {
            name: declaration.ident.to_string(),
            params,
            fields: named,
        });
    }
    found
}

fn enum_names_of(file: &syn::File) -> Vec<String> {
    file.items
        .iter()
        .filter_map(|item| match item {
            Item::Enum(declaration) => Some(declaration.ident.to_string()),
            _ => None,
        })
        .collect()
}

struct AssocCall<'a> {
    type_args: Option<&'a syn::AngleBracketedGenericArguments>,
    method: &'a syn::Ident,
}

struct ImplInfer<'a> {
    type_name: &'a str,
    params: &'a [String],
    explicit: Vec<Vec<Evidence>>,
    inferred: Vec<Vec<Evidence>>,
    methods: HashMap<String, MethodOpen>,
    structs: Vec<LocalStruct>,
    enums: Vec<String>,
}

impl ImplInfer<'_> {
    fn scan_source(&mut self, source: &str, scan: Scan) -> Result<(), FrontendError> {
        let file = parse_file(source)?;
        self.scan_items(&file.items, scan)
    }

    fn scan_items(&mut self, items: &[Item], scan: Scan) -> Result<(), FrontendError> {
        for item in items {
            match item {
                Item::Fn(function) if scan == Scan::Tests || is_test_like(function) => {
                    self.scan_function(function)?;
                }
                Item::Mod(module) => {
                    let Some((_, inner)) = &module.content else {
                        continue;
                    };
                    let inner_scan = if scan == Scan::Tests || is_test_module(module) {
                        Scan::Tests
                    } else {
                        Scan::Embedded
                    };
                    self.scan_items(inner, inner_scan)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn scan_function(&mut self, function: &ItemFn) -> Result<(), FrontendError> {
        let mut env = param_bindings(function, &self.enums);
        let mut receivers = HashSet::new();
        for arg in &function.sig.inputs {
            let FnArg::Typed(typed) = arg else {
                continue;
            };
            let Some(name) = plain_ident(&typed.pat) else {
                continue;
            };
            if self.adopt_type(&typed.ty)? {
                receivers.insert(name.to_string());
            }
        }
        self.walk_block(&function.block, &mut env, &mut receivers)
    }

    fn finish(&self) -> Result<HashMap<String, Type>, FrontendError> {
        let mut substitution = HashMap::new();
        for (index, name) in self.params.iter().enumerate() {
            let canonical = resolve_param(name, &self.merged_evidence(index))?;
            substitution.insert(name.clone(), parse_canonical(&canonical)?);
        }
        Ok(substitution)
    }

    fn merged_evidence(&self, index: usize) -> Vec<Evidence> {
        let mut evidence = evidence_bucket(&self.explicit, index).to_vec();
        let inferred = evidence_bucket(&self.inferred, index);
        if evidence.is_empty() {
            evidence.extend(inferred.iter().cloned());
            return evidence;
        }
        for item in inferred {
            if !matches!(item, Evidence::BareInt(_) | Evidence::OptionBareInt(_)) {
                evidence.push(item.clone());
            }
        }
        evidence
    }

    fn adopt_type(&mut self, ty: &Type) -> Result<bool, FrontendError> {
        let Some(app) = type_application(ty, self.type_name) else {
            return Ok(false);
        };
        if let TypeApp::Applied(args) = app {
            self.record_type_args(args)?;
        }
        Ok(true)
    }

    fn record_type_args(
        &mut self,
        args: &syn::AngleBracketedGenericArguments,
    ) -> Result<(), FrontendError> {
        if args
            .args
            .iter()
            .any(|arg| !matches!(arg, GenericArgument::Lifetime(_) | GenericArgument::Type(_)))
        {
            return Ok(());
        }
        let mut types = Vec::new();
        for arg in &args.args {
            if let GenericArgument::Type(ty) = arg {
                types.push(ty);
            }
        }
        if types.len() != self.params.len() {
            return Err(unsupported(format!(
                "struct `{}` requires {} type argument(s)",
                self.type_name,
                self.params.len()
            )));
        }
        for (index, ty) in types.iter().enumerate() {
            let shape = shape_of_type(ty, &self.enums);
            let Some(evidence) = noted(&shape, self.params)? else {
                continue;
            };
            if let Some(bucket) = self.explicit.get_mut(index) {
                bucket.push(evidence);
            }
        }
        Ok(())
    }

    fn walk_block(
        &mut self,
        block: &syn::Block,
        env: &mut HashMap<String, Binding>,
        receivers: &mut HashSet<String>,
    ) -> Result<(), FrontendError> {
        for statement in &block.stmts {
            self.walk_stmt(statement, env, receivers)?;
        }
        Ok(())
    }

    fn walk_stmt(
        &mut self,
        statement: &Stmt,
        env: &mut HashMap<String, Binding>,
        receivers: &mut HashSet<String>,
    ) -> Result<(), FrontendError> {
        match statement {
            Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    self.walk_expr(&init.expr, env, receivers)?;
                }
                let bound = plain_ident(&local.pat).map(ToString::to_string);
                let is_receiver = if let Some(ty) = ascription_type(&local.pat) {
                    self.adopt_type(ty)?
                } else {
                    local
                        .init
                        .as_ref()
                        .is_some_and(|init| self.expr_builds_receiver(&init.expr, receivers))
                };
                bind_local(local, env, &self.enums);
                if let Some(name) = bound {
                    if is_receiver {
                        receivers.insert(name);
                    } else {
                        receivers.remove(&name);
                    }
                }
                Ok(())
            }
            Stmt::Expr(expr, _) => self.walk_expr(expr, env, receivers),
            Stmt::Macro(statement) if statement.attrs.is_empty() => {
                self.walk_macro(&statement.mac, env, receivers)
            }
            _ => Ok(()),
        }
    }

    fn walk_expr(
        &mut self,
        expr: &RustExpr,
        env: &mut HashMap<String, Binding>,
        receivers: &mut HashSet<String>,
    ) -> Result<(), FrontendError> {
        let expr = strip(expr);
        match expr {
            RustExpr::Call(call) => {
                self.note_associated(call, env)?;
                for arg in &call.args {
                    self.walk_expr(arg, env, receivers)?;
                }
                Ok(())
            }
            RustExpr::MethodCall(call) => {
                self.note_method(call, env, receivers)?;
                self.walk_expr(&call.receiver, env, receivers)?;
                for arg in &call.args {
                    self.walk_expr(arg, env, receivers)?;
                }
                Ok(())
            }
            RustExpr::Macro(invocation) if invocation.attrs.is_empty() => {
                self.walk_macro(&invocation.mac, env, receivers)
            }
            RustExpr::Unary(unary) => self.walk_expr(&unary.expr, env, receivers),
            RustExpr::Binary(binary) => {
                self.walk_expr(&binary.left, env, receivers)?;
                self.walk_expr(&binary.right, env, receivers)
            }
            RustExpr::Assign(assign) => {
                self.walk_expr(&assign.left, env, receivers)?;
                self.walk_expr(&assign.right, env, receivers)
            }
            RustExpr::Reference(reference) => self.walk_expr(&reference.expr, env, receivers),
            RustExpr::Cast(cast) => self.walk_expr(&cast.expr, env, receivers),
            RustExpr::Block(block) if block.label.is_none() => {
                let mut inner_env = env.clone();
                let mut inner_receivers = receivers.clone();
                self.walk_block(&block.block, &mut inner_env, &mut inner_receivers)
            }
            RustExpr::If(if_expr) => self.walk_if(if_expr, env, receivers),
            RustExpr::While(while_expr) => self.walk_while(while_expr, env, receivers),
            RustExpr::Loop(loop_expr) => self.walk_loop(loop_expr, env, receivers),
            RustExpr::ForLoop(for_loop) => self.walk_for(for_loop, env, receivers),
            RustExpr::Match(match_expr) => self.walk_match(match_expr, env, receivers),
            RustExpr::Array(array) => {
                for element in &array.elems {
                    self.walk_expr(element, env, receivers)?;
                }
                Ok(())
            }
            RustExpr::Tuple(tuple) => {
                for element in &tuple.elems {
                    self.walk_expr(element, env, receivers)?;
                }
                Ok(())
            }
            RustExpr::Index(index) => {
                self.walk_expr(&index.expr, env, receivers)?;
                self.walk_expr(&index.index, env, receivers)
            }
            RustExpr::Field(field) => self.walk_expr(&field.base, env, receivers),
            RustExpr::Range(range) => {
                if let Some(start) = &range.start {
                    self.walk_expr(start, env, receivers)?;
                }
                if let Some(end) = &range.end {
                    self.walk_expr(end, env, receivers)?;
                }
                Ok(())
            }
            RustExpr::Closure(closure) => self.walk_expr(&closure.body, env, receivers),
            RustExpr::Let(let_expr) => self.walk_expr(&let_expr.expr, env, receivers),
            RustExpr::Repeat(repeat) => self.walk_expr(&repeat.expr, env, receivers),
            RustExpr::Return(ret) => {
                if let Some(value) = &ret.expr {
                    self.walk_expr(value, env, receivers)?;
                }
                Ok(())
            }
            RustExpr::Struct(literal) => {
                for field in &literal.fields {
                    self.walk_expr(&field.expr, env, receivers)?;
                }
                if let Some(rest) = &literal.rest {
                    self.walk_expr(rest, env, receivers)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn walk_if(
        &mut self,
        if_expr: &syn::ExprIf,
        env: &mut HashMap<String, Binding>,
        receivers: &mut HashSet<String>,
    ) -> Result<(), FrontendError> {
        self.walk_expr(&if_expr.cond, env, receivers)?;
        let mut then_env = env.clone();
        let mut then_receivers = receivers.clone();
        self.walk_block(&if_expr.then_branch, &mut then_env, &mut then_receivers)?;
        if let Some((_, else_branch)) = &if_expr.else_branch {
            let mut else_env = env.clone();
            let mut else_receivers = receivers.clone();
            self.walk_expr(else_branch, &mut else_env, &mut else_receivers)?;
        }
        Ok(())
    }

    fn walk_while(
        &mut self,
        while_expr: &syn::ExprWhile,
        env: &mut HashMap<String, Binding>,
        receivers: &mut HashSet<String>,
    ) -> Result<(), FrontendError> {
        self.walk_expr(&while_expr.cond, env, receivers)?;
        let mut inner_env = env.clone();
        let mut inner_receivers = receivers.clone();
        self.walk_block(&while_expr.body, &mut inner_env, &mut inner_receivers)
    }

    fn walk_loop(
        &mut self,
        loop_expr: &syn::ExprLoop,
        env: &mut HashMap<String, Binding>,
        receivers: &mut HashSet<String>,
    ) -> Result<(), FrontendError> {
        let mut inner_env = env.clone();
        let mut inner_receivers = receivers.clone();
        self.walk_block(&loop_expr.body, &mut inner_env, &mut inner_receivers)
    }

    fn walk_for(
        &mut self,
        for_loop: &syn::ExprForLoop,
        env: &mut HashMap<String, Binding>,
        receivers: &mut HashSet<String>,
    ) -> Result<(), FrontendError> {
        self.walk_expr(&for_loop.expr, env, receivers)?;
        let mut inner_env = env.clone();
        let mut inner_receivers = receivers.clone();
        self.walk_block(&for_loop.body, &mut inner_env, &mut inner_receivers)
    }

    fn walk_match(
        &mut self,
        match_expr: &syn::ExprMatch,
        env: &mut HashMap<String, Binding>,
        receivers: &mut HashSet<String>,
    ) -> Result<(), FrontendError> {
        self.walk_expr(&match_expr.expr, env, receivers)?;
        for arm in &match_expr.arms {
            let mut arm_env = env.clone();
            let mut arm_receivers = receivers.clone();
            if let Some((_, guard)) = &arm.guard {
                self.walk_expr(guard, &mut arm_env, &mut arm_receivers)?;
            }
            self.walk_expr(&arm.body, &mut arm_env, &mut arm_receivers)?;
        }
        Ok(())
    }

    fn walk_macro(
        &mut self,
        mac: &Macro,
        env: &mut HashMap<String, Binding>,
        receivers: &mut HashSet<String>,
    ) -> Result<(), FrontendError> {
        let Ok(parsed) =
            Punctuated::<RustExpr, Token![,]>::parse_terminated.parse2(mac.tokens.clone())
        else {
            return Ok(());
        };
        let exprs: Vec<RustExpr> = parsed.into_iter().collect();
        for expr in &exprs {
            self.walk_expr(expr, env, receivers)?;
        }
        let name = mac
            .path
            .segments
            .last()
            .map(|segment| segment.ident.to_string());
        if matches!(name.as_deref(), Some("assert_eq" | "assert_ne"))
            && let (Some(left), Some(right)) = (exprs.first(), exprs.get(1))
        {
            self.note_pair(left, right, env, receivers)?;
        }
        Ok(())
    }

    fn note_associated(
        &mut self,
        call: &ExprCall,
        env: &HashMap<String, Binding>,
    ) -> Result<(), FrontendError> {
        let Some(found) = self.associated_call(call) else {
            return Ok(());
        };
        if let Some(args) = found.type_args {
            self.record_type_args(args)?;
        }
        let Some(open) = self.methods.get(&found.method.to_string()).cloned() else {
            return Ok(());
        };
        self.constrain_args(&open.params, &call.args, env)
    }

    fn note_method(
        &mut self,
        call: &syn::ExprMethodCall,
        env: &HashMap<String, Binding>,
        receivers: &HashSet<String>,
    ) -> Result<(), FrontendError> {
        if !call.attrs.is_empty() {
            return Ok(());
        }
        let Some(name) = receiver_ident(&call.receiver) else {
            return Ok(());
        };
        if !receivers.contains(&name) {
            return Ok(());
        }
        let Some(open) = self.methods.get(&call.method.to_string()).cloned() else {
            return Ok(());
        };
        self.constrain_args(&open.params, &call.args, env)
    }

    fn note_pair(
        &mut self,
        left: &RustExpr,
        right: &RustExpr,
        env: &HashMap<String, Binding>,
        receivers: &HashSet<String>,
    ) -> Result<(), FrontendError> {
        let decided = vec![false; self.params.len()];
        if let Some(ret) = self.call_return(left, receivers) {
            let shape = shape_of_expr(right, env, &self.enums, 0)?;
            self.constrain(&ret, &shape, &decided)?;
        }
        if let Some(ret) = self.call_return(right, receivers) {
            let shape = shape_of_expr(left, env, &self.enums, 0)?;
            self.constrain(&ret, &shape, &decided)?;
        }
        Ok(())
    }

    fn constrain_args(
        &mut self,
        params: &[OpenTy],
        args: &Punctuated<RustExpr, Token![,]>,
        env: &HashMap<String, Binding>,
    ) -> Result<(), FrontendError> {
        let decided = vec![false; self.params.len()];
        for (arg, slot) in args.iter().zip(params.iter()) {
            let shape = shape_of_expr(arg, env, &self.enums, 0)?;
            self.constrain(slot, &shape, &decided)?;
        }
        Ok(())
    }

    fn associated_call<'a>(&self, call: &'a ExprCall) -> Option<AssocCall<'a>> {
        if !call.attrs.is_empty() {
            return None;
        }
        let RustExpr::Path(func) = strip(&call.func) else {
            return None;
        };
        if func.qself.is_some() || func.path.segments.len() != 2 {
            return None;
        }
        let mut segments = func.path.segments.iter();
        let type_segment = segments.next()?;
        let method_segment = segments.next()?;
        if !same_name(&type_segment.ident.to_string(), self.type_name) {
            return None;
        }
        let type_args = match &type_segment.arguments {
            PathArguments::None => None,
            PathArguments::AngleBracketed(args) => Some(args),
            PathArguments::Parenthesized(_) => return None,
        };
        Some(AssocCall {
            type_args,
            method: &method_segment.ident,
        })
    }

    fn call_return(&self, expr: &RustExpr, receivers: &HashSet<String>) -> Option<OpenTy> {
        match strip(expr) {
            RustExpr::MethodCall(call) => {
                if !call.attrs.is_empty() {
                    return None;
                }
                let name = receiver_ident(&call.receiver)?;
                if !receivers.contains(&name) {
                    return None;
                }
                self.methods
                    .get(&call.method.to_string())
                    .map(|open| open.ret.clone())
            }
            RustExpr::Call(call) => {
                let found = self.associated_call(call)?;
                self.methods
                    .get(&found.method.to_string())
                    .map(|open| open.ret.clone())
            }
            _ => None,
        }
    }

    fn expr_builds_receiver(&self, expr: &RustExpr, receivers: &HashSet<String>) -> bool {
        match strip(expr) {
            RustExpr::Call(call) => self.associated_call(call).is_some(),
            RustExpr::Struct(literal) => literal
                .path
                .segments
                .last()
                .is_some_and(|segment| same_name(&segment.ident.to_string(), self.type_name)),
            RustExpr::Reference(reference) => self.expr_builds_receiver(&reference.expr, receivers),
            other => receiver_ident(other).is_some_and(|name| receivers.contains(&name)),
        }
    }

    fn constrain(
        &mut self,
        open: &OpenTy,
        shape: &Shape,
        decided: &[bool],
    ) -> Result<(), FrontendError> {
        match open {
            OpenTy::Concrete | OpenTy::Opaque => Ok(()),
            OpenTy::Param(name) => {
                let Some(index) = self.params.iter().position(|param| param == name) else {
                    return Ok(());
                };
                if decided.get(index).is_some_and(|flag| *flag) {
                    return Ok(());
                }
                if let Some(evidence) = noted(shape, self.params)?
                    && let Some(bucket) = self.inferred.get_mut(index)
                {
                    bucket.push(evidence);
                }
                Ok(())
            }
            OpenTy::Option(inner) => match shape {
                Shape::Option(inner_shape) => self.constrain(inner, inner_shape, decided),
                _ => Ok(()),
            },
            OpenTy::Apply { name, args } => self.constrain_apply(name, args, shape, decided),
        }
    }

    fn constrain_apply(
        &mut self,
        name: &str,
        args: &[OpenTy],
        shape: &Shape,
        decided: &[bool],
    ) -> Result<(), FrontendError> {
        let Shape::Struct {
            name: literal_name,
            fields: literal_fields,
        } = shape
        else {
            return Ok(());
        };
        if literal_name != name {
            return Ok(());
        }
        let Some(decl) = self.structs.iter().find(|decl| decl.name == name).cloned() else {
            return Ok(());
        };
        if decl.params.len() != args.len() {
            return Ok(());
        }
        for (field_name, field_ty) in &decl.fields {
            let Some((_, field_shape)) = literal_fields
                .iter()
                .find(|(literal_field, _)| literal_field == field_name)
            else {
                continue;
            };
            let opened = open_in_struct(field_ty, &decl.params, args, self.params);
            self.constrain(&opened, field_shape, decided)?;
        }
        Ok(())
    }
}

fn evidence_bucket(buckets: &[Vec<Evidence>], index: usize) -> &[Evidence] {
    match buckets.get(index) {
        Some(bucket) => bucket.as_slice(),
        None => &[],
    }
}

enum TypeApp<'a> {
    Bare,
    Applied(&'a syn::AngleBracketedGenericArguments),
}

fn type_application<'a>(ty: &'a Type, type_name: &str) -> Option<TypeApp<'a>> {
    let ty = peel_ref_ty(ty);
    let Type::Path(path) = ty else {
        return None;
    };
    if path.qself.is_some() || path.path.leading_colon.is_some() || path.path.segments.len() != 1 {
        return None;
    }
    let segment = path.path.segments.first()?;
    if !same_name(&segment.ident.to_string(), type_name) {
        return None;
    }
    match &segment.arguments {
        PathArguments::None => Some(TypeApp::Bare),
        PathArguments::AngleBracketed(args) => Some(TypeApp::Applied(args)),
        PathArguments::Parenthesized(_) => None,
    }
}

fn ascription_type(pat: &Pat) -> Option<&Type> {
    match pat {
        Pat::Type(typed) => Some(&typed.ty),
        Pat::Paren(inner) => ascription_type(&inner.pat),
        Pat::Reference(inner) => ascription_type(&inner.pat),
        _ => None,
    }
}

fn receiver_ident(expr: &RustExpr) -> Option<String> {
    match strip(expr) {
        RustExpr::Reference(reference) => receiver_ident(&reference.expr),
        other => simple_ident(other),
    }
}

/// An inherent impl whose self type is one path segment.
///
/// An impl with type or lifetime parameters is included even when the self
/// type carries arguments (`Store<K>`, `Counter<'a>`). Const parameters, a
/// where clause with no type or lifetime parameter, and a self type that
/// already names concrete arguments (`Store<i64>`) stay hidden.
fn inherent_self_ident(imp: &syn::ItemImpl) -> Option<&syn::Ident> {
    if imp.trait_.is_some() {
        return None;
    }
    let Type::Path(path) = imp.self_ty.as_ref() else {
        return None;
    };
    if path.qself.is_some() || path.path.leading_colon.is_some() || path.path.segments.len() != 1 {
        return None;
    }
    let segment = path.path.segments.first()?;
    if impl_has_type_or_lifetime(imp) {
        return Some(&segment.ident);
    }
    if impl_has_generics(imp) || !matches!(segment.arguments, PathArguments::None) {
        return None;
    }
    Some(&segment.ident)
}

fn impl_has_type_or_lifetime(imp: &syn::ItemImpl) -> bool {
    imp.generics
        .params
        .iter()
        .any(|param| matches!(param, GenericParam::Type(_) | GenericParam::Lifetime(_)))
}

fn impl_has_generics(imp: &syn::ItemImpl) -> bool {
    !imp.generics.params.is_empty()
        || imp.generics.where_clause.is_some()
        || imp.generics.lt_token.is_some()
}

fn has_receiver(signature: &syn::Signature) -> bool {
    signature
        .inputs
        .iter()
        .any(|input| matches!(input, FnArg::Receiver(_)))
}

/// How the first parameter takes the method's receiver, if it is one.
enum ReceiverForm {
    /// `&self`.
    Shared,
    /// `&mut self`.
    Mut,
    /// `self` or `mut self`.
    Value,
    /// No receiver parameter.
    None,
}

fn receiver_form(signature: &syn::Signature) -> ReceiverForm {
    let Some(FnArg::Receiver(receiver)) = signature.inputs.first() else {
        return ReceiverForm::None;
    };
    if receiver.reference.is_none() {
        return ReceiverForm::Value;
    }
    if receiver.mutability.is_some() {
        ReceiverForm::Mut
    } else {
        ReceiverForm::Shared
    }
}

/// The one self type `target` is an `&self` method on, honouring `type_filter`.
///
/// Mirrors the choice [`select_method`] makes, so the caller can
/// specialize that type before selecting the method itself.
fn one_method_type(
    file: &syn::File,
    target: &str,
    type_filter: Option<&str>,
) -> Result<String, FrontendError> {
    let mut names: Vec<String> = Vec::new();
    for (type_name, _) in method_refs(file, target) {
        let name = type_name.to_string();
        if type_filter.is_some_and(|wanted| !same_name(&name, wanted)) {
            continue;
        }
        if !names.iter().any(|seen| same_name(seen, &name)) {
            names.push(name);
        }
    }
    match names.as_slice() {
        [name] => Ok(name.clone()),
        [] => Err(unsupported(format!(
            "expected exactly one definition of `{target}`"
        ))),
        several => Err(unsupported(format!(
            "method `{target}` is defined on several types ({}); pass --type to choose",
            several.join(", ")
        ))),
    }
}

fn select_method(
    file: &syn::File,
    target: &str,
    type_filter: Option<&str>,
) -> Result<ItemFn, FrontendError> {
    let matches: Vec<(&syn::Ident, &syn::ImplItemFn)> = method_refs(file, target)
        .into_iter()
        .filter(|(type_name, _)| {
            type_filter.is_none_or(|wanted| same_name(&type_name.to_string(), wanted))
        })
        .collect();
    match matches.as_slice() {
        [(type_name, function)] => Ok(prepare_method(type_name, function)),
        [] => Err(unsupported(format!(
            "expected exactly one definition of `{target}`"
        ))),
        several => {
            let mut names = Vec::new();
            for (type_name, _) in several {
                let name = type_name.to_string();
                if !names.iter().any(|seen: &String| same_name(seen, &name)) {
                    names.push(name);
                }
            }
            if names.len() > 1 {
                Err(unsupported(format!(
                    "method `{target}` is defined on several types ({}); pass --type to choose",
                    names.join(", ")
                )))
            } else {
                Err(unsupported(format!(
                    "expected exactly one definition of `{target}`"
                )))
            }
        }
    }
}

fn method_refs<'a>(
    file: &'a syn::File,
    target: &str,
) -> Vec<(&'a syn::Ident, &'a syn::ImplItemFn)> {
    let mut found = Vec::new();
    for item in &file.items {
        let Item::Impl(imp) = item else {
            continue;
        };
        let Some(type_name) = inherent_self_ident(imp) else {
            continue;
        };
        if !file_declares_type(file, type_name) || is_map_state_struct(file, type_name) {
            continue;
        }
        for impl_item in &imp.items {
            let syn::ImplItem::Fn(function) = impl_item else {
                continue;
            };
            if !same_name(&function.sig.ident.to_string(), target) {
                continue;
            }
            if !matches!(receiver_form(&function.sig), ReceiverForm::Shared) {
                continue;
            }
            found.push((type_name, function));
        }
    }
    found
}

fn out_of_scope_receivers<'a>(
    file: &'a syn::File,
    target: &str,
    type_filter: Option<&str>,
) -> Vec<(&'a syn::Ident, ReceiverForm)> {
    let mut found = Vec::new();
    for item in &file.items {
        let Item::Impl(imp) = item else {
            continue;
        };
        let Some(type_name) = inherent_self_ident(imp) else {
            continue;
        };
        if !file_declares_type(file, type_name) || is_map_state_struct(file, type_name) {
            continue;
        }
        if type_filter.is_some_and(|wanted| !same_name(&type_name.to_string(), wanted)) {
            continue;
        }
        for impl_item in &imp.items {
            let syn::ImplItem::Fn(function) = impl_item else {
                continue;
            };
            if !same_name(&function.sig.ident.to_string(), target) {
                continue;
            }
            let form = receiver_form(&function.sig);
            if matches!(form, ReceiverForm::Mut | ReceiverForm::Value) {
                found.push((type_name, form));
            }
        }
    }
    found
}

/// A struct with a `HashMap` or `BTreeMap` field stays on the state route.
fn is_map_state_struct(file: &syn::File, name: &syn::Ident) -> bool {
    file.items.iter().any(|item| {
        let Item::Struct(declaration) = item else {
            return false;
        };
        if declaration.ident != *name {
            return false;
        }
        let Fields::Named(fields) = &declaration.fields else {
            return false;
        };
        fields.named.iter().any(|field| type_is_map(&field.ty))
    })
}

fn type_is_map(ty: &Type) -> bool {
    let Type::Path(path) = peel_type(ty) else {
        return false;
    };
    let Some(segment) = path.path.segments.last() else {
        return false;
    };
    let name = segment.ident.to_string();
    name == "HashMap" || name == "BTreeMap"
}

fn prepare_method(type_name: &syn::Ident, function: &syn::ImplItemFn) -> ItemFn {
    let mut function = method_item_to_fn(type_name, function);
    RewriteSelf { type_name }.visit_item_fn_mut(&mut function);
    function
}

/// Drops the receiver and prepends an owned `self: Type` parameter.
///
/// `self` stays the parameter name, so `self.field` and `match self`
/// are uses of that argument. The parameter is built as a typed
/// pattern: parsing `self: Type` from source yields a receiver.
fn method_item_to_fn(type_name: &syn::Ident, function: &syn::ImplItemFn) -> ItemFn {
    let mut item = assoc_item_to_fn(function);
    let mut inputs = Punctuated::new();
    inputs.push(owned_self_parameter(type_name));
    for arg in item
        .sig
        .inputs
        .iter()
        .filter(|arg| !matches!(arg, FnArg::Receiver(_)))
    {
        inputs.push(arg.clone());
    }
    item.sig.inputs = inputs;
    item
}

fn owned_self_parameter(type_name: &syn::Ident) -> FnArg {
    let span = type_name.span();
    FnArg::Typed(syn::PatType {
        attrs: Vec::new(),
        pat: Box::new(Pat::Ident(syn::PatIdent {
            attrs: Vec::new(),
            by_ref: None,
            mutability: None,
            ident: syn::Ident::new("self", span),
            subpat: None,
        })),
        colon_token: <Token![:]>::default(),
        ty: Box::new(Type::Path(syn::TypePath {
            qself: None,
            path: syn::Path::from(type_name.clone()),
        })),
    })
}

fn file_declares_type(file: &syn::File, name: &syn::Ident) -> bool {
    file.items.iter().any(|item| match item {
        Item::Struct(declaration) => declaration.ident == *name,
        Item::Enum(declaration) => declaration.ident == *name,
        _ => false,
    })
}

fn prepare_associated(
    file: &syn::File,
    type_name: &syn::Ident,
    function: &syn::ImplItemFn,
) -> Result<ItemFn, FrontendError> {
    if !file_declares_type(file, type_name) && signature_mentions_self(&function.sig) {
        return Err(unsupported(format!(
            "`Self` in the signature of `{}` is read only when `{type_name}` is a struct or enum declared in the same file",
            function.sig.ident
        )));
    }
    let mut function = assoc_item_to_fn(function);
    RewriteSelf { type_name }.visit_item_fn_mut(&mut function);
    Ok(function)
}

fn assoc_item_to_fn(function: &syn::ImplItemFn) -> ItemFn {
    ItemFn {
        attrs: function.attrs.clone(),
        vis: function.vis.clone(),
        sig: function.sig.clone(),
        block: Box::new(function.block.clone()),
    }
}

/// Reads `Self` in one associated function as the impl's self type.
struct RewriteSelf<'a> {
    type_name: &'a syn::Ident,
}

impl VisitMut for RewriteSelf<'_> {
    fn visit_path_mut(&mut self, path: &mut syn::Path) {
        if path.leading_colon.is_none()
            && let Some(first) = path.segments.first_mut()
            && first.ident == "Self"
        {
            first.ident = self.type_name.clone();
        }
        syn::visit_mut::visit_path_mut(self, path);
    }
}

fn signature_mentions_self(signature: &syn::Signature) -> bool {
    let in_inputs = signature.inputs.iter().any(|arg| match arg {
        FnArg::Typed(arg) => type_mentions_self(&arg.ty),
        FnArg::Receiver(_) => false,
    });
    if in_inputs {
        return true;
    }
    match &signature.output {
        ReturnType::Type(_, ty) => type_mentions_self(ty),
        ReturnType::Default => false,
    }
}

fn type_mentions_self(ty: &Type) -> bool {
    struct FindSelf {
        found: bool,
    }
    impl<'ast> Visit<'ast> for FindSelf {
        fn visit_path(&mut self, path: &'ast syn::Path) {
            if path.leading_colon.is_none()
                && path
                    .segments
                    .first()
                    .is_some_and(|segment| segment.ident == "Self")
            {
                self.found = true;
                return;
            }
            syn::visit::visit_path(self, path);
        }
    }
    let mut find = FindSelf { found: false };
    find.visit_type(ty);
    find.found
}

fn file_functions(file: &syn::File) -> Result<Vec<&ItemFn>, FrontendError> {
    file.items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(function) => Some(Ok(function)),
            // Enums and structs are collected separately. A use item
            // declares neither a function nor a type, and the names it
            // introduces are not resolved. An impl block is likewise
            // not a free function: associated functions are read by
            // `parse_instantiated_assoc`, `&self` methods by
            // `parse_instantiated_method`, and skipping the block here
            // keeps a free function diagnosable in a file that also
            // has impls.
            Item::Enum(_) | Item::Struct(_) | Item::Use(_) | Item::Impl(_) => None,
            // A #[cfg(test)] module is test code, not part of the
            // implementation: it never hides a second definition of
            // the target, and parse_embedded_tests reads it separately.
            Item::Mod(module) if is_test_module(module) => None,
            _ => Some(Err(unsupported(
                "expected only top-level functions, enum declarations, and struct declarations",
            ))),
        })
        .collect()
}

/// Whether a module is marked `#[cfg(test)]`.
fn is_test_module(module: &syn::ItemMod) -> bool {
    module.attrs.iter().any(|attr| {
        matches!(&attr.meta, syn::Meta::List(list) if list.path.is_ident("cfg")
        && list.tokens.clone().into_iter().any(|tree| {
            matches!(tree, proc_macro2::TokenTree::Ident(ident) if ident == "test")
        }))
    })
}

/// Raw declarations in one file, plus the ones lowered because something demanded them.
///
/// Lowering is on demand. An unreferenced declaration cannot make a
/// diagnosis unavailable. Two declarations of one name are an error only
/// when that name is demanded, and the wording matches the old file-wide
/// check: duplicate enums first, then any other shared type name.
struct DeclEnv<'a> {
    enums: Vec<&'a ItemEnum>,
    structs: Vec<&'a ItemStruct>,
    /// Declarations cloned from other files of the same crate. Project
    /// mode only. They are owned so the file's lifetime stays one file.
    owned_enums: Vec<ItemEnum>,
    owned_structs: Vec<ItemStruct>,
    lowered_enums: Vec<Ty>,
    lowered_structs: Vec<StructDecl>,
    enum_names: Vec<String>,
    /// Names whose lowering is in progress, so a struct field that names
    /// its own struct does not recurse.
    pending: HashSet<String>,
    /// Names copied from another file of the crate. A lowering failure of
    /// one of these is not a failure of a declaration this file owns.
    external: HashSet<String>,
    /// The active demand failed while lowering a declaration in `external`,
    /// including when a local declaration failed only because it demanded one.
    external_cause: bool,
    /// Present only in project mode. Vocabulary-only functions never
    /// consult it, so building it does not walk the module tree.
    index: Option<CrateIndex>,
    module_file: Option<std::path::PathBuf>,
}

impl<'a> DeclEnv<'a> {
    fn empty() -> DeclEnv<'static> {
        DeclEnv {
            enums: Vec::new(),
            structs: Vec::new(),
            owned_enums: Vec::new(),
            owned_structs: Vec::new(),
            lowered_enums: Vec::new(),
            lowered_structs: Vec::new(),
            enum_names: Vec::new(),
            pending: HashSet::new(),
            external: HashSet::new(),
            external_cause: false,
            index: None,
            module_file: None,
        }
    }

    fn from_file(file: &'a syn::File) -> Self {
        let mut enums = Vec::new();
        let mut structs = Vec::new();
        for item in &file.items {
            match item {
                Item::Enum(declaration) => enums.push(declaration),
                Item::Struct(declaration) => structs.push(declaration),
                _ => {}
            }
        }
        Self {
            enums,
            structs,
            owned_enums: Vec::new(),
            owned_structs: Vec::new(),
            lowered_enums: Vec::new(),
            lowered_structs: Vec::new(),
            enum_names: Vec::new(),
            pending: HashSet::new(),
            external: HashSet::new(),
            external_cause: false,
            index: None,
            module_file: None,
        }
    }

    /// Attaches a project-mode index. File mode leaves both fields empty,
    /// and same-file cfg is then ignored, as it was before project lookup.
    fn attach_project(&mut self, project: Option<ProjectDecls<'_>>) {
        let Some(project) = project else {
            return;
        };
        self.index = Some(CrateIndex::new(project.root));
        self.module_file = Some(project.module_file.to_path_buf());
    }

    fn enums(&self) -> &[Ty] {
        &self.lowered_enums
    }

    fn structs(&self) -> &[StructDecl] {
        &self.lowered_structs
    }

    fn enum_names(&self) -> &[String] {
        &self.enum_names
    }

    /// Lowers declarations the target function names.
    ///
    /// Signature names (arguments, the return type, and `self`) keep a
    /// lowering failure, including one copied from another file. Body
    /// names do not: an external failure there is the same miss a name
    /// absent from this file used to be.
    fn demand_function(&mut self, function: &ItemFn) -> Result<(), FrontendError> {
        for name in signature_names(function) {
            self.demand_name(&name)?;
        }
        self.demand_body(function)
    }

    /// Lowers declarations named in the body. External lowering failures
    /// are skipped; the body reader then counts an extraction limit when
    /// it actually needed the type.
    fn demand_body(&mut self, function: &ItemFn) -> Result<(), FrontendError> {
        for name in body_names(function) {
            self.demand_degraded(&name)?;
        }
        Ok(())
    }

    /// Lowers declarations named by test literals.
    ///
    /// The test source is read as test code, except functions that are
    /// also defined in the implementation: project mode concatenates
    /// those files into the test text, and a sibling function must not
    /// reintroduce file-wide toxicity. Embedded `#[test]` items and
    /// `#[cfg(test)]` modules in the implementation are read too. A test
    /// source that does not parse is left to the test reader.
    fn demand_tests(&mut self, tests: &str, implementation: &str) -> Result<(), FrontendError> {
        let impl_fns = function_names(implementation);
        if let Ok(file) = parse_file(tests) {
            self.demand_test_items(&file.items, &impl_fns, false)?;
        }
        if let Ok(file) = parse_file(implementation) {
            self.demand_test_items(&file.items, &impl_fns, false)?;
        }
        Ok(())
    }

    fn demand_test_items(
        &mut self,
        items: &[Item],
        impl_fns: &HashSet<String>,
        in_test_module: bool,
    ) -> Result<(), FrontendError> {
        for item in items {
            match item {
                Item::Fn(function) => {
                    let name = function.sig.ident.to_string();
                    let reads_as_test =
                        is_test_like(function) || in_test_module || !impl_fns.contains(&name);
                    if reads_as_test {
                        // A test is a sample, not the target signature.
                        // An external lowering failure skips that demand.
                        self.demand_sample(function)?;
                    }
                }
                Item::Mod(module) => {
                    let Some((_, inner)) = &module.content else {
                        continue;
                    };
                    let nested = in_test_module || is_test_module(module);
                    self.demand_test_items(inner, impl_fns, nested)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn demand_name(&mut self, name: &str) -> Result<(), FrontendError> {
        if self.has_lowered(name) || self.pending.contains(name) {
            return Ok(());
        }
        let kind = self.kind_of(name)?;
        let pulled = self.external.contains(name);
        self.pending.insert(name.to_owned());
        let result = match kind {
            DeclKind::Missing => Ok(()),
            DeclKind::Cfg => Err(cfg_indeterminate(name)),
            DeclKind::Enum => self.lower_enum_named(name),
            DeclKind::Struct => self.lower_struct_named(name),
        };
        self.pending.remove(name);
        if result.is_err() && (pulled || self.external_cause) {
            self.external_cause = true;
        }
        result
    }

    /// Demands `name` for a use that is not the target's own signature.
    ///
    /// A lowering failure of a declaration copied from another file is
    /// dropped. The name stays unlowered, which is how a name this file
    /// does not declare was treated before cross-file lookup. A failure
    /// of a declaration in this file still surfaces. Resolution failures
    /// (cfg, ambiguous module, duplicate name) are not lowering failures
    /// and still surface.
    fn demand_degraded(&mut self, name: &str) -> Result<(), FrontendError> {
        let saved = self.external_cause;
        self.external_cause = false;
        let result = self.demand_name(name);
        let caused = self.external_cause;
        self.external_cause = saved || caused;
        if caused {
            return Ok(());
        }
        result
    }

    /// Every name a sample (a test function) mentions, signature included.
    ///
    /// The sample is not the target. An external lowering failure skips
    /// the sample's demand instead of making the target unavailable.
    fn demand_sample(&mut self, function: &ItemFn) -> Result<(), FrontendError> {
        for name in referenced_names(function) {
            self.demand_degraded(&name)?;
        }
        Ok(())
    }

    /// Local classification, then a project-mode lookup when this file
    /// has no kept declaration of `name`.
    fn kind_of(&mut self, name: &str) -> Result<DeclKind, FrontendError> {
        let kind = self.classify(name)?;
        if matches!(kind, DeclKind::Missing) {
            self.pull_external(name)
        } else {
            Ok(kind)
        }
    }

    /// Duplicate enums, then any other shared type name. The same order
    /// `demand_name` used when every declaration was lowered up front.
    ///
    /// With a project index, a same-file item whose cfg is not known true
    /// is not counted. If every local item of `name` was dropped that way,
    /// the kind is [`DeclKind::Cfg`] rather than missing.
    fn classify(&self, name: &str) -> Result<DeclKind, FrontendError> {
        let enum_count = self.kept_enum_count(name);
        let struct_count = self.kept_struct_count(name);
        if enum_count == 0 && struct_count == 0 {
            if self.cfg_blocked(name) {
                return Ok(DeclKind::Cfg);
            }
            return Ok(DeclKind::Missing);
        }
        if enum_count >= 2 {
            return Err(unsupported(format!("duplicate enum definition `{name}`")));
        }
        // One enum and one struct, or two structs. Two enums already returned.
        if struct_count >= 2 || (enum_count == 1 && struct_count == 1) {
            return Err(unsupported(format!("duplicate type name `{name}`")));
        }
        if enum_count == 1 {
            Ok(DeclKind::Enum)
        } else {
            Ok(DeclKind::Struct)
        }
    }

    fn kept_enum_count(&self, name: &str) -> usize {
        let local = self
            .enums
            .iter()
            .filter(|item| self.keeps(&item.attrs) && item.ident == name)
            .count();
        let owned = self
            .owned_enums
            .iter()
            .filter(|item| item.ident == name)
            .count();
        local.saturating_add(owned)
    }

    fn kept_struct_count(&self, name: &str) -> usize {
        let local = self
            .structs
            .iter()
            .filter(|item| self.keeps(&item.attrs) && item.ident == name)
            .count();
        let owned = self
            .owned_structs
            .iter()
            .filter(|item| item.ident == name)
            .count();
        local.saturating_add(owned)
    }

    /// File mode keeps every item. Project mode keeps an item only when
    /// its cfg is known to be true.
    fn keeps(&self, attrs: &[syn::Attribute]) -> bool {
        self.index.as_ref().is_none_or(|index| index.keeps(attrs))
    }

    fn cfg_blocked(&self, name: &str) -> bool {
        if self.index.is_none() {
            return false;
        }
        let enum_blocked = self
            .enums
            .iter()
            .any(|item| item.ident == name && !self.keeps(&item.attrs));
        let struct_blocked = self
            .structs
            .iter()
            .any(|item| item.ident == name && !self.keeps(&item.attrs));
        enum_blocked || struct_blocked
    }

    fn names_a_decl(&self, name: &str) -> bool {
        self.enums
            .iter()
            .any(|item| self.keeps(&item.attrs) && item.ident == name)
            || self
                .structs
                .iter()
                .any(|item| self.keeps(&item.attrs) && item.ident == name)
            || self.owned_enums.iter().any(|item| item.ident == name)
            || self.owned_structs.iter().any(|item| item.ident == name)
    }

    /// The raw declaration carries a lifetime parameter.
    ///
    /// Lowering such a declaration fails on its own; this check is for a
    /// function lifetime that names the same type before that failure is the
    /// one a caller sees.
    fn declaration_has_lifetime(&self, name: &str) -> bool {
        let on_struct = self.structs.iter().any(|item| {
            self.keeps(&item.attrs)
                && item.ident == name
                && generics_declare_lifetime(&item.generics)
        }) || self
            .owned_structs
            .iter()
            .any(|item| item.ident == name && generics_declare_lifetime(&item.generics));
        let on_enum = self.enums.iter().any(|item| {
            self.keeps(&item.attrs)
                && item.ident == name
                && generics_declare_lifetime(&item.generics)
        }) || self
            .owned_enums
            .iter()
            .any(|item| item.ident == name && generics_declare_lifetime(&item.generics));
        on_struct || on_enum
    }

    fn lowered_enum(&self, name: &str) -> Option<&Ty> {
        let index = self.enum_names.iter().position(|found| found == name)?;
        self.lowered_enums.get(index)
    }

    /// A declared type used as a payload. A name already on `pending` is a
    /// cycle; that check has to precede [`Self::demand_name`], which
    /// returns `Ok` for a name it is already lowering.
    fn declared_payload(&mut self, name: &str) -> Result<Ty, FrontendError> {
        if self.pending.contains(name) {
            return Err(unsupported(recursive_payload(name)));
        }
        match self.kind_of(name)? {
            DeclKind::Missing => Err(unsupported(PAYLOAD_FIELD)),
            DeclKind::Cfg => Err(cfg_indeterminate(name)),
            DeclKind::Enum => self.enum_payload(name),
            DeclKind::Struct => self.struct_payload(name),
        }
    }

    fn enum_payload(&mut self, name: &str) -> Result<Ty, FrontendError> {
        if self.pending.contains(name) {
            return Err(unsupported(recursive_payload(name)));
        }
        self.demand_name(name)?;
        let Some(ty) = self.lowered_enum(name).cloned() else {
            return Err(unsupported(PAYLOAD_FIELD));
        };
        if enum_is_shallow(&ty) {
            Ok(ty)
        } else {
            Err(unsupported(nested_payload(name)))
        }
    }

    fn struct_payload(&mut self, name: &str) -> Result<Ty, FrontendError> {
        if self.pending.contains(name) {
            return Err(unsupported(recursive_payload(name)));
        }
        let declaration = if let Some(item) = self
            .structs
            .iter()
            .copied()
            .find(|item| self.keeps(&item.attrs) && item.ident == name)
        {
            item.clone()
        } else if let Some(item) = self.owned_structs.iter().find(|item| item.ident == name) {
            item.clone()
        } else {
            return Err(unsupported(PAYLOAD_FIELD));
        };
        self.pending.insert(name.to_owned());
        let result = struct_payload_from(&declaration, self);
        self.pending.remove(name);
        result
    }

    fn has_lowered(&self, name: &str) -> bool {
        self.enum_names.iter().any(|found| found == name)
            || self.lowered_structs.iter().any(|decl| decl.name == name)
    }

    fn lower_enum_named(&mut self, name: &str) -> Result<(), FrontendError> {
        let declaration = if let Some(item) = self
            .enums
            .iter()
            .copied()
            .find(|item| self.keeps(&item.attrs) && item.ident == name)
        {
            item.clone()
        } else if let Some(item) = self.owned_enums.iter().find(|item| item.ident == name) {
            item.clone()
        } else {
            return Ok(());
        };
        let ty = lower_enum(&declaration, self)?;
        self.enum_names.push(declaration.ident.to_string());
        self.lowered_enums.push(ty);
        Ok(())
    }

    fn lower_struct_named(&mut self, name: &str) -> Result<(), FrontendError> {
        let declaration = if let Some(item) = self
            .structs
            .iter()
            .copied()
            .find(|item| self.keeps(&item.attrs) && item.ident == name)
        {
            item.clone()
        } else if let Some(item) = self.owned_structs.iter().find(|item| item.ident == name) {
            item.clone()
        } else {
            return Ok(());
        };
        let decl = lower_struct(&declaration)?;
        let referenced: Vec<String> = decl
            .fields
            .iter()
            .flat_map(|(_, ty)| names_in_type(ty))
            .collect();
        self.lowered_structs.push(decl);
        for referenced_name in referenced {
            self.demand_name(&referenced_name)?;
        }
        Ok(())
    }

    /// Copies one declaration from another module of the same crate.
    ///
    /// `local` is the name the function uses. A renamed import (`use Tok as
    /// Word`) is stored under `Word` so the signature and the patterns agree.
    /// The index is taken out for the lookup so the owned vectors can be
    /// filled afterwards without borrowing `self` twice.
    fn pull_external(&mut self, local: &str) -> Result<DeclKind, FrontendError> {
        if is_vocabulary(local) {
            return Ok(DeclKind::Missing);
        }
        let Some(index) = self.index.take() else {
            return Ok(DeclKind::Missing);
        };
        let Some(file) = self.module_file.clone() else {
            self.index = Some(index);
            return Ok(DeclKind::Missing);
        };
        let resolved = index
            .module_of(&file)
            .map(|module| index.resolve_type(module, &[local.to_owned()]));
        let cloned = match &resolved {
            Some(Resolve::Enum { module, name }) => {
                index.clone_enum(*module, name).map(ClonedDecl::Enum)
            }
            Some(Resolve::Struct { module, name }) => {
                index.clone_struct(*module, name).map(ClonedDecl::Struct)
            }
            _ => None,
        };
        self.index = Some(index);
        let Some(resolved) = resolved else {
            return Ok(DeclKind::Missing);
        };
        self.store_clone(local, resolved, cloned)
    }

    fn store_clone(
        &mut self,
        local: &str,
        resolved: Resolve,
        cloned: Option<ClonedDecl>,
    ) -> Result<DeclKind, FrontendError> {
        match resolved {
            Resolve::Missing => Ok(DeclKind::Missing),
            Resolve::Cfg { path } => Err(cfg_indeterminate(&path)),
            Resolve::Ambiguous { name } => Err(unsupported(ambiguous_module_reason(&name))),
            Resolve::Duplicate { name } => {
                Err(unsupported(format!("duplicate type name `{name}`")))
            }
            Resolve::Enum { .. } => {
                if let Some(ClonedDecl::Enum(mut item)) = cloned
                    && !self.names_a_decl(local)
                {
                    rename_ident(&mut item.ident, local);
                    self.owned_enums.push(item);
                    self.external.insert(local.to_owned());
                }
                Ok(DeclKind::Enum)
            }
            Resolve::Struct { .. } => {
                if let Some(ClonedDecl::Struct(mut item)) = cloned
                    && !self.names_a_decl(local)
                {
                    rename_ident(&mut item.ident, local);
                    self.owned_structs.push(item);
                    self.external.insert(local.to_owned());
                }
                Ok(DeclKind::Struct)
            }
        }
    }

    fn store_item(&mut self, cloned: ClonedDecl) {
        match cloned {
            ClonedDecl::Enum(item) => {
                let name = item.ident.to_string();
                if !self.names_a_decl(&name) {
                    self.owned_enums.push(item);
                    self.external.insert(name);
                }
            }
            ClonedDecl::Struct(item) => {
                let name = item.ident.to_string();
                if !self.names_a_decl(&name) {
                    self.owned_structs.push(item);
                    self.external.insert(name);
                }
            }
        }
    }
}

enum ClonedDecl {
    Enum(ItemEnum),
    Struct(ItemStruct),
}

/// Names a signature, a body, or a type mentions: variant-path qualifiers,
/// struct-literal types, and type-path constructors.
struct NameCollector {
    names: Vec<String>,
}

impl NameCollector {
    fn push_last(&mut self, path: &syn::Path) {
        if let Some(segment) = path.segments.last() {
            self.names.push(segment.ident.to_string());
        }
    }

    /// Every segment. A struct literal is `Wrap` or `Enum::Variant { .. }`,
    /// and a tuple-variant pattern is `Enum::Variant(..)`; the type name is
    /// not always the last segment, and a segment that is not a declaration
    /// is ignored later.
    fn push_all(&mut self, path: &syn::Path) {
        for segment in &path.segments {
            self.names.push(segment.ident.to_string());
        }
    }

    fn push_qualifier(&mut self, path: &syn::Path) {
        // The type in `Enum::Variant` is the segment before the last.
        let Some(qualifier) = path.segments.iter().rev().nth(1) else {
            return;
        };
        self.names.push(qualifier.ident.to_string());
    }
}

impl<'ast> Visit<'ast> for NameCollector {
    fn visit_type_path(&mut self, path: &'ast syn::TypePath) {
        self.push_last(&path.path);
        syn::visit::visit_type_path(self, path);
    }

    fn visit_expr_struct(&mut self, expr: &'ast syn::ExprStruct) {
        self.push_all(&expr.path);
        syn::visit::visit_expr_struct(self, expr);
    }

    fn visit_expr_path(&mut self, expr: &'ast syn::ExprPath) {
        // `Pat::Path` is an `ExprPath` in this syn, so a pattern
        // `Enum::Variant` arrives here too.
        self.push_qualifier(&expr.path);
        syn::visit::visit_expr_path(self, expr);
    }

    fn visit_pat_struct(&mut self, pat: &'ast syn::PatStruct) {
        self.push_all(&pat.path);
        syn::visit::visit_pat_struct(self, pat);
    }

    fn visit_pat_tuple_struct(&mut self, pat: &'ast syn::PatTupleStruct) {
        self.push_all(&pat.path);
        syn::visit::visit_pat_tuple_struct(self, pat);
    }
}

/// A multi-segment path needs the crate index. `Tok::Word` is one, so a
/// function that only mentions `i64` does not.
fn function_needs_rewrite(function: &ItemFn) -> bool {
    struct Finder {
        needed: bool,
    }
    impl Visit<'_> for Finder {
        fn visit_path(&mut self, path: &syn::Path) {
            if self.needed {
                return;
            }
            if path.leading_colon.is_none() && path.segments.len() > 1 {
                self.needed = true;
                return;
            }
            syn::visit::visit_path(self, path);
        }
    }
    let mut finder = Finder { needed: false };
    finder.visit_item_fn(function);
    finder.needed
}

/// Rewrites module paths to the declaration's own name and copies those
/// declarations into `decls`. A cfg-dropped path fails here, before the
/// signature allowlist can call the name missing.
fn rewrite_paths(function: &mut ItemFn, decls: &mut DeclEnv<'_>) -> Result<(), FrontendError> {
    let Some(index) = decls.index.take() else {
        return Ok(());
    };
    let Some(file) = decls.module_file.clone() else {
        decls.index = Some(index);
        return Ok(());
    };
    let Some(module) = index.module_of(&file) else {
        decls.index = Some(index);
        return Ok(());
    };
    let mut rewriter = PathRewriter {
        index: &index,
        module,
        error: None,
        found: Vec::new(),
    };
    rewriter.visit_item_fn_mut(function);
    let error = rewriter.error;
    let found = rewriter.found;
    let mut cloned = Vec::new();
    for resolved in &found {
        match resolved {
            Resolve::Enum { module, name } => {
                if let Some(item) = index.clone_enum(*module, name) {
                    cloned.push(ClonedDecl::Enum(item));
                }
            }
            Resolve::Struct { module, name } => {
                if let Some(item) = index.clone_struct(*module, name) {
                    cloned.push(ClonedDecl::Struct(item));
                }
            }
            Resolve::Cfg { .. }
            | Resolve::Ambiguous { .. }
            | Resolve::Duplicate { .. }
            | Resolve::Missing => {}
        }
    }
    decls.index = Some(index);
    if let Some(error) = error {
        return Err(error);
    }
    for item in cloned {
        decls.store_item(item);
    }
    Ok(())
}

struct PathRewriter<'a> {
    index: &'a CrateIndex,
    module: usize,
    error: Option<FrontendError>,
    found: Vec<Resolve>,
}

impl PathRewriter<'_> {
    fn note(&mut self, resolved: Resolve) {
        let key = match &resolved {
            Resolve::Enum { module, name } | Resolve::Struct { module, name } => {
                (*module, name.clone())
            }
            Resolve::Cfg { .. }
            | Resolve::Ambiguous { .. }
            | Resolve::Duplicate { .. }
            | Resolve::Missing => return,
        };
        let known = self.found.iter().any(|item| match item {
            Resolve::Enum { module, name } | Resolve::Struct { module, name } => {
                *module == key.0 && *name == key.1
            }
            Resolve::Cfg { .. }
            | Resolve::Ambiguous { .. }
            | Resolve::Duplicate { .. }
            | Resolve::Missing => false,
        });
        if !known {
            self.found.push(resolved);
        }
    }

    fn fail(&mut self, resolved: &Resolve) -> bool {
        match resolved {
            Resolve::Cfg { path } => {
                self.error = Some(cfg_indeterminate(path));
                true
            }
            Resolve::Ambiguous { name } => {
                self.error = Some(unsupported(ambiguous_module_reason(name)));
                true
            }
            Resolve::Duplicate { name } => {
                self.error = Some(unsupported(format!("duplicate type name `{name}`")));
                true
            }
            Resolve::Enum { .. } | Resolve::Struct { .. } | Resolve::Missing => false,
        }
    }

    fn rewrite_type(&mut self, path: &mut syn::Path) {
        if self.error.is_some() || path.leading_colon.is_some() || path.segments.len() <= 1 {
            return;
        }
        let segments = path_idents(path);
        let resolved = self.index.resolve_type(self.module, &segments);
        if self.fail(&resolved) {
            return;
        }
        if let Some(name) = resolved_name(&resolved) {
            self.note(resolved);
            set_simple_path(path, &name);
        }
    }

    fn rewrite_value(&mut self, path: &mut syn::Path) {
        if self.error.is_some() || path.leading_colon.is_some() || path.segments.len() < 2 {
            return;
        }
        let segments = path_idents(path);
        let prefix_len = segments.len().saturating_sub(1);
        let prefix = segments.get(..prefix_len).unwrap_or(&segments);
        let prefix_resolved = self.index.resolve_type(self.module, prefix);
        if self.fail(&prefix_resolved) {
            return;
        }
        if let Resolve::Enum { name, .. } = &prefix_resolved {
            let name = name.clone();
            self.note(prefix_resolved);
            set_variant_path(path, &name);
            return;
        }
        let resolved = self.index.resolve_type(self.module, &segments);
        if self.fail(&resolved) {
            return;
        }
        if let Some(name) = resolved_name(&resolved) {
            self.note(resolved);
            set_simple_path(path, &name);
        }
    }
}

impl VisitMut for PathRewriter<'_> {
    fn visit_type_path_mut(&mut self, type_path: &mut syn::TypePath) {
        if self.error.is_some() {
            return;
        }
        if type_path.qself.is_none() {
            self.rewrite_type(&mut type_path.path);
        }
        if self.error.is_some() {
            return;
        }
        syn::visit_mut::visit_type_path_mut(self, type_path);
    }

    fn visit_expr_path_mut(&mut self, expr: &mut syn::ExprPath) {
        if self.error.is_some() {
            return;
        }
        if expr.qself.is_none() {
            self.rewrite_value(&mut expr.path);
        }
        if self.error.is_some() {
            return;
        }
        syn::visit_mut::visit_expr_path_mut(self, expr);
    }

    fn visit_expr_struct_mut(&mut self, expr: &mut syn::ExprStruct) {
        if self.error.is_some() {
            return;
        }
        if expr.qself.is_none() {
            self.rewrite_value(&mut expr.path);
        }
        if self.error.is_some() {
            return;
        }
        syn::visit_mut::visit_expr_struct_mut(self, expr);
    }

    fn visit_pat_struct_mut(&mut self, pat: &mut syn::PatStruct) {
        if self.error.is_some() {
            return;
        }
        if pat.qself.is_none() {
            self.rewrite_value(&mut pat.path);
        }
        if self.error.is_some() {
            return;
        }
        syn::visit_mut::visit_pat_struct_mut(self, pat);
    }

    fn visit_pat_tuple_struct_mut(&mut self, pat: &mut syn::PatTupleStruct) {
        if self.error.is_some() {
            return;
        }
        if pat.qself.is_none() {
            self.rewrite_value(&mut pat.path);
        }
        if self.error.is_some() {
            return;
        }
        syn::visit_mut::visit_pat_tuple_struct_mut(self, pat);
    }
}

fn path_idents(path: &syn::Path) -> Vec<String> {
    path.segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect()
}

fn resolved_name(resolved: &Resolve) -> Option<String> {
    match resolved {
        Resolve::Enum { name, .. } | Resolve::Struct { name, .. } => Some(name.clone()),
        Resolve::Cfg { .. }
        | Resolve::Ambiguous { .. }
        | Resolve::Duplicate { .. }
        | Resolve::Missing => None,
    }
}

fn set_simple_path(path: &mut syn::Path, name: &str) {
    let arguments = path
        .segments
        .last()
        .map_or(PathArguments::None, |segment| segment.arguments.clone());
    let span = path
        .segments
        .last()
        .map_or_else(proc_macro2::Span::call_site, |segment| segment.ident.span());
    path.leading_colon = None;
    path.segments = Punctuated::new();
    path.segments.push(syn::PathSegment {
        ident: ident_at(name, span),
        arguments,
    });
}

fn set_variant_path(path: &mut syn::Path, enum_name: &str) {
    let Some(last) = path.segments.last().cloned() else {
        return;
    };
    let span = path
        .segments
        .first()
        .map_or_else(proc_macro2::Span::call_site, |segment| segment.ident.span());
    path.leading_colon = None;
    path.segments = Punctuated::new();
    path.segments.push(syn::PathSegment {
        ident: ident_at(enum_name, span),
        arguments: PathArguments::None,
    });
    path.segments.push(last);
}

fn ident_at(name: &str, span: proc_macro2::Span) -> syn::Ident {
    if let Some(raw) = name.strip_prefix("r#") {
        return syn::Ident::new_raw(raw, span);
    }
    match syn::parse_str::<syn::Ident>(name) {
        Ok(mut ident) => {
            ident.set_span(span);
            ident
        }
        Err(_) => syn::Ident::new("Unresolved", span),
    }
}

fn rename_ident(ident: &mut syn::Ident, local: &str) {
    if *ident == local {
        return;
    }
    *ident = ident_at(local, ident.span());
}

fn cfg_indeterminate(path: &str) -> FrontendError {
    unsupported(format!("cfg leaves `{path}` indeterminate"))
}

/// Names the signature parser already understands without a declaration.
///
/// A project-mode lookup of one of these would walk the module tree for
/// every `i64` parameter. `HashMap` is not here: a user struct of that
/// name in another file is still a declaration.
fn is_vocabulary(name: &str) -> bool {
    matches!(
        name,
        "bool"
            | "char"
            | "str"
            | "String"
            | "Option"
            | "Result"
            | "Vec"
            | "Box"
            | "f32"
            | "f64"
            | "Self"
            | "self"
            | "Some"
            | "None"
            | "Ok"
            | "Err"
    ) || integer_type_bounds(name).is_some()
        || integer_carrier_gap(name)
}

fn signature_names(function: &ItemFn) -> Vec<String> {
    let mut collector = NameCollector { names: Vec::new() };
    collector.visit_signature(&function.sig);
    collector.names
}

fn body_names(function: &ItemFn) -> Vec<String> {
    let mut collector = NameCollector { names: Vec::new() };
    collector.visit_block(&function.block);
    collector.names
}

fn referenced_names(function: &ItemFn) -> Vec<String> {
    let mut names = signature_names(function);
    names.extend(body_names(function));
    names
}

fn names_in_type(ty: &Type) -> Vec<String> {
    let mut collector = NameCollector { names: Vec::new() };
    collector.visit_type(ty);
    collector.names
}

fn function_names(source: &str) -> HashSet<String> {
    let Ok(file) = parse_file(source) else {
        return HashSet::new();
    };
    let mut names = HashSet::new();
    collect_function_names(&file.items, &mut names);
    names
}

fn collect_function_names(items: &[Item], names: &mut HashSet<String>) {
    for item in items {
        match item {
            Item::Fn(function) => {
                names.insert(function.sig.ident.to_string());
            }
            Item::Impl(imp) => {
                for impl_item in &imp.items {
                    if let syn::ImplItem::Fn(function) = impl_item {
                        names.insert(function.sig.ident.to_string());
                    }
                }
            }
            Item::Mod(module) => {
                if let Some((_, inner)) = &module.content {
                    collect_function_names(inner, names);
                }
            }
            _ => {}
        }
    }
}

fn generics_declare_lifetime(generics: &syn::Generics) -> bool {
    generics
        .params
        .iter()
        .any(|param| matches!(param, GenericParam::Lifetime(_)))
}

fn lower_struct(declaration: &ItemStruct) -> Result<StructDecl, FrontendError> {
    let params = struct_type_params(&declaration.generics, &declaration.ident.to_string())?;
    let named = match &declaration.fields {
        Fields::Unnamed(_) => {
            return Err(unsupported(
                "tuple structs are unsupported; only structs with named fields can be expanded into axes",
            ));
        }
        Fields::Unit => {
            return Err(unsupported(
                "unit structs are unsupported; only structs with named fields can be expanded into axes",
            ));
        }
        Fields::Named(named) if named.named.is_empty() => {
            return Err(unsupported(
                "expected a struct with at least one named field",
            ));
        }
        Fields::Named(named) => named,
    };
    let mut fields = Vec::with_capacity(named.named.len());
    for field in &named.named {
        let Some(name) = field.ident.as_ref() else {
            return Err(unsupported("expected a struct with named fields"));
        };
        let name = name.to_string();
        if fields
            .iter()
            .any(|(other, _): &(String, Type)| same_name(other, &name))
        {
            return Err(unsupported(format!("duplicate field name `{name}`")));
        }
        fields.push((name, field.ty.clone()));
    }
    Ok(StructDecl {
        name: declaration.ident.to_string(),
        params,
        fields,
    })
}

/// Type parameters of a struct.
fn struct_type_params(
    generics: &syn::Generics,
    struct_name: &str,
) -> Result<Vec<String>, FrontendError> {
    let mut names = Vec::new();
    for param in &generics.params {
        match param {
            GenericParam::Lifetime(_) => {
                return Err(unsupported(format!(
                    "lifetime parameters are unsupported; `{struct_name}` has a lifetime parameter"
                )));
            }
            GenericParam::Const(_) => {
                return Err(unsupported("const generics are unsupported"));
            }
            GenericParam::Type(param) => {
                let name = param.ident.to_string();
                if names.iter().any(|other| other == &name) {
                    return Err(unsupported(format!("duplicate type parameter `{name}`")));
                }
                names.push(name);
            }
        }
    }
    if generics
        .where_clause
        .as_ref()
        .is_some_and(where_mentions_lifetime)
    {
        return Err(unsupported(
            "where clauses that mention lifetimes are unsupported",
        ));
    }
    Ok(names)
}

fn lower_enum(declaration: &ItemEnum, env: &mut DeclEnv<'_>) -> Result<Ty, FrontendError> {
    if !declaration.generics.params.is_empty() || declaration.generics.where_clause.is_some() {
        return Err(unsupported("expected an enum declaration without generics"));
    }
    if declaration.variants.is_empty() || declaration.variants.len() > MAX_ENUM_VARIANTS {
        return Err(unsupported("expected an enum with one to 64 variants"));
    }
    let mut variants = Vec::with_capacity(declaration.variants.len());
    for variant in &declaration.variants {
        if variant
            .attrs
            .iter()
            .any(|attr| !ignored_item_attribute(attr))
        {
            return Err(unsupported("attributes on enum variants are unsupported"));
        }
        let name = variant.ident.to_string();
        if variants
            .iter()
            .any(|other: &EnumVariant| same_name(&other.name, &name))
        {
            return Err(unsupported(format!("duplicate variant name `{name}`")));
        }
        let payload = enum_variant_payload(variant, &name, env)?;
        variants.push(EnumVariant { name, payload });
    }
    Ok(Ty::Enum {
        name: declaration.ident.to_string(),
        variants,
    })
}

/// The tuple payload of one variant. Empty for a unit variant.
///
/// An integer literal discriminant on a unit variant is accepted and
/// ignored: the variant stays a symbol. Anything else is a reason.
fn enum_variant_payload(
    variant: &syn::Variant,
    name: &str,
    env: &mut DeclEnv<'_>,
) -> Result<Vec<Ty>, FrontendError> {
    match &variant.fields {
        Fields::Unit => {
            if let Some((_, expr)) = &variant.discriminant
                && !integer_discriminant_expr(expr)
            {
                return Err(unsupported("expected an integer literal discriminant"));
            }
            Ok(Vec::new())
        }
        Fields::Named(_) => Err(unsupported("struct variants are unsupported")),
        Fields::Unnamed(fields) => {
            if variant.discriminant.is_some() {
                return Err(unsupported(
                    "discriminants are supported on unit variants only",
                ));
            }
            if fields.unnamed.is_empty() || fields.unnamed.len() > MAX_TUPLE_PAYLOAD_FIELDS {
                return Err(unsupported("a tuple variant must have one to four fields"));
            }
            let mut payload = Vec::with_capacity(fields.unnamed.len());
            for field in &fields.unnamed {
                if field.attrs.iter().any(|attr| !ignored_item_attribute(attr)) {
                    return Err(unsupported("attributes on enum variants are unsupported"));
                }
                payload.push(scalar_payload_type(&field.ty, name, env)?);
            }
            Ok(payload)
        }
    }
}

/// An integer literal, including a negated integer literal.
fn integer_discriminant_expr(expr: &RustExpr) -> bool {
    match expr {
        RustExpr::Lit(lit) => matches!(lit.lit, Lit::Int(_)),
        RustExpr::Unary(unary) if matches!(unary.op, UnOp::Neg(_)) => {
            integer_discriminant_expr(&unary.expr)
        }
        RustExpr::Paren(paren) => integer_discriminant_expr(&paren.expr),
        RustExpr::Group(group) => integer_discriminant_expr(&group.expr),
        _ => false,
    }
}

/// An integer, `bool`, `char`, `&str`, `String`, or one level of declared payload.
///
/// `Box<T>` is peeled, including repeated boxes, and is not stored.
/// A declared enum is accepted only when its own fields stay in the
/// scalar vocabulary above. A declared struct expands to its fields.
/// A name already being lowered is a cycle and names that type.
fn scalar_payload_type(
    ty: &Type,
    variant: &str,
    env: &mut DeclEnv<'_>,
) -> Result<Ty, FrontendError> {
    let ty = peel_type(ty);
    if let Some(inner) = box_arg(ty) {
        return scalar_payload_type(inner, variant, env);
    }
    if let Some(lowered) = known_scalar(ty, variant)? {
        return Ok(lowered);
    }
    if let Some(name) = plain_type_ident(ty)
        && !is_vocabulary(&name)
    {
        return env.declared_payload(&name);
    }
    Err(unsupported(PAYLOAD_FIELD))
}

/// `Box<T>` with a single type argument. Lifetimes in the argument list
/// are ignored. Any other generic shape is not a box.
fn box_arg(ty: &Type) -> Option<&Type> {
    let Type::Path(path) = ty else {
        return None;
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return None;
    }
    let segment = path.path.segments.first()?;
    if segment.ident != "Box" {
        return None;
    }
    let PathArguments::AngleBracketed(args) = &segment.arguments else {
        return None;
    };
    let mut inner = None;
    for argument in &args.args {
        match argument {
            GenericArgument::Type(ty) => {
                if inner.is_some() {
                    return None;
                }
                inner = Some(ty);
            }
            GenericArgument::Lifetime(_) => {}
            _ => return None,
        }
    }
    inner
}

/// A scalar payload, or `None` when `ty` might still be a declared name.
///
/// `usize` and `i128` / `u128` keep their own reasons. `f64` and every
/// other constructor return `None` so the caller can try a declared type
/// and otherwise keep [`PAYLOAD_FIELD`].
fn known_scalar(ty: &Type, variant: &str) -> Result<Option<Ty>, FrontendError> {
    if is_bool(ty) {
        return Ok(Some(Ty::Bool));
    }
    if is_str_ref(ty) {
        return Ok(Some(Ty::Str));
    }
    if matches!(
        ty,
        Type::Reference(_) | Type::Slice(_) | Type::Array(_) | Type::Tuple(_)
    ) {
        return Ok(None);
    }
    let Type::Path(path) = ty else {
        return Ok(None);
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return Ok(None);
    }
    let Some(segment) = path.path.segments.last() else {
        return Ok(None);
    };
    if !matches!(segment.arguments, PathArguments::None) {
        return Ok(None);
    }
    let name = segment.ident.to_string();
    if name == "String" {
        return Ok(Some(Ty::String));
    }
    if name == "char" {
        return Ok(Some(Ty::Char));
    }
    if let Some(limits) = integer_type_bounds(&name) {
        if limits.max.is_none() {
            return Err(unsupported(unclaimed_bound_reason(variant, &name)));
        }
        return Ok(Some(Ty::Int {
            name,
            domain: IntDomain::from_limits(limits, &[]),
        }));
    }
    if integer_carrier_gap(&name) {
        return Err(unsupported(integer_carrier_reason(&name)));
    }
    Ok(None)
}

fn struct_payload_from(
    declaration: &ItemStruct,
    env: &mut DeclEnv<'_>,
) -> Result<Ty, FrontendError> {
    let decl = lower_struct(declaration)?;
    if !decl.params.is_empty() {
        return Err(unsupported(generic_payload(&decl.name)));
    }
    let mut fields = Vec::with_capacity(decl.fields.len());
    for (field_name, field_ty) in &decl.fields {
        fields.push((
            field_name.clone(),
            struct_field_payload(field_ty, &decl.name, env)?,
        ));
    }
    Ok(Ty::Record {
        name: decl.name,
        fields,
        form: RecordForm::Struct,
    })
}

/// A struct-payload field. A non-unit enum or another struct is one
/// level too deep. A name already being lowered is a cycle, not depth.
fn struct_field_payload(
    ty: &Type,
    owner: &str,
    env: &mut DeclEnv<'_>,
) -> Result<Ty, FrontendError> {
    let ty = peel_type(ty);
    if let Some(inner) = box_arg(ty) {
        return struct_field_payload(inner, owner, env);
    }
    if let Some(lowered) = known_scalar(ty, owner)? {
        return Ok(lowered);
    }
    let Some(name) = plain_type_ident(ty) else {
        return Err(unsupported(STRUCT_FIELD));
    };
    if env.pending.contains(&name) {
        return Err(unsupported(recursive_payload(&name)));
    }
    match env.kind_of(&name)? {
        DeclKind::Missing => Err(unsupported(STRUCT_FIELD)),
        DeclKind::Cfg => Err(cfg_indeterminate(&name)),
        DeclKind::Struct => Err(unsupported(nested_payload(&name))),
        DeclKind::Enum => {
            env.demand_name(&name)?;
            let Some(lowered) = env.lowered_enum(&name).cloned() else {
                return Err(unsupported(STRUCT_FIELD));
            };
            if enum_is_unit(&lowered) {
                Ok(lowered)
            } else {
                Err(unsupported(nested_payload(&name)))
            }
        }
    }
}

/// Every variant is a symbol. Used for a field of a struct payload.
fn enum_is_unit(ty: &Ty) -> bool {
    match ty {
        Ty::Enum { variants, .. } => variants.iter().all(EnumVariant::is_unit),
        Ty::Bool
        | Ty::Option(_)
        | Ty::Int { .. }
        | Ty::Str
        | Ty::String
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Slice { .. }
        | Ty::Result { .. }
        | Ty::Unit
        | Ty::Record { .. } => false,
    }
}

/// The payload enum's own fields stay in the phase 39/42 vocabulary.
///
/// A declared type inside those fields would be a second level. The
/// parameter enum itself is not passed here.
fn enum_is_shallow(ty: &Ty) -> bool {
    let Ty::Enum { variants, .. } = ty else {
        return false;
    };
    variants.iter().all(|variant| {
        variant.payload.iter().all(|field| {
            field.is_int() || field.is_bool() || field.is_char() || field.is_str_carrier()
        })
    })
}

fn recursive_payload(name: &str) -> String {
    format!("recursive payload type `{name}`")
}

fn nested_payload(name: &str) -> String {
    format!("declared payload type `{name}` is nested more than one level")
}

fn generic_payload(name: &str) -> String {
    format!("generic payload type `{name}` is unsupported")
}

fn lower_function(function: &ItemFn) -> Result<Function, FrontendError> {
    let decls = DeclEnv::empty();
    let (signature, _) = lower_signature(function, &decls, &[])?;
    let body = lower_body(function, &signature)?;
    Ok(Function { signature, body })
}

fn lower_signature(
    function: &ItemFn,
    decls: &DeclEnv<'_>,
    domains: &[(String, i128, i128)],
) -> Result<(Signature, Vec<Vec<i128>>), FrontendError> {
    check_function_declaration(function)?;
    if function
        .attrs
        .iter()
        .any(|attr| !ignored_item_attribute(attr))
    {
        return Err(unsupported(
            "attributes on Boolean functions are unsupported",
        ));
    }
    parse_signature(&function.sig, function, decls, domains)
}

fn lower_body(function: &ItemFn, signature: &Signature) -> Result<Expr, FrontendError> {
    // Leading precondition guards are not part of the tail expression:
    // on every input in the domain they hold by construction.
    let (_, rest) = split_guards(function)?;
    let expression = body_tail(rest, function, signature)?;
    parse_expr(&expression, signature)
}

/// Lowers the tail expression of a function with a non-Boolean return type to a value expression.
fn lower_value_body(function: &ItemFn, signature: &Signature) -> Result<ValueExpr, FrontendError> {
    let (_, rest) = split_guards(function)?;
    let expression = body_tail(rest, function, signature)?;
    parse_value_expr(&expression, signature)
}

/// Wraps a valued body so each partial `assert!` panics on its negation.
///
/// When the tail itself cannot be read, the panic split is kept and the
/// tail becomes an unread branch. The panic cell stays in the report.
fn wrap_panic_asserts(
    body: Result<ValueExpr, FrontendError>,
    atoms: &[RustExpr],
    signature: &Signature,
) -> Result<ValueExpr, FrontendError> {
    let mut expr = match body {
        Ok(expr) => expr,
        Err(error) if !atoms.is_empty() => ValueExpr::Unread(error.to_string()),
        Err(error) => return Err(error),
    };
    for atom in atoms.iter().rev() {
        let condition = parse_condition(atom, signature, true).map_err(|error| match error {
            FrontendError::Unsupported(reason) => {
                unsupported(format!("could not read the precondition guard: {reason}"))
            }
            FrontendError::Parse(_) => error,
        })?;
        expr = ValueExpr::If(
            Box::new(negate_predicate(condition)),
            Box::new(ValueExpr::Panic),
            Box::new(expr),
        );
    }
    Ok(expr)
}

/// Reads a function body as a tail expression, expanding its simple sequential `let` bindings first.
fn body_tail(
    statements: &[Stmt],
    function: &ItemFn,
    signature: &Signature,
) -> Result<RustExpr, FrontendError> {
    let Some((tail, prefix)) = statements.split_last() else {
        return Err(tail_error(function, signature));
    };
    let tail = match tail {
        Stmt::Expr(RustExpr::Return(return_expr), _) => {
            let Some(expression) = &return_expr.expr else {
                return Err(tail_error(function, signature));
            };
            expression.as_ref().clone()
        }
        Stmt::Expr(expression, None) => expression.clone(),
        _ => return Err(tail_error(function, signature)),
    };

    let mut bindings = HashMap::new();
    for statement in prefix {
        let Stmt::Local(local) = statement else {
            return Err(tail_error(function, signature));
        };
        let Some(initializer) = &local.init else {
            return Err(tail_error(function, signature));
        };
        let Pat::Ident(pattern) = &local.pat else {
            return Err(tail_error(function, signature));
        };
        if !local.attrs.is_empty()
            || !pattern.attrs.is_empty()
            || pattern.by_ref.is_some()
            || pattern.mutability.is_some()
            || pattern.subpat.is_some()
            || initializer.diverge.is_some()
        {
            return Err(tail_error(function, signature));
        }

        let mut expression = initializer.expr.as_ref().clone();
        substitute_bindings(&mut expression, &bindings);
        if expression_node_count(&expression) > MAX_LET_EXPANSION_NODES {
            return Err(unsupported(format!(
                "let expansion exceeds the maximum of {MAX_LET_EXPANSION_NODES} expression nodes"
            )));
        }
        bindings.insert(pattern.ident.to_string(), expression);
    }

    let mut tail = tail;
    substitute_bindings(&mut tail, &bindings);
    if expression_node_count(&tail) > MAX_LET_EXPANSION_NODES {
        return Err(unsupported(format!(
            "let expansion exceeds the maximum of {MAX_LET_EXPANSION_NODES} expression nodes"
        )));
    }
    Ok(tail)
}

/// Replaces plain paths with the already-expanded binding visible at that point.
fn substitute_bindings(expression: &mut RustExpr, bindings: &HashMap<String, RustExpr>) {
    struct Substituter<'a> {
        bindings: &'a HashMap<String, RustExpr>,
    }

    impl VisitMut for Substituter<'_> {
        fn visit_expr_mut(&mut self, expression: &mut RustExpr) {
            if let RustExpr::Path(path) = expression
                && path.qself.is_none()
                && path.path.segments.len() == 1
                && path
                    .path
                    .segments
                    .first()
                    .is_some_and(|segment| matches!(segment.arguments, syn::PathArguments::None))
                && let Some(name) = path.path.get_ident()
                && let Some((_, binding)) = self
                    .bindings
                    .iter()
                    .find(|(bound, _)| same_name(bound, &name.to_string()))
            {
                *expression = binding.clone();
                return;
            }
            syn::visit_mut::visit_expr_mut(self, expression);
        }
    }

    Substituter { bindings }.visit_expr_mut(expression);
}

/// Counts syn expression nodes with the same saturating-counting convention used by the lowered expression tree.
fn expression_node_count(expression: &RustExpr) -> usize {
    struct Counter {
        count: usize,
    }

    impl<'ast> Visit<'ast> for Counter {
        fn visit_expr(&mut self, expression: &'ast RustExpr) {
            self.count = self.count.saturating_add(1);
            syn::visit::visit_expr(self, expression);
        }
    }

    let mut counter = Counter { count: 0 };
    counter.visit_expr(expression);
    counter.count
}

/// The single tail expression of a block, for `if` branches.
fn block_tail(block: &syn::Block) -> Result<&RustExpr, FrontendError> {
    let [Stmt::Expr(expression, None)] = block.stmts.as_slice() else {
        return Err(unsupported(
            "expected a single tail expression in each branch of the body",
        ));
    };
    Ok(expression)
}

fn parse_value_expr(expr: &RustExpr, signature: &Signature) -> Result<ValueExpr, FrontendError> {
    parse_typed_value(expr, signature, signature.return_ty())
}

/// Lowers a value expression of type `expected`.
fn parse_typed_value(
    expr: &RustExpr,
    signature: &Signature,
    expected: &Ty,
) -> Result<ValueExpr, FrontendError> {
    if let Some(reason) = crate::inline::find_limit(expr) {
        return Err(unsupported(reason));
    }
    if let Ty::Slice {
        form: SeqForm::Vec, ..
    } = expected
    {
        return parse_vec_value(expr, signature, expected);
    }
    refuse_unprojected_slice(expr, signature)?;
    match expr {
        RustExpr::Paren(paren) if paren.attrs.is_empty() => {
            parse_typed_value(&paren.expr, signature, expected)
        }
        RustExpr::Group(group) if group.attrs.is_empty() => {
            parse_typed_value(&group.expr, signature, expected)
        }
        RustExpr::Block(block) if block.attrs.is_empty() && block.label.is_none() => {
            // An else branch written as a block arrives as a block
            // expression, unlike the then branch's bare block.
            parse_typed_value(block_tail(&block.block)?, signature, expected)
        }
        RustExpr::If(if_expr) if if_expr.attrs.is_empty() => {
            let condition = parse_expr(&if_expr.cond, signature)?;
            let then_branch =
                parse_typed_value(block_tail(&if_expr.then_branch)?, signature, expected)?;
            let Some((_, else_branch)) = &if_expr.else_branch else {
                return Err(unsupported("expected an else branch in the function body"));
            };
            let else_branch = parse_typed_value(else_branch, signature, expected)?;
            Ok(ValueExpr::If(
                Box::new(condition),
                Box::new(then_branch),
                Box::new(else_branch),
            ))
        }
        RustExpr::Match(match_expr) if expected.same_type(signature.return_ty()) => {
            lower_match_value(match_expr, signature)
        }
        _ => {
            if let Some(lowered) = sum_constructor(expr, signature, expected)? {
                return Ok(lowered);
            }
            if let Some(lowered) = enum_constructor(expr, signature, expected)? {
                return Ok(lowered);
            }
            if expected.is_int()
                && let Some(lowered) = int_method_value(expr, signature)?
            {
                return Ok(lowered);
            }
            if let Ty::Option(inner) = expected
                && inner.is_int()
                && let Some(lowered) = checked_method_value(expr, signature, inner)?
            {
                return Ok(lowered);
            }
            if let Ty::Record { name, fields, form } = expected {
                return match form {
                    RecordForm::Struct => parse_record_expr(expr, signature, name, fields),
                    RecordForm::Tuple => parse_tuple_expr(expr, signature, fields),
                };
            }
            if let Some(value) = literal_value(expr, expected, false) {
                return Ok(ValueExpr::Const(value));
            }
            if let Some(index) = passthrough_param(expr, signature, expected) {
                return Ok(ValueExpr::Param(index));
            }
            if expected.is_string()
                && let Some(lowered) = string_conversion(expr, signature)?
            {
                return Ok(lowered);
            }
            if expected.is_int()
                && let Some(arith) = parse_arith(expr, signature, expected)?
            {
                return arith_to_value(arith, signature);
            }
            if let Some(lowered) = panic_source_value(expr, signature, expected)? {
                return Ok(lowered);
            }
            // A bool element may be any Boolean expression the body
            // already accepts. It is stored as `if cond { true } else
            // { false }` so each cell evaluates it at its representative.
            if expected.is_bool() {
                let condition = parse_expr(expr, signature)?;
                return Ok(ValueExpr::If(
                    Box::new(condition),
                    Box::new(ValueExpr::Const(Value::Bool(true))),
                    Box::new(ValueExpr::Const(Value::Bool(false))),
                ));
            }
            let error = unsupported(
                "expected a literal, a parameter of the return type, arithmetic, an if expression, or a match expression in the function body",
            );
            salvage_panic(expr, signature, error)
        }
    }
}

/// Keeps a vocabulary panic split when the rest of the expression cannot be read.
fn salvage_panic(
    expr: &RustExpr,
    signature: &Signature,
    error: FrontendError,
) -> Result<ValueExpr, FrontendError> {
    let Some(condition) = vocabulary_panic_condition(expr, signature) else {
        return Err(error);
    };
    Ok(ValueExpr::If(
        Box::new(condition),
        Box::new(ValueExpr::Panic),
        Box::new(ValueExpr::Unread(error.to_string())),
    ))
}

/// A match arm body, reading a payload binder as that payload.
fn parse_bound_value(
    expr: &RustExpr,
    signature: &Signature,
    binds: &[PayloadBind],
) -> Result<ValueExpr, FrontendError> {
    if let Some(bind) = bound_payload(expr, binds)
        && bind.ty.same_type(signature.return_ty())
    {
        return Ok(ValueExpr::Payload {
            param: bind.param,
            side: bind.side,
            shape: bind.name.clone(),
        });
    }
    parse_value_expr(expr, signature)
}

/// The payload binder named by `expr`, when `expr` is that name and nothing else.
fn bound_payload<'a>(expr: &RustExpr, binds: &'a [PayloadBind]) -> Option<&'a PayloadBind> {
    let RustExpr::Path(path) = strip_expr(expr) else {
        return None;
    };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return None;
    }
    let name = path.path.get_ident()?.to_string();
    binds.iter().find(|bind| same_name(&bind.name, &name))
}

/// Lowers a panic source that is the whole expression.
///
/// `Ok(None)` means `expr` is not one of those sources. An error means
/// the source was recognized and its condition is outside the vocabulary.
fn panic_source_value(
    expr: &RustExpr,
    signature: &Signature,
    expected: &Ty,
) -> Result<Option<ValueExpr>, FrontendError> {
    if unconditional_panic(expr) {
        return Ok(Some(ValueExpr::Panic));
    }
    if let Some(lowered) = unwrap_value(expr, signature, expected)? {
        return Ok(Some(lowered));
    }
    array_index_value(expr, signature)
}

fn unconditional_panic(expr: &RustExpr) -> bool {
    let RustExpr::Macro(mac) = strip_expr(expr) else {
        return false;
    };
    if !mac.attrs.is_empty() {
        return false;
    }
    let Some(name) = mac.mac.path.get_ident() else {
        return false;
    };
    matches!(
        name.to_string().as_str(),
        "panic" | "todo" | "unimplemented" | "unreachable"
    )
}

/// `receiver.unwrap()` or `receiver.expect(...)` on a vocabulary sum.
fn unwrap_value(
    expr: &RustExpr,
    signature: &Signature,
    expected: &Ty,
) -> Result<Option<ValueExpr>, FrontendError> {
    let Some((param, side, shape)) = unwrap_parts(expr, signature)? else {
        return Ok(None);
    };
    let panic_tag = match side {
        PayloadSide::Some => TagKind::None,
        PayloadSide::Ok => TagKind::Err,
        PayloadSide::Err | PayloadSide::Enum { .. } => {
            return Err(unsupported(
                "unwrap of a value outside the vocabulary; the panicking inputs were not split into a cell",
            ));
        }
    };
    let success = match signature.param_types().get(param) {
        Some(Ty::Option(inner)) if inner.same_type(expected) => {
            ValueExpr::Payload { param, side, shape }
        }
        Some(Ty::Result { ok, .. }) if ok.same_type(expected) => {
            ValueExpr::Payload { param, side, shape }
        }
        _ => ValueExpr::Unread(
            "unwrap payload is not the return type; the value shape was not read".to_owned(),
        ),
    };
    Ok(Some(ValueExpr::If(
        Box::new(Expr::Tag {
            param,
            kind: panic_tag,
        }),
        Box::new(ValueExpr::Panic),
        Box::new(success),
    )))
}

/// Parameter, payload side, and value-cell text of an unwrap or expect.
///
/// `Ok(None)` when `expr` is not an unwrap or expect.
fn unwrap_parts(
    expr: &RustExpr,
    signature: &Signature,
) -> Result<Option<(usize, PayloadSide, String)>, FrontendError> {
    let RustExpr::MethodCall(call) = strip_expr(expr) else {
        return Ok(None);
    };
    if !call.attrs.is_empty() || call.turbofish.is_some() {
        return Ok(None);
    }
    let method = call.method.to_string();
    let expect = method == "expect" && call.args.len() == 1;
    let unwrap = method == "unwrap" && call.args.is_empty();
    if !expect && !unwrap {
        return Ok(None);
    }
    let Some(name) = axis_name(&call.receiver) else {
        return Err(unsupported(
            "unwrap of a value that is not a parameter; the panicking inputs were not split into a cell",
        ));
    };
    let Some(param) = signature
        .params()
        .iter()
        .position(|parameter| same_name(parameter, &name))
    else {
        return Err(unsupported(
            "unwrap of a value that is not a parameter; the panicking inputs were not split into a cell",
        ));
    };
    let side = match signature.param_types().get(param) {
        Some(Ty::Option(inner)) if inner.is_int() || inner.is_bool() => PayloadSide::Some,
        Some(Ty::Result { .. }) => PayloadSide::Ok,
        _ => {
            return Err(unsupported(
                "unwrap of a type outside the vocabulary; the panicking inputs were not split into a cell",
            ));
        }
    };
    let shape = if expect {
        format!("{name}.expect(...)")
    } else {
        format!("{name}.unwrap()")
    };
    Ok(Some((param, side, shape)))
}

/// `array[index]` when `array` was expanded to `array[0]` .. `array[N-1]`.
fn array_index_value(
    expr: &RustExpr,
    signature: &Signature,
) -> Result<Option<ValueExpr>, FrontendError> {
    let RustExpr::Index(index) = strip_expr(expr) else {
        return Ok(None);
    };
    if !index.attrs.is_empty() {
        return Ok(None);
    }
    let Some(base) = array_base_name(&index.expr) else {
        return Ok(None);
    };
    let Some(slots) = array_slots(signature, &base) else {
        if slice_parameter(signature, &base) {
            return Err(unsupported(format!(
                "index of `{base}` has no static length; the out-of-bounds panic was not split into a cell"
            )));
        }
        return Ok(None);
    };
    if let Some(literal) = literal_index(&index.index) {
        let position = usize::try_from(literal).ok();
        if let Some(position) = position
            && let Some(slot) = slots.get(position)
        {
            return Ok(Some(ValueExpr::Param(*slot)));
        }
        return Ok(Some(ValueExpr::Panic));
    }
    let Some(name) = axis_name(&index.index) else {
        return Err(unsupported(format!(
            "index of `{base}` is not a parameter or a literal; the out-of-bounds panic was not split into a cell"
        )));
    };
    let Some(param) = signature
        .params()
        .iter()
        .position(|parameter| same_name(parameter, &name))
    else {
        return Err(unsupported(format!(
            "index of `{base}` is not a parameter or a literal; the out-of-bounds panic was not split into a cell"
        )));
    };
    let Some(ty) = signature.param_types().get(param) else {
        return Ok(None);
    };
    if !ty.is_int() {
        return Err(unsupported(format!(
            "index of `{base}` is not an integer parameter; the out-of-bounds panic was not split into a cell"
        )));
    }
    let signed = ty.anchor_span().is_some_and(|span| span.min < 0);
    Ok(Some(index_choice(&slots, param, signed)))
}

fn array_base_name(expr: &RustExpr) -> Option<String> {
    match strip_expr(expr) {
        RustExpr::Path(path) if path.attrs.is_empty() && path.qself.is_none() => {
            path.path.get_ident().map(ToString::to_string)
        }
        RustExpr::Reference(reference) if reference.attrs.is_empty() => {
            array_base_name(&reference.expr)
        }
        RustExpr::Paren(paren) if paren.attrs.is_empty() => array_base_name(&paren.expr),
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Deref(_)) => {
            array_base_name(&unary.expr)
        }
        _ => None,
    }
}

/// Signature slots `base[0]` .. `base[N-1]`, in index order.
fn array_slots(signature: &Signature, base: &str) -> Option<Vec<usize>> {
    let mut slots = Vec::new();
    for offset in 0.. {
        let name = format!("{base}[{offset}]");
        let Some(position) = signature
            .params()
            .iter()
            .position(|parameter| same_name(parameter, &name))
        else {
            break;
        };
        slots.push(position);
    }
    (!slots.is_empty()).then_some(slots)
}

/// A slice in a value body is not a projection. An index names the unsplit panic.
fn refuse_unprojected_slice(expr: &RustExpr, signature: &Signature) -> Result<(), FrontendError> {
    if !rust_mentions_slice(expr, signature) {
        return Ok(());
    }
    if let Some(error) = slice_index_refusal(expr, signature) {
        return Err(error);
    }
    Err(unsupported(
        "a slice in a non-Boolean body is not read as a projection",
    ))
}

/// Names the unsplit panic when a slice index is the expression, or one step inside it.
///
/// A slice has no static length, so the out-of-bounds condition is not a
/// vocabulary atom. The error names that panic instead of the generic
/// slice refusal.
fn slice_index_refusal(expr: &RustExpr, signature: &Signature) -> Option<FrontendError> {
    for site in index_sites(expr) {
        match array_index_value(site, signature) {
            Err(error) => return Some(error),
            Ok(None) if matches!(strip_expr(site), RustExpr::Index(_)) => {
                return Some(unsupported(
                    "index of a slice has no static length; the out-of-bounds panic was not split into a cell",
                ));
            }
            Ok(_) => {}
        }
    }
    None
}

/// The expression itself, plus one operand, receiver, or call argument.
fn index_sites(expr: &RustExpr) -> Vec<&RustExpr> {
    let mut sites = vec![expr];
    match strip_expr(expr) {
        RustExpr::Binary(binary) => {
            sites.push(binary.left.as_ref());
            sites.push(binary.right.as_ref());
        }
        RustExpr::Unary(unary) => sites.push(unary.expr.as_ref()),
        RustExpr::Field(field) => sites.push(field.base.as_ref()),
        RustExpr::MethodCall(call) => sites.push(call.receiver.as_ref()),
        RustExpr::Call(call) => sites.extend(call.args.iter()),
        RustExpr::Paren(paren) => sites.push(paren.expr.as_ref()),
        RustExpr::Group(group) => sites.push(group.expr.as_ref()),
        _ => {}
    }
    sites
}

fn slice_parameter(signature: &Signature, name: &str) -> bool {
    signature
        .params()
        .iter()
        .position(|parameter| same_name(parameter, name))
        .and_then(|index| signature.param_types().get(index))
        .is_some_and(|ty| matches!(ty, Ty::Slice { .. }))
}

/// In-range indexes select the element. Every other index panics.
fn index_choice(slots: &[usize], index_param: usize, signed: bool) -> ValueExpr {
    let mut expr = ValueExpr::Panic;
    for (offset, slot) in slots.iter().enumerate().rev() {
        let Ok(position) = i128::try_from(offset) else {
            continue;
        };
        expr = ValueExpr::If(
            Box::new(Expr::Is(index_param, Value::Int(position))),
            Box::new(ValueExpr::Param(*slot)),
            Box::new(expr),
        );
    }
    if signed {
        expr = ValueExpr::If(
            Box::new(Expr::Cmp(index_param, CmpOp::Lt, 0)),
            Box::new(ValueExpr::Panic),
            Box::new(expr),
        );
    }
    expr
}

/// A panic condition written with a vocabulary atom, including one step inside `expr`.
fn vocabulary_panic_condition(expr: &RustExpr, signature: &Signature) -> Option<Expr> {
    if let Some(condition) = direct_panic_condition(expr, signature) {
        return Some(condition);
    }
    match strip_expr(expr) {
        RustExpr::Field(field) => direct_panic_condition(&field.base, signature),
        RustExpr::MethodCall(call) => direct_panic_condition(&call.receiver, signature),
        RustExpr::Unary(unary) => direct_panic_condition(&unary.expr, signature),
        RustExpr::Binary(binary) => direct_panic_condition(&binary.left, signature)
            .or_else(|| direct_panic_condition(&binary.right, signature)),
        RustExpr::Call(call) => call
            .args
            .iter()
            .find_map(|argument| direct_panic_condition(argument, signature)),
        _ => None,
    }
}

fn direct_panic_condition(expr: &RustExpr, signature: &Signature) -> Option<Expr> {
    if unconditional_panic(expr) {
        return Some(Expr::Lit(true));
    }
    if let Some(condition) = unwrap_condition(expr, signature) {
        return Some(condition);
    }
    if let Some(condition) = index_panic_condition(expr, signature) {
        return Some(condition);
    }
    div_panic_condition(expr, signature)
}

fn unwrap_condition(expr: &RustExpr, signature: &Signature) -> Option<Expr> {
    let (param, side, _) = unwrap_parts(expr, signature).ok().flatten()?;
    let kind = match side {
        PayloadSide::Some => TagKind::None,
        PayloadSide::Ok => TagKind::Err,
        PayloadSide::Err | PayloadSide::Enum { .. } => return None,
    };
    Some(Expr::Tag { param, kind })
}

fn index_panic_condition(expr: &RustExpr, signature: &Signature) -> Option<Expr> {
    let RustExpr::Index(index) = strip_expr(expr) else {
        return None;
    };
    let base = array_base_name(&index.expr)?;
    let slots = array_slots(signature, &base)?;
    let name = axis_name(&index.index)?;
    let param = signature
        .params()
        .iter()
        .position(|parameter| same_name(parameter, &name))?;
    let len = i128::try_from(slots.len()).ok()?;
    Some(Expr::Cmp(param, CmpOp::Ge, len))
}

fn div_panic_condition(expr: &RustExpr, signature: &Signature) -> Option<Expr> {
    let RustExpr::Binary(binary) = strip_expr(expr) else {
        return None;
    };
    if !matches!(binary.op, BinOp::Div(_) | BinOp::Rem(_)) {
        return None;
    }
    if literal_zero(&binary.right) {
        return Some(Expr::Lit(true));
    }
    let name = axis_name(&binary.right)?;
    let param = signature
        .params()
        .iter()
        .position(|parameter| same_name(parameter, &name))?;
    let ty = signature.param_types().get(param)?;
    span_contains_zero(ty).then_some(Expr::Is(param, Value::Int(0)))
}

fn literal_zero(expr: &RustExpr) -> bool {
    let RustExpr::Lit(lit) = strip_expr(expr) else {
        return false;
    };
    let Lit::Int(value) = &lit.lit else {
        return false;
    };
    value.base10_parse::<i128>().ok() == Some(0)
}

fn span_contains_zero(ty: &Ty) -> bool {
    let Some(span) = ty.anchor_span() else {
        return false;
    };
    span.min <= 0 && span.max.is_none_or(|max| max >= 0)
}

/// What a divisor contributes to the panic split.
enum DivGuard {
    /// The divisor is the literal `0`. The expression always panics.
    Always,
    /// The divisor is this parameter, and `0` is in its span.
    Param(usize),
}

/// Wraps division and remainder so a zero divisor is its own panics cell.
fn arith_to_value(arith: Arith, signature: &Signature) -> Result<ValueExpr, FrontendError> {
    let mut guards = Vec::new();
    collect_div_guards(&arith, signature, &mut guards)?;
    if guards.iter().any(|guard| matches!(guard, DivGuard::Always)) {
        return Ok(ValueExpr::Panic);
    }
    let mut seen = HashSet::new();
    let mut expr = ValueExpr::Arith(arith);
    for guard in guards {
        let DivGuard::Param(index) = guard else {
            continue;
        };
        if !seen.insert(index) {
            continue;
        }
        expr = ValueExpr::If(
            Box::new(Expr::Is(index, Value::Int(0))),
            Box::new(ValueExpr::Panic),
            Box::new(expr),
        );
    }
    Ok(expr)
}

fn collect_div_guards(
    arith: &Arith,
    signature: &Signature,
    guards: &mut Vec<DivGuard>,
) -> Result<(), FrontendError> {
    match arith {
        Arith::Lit(_) | Arith::Param(_) => Ok(()),
        Arith::Neg(inner) | Arith::Wide(inner) => collect_div_guards(inner, signature, guards),
        Arith::Bin(op, left, right) => {
            collect_div_guards(left, signature, guards)?;
            collect_div_guards(right, signature, guards)?;
            if matches!(op, ArithOp::Div | ArithOp::Rem) {
                if let Some(guard) = divisor_guard(right, signature)? {
                    guards.push(guard);
                }
            }
            Ok(())
        }
    }
}

fn divisor_guard(
    divisor: &Arith,
    signature: &Signature,
) -> Result<Option<DivGuard>, FrontendError> {
    match divisor {
        Arith::Lit(0) => Ok(Some(DivGuard::Always)),
        Arith::Lit(_) => Ok(None),
        Arith::Param(index) => {
            let contains = signature
                .param_types()
                .get(*index)
                .is_some_and(span_contains_zero);
            Ok(contains.then_some(DivGuard::Param(*index)))
        }
        Arith::Neg(_) | Arith::Wide(_) | Arith::Bin(..) => Err(unsupported(
            "division or remainder by an expression other than a parameter or a literal; the zero test is outside the vocabulary, so the panicking inputs were not split into a cell",
        )),
    }
}

/// `Some` / `None` when `expected` is an `Option`, or `Ok` / `Err` when it is a `Result`.
///
/// `Ok(None)` means the expression is not a constructor of `expected`, so the caller keeps reading it. A constructor whose payload does not parse is an error.
///
/// # Errors
///
/// Returns an error when the expression is the other sum's constructor, the right constructor with the wrong number of arguments, or a payload that does not parse.
fn sum_constructor(
    expr: &RustExpr,
    signature: &Signature,
    expected: &Ty,
) -> Result<Option<ValueExpr>, FrontendError> {
    match expected {
        Ty::Option(inner) => option_constructor(expr, signature, inner),
        Ty::Result { ok, err } => result_constructor(expr, signature, ok, err),
        _ => Ok(None),
    }
}

fn option_constructor(
    expr: &RustExpr,
    signature: &Signature,
    inner: &Ty,
) -> Result<Option<ValueExpr>, FrontendError> {
    let expr = strip_expr(expr);
    if let RustExpr::Path(path) = expr
        && path.attrs.is_empty()
        && path.qself.is_none()
        && path_is_none(&path.path)
    {
        return Ok(Some(ValueExpr::Const(option_none(inner))));
    }
    let RustExpr::Call(call) = expr else {
        return Ok(None);
    };
    if !call.attrs.is_empty() {
        return Ok(None);
    }
    if call_named(call.func.as_ref(), "Ok") || call_named(call.func.as_ref(), "Err") {
        return Err(unsupported("expected Some(...) or None in an Option value"));
    }
    if !call_named(call.func.as_ref(), "Some") {
        return Ok(None);
    }
    let argument = one_argument(call, "Some")?;
    let payload = parse_typed_value(argument, signature, inner)?;
    Ok(Some(fold_ctor(SumCtor::Some, inner, payload)))
}

fn result_constructor(
    expr: &RustExpr,
    signature: &Signature,
    ok: &Ty,
    err: &Ty,
) -> Result<Option<ValueExpr>, FrontendError> {
    let expr = strip_expr(expr);
    if let RustExpr::Path(path) = expr
        && path.attrs.is_empty()
        && path.qself.is_none()
        && path_is_none(&path.path)
    {
        return Err(unsupported(
            "expected Ok(...) or Err(...) in a Result value",
        ));
    }
    let RustExpr::Call(call) = expr else {
        return Ok(None);
    };
    if !call.attrs.is_empty() {
        return Ok(None);
    }
    if call_named(call.func.as_ref(), "Some") {
        return Err(unsupported(
            "expected Ok(...) or Err(...) in a Result value",
        ));
    }
    let (ctor, payload_ty) = if call_named(call.func.as_ref(), "Ok") {
        (SumCtor::Ok, ok)
    } else if call_named(call.func.as_ref(), "Err") {
        (SumCtor::Err, err)
    } else {
        return Ok(None);
    };
    let argument = one_argument(call, ctor.name())?;
    let payload = parse_typed_value(argument, signature, payload_ty)?;
    Ok(Some(fold_ctor(ctor, payload_ty, payload)))
}

/// `Enum::Variant` or `Enum::Variant(payload)` when `expected` is that enum.
///
/// A path that is not a variant of `expected` is `Ok(None)`, so the caller
/// keeps reading the expression. A variant written with the wrong shape is an error.
fn enum_constructor(
    expr: &RustExpr,
    signature: &Signature,
    expected: &Ty,
) -> Result<Option<ValueExpr>, FrontendError> {
    let Ty::Enum { name, variants } = expected else {
        return Ok(None);
    };
    let expr = strip_expr(expr);
    if let RustExpr::Path(path) = expr
        && path.attrs.is_empty()
        && path.qself.is_none()
    {
        let Some((_, variant)) = enum_variant_of(&path.path, name, variants) else {
            return Ok(None);
        };
        if !variant.is_unit() {
            return Err(unsupported(format!(
                "expected {name}::{}(...) with {} argument(s)",
                variant.name,
                variant.payload.len()
            )));
        }
        return Ok(Some(ValueExpr::Const(Value::Variant(format!(
            "{name}::{}",
            variant.name
        )))));
    }
    let RustExpr::Call(call) = expr else {
        return Ok(None);
    };
    if !call.attrs.is_empty() {
        return Ok(None);
    }
    let RustExpr::Path(path) = call.func.as_ref() else {
        return Ok(None);
    };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return Ok(None);
    }
    let Some((_, variant)) = enum_variant_of(&path.path, name, variants) else {
        return Ok(None);
    };
    if variant.is_unit() {
        return Err(unsupported(format!(
            "expected {name}::{} with no arguments",
            variant.name
        )));
    }
    if call.args.len() != variant.payload.len() {
        return Err(unsupported(format!(
            "expected {name}::{}(...) with {} argument(s)",
            variant.name,
            variant.payload.len()
        )));
    }
    let mut payloads = Vec::with_capacity(variant.payload.len());
    for (argument, payload_ty) in call.args.iter().zip(&variant.payload) {
        payloads.push(parse_typed_value(argument, signature, payload_ty)?);
    }
    Ok(Some(fold_enum_ctor(
        &format!("{name}::{}", variant.name),
        payloads,
    )))
}

/// A constructor whose every payload is constant is the constructed variant.
/// Anything else stays a constructor node.
fn fold_enum_ctor(path: &str, payloads: Vec<ValueExpr>) -> ValueExpr {
    let constants = payloads.iter().try_fold(Vec::new(), |mut values, payload| {
        let ValueExpr::Const(value) = payload else {
            return None;
        };
        values.push(value.clone());
        Some(values)
    });
    if let Some(values) = constants {
        ValueExpr::Const(Value::WithPayload {
            path: path.to_owned(),
            payloads: values,
        })
    } else {
        ValueExpr::EnumCtor {
            path: path.to_owned(),
            payloads,
        }
    }
}

fn one_argument<'a>(call: &'a ExprCall, name: &str) -> Result<&'a RustExpr, FrontendError> {
    call.args
        .first()
        .filter(|_| call.args.len() == 1)
        .ok_or_else(|| unsupported(format!("expected {name}(...) with one argument")))
}

/// A constant payload is the constructed value. Anything else stays a constructor node.
fn fold_ctor(ctor: SumCtor, payload_ty: &Ty, payload: ValueExpr) -> ValueExpr {
    match payload {
        ValueExpr::Const(value) => ValueExpr::Const(ctor.apply(payload_ty, value)),
        payload => ValueExpr::Ctor {
            ctor,
            payload_ty: payload_ty.clone(),
            payload: Box::new(payload),
        },
    }
}

/// Lowers a `Vec` value: a `vec!` literal, a parameter of the same type, or an `if` / `match` of those.
fn parse_vec_value(
    expr: &RustExpr,
    signature: &Signature,
    expected: &Ty,
) -> Result<ValueExpr, FrontendError> {
    let Ty::Slice { elem, .. } = expected else {
        return Err(unsupported("expected a Vec value"));
    };
    match expr {
        RustExpr::Paren(paren) if paren.attrs.is_empty() => {
            parse_vec_value(&paren.expr, signature, expected)
        }
        RustExpr::Group(group) if group.attrs.is_empty() => {
            parse_vec_value(&group.expr, signature, expected)
        }
        RustExpr::Block(block) if block.attrs.is_empty() && block.label.is_none() => {
            parse_vec_value(block_tail(&block.block)?, signature, expected)
        }
        RustExpr::If(if_expr) if if_expr.attrs.is_empty() => {
            let condition = parse_expr(&if_expr.cond, signature)?;
            let then_branch =
                parse_vec_value(block_tail(&if_expr.then_branch)?, signature, expected)?;
            let Some((_, else_branch)) = &if_expr.else_branch else {
                return Err(unsupported("expected an else branch in the function body"));
            };
            let else_branch = parse_vec_value(else_branch, signature, expected)?;
            Ok(ValueExpr::If(
                Box::new(condition),
                Box::new(then_branch),
                Box::new(else_branch),
            ))
        }
        RustExpr::Match(match_expr) if expected.same_type(signature.return_ty()) => {
            lower_match_value(match_expr, signature)
        }
        RustExpr::Macro(mac) if mac.attrs.is_empty() && mac.mac.path.is_ident("vec") => {
            parse_vec_literal(mac, signature, elem)
        }
        RustExpr::Path(_) | RustExpr::Field(_) => {
            let Some(name) = axis_name(expr) else {
                return Err(vec_value_error());
            };
            let Some(index) = signature
                .params()
                .iter()
                .position(|param| same_name(param, &name))
            else {
                return Err(vec_value_error());
            };
            let same = signature
                .param_types()
                .get(index)
                .is_some_and(|ty| ty.same_type(expected));
            if same {
                Ok(ValueExpr::Param(index))
            } else {
                Err(vec_value_error())
            }
        }
        _ => Err(vec_value_error()),
    }
}

fn vec_value_error() -> FrontendError {
    unsupported(
        "expected a vec! literal, a Vec parameter, an if expression, or a match expression in the function body",
    )
}

/// Lowers a `vec!` literal; the repeat form needs a literal count.
fn parse_vec_literal(
    mac: &syn::ExprMacro,
    signature: &Signature,
    elem: &Ty,
) -> Result<ValueExpr, FrontendError> {
    use syn::parse::Parser as _;
    if let Some((element, count)) = vec_repeat_parts(&mac.mac.tokens) {
        let element = parse_typed_value(&element, signature, elem)?;
        let Some(count) = usize::try_from(count).ok().filter(|count| *count <= 64) else {
            return Err(unsupported("a `vec!` repeat count above 64 is not read"));
        };
        return Ok(ValueExpr::Seq(vec![element; count]));
    }
    let parsed = Punctuated::<RustExpr, Token![,]>::parse_terminated
        .parse2(mac.mac.tokens.clone())
        .map_err(|_| vec_value_error())?;
    if parsed.len() > 64 {
        return Err(unsupported(
            "a `vec!` literal above 64 elements is not read",
        ));
    }
    let mut elements = Vec::with_capacity(parsed.len());
    for element in &parsed {
        elements.push(parse_typed_value(element, signature, elem)?);
    }
    Ok(ValueExpr::Seq(elements))
}

/// Splits `vec![element; count]` tokens into the element expression and a literal count.
fn vec_repeat_parts(tokens: &proc_macro2::TokenStream) -> Option<(RustExpr, i128)> {
    use proc_macro2::TokenTree;
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let split = trees
        .iter()
        .position(|tree| matches!(tree, TokenTree::Punct(punct) if punct.as_char() == ';'))?;
    let mut iter = trees.into_iter();
    let element: proc_macro2::TokenStream = iter.by_ref().take(split).collect();
    iter.next();
    let count: proc_macro2::TokenStream = iter.collect();
    let element = syn::parse2::<RustExpr>(element).ok()?;
    let count = syn::parse2::<RustExpr>(count).ok()?;
    let count = const_int(&count)?;
    Some((element, count))
}

/// A returned struct literal.
fn parse_record_expr(
    expr: &RustExpr,
    signature: &Signature,
    name: &str,
    fields: &[(String, Ty)],
) -> Result<ValueExpr, FrontendError> {
    let expr = strip(expr);
    let RustExpr::Struct(literal) = expr else {
        return Err(unsupported(format!("expected a `{name}` literal")));
    };
    let declared: Vec<&str> = fields.iter().map(|(field, _)| field.as_str()).collect();
    let aligned = aligned_struct_fields(literal, name, &declared)?;
    let mut lowered = Vec::with_capacity(fields.len());
    for ((field_name, field_ty), field_expr) in fields.iter().zip(aligned) {
        let value = parse_typed_value(field_expr, signature, field_ty)?;
        lowered.push((field_name.clone(), value));
    }
    Ok(ValueExpr::Record {
        name: name.to_owned(),
        fields: lowered,
        form: RecordForm::Struct,
    })
}

/// A returned tuple expression.
fn parse_tuple_expr(
    expr: &RustExpr,
    signature: &Signature,
    fields: &[(String, Ty)],
) -> Result<ValueExpr, FrontendError> {
    let expr = strip(expr);
    let RustExpr::Tuple(tuple) = expr else {
        return Err(unsupported("expected a tuple expression"));
    };
    if !tuple.attrs.is_empty() {
        return Err(unsupported("expected a tuple expression"));
    }
    if tuple.elems.len() != fields.len() {
        return Err(unsupported(format!(
            "expected a {}-element tuple expression",
            fields.len()
        )));
    }
    let mut lowered = Vec::with_capacity(fields.len());
    for ((field_name, field_ty), element) in fields.iter().zip(&tuple.elems) {
        let value = parse_typed_value(element, signature, field_ty)?;
        lowered.push((field_name.clone(), value));
    }
    Ok(ValueExpr::Record {
        name: String::new(),
        fields: lowered,
        form: RecordForm::Tuple,
    })
}

/// A parameter whose value is the returned value.
fn passthrough_param(expr: &RustExpr, signature: &Signature, expected: &Ty) -> Option<usize> {
    let name = axis_name(expr)?;
    let index = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))?;
    let ty = signature.param_types().get(index)?;
    if ty.same_type(expected) || (expected.is_string() && ty.is_str_carrier()) {
        Some(index)
    } else {
        None
    }
}

/// `"..." .to_string()`, `String::from(...)`, and the same forms on a string parameter.
///
/// # Errors
///
/// Returns an error when the expression is a string conversion whose
/// receiver is neither a literal nor a string parameter.
fn string_conversion(
    expr: &RustExpr,
    signature: &Signature,
) -> Result<Option<ValueExpr>, FrontendError> {
    if let Some(value) = owned_string_literal(expr) {
        return Ok(Some(ValueExpr::Const(value)));
    }
    if let Some(index) = string_method_param(expr, signature) {
        return Ok(Some(ValueExpr::Param(index)));
    }
    if let Some(argument) = string_from_argument(expr) {
        if let Some(index) = string_param_index(argument, signature) {
            return Ok(Some(ValueExpr::Param(index)));
        }
        return Err(unsupported(
            "a String conversion is read only from a string literal or a string parameter",
        ));
    }
    if is_string_method(expr) {
        return Err(unsupported(
            "a String conversion is read only from a string literal or a string parameter",
        ));
    }
    Ok(None)
}

/// `param.to_string()` or `param.to_owned()` when `param` is `&str` or `String`.
fn string_method_param(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let RustExpr::MethodCall(call) = strip(expr) else {
        return None;
    };
    if !call.attrs.is_empty()
        || call.turbofish.is_some()
        || !call.args.is_empty()
        || (call.method != "to_string" && call.method != "to_owned")
    {
        return None;
    }
    string_param_index(&call.receiver, signature)
}

/// Whether `expr` is `to_string` or `to_owned` with no arguments.
fn is_string_method(expr: &RustExpr) -> bool {
    let RustExpr::MethodCall(call) = strip(expr) else {
        return false;
    };
    call.attrs.is_empty()
        && call.turbofish.is_none()
        && call.args.is_empty()
        && (call.method == "to_string" || call.method == "to_owned")
}

/// The argument of `String::from(...)`, when `expr` is that call.
fn string_from_argument(expr: &RustExpr) -> Option<&RustExpr> {
    let RustExpr::Call(call) = strip(expr) else {
        return None;
    };
    if !call.attrs.is_empty() || call.args.len() != 1 || !string_from_path(call.func.as_ref()) {
        return None;
    }
    call.args.first()
}

/// Index of a `&str` or `String` parameter named by `expr`.
fn string_param_index(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let name = axis_name(expr)?;
    let index = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))?;
    signature
        .param_types()
        .get(index)
        .is_some_and(Ty::is_str_carrier)
        .then_some(index)
}

/// Named fields of `literal` in `fields` order.
fn aligned_struct_fields<'a>(
    literal: &'a syn::ExprStruct,
    name: &str,
    fields: &[&str],
) -> Result<Vec<&'a RustExpr>, FrontendError> {
    if !literal.attrs.is_empty() || literal.qself.is_some() {
        return Err(unsupported(format!("expected a `{name}` literal")));
    }
    if literal.rest.is_some() {
        return Err(unsupported(
            "struct update syntax in a struct value is unsupported",
        ));
    }
    let Some(ident) = literal.path.get_ident() else {
        return Err(unsupported(format!("expected a `{name}` literal")));
    };
    if !same_name(&ident.to_string(), name) {
        return Err(unsupported(format!("expected a `{name}` literal")));
    }
    let mut aligned = Vec::with_capacity(fields.len());
    for field_name in fields {
        let mut found = None;
        for field in &literal.fields {
            let syn::Member::Named(member) = &field.member else {
                return Err(unsupported(format!("expected named fields of `{name}`")));
            };
            if !same_name(&member.to_string(), field_name) {
                continue;
            }
            if found.is_some() || !field.attrs.is_empty() {
                return Err(unsupported(format!(
                    "duplicate field `{field_name}` in `{name}`"
                )));
            }
            found = Some(&field.expr);
        }
        let Some(expr) = found else {
            return Err(unsupported(format!(
                "expected field `{field_name}` of `{name}`"
            )));
        };
        aligned.push(expr);
    }
    if literal.fields.len() != fields.len() {
        return Err(unsupported(format!(
            "`{name}` has a field that is not part of the declaration"
        )));
    }
    Ok(aligned)
}

/// Lowers integer arithmetic.
fn parse_arith(
    expr: &RustExpr,
    signature: &Signature,
    expected: &Ty,
) -> Result<Option<Arith>, FrontendError> {
    match expr {
        RustExpr::Paren(paren) if paren.attrs.is_empty() => {
            parse_arith(&paren.expr, signature, expected)
        }
        RustExpr::Group(group) if group.attrs.is_empty() => {
            parse_arith(&group.expr, signature, expected)
        }
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Neg(_)) => {
            let Some(inner) = parse_arith(&unary.expr, signature, expected)? else {
                return Ok(None);
            };
            Ok(Some(Arith::Neg(Box::new(inner))))
        }
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Deref(_)) => {
            parse_arith(&unary.expr, signature, expected)
        }
        RustExpr::Binary(binary) if binary.attrs.is_empty() => {
            let Some(op) = arith_op(&binary.op) else {
                return Ok(None);
            };
            let (Some(left), Some(right)) = (
                parse_arith(&binary.left, signature, expected)?,
                parse_arith(&binary.right, signature, expected)?,
            ) else {
                return Ok(None);
            };
            Ok(Some(Arith::Bin(op, Box::new(left), Box::new(right))))
        }
        RustExpr::MethodCall(call) if call.attrs.is_empty() => {
            let Some(recognized) = int_method_call(expr, signature)? else {
                return Ok(None);
            };
            let IntMethod::Pow(exponent) = recognized.method else {
                return Ok(None);
            };
            let Some(base) = parse_arith(&call.receiver, signature, expected)? else {
                return Ok(None);
            };
            Ok(Some(pow_expansion(&base, exponent)))
        }
        RustExpr::Lit(_) => Ok(int_literal(expr, expected).map(Arith::Lit)),
        RustExpr::Path(_) | RustExpr::Field(_) | RustExpr::Index(_) => {
            let Some(name) = axis_name(expr) else {
                return Ok(None);
            };
            let Some(index) = signature
                .params()
                .iter()
                .position(|param| same_name(param, &name))
            else {
                return Ok(None);
            };
            let integer = signature.param_types().get(index).is_some_and(Ty::is_int);
            Ok(integer.then_some(Arith::Param(index)))
        }
        _ => Ok(None),
    }
}

/// A pure scalar method on an integer parameter, read for lowering.
#[derive(Clone, Copy)]
enum IntMethod {
    Abs,
    Min(i128),
    Max(i128),
    Clamp(i128, i128),
    Signum,
    Pow(u32),
    IsMultipleOf(i64),
    IsPositive,
    IsNegative,
    WrappingAdd(i128),
    WrappingSub(i128),
    WrappingMul(i128),
    CheckedAdd(i128),
    CheckedSub(i128),
    CheckedMul(i128),
    SaturatingAdd(i128),
    SaturatingSub(i128),
    SaturatingMul(i128),
}

/// An [`IntMethod`] with the signature index of its receiver.
#[derive(Clone, Copy)]
struct IntMethodCall {
    param: usize,
    method: IntMethod,
}

/// The integer parameter an expression names, with its type.
fn int_axis<'a>(expr: &RustExpr, signature: &'a Signature) -> Option<(usize, &'a Ty)> {
    let name = axis_name(expr)?;
    let index = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))?;
    let ty = signature.param_types().get(index)?;
    ty.is_int().then_some((index, ty))
}

/// Reads a pure scalar method call on an integer parameter.
fn int_method_call(
    expr: &RustExpr,
    signature: &Signature,
) -> Result<Option<IntMethodCall>, FrontendError> {
    match expr {
        RustExpr::Paren(paren) if paren.attrs.is_empty() => int_method_call(&paren.expr, signature),
        RustExpr::Group(group) if group.attrs.is_empty() => int_method_call(&group.expr, signature),
        RustExpr::MethodCall(call) if call.attrs.is_empty() && call.turbofish.is_none() => {
            let args: Vec<&RustExpr> = call.args.iter().collect();
            int_method_parts(&call.receiver, &call.method.to_string(), &args, signature)
        }
        _ => Ok(None),
    }
}

/// Reads the receiver, name, and arguments of an integer method call.
fn int_method_parts(
    receiver: &RustExpr,
    name: &str,
    args: &[&RustExpr],
    signature: &Signature,
) -> Result<Option<IntMethodCall>, FrontendError> {
    let Some((param, ty)) = int_axis(receiver, signature) else {
        return Ok(None);
    };
    let Ty::Int {
        name: type_name, ..
    } = ty
    else {
        return Ok(None);
    };
    let signed = type_name.starts_with('i');
    let literal = |arg: &RustExpr| int_literal(arg, ty);
    let unary = |method: IntMethod| -> Result<Option<IntMethodCall>, FrontendError> {
        Ok(Some(IntMethodCall { param, method }))
    };
    let method = match (name, args) {
        ("abs", []) => {
            if !signed {
                return Err(unsupported("method `abs` is not a supported observation"));
            }
            IntMethod::Abs
        }
        ("signum", []) => IntMethod::Signum,
        ("is_positive", []) => {
            if !signed {
                return Err(unsupported(
                    "method `is_positive` is not a supported observation",
                ));
            }
            IntMethod::IsPositive
        }
        ("is_negative", []) => {
            if !signed {
                return Err(unsupported(
                    "method `is_negative` is not a supported observation",
                ));
            }
            IntMethod::IsNegative
        }
        ("min", [arg]) => {
            let Some(value) = literal(arg) else {
                return Ok(None);
            };
            IntMethod::Min(value)
        }
        ("max", [arg]) => {
            let Some(value) = literal(arg) else {
                return Ok(None);
            };
            IntMethod::Max(value)
        }
        ("clamp", [low, high]) => {
            let (Some(low), Some(high)) = (literal(low), literal(high)) else {
                return Ok(None);
            };
            if low > high {
                return Err(unsupported("`clamp` lower bound exceeds its upper bound"));
            }
            IntMethod::Clamp(low, high)
        }
        ("pow", [arg]) => {
            let Some(exponent) = const_int(arg).and_then(|value| u32::try_from(value).ok()) else {
                return Ok(None);
            };
            if exponent > 4 {
                return Ok(None);
            }
            IntMethod::Pow(exponent)
        }
        ("is_multiple_of", [arg]) => {
            let Some(modulus) = literal(arg) else {
                return Ok(None);
            };
            if modulus == 0 {
                return Err(unsupported("`is_multiple_of` with a zero modulus"));
            }
            let Some(modulus) = i64::try_from(modulus.unsigned_abs()).ok() else {
                return Ok(None);
            };
            IntMethod::IsMultipleOf(modulus)
        }
        (name, [arg]) => {
            let Some(value) = literal(arg) else {
                return Ok(None);
            };
            let Some(method) = literal_overflow_method(name, value) else {
                return Ok(None);
            };
            method
        }
        _ => return Ok(None),
    };
    unary(method)
}

/// `wrapping_`, `checked_`, and `saturating_` add, sub, and mul.
fn literal_overflow_method(name: &str, value: i128) -> Option<IntMethod> {
    Some(match name {
        "wrapping_add" => IntMethod::WrappingAdd(value),
        "wrapping_sub" => IntMethod::WrappingSub(value),
        "wrapping_mul" => IntMethod::WrappingMul(value),
        "checked_add" => IntMethod::CheckedAdd(value),
        "checked_sub" => IntMethod::CheckedSub(value),
        "checked_mul" => IntMethod::CheckedMul(value),
        "saturating_add" => IntMethod::SaturatingAdd(value),
        "saturating_sub" => IntMethod::SaturatingSub(value),
        "saturating_mul" => IntMethod::SaturatingMul(value),
        _ => return None,
    })
}

/// Expands `base.pow(exponent)` for a literal exponent of at most four.
fn pow_expansion(base: &Arith, exponent: u32) -> Arith {
    if exponent == 0 {
        return Arith::Lit(1);
    }
    let mut result = base.clone();
    for _ in 1..exponent {
        result = Arith::Bin(ArithOp::Mul, Box::new(result), Box::new(base.clone()));
    }
    result
}

/// Lowers an integer method call in value position to an `if` over its receiver.
fn int_method_value(
    expr: &RustExpr,
    signature: &Signature,
) -> Result<Option<ValueExpr>, FrontendError> {
    let Some(recognized) = int_method_call(expr, signature)? else {
        return Ok(None);
    };
    let param = recognized.param;
    let constant = |value: i128| ValueExpr::Const(Value::Int(value));
    let if_ = |op: CmpOp, bound: i128, then_branch: ValueExpr, else_branch: ValueExpr| {
        ValueExpr::If(
            Box::new(Expr::Cmp(param, op, bound)),
            Box::new(then_branch),
            Box::new(else_branch),
        )
    };
    let lowered = match recognized.method {
        IntMethod::Abs => if_(
            CmpOp::Ge,
            0,
            ValueExpr::Param(param),
            ValueExpr::Arith(Arith::Neg(Box::new(Arith::Param(param)))),
        ),
        IntMethod::Min(bound) => if_(CmpOp::Le, bound, ValueExpr::Param(param), constant(bound)),
        IntMethod::Max(bound) => if_(CmpOp::Ge, bound, ValueExpr::Param(param), constant(bound)),
        IntMethod::Clamp(low, high) => if_(
            CmpOp::Lt,
            low,
            constant(low),
            if_(CmpOp::Gt, high, constant(high), ValueExpr::Param(param)),
        ),
        IntMethod::Signum => if_(
            CmpOp::Gt,
            0,
            constant(1),
            if_(CmpOp::Lt, 0, constant(-1), constant(0)),
        ),
        IntMethod::WrappingAdd(literal) => {
            return lower_wrapping_add(signature, param, literal).map(Some);
        }
        IntMethod::WrappingSub(literal) => {
            return lower_wrapping_sub(signature, param, literal).map(Some);
        }
        IntMethod::WrappingMul(literal) => {
            return lower_wrapping_mul(signature, param, literal).map(Some);
        }
        IntMethod::SaturatingAdd(literal) => {
            return lower_saturating_add(signature, param, literal).map(Some);
        }
        IntMethod::SaturatingSub(literal) => {
            return lower_saturating_sub(signature, param, literal).map(Some);
        }
        IntMethod::SaturatingMul(literal) => {
            return lower_saturating_mul(signature, param, literal).map(Some);
        }
        IntMethod::Pow(_)
        | IntMethod::IsMultipleOf(_)
        | IntMethod::IsPositive
        | IntMethod::IsNegative
        | IntMethod::CheckedAdd(_)
        | IntMethod::CheckedSub(_)
        | IntMethod::CheckedMul(_) => return Ok(None),
    };
    Ok(Some(lowered))
}

/// Lowers `checked_add` / `checked_sub` / `checked_mul` when the expected type is `Option` of an integer.
fn checked_method_value(
    expr: &RustExpr,
    signature: &Signature,
    payload_ty: &Ty,
) -> Result<Option<ValueExpr>, FrontendError> {
    let Some(recognized) = int_method_call(expr, signature)? else {
        return Ok(None);
    };
    let param = recognized.param;
    let lowered = match recognized.method {
        IntMethod::CheckedAdd(literal) => lower_checked_add(signature, param, literal, payload_ty)?,
        IntMethod::CheckedSub(literal) => lower_checked_sub(signature, param, literal, payload_ty)?,
        IntMethod::CheckedMul(literal) => lower_checked_mul(signature, param, literal, payload_ty)?,
        _ => return Ok(None),
    };
    Ok(Some(lowered))
}

/// Most affine pieces a multiplied integer method may emit.
const MAX_MUL_PIECES: i128 = 64;

fn int_const(value: i128) -> ValueExpr {
    ValueExpr::Const(Value::Int(value))
}

fn int_if(
    param: usize,
    op: CmpOp,
    bound: i128,
    then_branch: ValueExpr,
    else_branch: ValueExpr,
) -> ValueExpr {
    ValueExpr::If(
        Box::new(Expr::Cmp(param, op, bound)),
        Box::new(then_branch),
        Box::new(else_branch),
    )
}

fn wide_bin(op: ArithOp, param: usize, literal: i128) -> ValueExpr {
    ValueExpr::Arith(Arith::Wide(Box::new(Arith::Bin(
        op,
        Box::new(Arith::Param(param)),
        Box::new(Arith::Lit(literal)),
    ))))
}

fn wide_neg(param: usize) -> ValueExpr {
    ValueExpr::Arith(Arith::Wide(Box::new(Arith::Neg(Box::new(Arith::Param(
        param,
    ))))))
}

fn wide_sub_from(literal: i128, param: usize) -> ValueExpr {
    ValueExpr::Arith(Arith::Wide(Box::new(Arith::Bin(
        ArithOp::Sub,
        Box::new(Arith::Lit(literal)),
        Box::new(Arith::Param(param)),
    ))))
}

fn some_value(payload_ty: &Ty, payload: ValueExpr) -> ValueExpr {
    match payload {
        ValueExpr::Const(value) => ValueExpr::Const(SumCtor::Some.apply(payload_ty, value)),
        other => ValueExpr::Ctor {
            ctor: SumCtor::Some,
            payload_ty: payload_ty.clone(),
            payload: Box::new(other),
        },
    }
}

fn none_value(payload_ty: &Ty) -> ValueExpr {
    ValueExpr::Const(option_none(payload_ty))
}

fn receiver_limits(
    signature: &Signature,
    param: usize,
) -> Result<crate::ir::IntLimits, FrontendError> {
    let name = signature
        .params()
        .get(param)
        .map_or("parameter", String::as_str);
    let Some(Ty::Int {
        name: type_name, ..
    }) = signature.param_types().get(param)
    else {
        return Err(unsupported(format!(
            "method receiver `{name}` is not an integer parameter"
        )));
    };
    integer_type_bounds(type_name)
        .ok_or_else(|| unsupported(format!("integer type `{type_name}` has no modeled range")))
}

fn type_modulus(limits: crate::ir::IntLimits) -> Result<i128, FrontendError> {
    let Some(max) = limits.max else {
        return Err(unsupported(
            "wrapping and checked arithmetic needs a claimed type maximum",
        ));
    };
    max.checked_sub(limits.min)
        .and_then(|width| width.checked_add(1))
        .ok_or_else(|| unsupported("the integer type's width does not fit in the carrier"))
}

fn literal_in_type(
    limits: crate::ir::IntLimits,
    literal: i128,
    method: &str,
) -> Result<(), FrontendError> {
    if limits.contains(literal) {
        Ok(())
    } else {
        Err(unsupported(format!(
            "`{method}` argument {literal} is outside the receiver type"
        )))
    }
}

fn carrier_overflow() -> FrontendError {
    unsupported("integer method arithmetic does not fit in the carrier")
}

fn too_many_pieces(method: &str, literal: i128, count: i128) -> FrontendError {
    unsupported(format!(
        "`{method}` by {literal} splits into {count} affine pieces, above the limit of {MAX_MUL_PIECES}"
    ))
}

fn claimed_max(limits: crate::ir::IntLimits) -> Result<i128, FrontendError> {
    limits
        .max
        .ok_or_else(|| unsupported("integer method needs a claimed type maximum"))
}

fn lower_wrapping_add(
    signature: &Signature,
    param: usize,
    literal: i128,
) -> Result<ValueExpr, FrontendError> {
    let limits = receiver_limits(signature, param)?;
    literal_in_type(limits, literal, "wrapping_add")?;
    let modulus = type_modulus(limits)?;
    let offset = literal
        .checked_rem_euclid(modulus)
        .ok_or_else(carrier_overflow)?;
    if offset == 0 {
        return Ok(ValueExpr::Param(param));
    }
    let max = claimed_max(limits)?;
    let bound = max.checked_sub(offset).ok_or_else(carrier_overflow)?;
    let wrapped = offset.checked_sub(modulus).ok_or_else(carrier_overflow)?;
    Ok(int_if(
        param,
        CmpOp::Le,
        bound,
        wide_bin(ArithOp::Add, param, offset),
        wide_bin(ArithOp::Add, param, wrapped),
    ))
}

fn lower_wrapping_sub(
    signature: &Signature,
    param: usize,
    literal: i128,
) -> Result<ValueExpr, FrontendError> {
    let limits = receiver_limits(signature, param)?;
    literal_in_type(limits, literal, "wrapping_sub")?;
    let modulus = type_modulus(limits)?;
    let offset = literal
        .checked_rem_euclid(modulus)
        .ok_or_else(carrier_overflow)?;
    if offset == 0 {
        return Ok(ValueExpr::Param(param));
    }
    let bound = limits
        .min
        .checked_add(offset)
        .ok_or_else(carrier_overflow)?;
    let wrapped = modulus.checked_sub(offset).ok_or_else(carrier_overflow)?;
    Ok(int_if(
        param,
        CmpOp::Ge,
        bound,
        wide_bin(ArithOp::Sub, param, offset),
        wide_bin(ArithOp::Add, param, wrapped),
    ))
}

fn lower_saturating_add(
    signature: &Signature,
    param: usize,
    literal: i128,
) -> Result<ValueExpr, FrontendError> {
    let limits = receiver_limits(signature, param)?;
    literal_in_type(limits, literal, "saturating_add")?;
    if literal == 0 {
        return Ok(ValueExpr::Param(param));
    }
    let max = claimed_max(limits)?;
    let (op, bound) = add_split(limits, literal)?;
    let end = if literal > 0 { max } else { limits.min };
    Ok(int_if(
        param,
        op,
        bound,
        wide_bin(ArithOp::Add, param, literal),
        int_const(end),
    ))
}

fn lower_saturating_sub(
    signature: &Signature,
    param: usize,
    literal: i128,
) -> Result<ValueExpr, FrontendError> {
    let limits = receiver_limits(signature, param)?;
    literal_in_type(limits, literal, "saturating_sub")?;
    if literal == 0 {
        return Ok(ValueExpr::Param(param));
    }
    let max = claimed_max(limits)?;
    let (op, bound, end) = sub_split(limits, max, literal)?;
    Ok(int_if(
        param,
        op,
        bound,
        wide_bin(ArithOp::Sub, param, literal),
        int_const(end),
    ))
}

fn lower_checked_add(
    signature: &Signature,
    param: usize,
    literal: i128,
    payload_ty: &Ty,
) -> Result<ValueExpr, FrontendError> {
    let limits = receiver_limits(signature, param)?;
    literal_in_type(limits, literal, "checked_add")?;
    if literal == 0 {
        return Ok(some_value(payload_ty, ValueExpr::Param(param)));
    }
    let (op, bound) = add_split(limits, literal)?;
    Ok(int_if(
        param,
        op,
        bound,
        some_value(payload_ty, wide_bin(ArithOp::Add, param, literal)),
        none_value(payload_ty),
    ))
}

fn lower_checked_sub(
    signature: &Signature,
    param: usize,
    literal: i128,
    payload_ty: &Ty,
) -> Result<ValueExpr, FrontendError> {
    let limits = receiver_limits(signature, param)?;
    literal_in_type(limits, literal, "checked_sub")?;
    if literal == 0 {
        return Ok(some_value(payload_ty, ValueExpr::Param(param)));
    }
    let max = claimed_max(limits)?;
    let (op, bound, _) = sub_split(limits, max, literal)?;
    Ok(int_if(
        param,
        op,
        bound,
        some_value(payload_ty, wide_bin(ArithOp::Sub, param, literal)),
        none_value(payload_ty),
    ))
}

/// Comparison that keeps `x + literal` inside the type, and its bound.
fn add_split(limits: crate::ir::IntLimits, literal: i128) -> Result<(CmpOp, i128), FrontendError> {
    let max = claimed_max(limits)?;
    if literal > 0 {
        let bound = max.checked_sub(literal).ok_or_else(carrier_overflow)?;
        return Ok((CmpOp::Le, bound));
    }
    let bound = limits
        .min
        .checked_sub(literal)
        .ok_or_else(carrier_overflow)?;
    Ok((CmpOp::Ge, bound))
}

/// Comparison that keeps `x - literal` inside the type, and the saturated end.
fn sub_split(
    limits: crate::ir::IntLimits,
    max: i128,
    literal: i128,
) -> Result<(CmpOp, i128, i128), FrontendError> {
    if literal > 0 {
        let bound = limits
            .min
            .checked_add(literal)
            .ok_or_else(carrier_overflow)?;
        return Ok((CmpOp::Ge, bound, limits.min));
    }
    let bound = max.checked_add(literal).ok_or_else(carrier_overflow)?;
    Ok((CmpOp::Le, bound, max))
}

fn lower_wrapping_mul(
    signature: &Signature,
    param: usize,
    literal: i128,
) -> Result<ValueExpr, FrontendError> {
    let limits = receiver_limits(signature, param)?;
    literal_in_type(limits, literal, "wrapping_mul")?;
    let modulus = type_modulus(limits)?;
    let max = claimed_max(limits)?;
    let reduced = literal
        .checked_rem_euclid(modulus)
        .ok_or_else(carrier_overflow)?;
    if reduced == 0 {
        return Ok(int_const(0));
    }
    if reduced == 1 {
        return Ok(ValueExpr::Param(param));
    }
    let negative_one = modulus.checked_sub(1).ok_or_else(carrier_overflow)?;
    if reduced == negative_one {
        return lower_wrapping_neg(param, limits.min, modulus);
    }
    if reduced > MAX_MUL_PIECES {
        return Err(too_many_pieces("wrapping_mul", literal, reduced));
    }
    let raw = unsigned_mul_pieces(modulus, reduced)?;
    let pieces = if limits.min == 0 {
        raw.iter()
            .map(|piece| AffinePiece {
                start: piece.start,
                add: piece.base,
                slope: reduced,
            })
            .collect()
    } else {
        signed_mul_pieces(max, modulus, reduced, &raw)?
    };
    let count = i128::try_from(pieces.len()).unwrap_or(i128::MAX);
    if count > MAX_MUL_PIECES {
        return Err(too_many_pieces("wrapping_mul", literal, count));
    }
    chain_pieces(param, pieces)
}

fn lower_wrapping_neg(param: usize, min: i128, modulus: i128) -> Result<ValueExpr, FrontendError> {
    if min == 0 {
        let above = 1;
        return Ok(int_if(
            param,
            CmpOp::Ge,
            above,
            wide_sub_from(modulus, param),
            int_const(0),
        ));
    }
    let above = min.checked_add(1).ok_or_else(carrier_overflow)?;
    Ok(int_if(
        param,
        CmpOp::Ge,
        above,
        wide_neg(param),
        int_const(min),
    ))
}

fn lower_checked_mul(
    signature: &Signature,
    param: usize,
    literal: i128,
    payload_ty: &Ty,
) -> Result<ValueExpr, FrontendError> {
    let limits = receiver_limits(signature, param)?;
    literal_in_type(limits, literal, "checked_mul")?;
    let max = claimed_max(limits)?;
    if literal == 0 {
        return Ok(some_value(payload_ty, int_const(0)));
    }
    if literal == 1 {
        return Ok(some_value(payload_ty, ValueExpr::Param(param)));
    }
    if literal == -1 && limits.min < 0 {
        let above = limits.min.checked_add(1).ok_or_else(carrier_overflow)?;
        return Ok(int_if(
            param,
            CmpOp::Ge,
            above,
            some_value(payload_ty, wide_neg(param)),
            none_value(payload_ty),
        ));
    }
    let (fit_lo, fit_hi) = fit_bounds(limits.min, max, literal)?;
    let inside = some_value(payload_ty, wide_bin(ArithOp::Mul, param, literal));
    let outside = none_value(payload_ty);
    Ok(range_split(
        MulSplit {
            param,
            min: limits.min,
            max,
            fit_lo,
            fit_hi,
        },
        inside,
        outside.clone(),
        outside,
    ))
}

fn lower_saturating_mul(
    signature: &Signature,
    param: usize,
    literal: i128,
) -> Result<ValueExpr, FrontendError> {
    let limits = receiver_limits(signature, param)?;
    literal_in_type(limits, literal, "saturating_mul")?;
    let max = claimed_max(limits)?;
    if literal == 0 {
        return Ok(int_const(0));
    }
    if literal == 1 {
        return Ok(ValueExpr::Param(param));
    }
    if literal == -1 && limits.min < 0 {
        let above = limits.min.checked_add(1).ok_or_else(carrier_overflow)?;
        return Ok(int_if(
            param,
            CmpOp::Ge,
            above,
            wide_neg(param),
            int_const(max),
        ));
    }
    let (fit_lo, fit_hi) = fit_bounds(limits.min, max, literal)?;
    let below = if literal > 0 { limits.min } else { max };
    let above = if literal > 0 { max } else { limits.min };
    Ok(range_split(
        MulSplit {
            param,
            min: limits.min,
            max,
            fit_lo,
            fit_hi,
        },
        wide_bin(ArithOp::Mul, param, literal),
        int_const(below),
        int_const(above),
    ))
}

fn fit_bounds(min: i128, max: i128, literal: i128) -> Result<(i128, i128), FrontendError> {
    let fit_lo = lowest_fitting(min, max, literal).ok_or_else(|| {
        unsupported("checked or saturating multiplication has no in-range product")
    })?;
    let fit_hi = highest_fitting(min, max, literal).ok_or_else(|| {
        unsupported("checked or saturating multiplication has no in-range product")
    })?;
    Ok((fit_lo, fit_hi))
}

fn product_fits(x: i128, factor: i128, min: i128, max: i128) -> bool {
    x.checked_mul(factor)
        .is_some_and(|product| product >= min && product <= max)
}

fn lowest_fitting(min: i128, max: i128, factor: i128) -> Option<i128> {
    if product_fits(min, factor, min, max) {
        return Some(min);
    }
    let hi = if min > 0 { max } else { 0 };
    search_lowest(min, hi, factor, min, max)
}

fn highest_fitting(min: i128, max: i128, factor: i128) -> Option<i128> {
    if product_fits(max, factor, min, max) {
        return Some(max);
    }
    let lo = if max < 0 { min } else { 0 };
    search_highest(lo, max, factor, min, max)
}

fn search_lowest(mut lo: i128, mut hi: i128, factor: i128, min: i128, max: i128) -> Option<i128> {
    if !product_fits(hi, factor, min, max) {
        return None;
    }
    loop {
        let span = hi.checked_sub(lo)?;
        if span <= 1 {
            break;
        }
        let mid = lo.checked_add(span.checked_div(2)?)?;
        if product_fits(mid, factor, min, max) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    product_fits(hi, factor, min, max).then_some(hi)
}

fn search_highest(mut lo: i128, mut hi: i128, factor: i128, min: i128, max: i128) -> Option<i128> {
    if !product_fits(lo, factor, min, max) {
        return None;
    }
    loop {
        let span = hi.checked_sub(lo)?;
        if span <= 1 {
            break;
        }
        let mid = lo.checked_add(span.checked_div(2)?)?;
        if product_fits(mid, factor, min, max) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    product_fits(lo, factor, min, max).then_some(lo)
}

#[derive(Clone, Copy)]
struct MulSplit {
    param: usize,
    min: i128,
    max: i128,
    fit_lo: i128,
    fit_hi: i128,
}

fn range_split(
    split: MulSplit,
    inside: ValueExpr,
    below: ValueExpr,
    above: ValueExpr,
) -> ValueExpr {
    if split.fit_lo <= split.min && split.fit_hi >= split.max {
        return inside;
    }
    if split.fit_lo <= split.min {
        return int_if(split.param, CmpOp::Le, split.fit_hi, inside, above);
    }
    if split.fit_hi >= split.max {
        return int_if(split.param, CmpOp::Ge, split.fit_lo, inside, below);
    }
    let upper = int_if(split.param, CmpOp::Le, split.fit_hi, inside, above);
    int_if(split.param, CmpOp::Ge, split.fit_lo, upper, below)
}

#[derive(Clone, Copy)]
struct AffinePiece {
    start: i128,
    add: i128,
    slope: i128,
}

struct RawPiece {
    start: i128,
    end: i128,
    base: i128,
}

fn affine_value(param: usize, piece: &AffinePiece) -> ValueExpr {
    if piece.slope == 0 {
        return int_const(piece.add);
    }
    let delta = if piece.start == 0 {
        Arith::Param(param)
    } else {
        Arith::Bin(
            ArithOp::Sub,
            Box::new(Arith::Param(param)),
            Box::new(Arith::Lit(piece.start)),
        )
    };
    let scaled = if piece.slope == 1 {
        delta
    } else {
        Arith::Bin(
            ArithOp::Mul,
            Box::new(delta),
            Box::new(Arith::Lit(piece.slope)),
        )
    };
    let whole = if piece.add == 0 {
        scaled
    } else {
        Arith::Bin(
            ArithOp::Add,
            Box::new(Arith::Lit(piece.add)),
            Box::new(scaled),
        )
    };
    ValueExpr::Arith(Arith::Wide(Box::new(whole)))
}

fn chain_pieces(param: usize, mut pieces: Vec<AffinePiece>) -> Result<ValueExpr, FrontendError> {
    if pieces.is_empty() {
        return Err(unsupported("wrapping_mul produced no affine piece"));
    }
    pieces.sort_by_key(|piece| piece.start);
    let Some((first, rest)) = pieces.split_first() else {
        return Err(unsupported("wrapping_mul produced no affine piece"));
    };
    let mut expr = affine_value(param, first);
    for piece in rest {
        expr = int_if(
            param,
            CmpOp::Ge,
            piece.start,
            affine_value(param, piece),
            expr,
        );
    }
    Ok(expr)
}

fn ceil_div(numer: i128, denom: i128) -> Result<i128, FrontendError> {
    if denom <= 0 {
        return Err(unsupported("wrapping_mul modulus is not positive"));
    }
    numer
        .checked_add(denom)
        .and_then(|sum| sum.checked_sub(1))
        .and_then(|biased| biased.checked_div(denom))
        .ok_or_else(carrier_overflow)
}

fn unsigned_mul_pieces(modulus: i128, factor: i128) -> Result<Vec<RawPiece>, FrontendError> {
    let mut pieces = Vec::new();
    let mut index = 0_i128;
    while index < factor {
        let start = ceil_div(
            index.checked_mul(modulus).ok_or_else(carrier_overflow)?,
            factor,
        )?;
        let next = index.checked_add(1).ok_or_else(carrier_overflow)?;
        let end = ceil_div(
            next.checked_mul(modulus).ok_or_else(carrier_overflow)?,
            factor,
        )?
        .checked_sub(1)
        .ok_or_else(carrier_overflow)?;
        if start <= end {
            let base = start
                .checked_mul(factor)
                .ok_or_else(carrier_overflow)?
                .checked_rem(modulus)
                .ok_or_else(carrier_overflow)?;
            pieces.push(RawPiece { start, end, base });
        }
        index = next;
    }
    Ok(pieces)
}

fn signed_mul_pieces(
    max: i128,
    modulus: i128,
    factor: i128,
    raw: &[RawPiece],
) -> Result<Vec<AffinePiece>, FrontendError> {
    let half = modulus.checked_div(2).ok_or_else(carrier_overflow)?;
    let last = modulus.checked_sub(1).ok_or_else(carrier_overflow)?;
    let mut pieces = Vec::new();
    for piece in raw {
        let mut ranges = Vec::new();
        push_overlap(piece.start, piece.end, 0, max, &mut ranges);
        push_overlap(piece.start, piece.end, half, last, &mut ranges);
        for (start, end) in ranges {
            split_prod_sign(piece, factor, modulus, half, start, end, &mut pieces)?;
        }
    }
    Ok(pieces)
}

fn push_overlap(start: i128, end: i128, lo: i128, hi: i128, out: &mut Vec<(i128, i128)>) {
    let lower = start.max(lo);
    let upper = end.min(hi);
    if lower <= upper {
        out.push((lower, upper));
    }
}

fn prod_at(piece: &RawPiece, point: i128, factor: i128) -> Result<i128, FrontendError> {
    let delta = point
        .checked_sub(piece.start)
        .ok_or_else(carrier_overflow)?;
    let scaled = delta.checked_mul(factor).ok_or_else(carrier_overflow)?;
    piece.base.checked_add(scaled).ok_or_else(carrier_overflow)
}

fn split_prod_sign(
    piece: &RawPiece,
    factor: i128,
    modulus: i128,
    half: i128,
    start: i128,
    end: i128,
    out: &mut Vec<AffinePiece>,
) -> Result<(), FrontendError> {
    let low = prod_at(piece, start, factor)?;
    let high = prod_at(piece, end, factor)?;
    if low >= half {
        push_affine(piece, factor, modulus, half, start, true, out)?;
        return Ok(());
    }
    if high < half {
        push_affine(piece, factor, modulus, half, start, false, out)?;
        return Ok(());
    }
    let gap = half.checked_sub(low).ok_or_else(carrier_overflow)?;
    let steps = ceil_div(gap, factor)?;
    let cross = start.checked_add(steps).ok_or_else(carrier_overflow)?;
    let before = cross.checked_sub(1).ok_or_else(carrier_overflow)?;
    if start <= before {
        push_affine(piece, factor, modulus, half, start, false, out)?;
    }
    if cross <= end {
        push_affine(piece, factor, modulus, half, cross, true, out)?;
    }
    Ok(())
}

fn push_affine(
    piece: &RawPiece,
    factor: i128,
    modulus: i128,
    half: i128,
    point: i128,
    high: bool,
    out: &mut Vec<AffinePiece>,
) -> Result<(), FrontendError> {
    let start = if point >= half {
        point.checked_sub(modulus).ok_or_else(carrier_overflow)?
    } else {
        point
    };
    let prod = prod_at(piece, point, factor)?;
    let add = if high {
        prod.checked_sub(modulus).ok_or_else(carrier_overflow)?
    } else {
        prod
    };
    out.push(AffinePiece {
        start,
        add,
        slope: factor,
    });
    Ok(())
}

/// Lowers a Boolean-valued integer method call in condition position.
fn int_method_atom(
    call: &syn::ExprMethodCall,
    signature: &Signature,
) -> Result<Option<Expr>, FrontendError> {
    if !call.attrs.is_empty() || call.turbofish.is_some() {
        return Ok(None);
    }
    let args: Vec<&RustExpr> = call.args.iter().collect();
    let Some(recognized) =
        int_method_parts(&call.receiver, &call.method.to_string(), &args, signature)?
    else {
        return Ok(None);
    };
    let param = recognized.param;
    let lowered = match recognized.method {
        IntMethod::IsMultipleOf(modulus) => Expr::Rem {
            param,
            modulus,
            residue: 0,
            kind: RemKind::Trunc,
        },
        IntMethod::IsPositive => Expr::Cmp(param, CmpOp::Gt, 0),
        IntMethod::IsNegative => Expr::Cmp(param, CmpOp::Lt, 0),
        IntMethod::Abs
        | IntMethod::Min(_)
        | IntMethod::Max(_)
        | IntMethod::Clamp(..)
        | IntMethod::Signum
        | IntMethod::Pow(_)
        | IntMethod::WrappingAdd(_)
        | IntMethod::WrappingSub(_)
        | IntMethod::WrappingMul(_)
        | IntMethod::CheckedAdd(_)
        | IntMethod::CheckedSub(_)
        | IntMethod::CheckedMul(_)
        | IntMethod::SaturatingAdd(_)
        | IntMethod::SaturatingSub(_)
        | IntMethod::SaturatingMul(_) => return Ok(None),
    };
    Ok(Some(lowered))
}

fn bool_and(left: Expr, right: Expr) -> Expr {
    Expr::And(Box::new(left), Box::new(right))
}

fn bool_or(left: Expr, right: Expr) -> Expr {
    Expr::Or(Box::new(left), Box::new(right))
}

fn negate_predicate(expr: Expr) -> Expr {
    match expr {
        Expr::Lit(value) => Expr::Lit(!value),
        other => Expr::Not(Box::new(other)),
    }
}

/// Distributes `abs(x) ⋈ value` over the sign of `x`.
fn abs_ordering(param: usize, op: CmpOp, value: i128) -> Option<Expr> {
    let cmp = |op: CmpOp, bound: i128| Expr::Cmp(param, op, bound);
    let negated = value.checked_neg()?;
    let lowered = match op {
        CmpOp::Gt => bool_or(cmp(CmpOp::Gt, value), cmp(CmpOp::Lt, negated)),
        CmpOp::Ge => bool_or(cmp(CmpOp::Ge, value), cmp(CmpOp::Le, negated)),
        CmpOp::Lt => bool_and(cmp(CmpOp::Lt, value), cmp(CmpOp::Gt, negated)),
        CmpOp::Le => bool_and(cmp(CmpOp::Le, value), cmp(CmpOp::Ge, negated)),
    };
    Some(lowered)
}

/// Distributes `x.min(bound) ⋈ value`; the bound side is decided at read time.
fn min_ordering(param: usize, bound: i128, op: CmpOp, value: i128) -> Expr {
    let cmp = |op: CmpOp| Expr::Cmp(param, op, value);
    match op {
        CmpOp::Gt if bound > value => cmp(CmpOp::Gt),
        CmpOp::Ge if bound >= value => cmp(CmpOp::Ge),
        CmpOp::Lt if bound >= value => cmp(CmpOp::Lt),
        CmpOp::Le if bound > value => cmp(CmpOp::Le),
        CmpOp::Gt | CmpOp::Ge => Expr::Lit(false),
        CmpOp::Lt | CmpOp::Le => Expr::Lit(true),
    }
}

/// Distributes `x.max(bound) ⋈ value`; the bound side is decided at read time.
fn max_ordering(param: usize, bound: i128, op: CmpOp, value: i128) -> Expr {
    let cmp = |op: CmpOp| Expr::Cmp(param, op, value);
    match op {
        CmpOp::Gt if bound <= value => cmp(CmpOp::Gt),
        CmpOp::Ge if bound < value => cmp(CmpOp::Ge),
        CmpOp::Lt if bound < value => cmp(CmpOp::Lt),
        CmpOp::Le if bound <= value => cmp(CmpOp::Le),
        CmpOp::Gt | CmpOp::Ge => Expr::Lit(true),
        CmpOp::Lt | CmpOp::Le => Expr::Lit(false),
    }
}

/// Distributes `x.clamp(low, high) ⋈ value` over the three regions of the clamp.
fn clamp_ordering(param: usize, low: i128, high: i128, op: CmpOp, value: i128) -> Expr {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let cmp = |op: CmpOp| Expr::Cmp(param, op, value);
    match (op, value.cmp(&low), value.cmp(&high)) {
        (CmpOp::Gt, Less, _)
        | (CmpOp::Ge, Less | Equal, _)
        | (CmpOp::Lt, _, Greater)
        | (CmpOp::Le, _, Greater | Equal) => Expr::Lit(true),
        (CmpOp::Gt, _, Equal | Greater)
        | (CmpOp::Ge, _, Greater)
        | (CmpOp::Lt, Less | Equal, _)
        | (CmpOp::Le, Less, _) => Expr::Lit(false),
        (CmpOp::Gt, _, _) => cmp(CmpOp::Gt),
        (CmpOp::Ge, _, _) => cmp(CmpOp::Ge),
        (CmpOp::Lt, _, _) => cmp(CmpOp::Lt),
        (CmpOp::Le, _, _) => cmp(CmpOp::Le),
    }
}

/// Distributes `x.signum() ⋈ value` over the three sign classes.
fn signum_ordering(param: usize, op: CmpOp, value: i128) -> Expr {
    let applies = |class: i128| match op {
        CmpOp::Lt => class < value,
        CmpOp::Le => class <= value,
        CmpOp::Gt => class > value,
        CmpOp::Ge => class >= value,
    };
    let mut parts: Vec<Expr> = Vec::new();
    if applies(-1) {
        parts.push(Expr::Cmp(param, CmpOp::Lt, 0));
    }
    if applies(0) {
        parts.push(Expr::Is(param, Value::Int(0)));
    }
    if applies(1) {
        parts.push(Expr::Cmp(param, CmpOp::Gt, 0));
    }
    match parts.len() {
        0 => Expr::Lit(false),
        3 => Expr::Lit(true),
        _ => parts
            .into_iter()
            .reduce(bool_or)
            .unwrap_or(Expr::Lit(false)),
    }
}

/// Distributes an ordering comparison over an integer method call.
fn method_ordering(call: IntMethodCall, op: CmpOp, value: i128) -> Option<Expr> {
    let param = call.param;
    let lowered = match call.method {
        IntMethod::Abs => abs_ordering(param, op, value)?,
        IntMethod::Min(bound) => min_ordering(param, bound, op, value),
        IntMethod::Max(bound) => max_ordering(param, bound, op, value),
        IntMethod::Clamp(low, high) => clamp_ordering(param, low, high, op, value),
        IntMethod::Signum => signum_ordering(param, op, value),
        IntMethod::Pow(_)
        | IntMethod::IsMultipleOf(_)
        | IntMethod::IsPositive
        | IntMethod::IsNegative
        | IntMethod::WrappingAdd(_)
        | IntMethod::WrappingSub(_)
        | IntMethod::WrappingMul(_)
        | IntMethod::CheckedAdd(_)
        | IntMethod::CheckedSub(_)
        | IntMethod::CheckedMul(_)
        | IntMethod::SaturatingAdd(_)
        | IntMethod::SaturatingSub(_)
        | IntMethod::SaturatingMul(_) => return None,
    };
    Some(lowered)
}

/// Reads `method call ⋈ literal` (or the mirrored form) as predicates over the receiver.
fn parse_method_ordering(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    op: CmpOp,
) -> Result<Option<Expr>, FrontendError> {
    for (call_side, literal_side, op) in [(left, right, op), (right, left, op.flipped())] {
        let Some(recognized) = int_method_call(call_side, signature)? else {
            continue;
        };
        let Some(ty) = signature.param_types().get(recognized.param) else {
            continue;
        };
        let Some(value) = int_literal(literal_side, ty) else {
            continue;
        };
        if let Some(lowered) = method_ordering(recognized, op, value) {
            return Ok(Some(lowered));
        }
    }
    Ok(None)
}

/// The positive equality predicate for an integer method call against a literal.
fn method_equality(call: IntMethodCall, value: i128) -> Option<Expr> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let param = call.param;
    let is = |value: i128| Expr::Is(param, Value::Int(value));
    let cmp = |op: CmpOp, bound: i128| Expr::Cmp(param, op, bound);
    let lowered = match call.method {
        IntMethod::Abs => {
            if value < 0 {
                Expr::Lit(false)
            } else {
                bool_or(is(value), is(value.checked_neg()?))
            }
        }
        IntMethod::Min(bound) => match value.cmp(&bound) {
            Less => is(value),
            Equal => cmp(CmpOp::Ge, bound),
            Greater => Expr::Lit(false),
        },
        IntMethod::Max(bound) => match value.cmp(&bound) {
            Greater => is(value),
            Equal => cmp(CmpOp::Le, bound),
            Less => Expr::Lit(false),
        },
        IntMethod::Clamp(low, high) => {
            if low == high {
                Expr::Lit(value == low)
            } else {
                match (value.cmp(&low), value.cmp(&high)) {
                    (Less, _) | (_, Greater) => Expr::Lit(false),
                    (Equal, _) => cmp(CmpOp::Le, low),
                    (_, Equal) => cmp(CmpOp::Ge, high),
                    _ => is(value),
                }
            }
        }
        IntMethod::Signum => match value {
            -1 => cmp(CmpOp::Lt, 0),
            0 => is(0),
            1 => cmp(CmpOp::Gt, 0),
            _ => Expr::Lit(false),
        },
        IntMethod::Pow(_)
        | IntMethod::IsMultipleOf(_)
        | IntMethod::IsPositive
        | IntMethod::IsNegative
        | IntMethod::WrappingAdd(_)
        | IntMethod::WrappingSub(_)
        | IntMethod::WrappingMul(_)
        | IntMethod::CheckedAdd(_)
        | IntMethod::CheckedSub(_)
        | IntMethod::CheckedMul(_)
        | IntMethod::SaturatingAdd(_)
        | IntMethod::SaturatingSub(_)
        | IntMethod::SaturatingMul(_) => return None,
    };
    Some(lowered)
}

/// Reads `method call == literal` (or `!=`, or the mirrored forms).
fn parse_method_equality(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Option<Expr>, FrontendError> {
    for (call_side, literal_side) in [(left, right), (right, left)] {
        let Some(recognized) = int_method_call(call_side, signature)? else {
            continue;
        };
        let Some(ty) = signature.param_types().get(recognized.param) else {
            continue;
        };
        let Some(value) = int_literal(literal_side, ty) else {
            continue;
        };
        if let Some(positive) = method_equality(recognized, value) {
            return Ok(Some(if negate {
                negate_predicate(positive)
            } else {
                positive
            }));
        }
    }
    Ok(None)
}

fn arith_op(op: &BinOp) -> Option<ArithOp> {
    Some(match op {
        BinOp::Add(_) => ArithOp::Add,
        BinOp::Sub(_) => ArithOp::Sub,
        BinOp::Mul(_) => ArithOp::Mul,
        BinOp::Div(_) => ArithOp::Div,
        BinOp::Rem(_) => ArithOp::Rem,
        _ => return None,
    })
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
    function: &ItemFn,
    decls: &DeclEnv<'_>,
    domains: &[(String, i128, i128)],
) -> Result<(Signature, Vec<Vec<i128>>), FrontendError> {
    // The limit counts declared arguments. Expanding a struct into
    // field paths may produce more than four analysis parameters;
    // the candidate row cap handles that product.
    if signature.inputs.len() > 4 {
        return Err(unsupported("expected zero to four parameters"));
    }
    let ReturnType::Type(_, return_type) = &signature.output else {
        return Err(unsupported("expected a return type"));
    };
    let return_ty = parse_return_type(return_type, decls)?;
    let mut params = Vec::new();
    let mut param_types = Vec::new();
    let mut literals = Vec::new();
    let mut shapes = Vec::new();
    for arg in &signature.inputs {
        let FnArg::Typed(arg) = arg else {
            return Err(unsupported("receiver parameters are unsupported"));
        };
        let pattern = match peel_pat(arg.pat.as_ref()) {
            Pat::Tuple(_) => {
                return Err(unsupported(
                    "tuple patterns in parameters are unsupported; parameters must be plain names",
                ));
            }
            Pat::Ident(pattern) => pattern,
            _ => return Err(unsupported("expected a parameter name")),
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
                "expected an unannotated bool, Option<bool>, &str, declared enum, integer, or struct parameter",
            ));
        }
        let expanded = expand_parameter(&name, &arg.ty, function, decls, domains)?;
        for field in &expanded.names {
            if params.iter().any(|param| same_name(param, field)) {
                return Err(unsupported(format!("duplicate parameter name `{field}`")));
            }
        }
        params.extend(expanded.names);
        param_types.extend(expanded.types);
        literals.extend(expanded.literals);
        shapes.push(expanded.shape);
    }
    // A struct that expanded to nothing is still not a target. A
    // function that declared no parameters is a one-point domain.
    if params.is_empty() && !signature.inputs.is_empty() {
        return Err(unsupported(
            "expected a struct parameter with at least one field",
        ));
    }
    let expanded = shapes.iter().any(|shape| !matches!(shape, ArgShape::Leaf));
    // A record return keeps the written header so `Wrap<i32>` is not
    // printed as `Wrap`. Field paths are still not parameters.
    let keep_header = expanded || return_ty.is_record();
    // The domains' row product is deliberately not gated here: a
    // product past the candidate cap still yields a signature, and
    // the row-independent checks run on it.
    Ok((
        Signature {
            name: signature.ident.to_string(),
            params,
            param_types,
            return_ty,
            precondition: None,
            source_header: keep_header.then(|| render_signature(signature)),
            arg_shapes: if expanded { shapes } else { Vec::new() },
            absorbed: Vec::new(),
        },
        literals,
    ))
}

/// One declared argument after struct fields have been flattened.
struct ExpandedParam {
    names: Vec<String>,
    types: Vec<Ty>,
    literals: Vec<Vec<i128>>,
    shape: ArgShape,
}

/// A named-field struct declared in the implementation file.
#[derive(Clone)]
struct StructDecl {
    name: String,
    params: Vec<String>,
    fields: Vec<(String, Type)>,
}

/// Which declaration a payload name refers to, after duplicate checks.
enum DeclKind {
    Missing,
    /// Every local declaration of the name is cfg-dropped. Not the same
    /// as a name the crate does not declare.
    Cfg,
    Enum,
    Struct,
}

/// Largest fixed-length array accepted as one parameter.
const MAX_ARRAY_LEN: usize = 4;

/// Strips parentheses and invisible groups around a type.
fn peel_type(ty: &Type) -> &Type {
    match ty {
        Type::Paren(inner) => peel_type(&inner.elem),
        Type::Group(group) => peel_type(&group.elem),
        other => other,
    }
}

/// Strips parentheses around a pattern.
fn peel_pat(pat: &Pat) -> &Pat {
    match pat {
        Pat::Paren(inner) => peel_pat(&inner.pat),
        other => other,
    }
}

fn expand_parameter(
    name: &str,
    ty: &Type,
    function: &ItemFn,
    decls: &DeclEnv<'_>,
    domains: &[(String, i128, i128)],
) -> Result<ExpandedParam, FrontendError> {
    let ty = peel_type(ty);
    if let Some(decl) = instantiate_struct_type(ty, decls)? {
        let mut stack = Vec::new();
        return expand_struct(&decl, name, function, decls, &mut stack);
    }
    if let Type::Tuple(tuple) = ty {
        return expand_tuple(tuple, name, function, decls);
    }
    if let Type::Array(array) = ty {
        return expand_array(array, name, function, decls.enums());
    }
    if let Type::Reference(reference) = ty {
        return expand_reference(name, ty, reference, function, decls, domains);
    }
    if let Type::Slice(_) = ty {
        return Err(unsupported(
            "bare slice parameters are unsupported; write a shared slice &[T]",
        ));
    }
    if let Some(expanded) = try_expand_vec(name, ty, decls.enums(), SeqForm::Vec)? {
        return Ok(expanded);
    }
    if let Some(reason) = rejected_container(ty) {
        return Err(unsupported(reason));
    }
    leaf_param(name, ty, function, decls.enums(), domains)
}

/// One scalar analysis parameter named `name`.
fn leaf_param(
    name: &str,
    ty: &Type,
    function: &ItemFn,
    enums: &[Ty],
    domains: &[(String, i128, i128)],
) -> Result<ExpandedParam, FrontendError> {
    let literals = body_comparison_literals(function, name);
    let ty = parse_type(ty, name, enums, domains, &literals)?;
    Ok(ExpandedParam {
        names: vec![name.to_owned()],
        types: vec![ty],
        literals: vec![literals],
        shape: ArgShape::Leaf,
    })
}

/// Peels one shared reference. `&str` stays a string axis. `&mut`
fn expand_reference(
    name: &str,
    ty: &Type,
    reference: &syn::TypeReference,
    function: &ItemFn,
    decls: &DeclEnv<'_>,
    domains: &[(String, i128, i128)],
) -> Result<ExpandedParam, FrontendError> {
    let inner = peel_type(&reference.elem);
    if reference.mutability.is_some() {
        if matches!(inner, Type::Slice(_)) {
            return Err(unsupported("mutable slices are unsupported"));
        }
        return Err(unsupported("mutable references are unsupported"));
    }
    if is_str_ref(ty) {
        return leaf_param(name, ty, function, decls.enums(), domains);
    }
    if matches!(inner, Type::Slice(_)) {
        return expand_slice(name, inner, decls.enums());
    }
    if let Some(expanded) = try_expand_vec(name, inner, decls.enums(), SeqForm::RefVec)? {
        return Ok(expanded);
    }
    if matches!(inner, Type::Reference(_)) {
        return Err(unsupported("nested references are unsupported"));
    }
    let mut expanded = expand_parameter(name, inner, function, decls, domains)?;
    expanded.shape = ArgShape::Ref(Box::new(expanded.shape));
    Ok(expanded)
}

/// Flattens a tuple into index paths (`p.0`, `p.1`, nested `p.0.1`).
fn expand_tuple(
    tuple: &syn::TypeTuple,
    prefix: &str,
    function: &ItemFn,
    decls: &DeclEnv<'_>,
) -> Result<ExpandedParam, FrontendError> {
    if tuple.elems.is_empty() {
        return Err(unsupported("empty tuple parameters are unsupported"));
    }
    let mut names = Vec::new();
    let mut types = Vec::new();
    let mut literals = Vec::new();
    let mut elements = Vec::new();
    for (index, element) in tuple.elems.iter().enumerate() {
        let path = format!("{prefix}.{index}");
        let inner = expand_tuple_element(&path, element, function, decls)?;
        names.extend(inner.names);
        types.extend(inner.types);
        literals.extend(inner.literals);
        elements.push(inner.shape);
    }
    Ok(ExpandedParam {
        names,
        types,
        literals,
        shape: ArgShape::Tuple(elements),
    })
}

fn expand_tuple_element(
    path: &str,
    ty: &Type,
    function: &ItemFn,
    decls: &DeclEnv<'_>,
) -> Result<ExpandedParam, FrontendError> {
    let ty = peel_type(ty);
    if let Type::Tuple(tuple) = ty {
        return expand_tuple(tuple, path, function, decls);
    }
    if !tuple_element_allowed(ty, decls) {
        return Err(unsupported(format!(
            "tuple element `{path}` must be a scalar or a nested tuple"
        )));
    }
    leaf_param(path, ty, function, decls.enums(), &[]).map_err(|error| match error {
        FrontendError::Unsupported(reason) => {
            unsupported(format!("tuple element `{path}`: {reason}"))
        }
        parse @ FrontendError::Parse(_) => parse,
    })
}

/// Scalars, including `&str`, and not a struct, array, or other reference.
fn tuple_element_allowed(ty: &Type, decls: &DeclEnv<'_>) -> bool {
    if names_known_struct(ty, decls) || matches!(ty, Type::Array(_) | Type::Slice(_)) {
        return false;
    }
    if matches!(ty, Type::Reference(_)) && !is_str_ref(ty) {
        return false;
    }
    true
}

/// Expands `[T; N]` into `prefix[0]` .. `prefix[N-1]`.
fn expand_array(
    array: &syn::TypeArray,
    prefix: &str,
    function: &ItemFn,
    enums: &[Ty],
) -> Result<ExpandedParam, FrontendError> {
    let len = array_length(&array.len)?;
    let mut names = Vec::new();
    let mut types = Vec::new();
    let mut literals = Vec::new();
    let mut elements = Vec::new();
    for index in 0..len {
        let path = format!("{prefix}[{index}]");
        let element_literals = body_comparison_literals(function, &path);
        let ty = array_element_type(&array.elem, &path, enums, &element_literals)?;
        names.push(path);
        types.push(ty);
        literals.push(element_literals);
        elements.push(ArgShape::Leaf);
    }
    Ok(ExpandedParam {
        names,
        types,
        literals,
        shape: ArgShape::Array(elements),
    })
}

fn array_element_type(
    ty: &Type,
    path: &str,
    enums: &[Ty],
    literals: &[i128],
) -> Result<Ty, FrontendError> {
    match parse_type(ty, path, enums, &[], literals) {
        Ok(ty) if is_array_scalar(&ty) => Ok(ty),
        Err(FrontendError::Unsupported(reason)) if reason.contains("does not fit in i128") => {
            Err(unsupported(format!("array element `{path}`: {reason}")))
        }
        Ok(_) | Err(FrontendError::Unsupported(_)) => Err(unsupported(format!(
            "array element `{path}` must be bool, an integer, or a declared enum"
        ))),
        Err(parse @ FrontendError::Parse(_)) => Err(parse),
    }
}

fn is_array_scalar(ty: &Ty) -> bool {
    matches!(ty, Ty::Bool | Ty::Int { .. } | Ty::Enum { .. })
}

/// The integer literal length of a fixed-length array, when it is in `1..=MAX_ARRAY_LEN`.
fn array_length(expr: &RustExpr) -> Result<usize, FrontendError> {
    let expr = strip_expr(expr);
    let RustExpr::Lit(lit) = expr else {
        return Err(unsupported(
            "fixed-length array length must be an integer literal",
        ));
    };
    if !lit.attrs.is_empty() {
        return Err(unsupported(
            "fixed-length array length must be an integer literal",
        ));
    }
    let Lit::Int(value) = &lit.lit else {
        return Err(unsupported(
            "fixed-length array length must be an integer literal",
        ));
    };
    let parsed = value
        .base10_parse::<u128>()
        .map_err(|_| unsupported("fixed-length array length must be an integer literal"))?;
    let len = usize::try_from(parsed).unwrap_or(MAX_ARRAY_LEN.saturating_add(1));
    if len == 0 {
        return Err(unsupported(
            "fixed-length arrays must have at least one element",
        ));
    }
    if len > MAX_ARRAY_LEN {
        return Err(unsupported(
            "fixed-length arrays longer than 4 are unsupported",
        ));
    }
    Ok(len)
}

/// Flattens a struct into field-path parameters.
fn expand_struct(
    decl: &StructDecl,
    prefix: &str,
    function: &ItemFn,
    decls: &DeclEnv<'_>,
    stack: &mut Vec<String>,
) -> Result<ExpandedParam, FrontendError> {
    if stack.iter().any(|seen| seen == &decl.name) {
        return Err(unsupported(format!(
            "struct `{}` recurses through its fields",
            decl.name
        )));
    }
    stack.push(decl.name.clone());
    let mut names = Vec::new();
    let mut types = Vec::new();
    let mut literals = Vec::new();
    let mut fields = Vec::new();
    for (field_name, field_ty) in &decl.fields {
        let path = format!("{prefix}.{field_name}");
        if let Some(nested) = instantiate_struct_type(field_ty, decls)? {
            let inner = expand_struct(&nested, &path, function, decls, stack)?;
            names.extend(inner.names);
            types.extend(inner.types);
            literals.extend(inner.literals);
            fields.push((field_name.clone(), inner.shape));
            continue;
        }
        let field_literals = body_comparison_literals(function, &path);
        let ty =
            parse_type(field_ty, &path, decls.enums(), &[], &field_literals).map_err(|error| {
                match error {
                    FrontendError::Unsupported(reason) => {
                        unsupported(format!("field `{path}`: {reason}"))
                    }
                    parse @ FrontendError::Parse(_) => parse,
                }
            })?;
        names.push(path);
        types.push(ty);
        literals.push(field_literals);
        fields.push((field_name.clone(), ArgShape::Leaf));
    }
    stack.pop();
    Ok(ExpandedParam {
        names,
        types,
        literals,
        shape: ArgShape::Struct {
            name: decl.name.clone(),
            fields,
        },
    })
}

/// The struct named by `ty`, with type arguments substituted into a clone of its fields.
fn instantiate_struct_type(
    ty: &Type,
    decls: &DeclEnv<'_>,
) -> Result<Option<StructDecl>, FrontendError> {
    let ty = peel_type(ty);
    let Type::Path(path) = ty else {
        return Ok(None);
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return Ok(None);
    }
    let Some(segment) = path.path.segments.last() else {
        return Ok(None);
    };
    let Some(decl) = decls
        .structs()
        .iter()
        .find(|decl| segment.ident == decl.name)
    else {
        return Ok(None);
    };
    applied_struct(decl, &segment.arguments).map(Some)
}

fn applied_struct(
    decl: &StructDecl,
    arguments: &PathArguments,
) -> Result<StructDecl, FrontendError> {
    let args = struct_type_arguments(arguments, &decl.name)?;
    if decl.params.is_empty() {
        if args.is_empty() {
            return Ok(decl.clone());
        }
        return Err(unsupported(format!(
            "struct `{}` does not take type arguments",
            decl.name
        )));
    }
    if decl.params.len() != args.len() {
        let count = decl.params.len();
        let noun = if count == 1 { "argument" } else { "arguments" };
        return Err(unsupported(format!(
            "struct `{}` requires {count} type {noun}",
            decl.name
        )));
    }
    let substitution: HashMap<String, Type> = decl.params.iter().cloned().zip(args).collect();
    let mut fields = decl.fields.clone();
    let mut replacer = ReplaceParams {
        types: &substitution,
    };
    for (_, field_ty) in &mut fields {
        replacer.visit_type_mut(field_ty);
    }
    Ok(StructDecl {
        name: decl.name.clone(),
        params: Vec::new(),
        fields,
    })
}

fn struct_type_arguments(
    arguments: &PathArguments,
    name: &str,
) -> Result<Vec<Type>, FrontendError> {
    match arguments {
        PathArguments::None => Ok(Vec::new()),
        PathArguments::Parenthesized(_) => Err(unsupported(format!(
            "struct `{name}` does not take parenthesized type arguments"
        ))),
        PathArguments::AngleBracketed(args) => {
            let mut types = Vec::new();
            for arg in &args.args {
                match arg {
                    GenericArgument::Type(ty) => types.push(ty.clone()),
                    GenericArgument::Lifetime(_) => {
                        return Err(unsupported("lifetime arguments are unsupported"));
                    }
                    GenericArgument::Const(_) => {
                        return Err(unsupported("const generic arguments are unsupported"));
                    }
                    _ => {
                        return Err(unsupported(format!(
                            "struct `{name}` has an unsupported type argument"
                        )));
                    }
                }
            }
            Ok(types)
        }
    }
}

/// Whether `ty` names a declared struct, type arguments included.
fn names_known_struct(ty: &Type, decls: &DeclEnv<'_>) -> bool {
    let ty = peel_type(ty);
    let Type::Path(path) = ty else {
        return false;
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return false;
    }
    path.path.segments.last().is_some_and(|segment| {
        decls
            .structs()
            .iter()
            .any(|decl| segment.ident == decl.name)
    })
}

/// The single identifier of a type path with no arguments, if it is one.
fn plain_type_ident(ty: &Type) -> Option<String> {
    let Type::Path(path) = ty else {
        return None;
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return None;
    }
    let segment = path.path.segments.last()?;
    if !matches!(segment.arguments, PathArguments::None) {
        return None;
    }
    Some(segment.ident.to_string())
}

/// Maps a return type to its descriptor: `bool`, `Option<T>` or `Result<T, E>` of a modeled payload, an enum declared in the same file, an integer type, `char`, `String`, one same-file named-field struct whose fields are scalar value types, or a tuple of two to four scalars.
fn parse_return_type(ty: &Type, decls: &DeclEnv<'_>) -> Result<Ty, FrontendError> {
    let ty = peel_type(ty);
    if let Type::Tuple(tuple) = ty {
        return parse_tuple_return(tuple);
    }
    if let Type::Array(_) = ty {
        return Err(unsupported("array return types are unsupported"));
    }
    if let Type::Slice(_) = ty {
        return Err(unsupported("slice return types are unsupported"));
    }
    if let Type::Reference(reference) = ty {
        if reference.mutability.is_some() {
            return Err(unsupported(
                "mutable reference return types are unsupported",
            ));
        }
        if matches!(peel_type(&reference.elem), Type::Slice(_)) {
            return Err(unsupported("slice return types are unsupported"));
        }
        // `&str` and `&'static str` are the string lattice. Other
        // references stay rejected with the message tests match.
        if is_str_ref(ty) {
            return Ok(Ty::Str);
        }
        return Err(unsupported("reference return types are unsupported"));
    }
    if let Some(decl) = instantiate_struct_type(ty, decls)? {
        return scalar_record(&decl, decls.enums());
    }
    if is_string_type(ty) {
        return Ok(Ty::String);
    }
    if let Some(width) = float_type_width(ty) {
        return Ok(Ty::Float { width });
    }
    match named_sum(ty)? {
        NamedSum::Absent => parse_scalar_return(ty, decls.enums()),
        NamedSum::Option(inner) => Ok(Ty::Option(Box::new(parse_modeled_payload(inner, decls)?))),
        NamedSum::Result(ok, err) => Ok(Ty::Result {
            ok: Box::new(parse_modeled_payload(ok, decls)?),
            err: Box::new(parse_modeled_payload(err, decls)?),
        }),
    }
}

/// An `Option` or `Result` payload: a bool, an integer, `char`, a declared enum, `&str`, `String`, a `Vec` of an integer or `bool`, or an `Option` or `Result` of those.
const MODELED_PAYLOAD: &str = "an Option or Result payload must be a bool, an integer, char, a declared enum, &str, String, a Vec of an integer or bool, or an Option or Result of those";

/// `Option` or `Result` as a single-segment return path, or some other type.
enum NamedSum<'a> {
    /// Not an `Option` or `Result` path.
    Absent,
    /// `Option<T>`.
    Option(&'a Type),
    /// `Result<T, E>`.
    Result(&'a Type, &'a Type),
}

/// Which sum the return path names.
#[derive(Clone, Copy)]
enum SumKind {
    /// `Option`.
    Option,
    /// `Result`.
    Result,
}

fn modeled_sum_arity(kind: SumKind) -> &'static str {
    match kind {
        SumKind::Option => "expected Option<T> with one type argument",
        SumKind::Result => "expected Result<T, E> with two type arguments",
    }
}

/// `Option<T>` or `Result<T, E>` when `ty` is that path. Any other shape is [`NamedSum::Absent`].
///
/// A path that is `Option` or `Result` but has the wrong arguments is an error.
///
/// # Errors
///
/// Returns an error when the path is `Option` or `Result` with a lifetime, a non-type argument, or the wrong number of type arguments.
fn named_sum(ty: &Type) -> Result<NamedSum<'_>, FrontendError> {
    let Type::Path(path) = ty else {
        return Ok(NamedSum::Absent);
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return Ok(NamedSum::Absent);
    }
    let Some(segment) = path.path.segments.last() else {
        return Ok(NamedSum::Absent);
    };
    let kind = if segment.ident == "Option" {
        SumKind::Option
    } else if segment.ident == "Result" {
        SumKind::Result
    } else {
        return Ok(NamedSum::Absent);
    };
    let PathArguments::AngleBracketed(arguments) = &segment.arguments else {
        return Err(unsupported(modeled_sum_arity(kind)));
    };
    let types = angle_type_arguments(arguments, kind)?;
    match kind {
        SumKind::Option => {
            let [inner] = types.as_slice() else {
                return Err(unsupported(modeled_sum_arity(kind)));
            };
            Ok(NamedSum::Option(inner))
        }
        SumKind::Result => {
            let [ok, err] = types.as_slice() else {
                return Err(unsupported(modeled_sum_arity(kind)));
            };
            Ok(NamedSum::Result(ok, err))
        }
    }
}

fn angle_type_arguments(
    arguments: &syn::AngleBracketedGenericArguments,
    kind: SumKind,
) -> Result<Vec<&Type>, FrontendError> {
    let mut types = Vec::new();
    for argument in &arguments.args {
        match argument {
            GenericArgument::Type(ty) => types.push(ty),
            GenericArgument::Lifetime(_) => {
                return Err(unsupported(
                    "lifetime arguments on Option/Result are unsupported",
                ));
            }
            _ => return Err(unsupported(modeled_sum_arity(kind))),
        }
    }
    let expected = match kind {
        SumKind::Option => 1,
        SumKind::Result => 2,
    };
    if types.len() != expected {
        return Err(unsupported(modeled_sum_arity(kind)));
    }
    Ok(types)
}

/// One payload of a returned `Option` or `Result`.
///
/// # Errors
///
/// Returns an error when the payload is outside the modeled set. A `Vec` element that is not an integer or `bool`, and an integer that does not fit in `i128`, keep their more specific reasons.
fn parse_modeled_payload(ty: &Type, decls: &DeclEnv<'_>) -> Result<Ty, FrontendError> {
    let ty = peel_type(ty);
    match named_sum(ty)? {
        NamedSum::Option(inner) => {
            return Ok(Ty::Option(Box::new(parse_modeled_payload(inner, decls)?)));
        }
        NamedSum::Result(ok, err) => {
            return Ok(Ty::Result {
                ok: Box::new(parse_modeled_payload(ok, decls)?),
                err: Box::new(parse_modeled_payload(err, decls)?),
            });
        }
        NamedSum::Absent => {}
    }
    if is_str_ref(ty) {
        return Ok(Ty::Str);
    }
    if is_string_type(ty) {
        return Ok(Ty::String);
    }
    if let Some(element) = vec_type_argument(ty)? {
        let elem = slice_element_type(element, "payload", decls.enums(), "Vec")?;
        return Ok(Ty::Slice {
            elem: Box::new(elem),
            form: SeqForm::Vec,
        });
    }
    if is_bool(ty) {
        return Ok(Ty::Bool);
    }
    if let Type::Path(path) = ty
        && path.qself.is_none()
        && path.path.segments.len() == 1
        && let Some(segment) = path.path.segments.last()
        && matches!(segment.arguments, PathArguments::None)
    {
        let name = segment.ident.to_string();
        if let Some(found) = decls
            .enums()
            .iter()
            .find(|ty| matches!(ty, Ty::Enum { name: other, .. } if *other == name))
        {
            return Ok(found.clone());
        }
        if let Some(limits) = integer_type_bounds(&name) {
            return Ok(Ty::Int {
                name,
                domain: IntDomain::from_limits(limits, &[]),
            });
        }
        if integer_carrier_gap(&name) {
            return Err(unsupported(integer_carrier_reason(&name)));
        }
        if name == "char" {
            return Ok(Ty::Char);
        }
    }
    Err(unsupported(MODELED_PAYLOAD))
}

/// A tuple return of two to four scalar elements, stored as a record.
fn parse_tuple_return(tuple: &syn::TypeTuple) -> Result<Ty, FrontendError> {
    let count = tuple.elems.len();
    if !(2..=4).contains(&count) {
        return Err(unsupported(format!(
            "a tuple return must have 2 to 4 elements, not {count}"
        )));
    }
    let mut fields = Vec::with_capacity(count);
    for (index, element) in tuple.elems.iter().enumerate() {
        match parse_tuple_element(element) {
            Ok(ty) => fields.push((index.to_string(), ty)),
            Err(FrontendError::Unsupported(reason)) => {
                return Err(unsupported(format!(
                    "element `{index}` of a returned tuple is not a supported value type: {reason}"
                )));
            }
            Err(parse @ FrontendError::Parse(_)) => return Err(parse),
        }
    }
    Ok(Ty::Record {
        name: String::new(),
        fields,
        form: RecordForm::Tuple,
    })
}

/// One tuple element: an integer, `bool`, `char`, or `&str`.
fn parse_tuple_element(ty: &Type) -> Result<Ty, FrontendError> {
    let ty = peel_type(ty);
    if is_str_ref(ty) {
        return Ok(Ty::Str);
    }
    let parsed = parse_scalar_return(ty, &[])?;
    if matches!(parsed, Ty::Bool | Ty::Int { .. } | Ty::Char) {
        return Ok(parsed);
    }
    Err(unsupported(
        "expected an integer, bool, char, or &str tuple element",
    ))
}

fn is_string_type(ty: &Type) -> bool {
    matches!(ty, Type::Path(path) if path.qself.is_none() && path.path.is_ident("String"))
}

/// One record return. Fields use the argument vocabulary: scalars, `String`,
/// `&str`, `Vec` of an integer or `bool`, and a declared enum.
fn scalar_record(decl: &StructDecl, enums: &[Ty]) -> Result<Ty, FrontendError> {
    let mut fields = Vec::with_capacity(decl.fields.len());
    for (name, field_ty) in &decl.fields {
        match record_field_type(field_ty, enums) {
            Ok(ty) => fields.push((name.clone(), ty)),
            Err(FrontendError::Unsupported(reason)) => {
                return Err(unsupported(format!(
                    "field `{name}` of returned struct `{}` is not a supported value type: {reason}",
                    decl.name
                )));
            }
            Err(parse @ FrontendError::Parse(_)) => return Err(parse),
        }
    }
    Ok(Ty::Record {
        name: decl.name.clone(),
        fields,
        form: RecordForm::Struct,
    })
}

/// A returned struct field. `String` and `&str` join the scalar return vocabulary.
///
/// Tuple elements stay on [`parse_scalar_return`], which still rejects `String`,
/// so a string tuple element keeps its own reason.
fn record_field_type(ty: &Type, enums: &[Ty]) -> Result<Ty, FrontendError> {
    let ty = peel_type(ty);
    if is_str_ref(ty) {
        return Ok(Ty::Str);
    }
    if is_string_type(ty) {
        return Ok(Ty::String);
    }
    parse_scalar_return(ty, enums)
}

/// A scalar value return: `bool`, `Option<bool>`, a declared enum, an integer, or `char`.
fn parse_scalar_return(ty: &Type, enums: &[Ty]) -> Result<Ty, FrontendError> {
    let ty = peel_type(ty);
    // A `Vec` return is named on its own. `&Vec` never reaches here:
    // a reference return is rejected before the referent is read.
    if let Some(element) = vec_type_argument(ty)? {
        let elem = slice_element_type(element, "return", enums, "Vec")?;
        return Ok(Ty::Slice {
            elem: Box::new(elem),
            form: SeqForm::Vec,
        });
    }
    if is_bool(ty) {
        return Ok(Ty::Bool);
    }
    if let Type::Tuple(_) = ty {
        return Err(unsupported("tuple return types are unsupported"));
    }
    if let Type::Array(_) = ty {
        return Err(unsupported("array return types are unsupported"));
    }
    if let Type::Slice(_) = ty {
        return Err(unsupported("slice return types are unsupported"));
    }
    if let Type::Reference(reference) = ty {
        if reference.mutability.is_some() {
            return Err(unsupported(
                "mutable reference return types are unsupported",
            ));
        }
        if matches!(peel_type(&reference.elem), Type::Slice(_)) {
            return Err(unsupported("slice return types are unsupported"));
        }
        return Err(unsupported("reference return types are unsupported"));
    }
    let Type::Path(path) = ty else {
        return Err(unsupported(
            "expected a bool, Option<bool>, declared enum, integer, or char return type",
        ));
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return Err(unsupported(
            "expected a bool, Option<bool>, declared enum, integer, or char return type",
        ));
    }
    let Some(segment) = path.path.segments.last() else {
        return Err(unsupported(
            "expected a bool, Option<bool>, declared enum, integer, or char return type",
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
            "expected a bool, Option<bool>, declared enum, integer, or char return type",
        ));
    }
    let name = segment.ident.to_string();
    if let Some(ty) = enums
        .iter()
        .find(|ty| matches!(ty, Ty::Enum { name: other, .. } if *other == name))
    {
        return Ok(ty.clone());
    }
    if let Some(limits) = integer_type_bounds(&name) {
        return Ok(Ty::Int {
            name,
            domain: IntDomain::from_limits(limits, &[]),
        });
    }
    if integer_carrier_gap(&name) {
        return Err(unsupported(integer_carrier_reason(&name)));
    }
    if name == "char" {
        return Ok(Ty::Char);
    }
    if name == "String" {
        return Err(unsupported("String return types are unsupported"));
    }
    if FloatWidth::from_name(&name).is_some() {
        return Err(unsupported(
            "float fields and tuple elements are unsupported",
        ));
    }
    Err(unsupported(
        "expected a bool, Option<bool>, declared enum, integer, or char return type",
    ))
}

/// `f32` or `f64` written as a path with no arguments.
fn float_type_width(ty: &Type) -> Option<FloatWidth> {
    let Type::Path(path) = ty else {
        return None;
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return None;
    }
    let segment = path.path.segments.last()?;
    if !matches!(segment.arguments, syn::PathArguments::None) {
        return None;
    }
    FloatWidth::from_name(&segment.ident.to_string())
}

/// Maps a source type to its descriptor, for the types the allowlist accepts today: `bool`, `Option<bool>`, `Option` of an integer, `Option<Option<integer>>`, a finite `Option` nest, `Result<T, E>` whose payloads are `bool`, an integer, `Option<bool>`, a same-file enum, or `()`, `&str`, `String`, `char`, an enum declared in the same file, and an integer type whose domain a precondition guard in the function body determines for this parameter.
pub(crate) fn parse_type(
    ty: &Type,
    param: &str,
    enums: &[Ty],
    domains: &[(String, i128, i128)],
    literals: &[i128],
) -> Result<Ty, FrontendError> {
    if is_bool(ty) {
        return Ok(Ty::Bool);
    }
    if is_str_ref(ty) {
        return Ok(Ty::Str);
    }
    let Type::Path(path) = ty else {
        return Err(unsupported(
            "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter",
        ));
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return Err(unsupported(
            "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter",
        ));
    }
    let Some(segment) = path.path.segments.last() else {
        return Err(unsupported(
            "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter",
        ));
    };
    if segment.ident == "Option" || segment.ident == "Result" {
        return parse_sum_type(segment, param, enums, literals);
    }
    if !matches!(segment.arguments, syn::PathArguments::None) {
        return Err(unsupported(
            "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter",
        ));
    }
    let name = segment.ident.to_string();
    if let Some(ty) = enums
        .iter()
        .find(|ty| matches!(ty, Ty::Enum { name: other, .. } if *other == name))
    {
        return Ok(ty.clone());
    }
    if let Some(limits) = integer_type_bounds(&name) {
        if let Some(&(_, min, max)) = domains.iter().find(|(declared, _, _)| declared == param) {
            if min > max || min < limits.min || limits.max.is_some_and(|type_max| max > type_max) {
                return Err(unsupported(format!(
                    "precondition domain {min}..={max} for parameter `{param}` is outside the range of {name}"
                )));
            }
            // The body's literals inside the span cut its
            // partition; the tests' literals join in
            // finalize_domains.
            return Ok(Ty::Int {
                name,
                domain: IntDomain::stated(min, max, literals),
            });
        }
        // No guard states a domain for this parameter: infer the
        // cut points from the literals the body compares against
        // it. The tests' literals join in finalize_domains.
        return Ok(Ty::Int {
            name,
            domain: IntDomain::from_limits(limits, literals),
        });
    }
    if integer_carrier_gap(&name) {
        return Err(unsupported(integer_carrier_reason(&name)));
    }
    if name == "char" {
        return Ok(Ty::Char);
    }
    if name == "String" {
        return Ok(Ty::String);
    }
    if let Some(width) = FloatWidth::from_name(&name) {
        return Ok(Ty::Float { width });
    }
    Err(unsupported(
        "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter",
    ))
}

fn is_bool(ty: &Type) -> bool {
    matches!(ty, Type::Path(ty) if ty.qself.is_none() && ty.path.is_ident("bool"))
}

/// `&str` or `&'a str`, but not `&mut str`.
fn is_str_ref(ty: &Type) -> bool {
    let Type::Reference(reference) = ty else {
        return false;
    };
    if reference.mutability.is_some() {
        return false;
    }
    matches!(reference.elem.as_ref(), Type::Path(path) if path.qself.is_none() && path.path.is_ident("str"))
}

fn is_unit_type(ty: &Type) -> bool {
    matches!(peel_type(ty), Type::Tuple(tuple) if tuple.elems.is_empty())
}

/// `Option<integer>` and `Result<T, E>`.
fn parse_sum_type(
    segment: &syn::PathSegment,
    param: &str,
    enums: &[Ty],
    literals: &[i128],
) -> Result<Ty, FrontendError> {
    let syn::PathArguments::AngleBracketed(arguments) = &segment.arguments else {
        return Err(unsupported(sum_argument_reason(&segment.ident.to_string())));
    };
    let mut types = Vec::new();
    for argument in &arguments.args {
        match argument {
            syn::GenericArgument::Type(ty) => types.push(ty),
            _ => return Err(unsupported(sum_argument_reason(&segment.ident.to_string()))),
        }
    }
    if segment.ident == "Option" {
        let [inner] = types.as_slice() else {
            return Err(unsupported("expected Option<bool> with one type argument"));
        };
        return parse_option_type(inner, param, enums, literals);
    }
    let [ok, err] = types.as_slice() else {
        return Err(unsupported("expected Result<T, E> with two type arguments"));
    };
    // The parameter's literals usually belong to neither payload. An
    // `Ok` integer still sees them, so `Ok(n) == 1` written on the
    // parameter name can cut that side. The `Err` side stays the type
    // range.
    let ok = parse_payload_type(ok, param, enums, literals)?;
    let err = parse_payload_type(err, param, enums, &[])?;
    Ok(Ty::Result {
        ok: Box::new(ok),
        err: Box::new(err),
    })
}

/// `Option<bool>`, `Option<()>` , `Option` of an integer through two layers, or `Option` of a finite payload at most three layers deep.
fn parse_option_type(
    inner: &Type,
    param: &str,
    enums: &[Ty],
    literals: &[i128],
) -> Result<Ty, FrontendError> {
    let inner = peel_type(inner);
    if is_bool(inner) {
        return Ok(Ty::Option(Box::new(Ty::Bool)));
    }
    if is_unit_type(inner) {
        return Ok(Ty::Option(Box::new(Ty::Unit)));
    }
    let parsed = match parse_type(inner, param, enums, &[], literals) {
        Ok(ty) => ty,
        Err(error @ FrontendError::Parse(_)) => return Err(error),
        Err(FrontendError::Unsupported(reason)) if option_reason_kept(&reason) => {
            Err(unsupported(reason))?
        }
        Err(FrontendError::Unsupported(_)) => {
            return Err(unsupported(
                "expected Option<bool>, Option of an integer, or Option of a finite payload",
            ));
        }
    };
    if parsed.is_int() || parsed.is_option_int() {
        return Ok(Ty::Option(Box::new(parsed)));
    }
    if parsed.is_nested_option_int() {
        return Err(unsupported(
            "Option of an integer is supported through two Option layers",
        ));
    }
    if parsed.is_char() {
        return Err(unsupported("Option<char> is unsupported"));
    }
    if parsed.is_string() || matches!(parsed, Ty::Str) {
        return Err(unsupported("Option<String> is unsupported"));
    }
    if parsed.is_float() {
        return Err(unsupported("Option of a float is unsupported"));
    }
    if parsed.is_flat_payload() {
        let wrapped = Ty::Option(Box::new(parsed));
        if wrapped.option_depth() > crate::ir::MAX_OPTION_DEPTH {
            return Err(unsupported("Option nesting deeper than 3 is unsupported"));
        }
        return Ok(wrapped);
    }
    Err(unsupported(
        "expected Option<bool>, Option of an integer, or Option of a finite payload",
    ))
}

fn option_reason_kept(reason: &str) -> bool {
    reason.contains("does not fit in i128")
        || reason.contains("Option nesting deeper")
        || reason.contains("Option of an integer is supported through")
        || reason.contains("Option<char>")
        || reason.contains("Option<String>")
}

fn sum_argument_reason(name: &str) -> String {
    if name == "Option" {
        "expected Option<bool> with one type argument".to_owned()
    } else {
        "expected Result<T, E> with two type arguments".to_owned()
    }
}

const PAYLOAD_TYPE_REASON: &str =
    "a Result payload must be bool, an integer, Option<bool>, a declared enum, or ()";

fn parse_payload_type(
    ty: &Type,
    param: &str,
    enums: &[Ty],
    literals: &[i128],
) -> Result<Ty, FrontendError> {
    let ty = peel_type(ty);
    if is_unit_type(ty) {
        return Ok(Ty::Unit);
    }
    if is_str_ref(ty)
        || matches!(
            ty,
            Type::Reference(_) | Type::Slice(_) | Type::Array(_) | Type::Tuple(_)
        )
    {
        return Err(unsupported(PAYLOAD_TYPE_REASON));
    }
    match parse_type(ty, param, enums, &[], literals) {
        Ok(Ty::Bool) => Ok(Ty::Bool),
        Ok(ty @ Ty::Int { .. }) => Ok(ty),
        Ok(ty) if ty.is_option_bool() => Ok(ty),
        Ok(ty @ Ty::Enum { .. }) => Ok(ty),
        Err(error @ FrontendError::Parse(_)) => Err(error),
        Err(FrontendError::Unsupported(reason)) if reason.contains("does not fit in i128") => {
            Err(unsupported(reason))
        }
        Ok(_) | Err(FrontendError::Unsupported(_)) => Err(unsupported(PAYLOAD_TYPE_REASON)),
    }
}

fn same_name(left: &str, right: &str) -> bool {
    left.strip_prefix("r#").unwrap_or(left) == right.strip_prefix("r#").unwrap_or(right)
}

fn parse_expr(expr: &RustExpr, signature: &Signature) -> Result<Expr, FrontendError> {
    parse_condition(expr, signature, true)
}

/// Lowers a Boolean condition.
fn parse_condition(
    expr: &RustExpr,
    signature: &Signature,
    allow_ordering: bool,
) -> Result<Expr, FrontendError> {
    if let Some(reason) = crate::inline::find_limit(expr) {
        return Err(unsupported(reason));
    }
    match expr {
        RustExpr::Lit(_) => bool_literal(expr).map(Expr::Lit),
        RustExpr::Path(_) => param_var(expr, signature),
        RustExpr::Field(field) => parse_field_atom(field, signature),
        RustExpr::Index(index) => parse_index_atom(index, signature),
        RustExpr::MethodCall(call) if call.attrs.is_empty() => parse_method_atom(call, signature),
        RustExpr::Paren(paren) if paren.attrs.is_empty() => {
            parse_condition(&paren.expr, signature, allow_ordering)
        }
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Deref(_)) => {
            parse_condition(&unary.expr, signature, allow_ordering)
        }
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Not(_)) => {
            Ok(Expr::Not(Box::new(parse_condition(
                &unary.expr,
                signature,
                allow_ordering,
            )?)))
        }
        RustExpr::Unary(unary)
            if unary.attrs.is_empty() && float_param(&unary.expr, signature).is_some() =>
        {
            Err(unsupported(FLOAT_PURITY))
        }
        RustExpr::Cast(cast)
            if cast.attrs.is_empty() && float_param(&cast.expr, signature).is_some() =>
        {
            Err(unsupported(FLOAT_PURITY))
        }
        RustExpr::Binary(binary) if binary.attrs.is_empty() => match binary.op {
            BinOp::And(_) => Ok(Expr::And(
                Box::new(parse_condition(&binary.left, signature, allow_ordering)?),
                Box::new(parse_condition(&binary.right, signature, allow_ordering)?),
            )),
            BinOp::Or(_) => Ok(Expr::Or(
                Box::new(parse_condition(&binary.left, signature, allow_ordering)?),
                Box::new(parse_condition(&binary.right, signature, allow_ordering)?),
            )),
            BinOp::Eq(_) => parse_equality(&binary.left, &binary.right, signature, false),
            BinOp::Ne(_) => parse_equality(&binary.left, &binary.right, signature, true),
            BinOp::Gt(_) if allow_ordering => {
                parse_order_or_len(&binary.left, &binary.right, signature, CmpOp::Gt)
            }
            BinOp::Ge(_) if allow_ordering => {
                parse_order_or_len(&binary.left, &binary.right, signature, CmpOp::Ge)
            }
            BinOp::Lt(_) if allow_ordering => {
                parse_order_or_len(&binary.left, &binary.right, signature, CmpOp::Lt)
            }
            BinOp::Le(_) if allow_ordering => {
                parse_order_or_len(&binary.left, &binary.right, signature, CmpOp::Le)
            }
            _ if float_param(&binary.left, signature).is_some()
                || float_param(&binary.right, signature).is_some() =>
            {
                Err(unsupported(FLOAT_PURITY))
            }
            _ => Err(unsupported("only && and || are supported binary operators")),
        },
        RustExpr::Block(block) if block.attrs.is_empty() && block.label.is_none() => {
            parse_condition(block_tail(&block.block)?, signature, allow_ordering)
        }
        RustExpr::If(if_expr) if if_expr.attrs.is_empty() => {
            lower_bool_if(if_expr, signature, allow_ordering)
        }
        RustExpr::Match(match_expr) => lower_match_bool(match_expr, signature, allow_ordering),
        RustExpr::Macro(mac) if mac.attrs.is_empty() => {
            parse_matches_macro(mac, signature, allow_ordering)
        }
        _ => Err(unsupported(
            "expected a parameter, Boolean literal, !, &&, ||, parentheses, or a match expression",
        )),
    }
}

/// Lowers `if c { a } else { b }` to `(c && a) || (!c && b)` so the condition stays visible to predicate extraction.
fn lower_bool_if(
    if_expr: &syn::ExprIf,
    signature: &Signature,
    allow_ordering: bool,
) -> Result<Expr, FrontendError> {
    let condition = parse_condition(&if_expr.cond, signature, allow_ordering)?;
    let then_branch =
        parse_condition(block_tail(&if_expr.then_branch)?, signature, allow_ordering)?;
    let Some((_, else_branch)) = &if_expr.else_branch else {
        return Err(unsupported("expected an else branch in the function body"));
    };
    let else_branch = parse_condition(else_branch, signature, allow_ordering)?;
    Ok(Expr::Or(
        Box::new(Expr::And(
            Box::new(condition.clone()),
            Box::new(then_branch),
        )),
        Box::new(Expr::And(
            Box::new(Expr::Not(Box::new(condition))),
            Box::new(else_branch),
        )),
    ))
}

/// Signature and flags shared by match lowering.
struct MatchCtx<'a> {
    signature: &'a Signature,
    allow_ordering: bool,
}

/// One position of a match scrutinee: the parameter, or its remainder.
#[derive(Clone, Copy)]
enum Place {
    Param(usize),
    Remainder(RemainderOperand),
}

/// Whether a pattern constrains the scrutinee.
enum ArmTest {
    /// Wildcard or binding: every value of this scrutinee matches.
    Irrefutable,
    /// Matches when the predicate holds.
    When(Expr),
}

/// Lowers `match` into the predicates and `if` chain the anchored model already reads.
fn lower_match_bool(
    expr: &syn::ExprMatch,
    signature: &Signature,
    allow_ordering: bool,
) -> Result<Expr, FrontendError> {
    let ctx = MatchCtx {
        signature,
        allow_ordering,
    };
    let (checked, fallback) = lower_match_arms(expr, &ctx, |body, ctx, binds| {
        parse_arm_bool(body, ctx, binds)
    })?;
    Ok(fold_bool(checked, fallback))
}

fn lower_match_value(
    expr: &syn::ExprMatch,
    signature: &Signature,
) -> Result<ValueExpr, FrontendError> {
    let ctx = MatchCtx {
        signature,
        allow_ordering: true,
    };
    let (checked, fallback) = lower_match_arms(expr, &ctx, |body, ctx, binds| {
        parse_bound_value(body, ctx.signature, binds)
    })?;
    Ok(fold_value(checked, fallback))
}

fn lower_match_arms<T>(
    expr: &syn::ExprMatch,
    ctx: &MatchCtx<'_>,
    mut lower_body: impl FnMut(&RustExpr, &MatchCtx<'_>, &[PayloadBind]) -> Result<T, FrontendError>,
) -> Result<(Vec<(Expr, T)>, T), FrontendError> {
    if !expr.attrs.is_empty() {
        return Err(unsupported(
            "attributes on match expressions are unsupported",
        ));
    }
    if expr.arms.is_empty() {
        return Err(unsupported("expected at least one match arm"));
    }
    let places = match_places(&expr.expr, ctx)?;
    let mut arms = Vec::with_capacity(expr.arms.len());
    for arm in &expr.arms {
        if !arm.attrs.is_empty() {
            return Err(unsupported("attributes on match arms are unsupported"));
        }
        let pattern = pattern_test(&arm.pat, &places, ctx)?;
        let binds = payload_binds(&arm.pat, &places, ctx);
        let test = match &arm.guard {
            None => pattern,
            Some((_, guard)) => {
                let guard = if binds.is_empty() {
                    let binding = whole_binding(&arm.pat, &places, ctx);
                    guard_predicate(guard, binding.as_deref(), &places, ctx)?
                } else {
                    parse_payloads_expr(guard, &binds, ctx)?
                };
                match pattern {
                    ArmTest::Irrefutable => ArmTest::When(guard),
                    ArmTest::When(predicate) => {
                        ArmTest::When(Expr::And(Box::new(predicate), Box::new(guard)))
                    }
                }
            }
        };
        let body = lower_body(&arm.body, ctx, &binds)?;
        arms.push((test, body));
    }
    split_match(arms, &places, ctx)
}

fn fold_bool(checked: Vec<(Expr, Expr)>, fallback: Expr) -> Expr {
    let mut expr = fallback;
    for (predicate, body) in checked.into_iter().rev() {
        expr = Expr::Or(
            Box::new(Expr::And(Box::new(predicate.clone()), Box::new(body))),
            Box::new(Expr::And(
                Box::new(Expr::Not(Box::new(predicate))),
                Box::new(expr),
            )),
        );
    }
    expr
}

fn fold_value(checked: Vec<(Expr, ValueExpr)>, fallback: ValueExpr) -> ValueExpr {
    let mut expr = fallback;
    for (predicate, body) in checked.into_iter().rev() {
        expr = ValueExpr::If(Box::new(predicate), Box::new(body), Box::new(expr));
    }
    expr
}

/// The first irrefutable arm is the `else`.
fn split_match<T>(
    mut arms: Vec<(ArmTest, T)>,
    places: &[Place],
    ctx: &MatchCtx<'_>,
) -> Result<(Vec<(Expr, T)>, T), FrontendError> {
    if let Some(irrefutable_at) = arms
        .iter()
        .position(|(test, _)| matches!(test, ArmTest::Irrefutable))
    {
        let rest = arms.split_off(irrefutable_at);
        let Some((_, fallback)) = rest.into_iter().next() else {
            return Err(coverage_error());
        };
        let mut checked = Vec::with_capacity(arms.len());
        for (test, body) in arms {
            let ArmTest::When(predicate) = test else {
                return Err(coverage_error());
            };
            checked.push((predicate, body));
        }
        return Ok((checked, fallback));
    }
    split_finite(arms, places, ctx)
}

fn split_finite<T>(
    arms: Vec<(ArmTest, T)>,
    places: &[Place],
    ctx: &MatchCtx<'_>,
) -> Result<(Vec<(Expr, T)>, T), FrontendError> {
    let Some(place) = places.first().filter(|_| places.len() == 1) else {
        return Err(coverage_error());
    };
    let Place::Param(index) = *place else {
        return Err(coverage_error());
    };
    if !arms.iter().all(|(test, _)| test.mentions_only(index)) {
        return Err(coverage_error());
    }
    let Some(ty) = ctx.signature.param_types().get(index) else {
        return Err(coverage_error());
    };
    if ty.is_option_bool() || ty.is_flat_option() || matches!(ty, Ty::Bool | Ty::Enum { .. }) {
        return split_enumerated(arms, index, ty, ctx);
    }
    if is_dependent_sum(ty) {
        return split_sum(arms, index, ty);
    }
    Err(coverage_error())
}

fn split_enumerated<T>(
    mut arms: Vec<(ArmTest, T)>,
    index: usize,
    ty: &Ty,
    ctx: &MatchCtx<'_>,
) -> Result<(Vec<(Expr, T)>, T), FrontendError> {
    let values = ty.values();
    if !remainder_covered(&arms, index, &values, ctx.signature.arity()) {
        return Err(coverage_error());
    }
    let Some((last, fallback)) = arms.pop() else {
        return Err(coverage_error());
    };
    if !matches!(last, ArmTest::When(_)) {
        return Err(coverage_error());
    }
    let mut checked = Vec::with_capacity(arms.len());
    for (test, body) in arms {
        let ArmTest::When(predicate) = test else {
            return Err(coverage_error());
        };
        checked.push((predicate, body));
    }
    Ok((checked, fallback))
}

fn remainder_covered<T>(
    arms: &[(ArmTest, T)],
    index: usize,
    values: &[Value],
    arity: usize,
) -> bool {
    let Some((last, earlier)) = arms.split_last() else {
        return false;
    };
    values.iter().all(|value| {
        let covered_earlier = earlier
            .iter()
            .any(|(test, _)| test.holds(index, value, arity));
        covered_earlier || last.0.holds(index, value, arity)
    })
}

impl ArmTest {
    fn mentions_only(&self, index: usize) -> bool {
        match self {
            Self::Irrefutable => true,
            Self::When(predicate) => expr_mentions_only(predicate, index),
        }
    }

    fn holds(&self, index: usize, value: &Value, arity: usize) -> bool {
        match self {
            Self::Irrefutable => true,
            Self::When(predicate) => {
                let mut inputs = vec![Value::Bool(false); arity];
                if let Some(slot) = inputs.get_mut(index) {
                    *slot = value.clone();
                }
                eval(predicate, &inputs)
            }
        }
    }
}

fn expr_mentions_only(expr: &Expr, index: usize) -> bool {
    match expr {
        Expr::Lit(_) => true,
        Expr::Var(param)
        | Expr::Is(param, _)
        | Expr::Cmp(param, _, _)
        | Expr::Rem { param, .. }
        | Expr::LenCmp { param, .. }
        | Expr::LenEq { param, .. }
        | Expr::Sorted(param)
        | Expr::Contains { param, .. }
        | Expr::Quant { param, .. }
        | Expr::Tag { param, .. }
        | Expr::PayloadCmp { param, .. }
        | Expr::PayloadEq { param, .. }
        | Expr::PayloadIs { param, .. }
        | Expr::PayloadSame { param, .. }
        | Expr::IndexCmp { param, .. }
        | Expr::IndexEq { param, .. } => *param == index,
        Expr::Rel(left, _, right) => *left == index && *right == index,
        Expr::ContainsParam { slice, key } => *slice == index && *key == index,
        Expr::Not(inner) => expr_mentions_only(inner, index),
        Expr::And(left, right) | Expr::Or(left, right) => {
            expr_mentions_only(left, index) && expr_mentions_only(right, index)
        }
    }
}

fn match_places(expr: &RustExpr, ctx: &MatchCtx<'_>) -> Result<Vec<Place>, FrontendError> {
    match strip_expr(expr) {
        RustExpr::Tuple(tuple) if tuple.attrs.is_empty() => {
            if tuple.elems.is_empty() {
                return Err(scrutinee_error());
            }
            let mut places = Vec::with_capacity(tuple.elems.len());
            for element in &tuple.elems {
                places.push(one_place(element, ctx)?);
            }
            Ok(places)
        }
        other => Ok(vec![one_place(other, ctx)?]),
    }
}

fn one_place(expr: &RustExpr, ctx: &MatchCtx<'_>) -> Result<Place, FrontendError> {
    let expr = strip_expr(expr);
    if let Some(index) = parameter_index(expr, ctx.signature) {
        return Ok(Place::Param(index));
    }
    if let Some(operand) = remainder_operand(expr, ctx.signature)? {
        return Ok(Place::Remainder(operand));
    }
    Err(scrutinee_error())
}

fn parameter_index(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let name = axis_name(expr)?;
    signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))
}

/// The analysis parameter named by an expression: a bare parameter, a field chain (`p.x`, `w.inner.x`), a tuple index (`p.0`, `p.0.1`), or a literal array index (`p[0]`).
fn axis_name(expr: &RustExpr) -> Option<String> {
    match strip_expr(expr) {
        RustExpr::Reference(reference) if reference.attrs.is_empty() => axis_name(&reference.expr),
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Deref(_)) => {
            axis_name(&unary.expr)
        }
        RustExpr::Path(path) if path.attrs.is_empty() && path.qself.is_none() => {
            path.path.get_ident().map(ToString::to_string)
        }
        RustExpr::Field(field) if field.attrs.is_empty() => {
            let base = axis_name(&field.base)?;
            match &field.member {
                syn::Member::Named(member) => Some(format!("{base}.{member}")),
                syn::Member::Unnamed(index) => Some(format!("{base}.{}", index.index)),
            }
        }
        RustExpr::Index(index) if index.attrs.is_empty() => {
            let base = axis_name(&index.expr)?;
            let position = literal_index(&index.index)?;
            Some(format!("{base}[{position}]"))
        }
        _ => None,
    }
}

/// A literal index such as `0` in `p[0]`.
fn literal_index(expr: &RustExpr) -> Option<u32> {
    let RustExpr::Lit(lit) = strip_expr(expr) else {
        return None;
    };
    if !lit.attrs.is_empty() {
        return None;
    }
    let Lit::Int(value) = &lit.lit else {
        return None;
    };
    value.base10_parse().ok()
}

fn param_var(expr: &RustExpr, signature: &Signature) -> Result<Expr, FrontendError> {
    let Some(name) = axis_name(expr) else {
        return Err(unsupported(
            "expected a parameter name without path qualifiers",
        ));
    };
    let Some(index) = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))
    else {
        return Err(unsupported(format!("unknown parameter `{name}`")));
    };
    if signature
        .param_types()
        .get(index)
        .is_some_and(|ty| matches!(ty, Ty::Slice { .. }))
    {
        return Err(unsupported(format!(
            "parameter `{name}` is a slice and is not a Boolean value"
        )));
    }
    if signature.param_types().get(index).is_some_and(Ty::is_float) {
        return Err(unsupported(FLOAT_PURITY));
    }
    Ok(Expr::Var(index))
}

fn strip_expr(expr: &RustExpr) -> &RustExpr {
    match expr {
        RustExpr::Paren(paren) if paren.attrs.is_empty() => strip_expr(&paren.expr),
        RustExpr::Group(group) if group.attrs.is_empty() => strip_expr(&group.expr),
        other => other,
    }
}

fn pattern_test(pat: &Pat, places: &[Place], ctx: &MatchCtx<'_>) -> Result<ArmTest, FrontendError> {
    ensure_no_pat_attrs(pat)?;
    match pat {
        Pat::Wild(_) => Ok(ArmTest::Irrefutable),
        Pat::Paren(paren) => pattern_test(&paren.pat, places, ctx),
        Pat::Type(ascribed) => pattern_test(&ascribed.pat, places, ctx),
        Pat::Or(or_pattern) => {
            let mut tests = Vec::new();
            for case in &or_pattern.cases {
                tests.push(pattern_test(case, places, ctx)?);
            }
            disjoin(tests)
        }
        Pat::Ident(ident) => ident_pattern(ident, places, ctx),
        Pat::Tuple(tuple) => tuple_pattern(tuple, places, ctx),
        other => {
            let Some(place) = places.first().filter(|_| places.len() == 1) else {
                return Err(pattern_error());
            };
            single_pattern(other, place, ctx)
        }
    }
}

fn ident_pattern(
    pat: &syn::PatIdent,
    places: &[Place],
    ctx: &MatchCtx<'_>,
) -> Result<ArmTest, FrontendError> {
    if let Some((_, sub)) = &pat.subpat {
        return pattern_test(sub, places, ctx);
    }
    if places.len() == 1
        && pat.by_ref.is_none()
        && pat.mutability.is_none()
        && let Some(place) = places.first()
        && let Some(test) = value_named(&pat.ident.to_string(), place, ctx)?
    {
        return Ok(test);
    }
    Ok(ArmTest::Irrefutable)
}

fn value_named(
    name: &str,
    place: &Place,
    ctx: &MatchCtx<'_>,
) -> Result<Option<ArmTest>, FrontendError> {
    let Place::Param(index) = place else {
        return Ok(None);
    };
    let Some(ty) = ctx.signature.param_types().get(*index) else {
        return Ok(None);
    };
    match ty {
        Ty::Option(inner) if name == "None" && inner.is_bool() => {
            Ok(Some(ArmTest::When(Expr::Is(*index, Value::Option(None)))))
        }
        Ty::Option(inner) if name == "None" && inner.is_int() => {
            Ok(Some(ArmTest::When(Expr::Tag {
                param: *index,
                kind: TagKind::None,
            })))
        }
        Ty::Option(inner) if name == "Some" && inner.is_bool() => {
            Err(unsupported("expected Some(...) with a Boolean pattern"))
        }
        Ty::Option(inner) if name == "Some" && inner.is_int() => {
            Err(unsupported("expected Some(...) with an integer pattern"))
        }
        Ty::Enum {
            name: enum_name,
            variants,
        } if variants
            .iter()
            .any(|variant| variant.is_unit() && same_name(&variant.name, name)) =>
        {
            Ok(Some(ArmTest::When(Expr::Is(
                *index,
                Value::Variant(format!("{enum_name}::{name}")),
            ))))
        }
        _ => Ok(None),
    }
}

fn single_pattern(pat: &Pat, place: &Place, ctx: &MatchCtx<'_>) -> Result<ArmTest, FrontendError> {
    match pat {
        Pat::Lit(lit) => lit_pattern(lit, place, ctx),
        Pat::Path(path) => path_pattern(path, place, ctx),
        Pat::Range(range) => range_pattern(range, place, ctx),
        Pat::TupleStruct(tuple) => tuple_struct_pattern(tuple, place, ctx),
        Pat::Reference(_) => Err(unsupported("reference patterns in match are not supported")),
        _ => Err(pattern_error()),
    }
}

fn lit_pattern(
    lit: &syn::ExprLit,
    place: &Place,
    ctx: &MatchCtx<'_>,
) -> Result<ArmTest, FrontendError> {
    match place {
        Place::Param(index) => param_lit(*index, lit, ctx),
        Place::Remainder(operand) => {
            let Some(ty) = ctx.signature.param_types().get(operand.index) else {
                return Err(pattern_error());
            };
            let Some(residue) = lit_int(&lit.lit, ty) else {
                return Err(unsupported(
                    "expected an integer literal pattern on a remainder",
                ));
            };
            let Ok(residue) = i64::try_from(residue) else {
                return Err(unsupported("the remainder residue does not fit in i64"));
            };
            Ok(ArmTest::When(Expr::Rem {
                param: operand.index,
                modulus: operand.modulus,
                residue,
                kind: operand.kind,
            }))
        }
    }
}

fn param_lit(
    index: usize,
    lit: &syn::ExprLit,
    ctx: &MatchCtx<'_>,
) -> Result<ArmTest, FrontendError> {
    let Some(ty) = ctx.signature.param_types().get(index) else {
        return Err(pattern_error());
    };
    let value = match ty {
        Ty::Bool => {
            let Lit::Bool(value) = &lit.lit else {
                return Err(unsupported("expected a Boolean literal pattern"));
            };
            let variable = Expr::Var(index);
            return Ok(ArmTest::When(if value.value() {
                variable
            } else {
                Expr::Not(Box::new(variable))
            }));
        }
        Ty::Int { .. } => {
            let Some(value) = lit_int(&lit.lit, ty) else {
                return Err(unsupported("expected an integer literal pattern"));
            };
            if !ty.contains_value(&Value::Int(value)) {
                return Err(unsupported(
                    "integer literal pattern is outside the parameter's domain",
                ));
            }
            Value::Int(value)
        }
        Ty::Str | Ty::String => {
            let Lit::Str(value) = &lit.lit else {
                return Err(unsupported("expected a string literal pattern"));
            };
            Value::Str(value.value())
        }
        Ty::Char => {
            let Lit::Char(value) = &lit.lit else {
                return Err(unsupported("expected a char literal pattern"));
            };
            Value::Char(value.value())
        }
        Ty::Float { .. } => {
            let Some(value) = literal_value(&RustExpr::Lit(lit.clone()), ty, true) else {
                return Err(unsupported("expected a finite float literal pattern"));
            };
            value
        }
        Ty::Slice { .. } => {
            return Err(unsupported("slice parameters are not matched as literals"));
        }
        Ty::Option(_) | Ty::Enum { .. } | Ty::Result { .. } | Ty::Unit | Ty::Record { .. } => {
            return Err(unsupported(
                "expected a variant or Some/None pattern for this parameter",
            ));
        }
    };
    Ok(ArmTest::When(Expr::Is(index, value)))
}

fn lit_int(lit: &Lit, ty: &Ty) -> Option<i128> {
    let Ty::Int { name, .. } = ty else {
        return None;
    };
    let limits = integer_type_bounds(name)?;
    let Lit::Int(value) = lit else {
        return None;
    };
    let suffix = value.suffix();
    if !suffix.is_empty() && suffix != name {
        return None;
    }
    let parsed = value.base10_parse::<i128>().ok()?;
    if !suffix.is_empty() && !limits.contains(parsed) {
        return None;
    }
    accept_carrier(parsed, limits)
}

fn path_pattern(
    path: &syn::ExprPath,
    place: &Place,
    ctx: &MatchCtx<'_>,
) -> Result<ArmTest, FrontendError> {
    if path.qself.is_some() {
        return Err(pattern_error());
    }
    let Place::Param(index) = place else {
        return Err(unsupported(
            "path patterns are supported on parameters only",
        ));
    };
    let Some(ty) = ctx.signature.param_types().get(*index) else {
        return Err(pattern_error());
    };
    if let Some(value) = enum_from_path(&path.path, ty) {
        return Ok(ArmTest::When(Expr::Is(*index, value)));
    }
    if ty.is_float() {
        let reason = match float_path_kind(&path.path) {
            Some(FloatPathKind::Nan) => FLOAT_NAN,
            Some(FloatPathKind::Infinity) => FLOAT_NON_FINITE,
            None => FLOAT_PURITY,
        };
        return Err(unsupported(reason));
    }
    if path_is_none(&path.path) {
        if ty.is_option_bool() {
            return Ok(ArmTest::When(Expr::Is(*index, Value::Option(None))));
        }
        if is_option_int(ty) || ty.is_nested_option_int() {
            return Ok(ArmTest::When(Expr::Tag {
                param: *index,
                kind: TagKind::None,
            }));
        }
        if ty.is_flat_option() {
            return Ok(ArmTest::When(Expr::Is(*index, Value::Fin(None))));
        }
    }
    Err(pattern_error())
}

fn enum_from_path(path: &syn::Path, ty: &Ty) -> Option<Value> {
    let Ty::Enum { name, variants } = ty else {
        return None;
    };
    if path.segments.len() != 2 {
        return None;
    }
    let (_, variant) = enum_variant_of(path, name, variants)?;
    Some(Value::Variant(format!("{name}::{}", variant.name)))
}

/// `Enum::Variant` or a bare `Variant`, when that name is declared.
fn enum_variant_of<'a>(
    path: &syn::Path,
    enum_name: &str,
    variants: &'a [EnumVariant],
) -> Option<(usize, &'a EnumVariant)> {
    if path
        .segments
        .iter()
        .any(|segment| !matches!(segment.arguments, PathArguments::None))
    {
        return None;
    }
    let segments: Vec<_> = path.segments.iter().collect();
    let variant_name = match segments.as_slice() {
        [qualifier, variant] if qualifier.ident == enum_name => variant.ident.to_string(),
        [variant] => variant.ident.to_string(),
        _ => return None,
    };
    variants
        .iter()
        .enumerate()
        .find(|(_, variant)| same_name(&variant.name, &variant_name))
}

fn range_pattern(
    range: &syn::ExprRange,
    place: &Place,
    ctx: &MatchCtx<'_>,
) -> Result<ArmTest, FrontendError> {
    if !ctx.allow_ordering {
        return Err(unsupported(
            "range patterns are not allowed in this position",
        ));
    }
    let Place::Param(index) = place else {
        return Err(unsupported(
            "range patterns are supported on integer parameters only",
        ));
    };
    let Some(ty) = ctx.signature.param_types().get(*index) else {
        return Err(pattern_error());
    };
    if ty.is_float() {
        return Err(unsupported(FLOAT_PURITY));
    }
    if !ty.is_int() {
        return Err(unsupported(
            "range patterns are supported on integer parameters only",
        ));
    }
    let mut parts = Vec::new();
    if let Some(start) = &range.start {
        let Some(value) = int_literal(start, ty) else {
            return Err(unsupported(
                "expected an integer literal at the start of a range pattern",
            ));
        };
        parts.push(Expr::Cmp(*index, CmpOp::Ge, value));
    }
    if let Some(end) = &range.end {
        let Some(value) = int_literal(end, ty) else {
            return Err(unsupported(
                "expected an integer literal at the end of a range pattern",
            ));
        };
        let op = match range.limits {
            syn::RangeLimits::Closed(_) => CmpOp::Le,
            syn::RangeLimits::HalfOpen(_) => CmpOp::Lt,
        };
        parts.push(Expr::Cmp(*index, op, value));
    }
    let Some(predicate) = conjoin(parts) else {
        return Err(unsupported("expected a bounded range pattern"));
    };
    Ok(ArmTest::When(predicate))
}

fn tuple_struct_pattern(
    pat: &syn::PatTupleStruct,
    place: &Place,
    ctx: &MatchCtx<'_>,
) -> Result<ArmTest, FrontendError> {
    if pat.qself.is_some()
        || pat
            .elems
            .iter()
            .any(|element| matches!(element, Pat::Rest(_)))
    {
        return Err(pattern_error());
    }
    let Place::Param(index) = place else {
        return Err(pattern_error());
    };
    let Some(ty) = ctx.signature.param_types().get(*index) else {
        return Err(pattern_error());
    };
    if ty.is_option_bool() && is_some_path(&pat.path) {
        let mut elements = pat.elems.iter();
        let (Some(inner), None) = (elements.next(), elements.next()) else {
            return Err(unsupported("expected Some(...) with one Boolean pattern"));
        };
        return some_inner(inner, *index);
    }
    if ty.is_flat_option() && is_some_path(&pat.path) {
        return flat_some_pattern(pat, *index, ty);
    }
    if let Ty::Enum { name, variants } = ty {
        return enum_tuple_pattern(pat, *index, name, variants);
    }
    if let Some((side, payload, inner)) = payload_constructor(pat, ty) {
        return payload_pattern(inner, *index, side, payload);
    }
    Err(pattern_error())
}

/// `Enum::Variant(fields)` as the tag of that variant, plus a test for each literal field.
fn enum_tuple_pattern(
    pat: &syn::PatTupleStruct,
    index: usize,
    enum_name: &str,
    variants: &[EnumVariant],
) -> Result<ArmTest, FrontendError> {
    let Some((ordinal, variant)) = enum_variant_of(&pat.path, enum_name, variants) else {
        return Err(pattern_error());
    };
    if variant.payload.is_empty() {
        return Err(unsupported("a tuple variant must have one to four fields"));
    }
    if pat.elems.len() != variant.payload.len() {
        return Err(unsupported(format!(
            "expected a tuple pattern with {} fields",
            variant.payload.len()
        )));
    }
    let Ok(side_index) = u8::try_from(ordinal) else {
        return Err(unsupported("expected an enum with one to 64 variants"));
    };
    let mut parts = vec![Expr::Is(
        index,
        Value::Variant(format!("{enum_name}::{}", variant.name)),
    )];
    for (field, (element, payload_ty)) in pat.elems.iter().zip(&variant.payload).enumerate() {
        let Ok(field_index) = u8::try_from(field) else {
            return Err(unsupported("a tuple variant must have one to four fields"));
        };
        let side = PayloadSide::enum_field(side_index, field_index);
        if let Some(predicate) = payload_field_test(element, index, side, payload_ty)? {
            parts.push(predicate);
        }
    }
    let Some(predicate) = conjoin(parts) else {
        return Err(pattern_error());
    };
    Ok(ArmTest::When(predicate))
}

/// A literal field becomes a payload test. A binder or wildcard adds none.
fn payload_field_test(
    pat: &Pat,
    index: usize,
    side: PayloadSide,
    payload: &Ty,
) -> Result<Option<Expr>, FrontendError> {
    match peel_pat(pat) {
        Pat::Wild(_) => Ok(None),
        Pat::Paren(paren) => payload_field_test(&paren.pat, index, side, payload),
        Pat::Ident(ident) if ident.by_ref.is_none() && ident.mutability.is_none() => {
            if let Some((_, sub)) = &ident.subpat {
                return payload_field_test(sub, index, side, payload);
            }
            if let Some(value) = payload_variant(payload, &ident.ident.to_string()) {
                return Ok(Some(Expr::PayloadIs {
                    param: index,
                    side,
                    value,
                }));
            }
            Ok(None)
        }
        Pat::Path(path) => {
            let Some(value) = enum_from_path(&path.path, payload) else {
                return Err(unsupported(PAYLOAD_LITERAL));
            };
            Ok(Some(Expr::PayloadIs {
                param: index,
                side,
                value,
            }))
        }
        Pat::TupleStruct(tuple) => declared_enum_field_pattern(tuple, index, side, payload),
        Pat::Lit(lit) => match payload_lit_pattern(lit, index, side, payload)? {
            ArmTest::When(predicate) => Ok(Some(predicate)),
            ArmTest::Irrefutable => Ok(None),
        },
        _ => Err(unsupported(PAYLOAD_LITERAL)),
    }
}

/// `Tok::Num(n)` inside an enum payload: the variant test, plus each literal field.
fn declared_enum_field_pattern(
    tuple: &syn::PatTupleStruct,
    index: usize,
    side: PayloadSide,
    payload: &Ty,
) -> Result<Option<Expr>, FrontendError> {
    let Ty::Enum { name, variants } = payload else {
        return Err(unsupported(PAYLOAD_LITERAL));
    };
    if tuple.qself.is_some() {
        return Err(pattern_error());
    }
    let Some((ordinal, variant)) = enum_variant_of(&tuple.path, name, variants) else {
        return Err(pattern_error());
    };
    let mut parts = vec![Expr::PayloadIs {
        param: index,
        side,
        value: Value::Variant(format!("{name}::{}", variant.name)),
    }];
    if variant.payload.is_empty() {
        if !tuple.elems.is_empty() {
            return Err(unsupported(PAYLOAD_LITERAL));
        }
        return Ok(conjoin(parts));
    }
    if tuple.elems.len() != variant.payload.len() {
        return Err(unsupported(format!(
            "expected a tuple pattern with {} fields",
            variant.payload.len()
        )));
    }
    let Ok(inner_variant) = u8::try_from(ordinal) else {
        return Err(unsupported("expected an enum with one to 64 variants"));
    };
    for (field, (element, field_ty)) in tuple.elems.iter().zip(&variant.payload).enumerate() {
        let Ok(field_index) = u8::try_from(field) else {
            return Err(unsupported("a tuple variant must have one to four fields"));
        };
        let nested = side.with_nest(PayloadNest::Enum {
            variant: inner_variant,
            field: field_index,
        });
        if let Some(predicate) = payload_field_test(element, index, nested, field_ty)? {
            parts.push(predicate);
        }
    }
    Ok(conjoin(parts))
}

fn flat_some_pattern(
    pat: &syn::PatTupleStruct,
    index: usize,
    ty: &Ty,
) -> Result<ArmTest, FrontendError> {
    let Ty::Option(inner) = ty else {
        return Err(pattern_error());
    };
    let mut elements = pat.elems.iter();
    let (Some(element), None) = (elements.next(), elements.next()) else {
        return Err(unsupported("expected Some(...) with one pattern"));
    };
    let values = pattern_values(element, inner)?;
    let tests = values
        .into_iter()
        .map(|payload| ArmTest::When(Expr::Is(index, Value::Fin(Some(Box::new(payload))))))
        .collect();
    disjoin(tests)
}

/// Values of `ty` that `pat` accepts.
fn pattern_values(pat: &Pat, ty: &Ty) -> Result<Vec<Value>, FrontendError> {
    match peel_pat(pat) {
        Pat::Wild(_) => Ok(ty.values()),
        Pat::Paren(paren) => pattern_values(&paren.pat, ty),
        Pat::Ident(ident) if ident.by_ref.is_none() && ident.mutability.is_none() => {
            if let Some((_, sub)) = &ident.subpat {
                return pattern_values(sub, ty);
            }
            if let Ty::Enum { name, variants } = ty {
                let variant = ident.ident.to_string();
                if variants
                    .iter()
                    .any(|known| known.is_unit() && same_name(&known.name, &variant))
                {
                    return Ok(vec![Value::Variant(format!("{name}::{variant}"))]);
                }
            }
            Ok(ty.values())
        }
        Pat::Lit(lit) => {
            let Some(value) = literal_value(&RustExpr::Lit(lit.clone()), ty, false) else {
                return Err(unsupported("expected a literal pattern of this type"));
            };
            Ok(vec![value])
        }
        Pat::Path(path) => {
            if let Some(value) = enum_from_path(&path.path, ty) {
                return Ok(vec![value]);
            }
            if path_is_none(&path.path) && ty.is_option_bool() {
                return Ok(vec![Value::Option(None)]);
            }
            if path_is_none(&path.path) && ty.is_flat_option() {
                return Ok(vec![Value::Fin(None)]);
            }
            Err(pattern_error())
        }
        Pat::TupleStruct(tuple) if is_some_path(&tuple.path) => {
            let Ty::Option(inner) = ty else {
                return Err(pattern_error());
            };
            let mut elements = tuple.elems.iter();
            let (Some(element), None) = (elements.next(), elements.next()) else {
                return Err(unsupported("expected Some(...) with one pattern"));
            };
            let payloads = pattern_values(element, inner)?;
            Ok(payloads
                .into_iter()
                .map(|payload| {
                    if ty.is_option_bool() {
                        match payload {
                            Value::Bool(bit) => Value::Option(Some(bit)),
                            other => Value::Fin(Some(Box::new(other))),
                        }
                    } else {
                        Value::Fin(Some(Box::new(payload)))
                    }
                })
                .collect())
        }
        Pat::Tuple(tuple) if tuple.elems.is_empty() && matches!(ty, Ty::Unit) => {
            Ok(vec![Value::Unit])
        }
        Pat::Or(or_pattern) => {
            let mut values = Vec::new();
            for case in &or_pattern.cases {
                for value in pattern_values(case, ty)? {
                    if !values.contains(&value) {
                        values.push(value);
                    }
                }
            }
            Ok(values)
        }
        _ => Err(pattern_error()),
    }
}

fn is_some_path(path: &syn::Path) -> bool {
    if path
        .segments
        .iter()
        .any(|segment| !matches!(segment.arguments, syn::PathArguments::None))
    {
        return false;
    }
    let segments: Vec<_> = path.segments.iter().collect();
    match segments.as_slice() {
        [name] => name.ident == "Some",
        [qualifier, name] => qualifier.ident == "Option" && name.ident == "Some",
        _ => false,
    }
}

fn some_inner(pat: &Pat, index: usize) -> Result<ArmTest, FrontendError> {
    match pat {
        Pat::Wild(_) => Ok(some_either(index)),
        Pat::Paren(paren) => some_inner(&paren.pat, index),
        Pat::Ident(ident) => {
            if let Some((_, sub)) = &ident.subpat {
                some_inner(sub, index)
            } else {
                Ok(some_either(index))
            }
        }
        Pat::Lit(lit) => {
            let Lit::Bool(value) = &lit.lit else {
                return Err(unsupported("expected Some(true) or Some(false)"));
            };
            Ok(ArmTest::When(Expr::Is(
                index,
                Value::Option(Some(value.value())),
            )))
        }
        Pat::Or(or_pattern) => {
            let mut tests = Vec::new();
            for case in &or_pattern.cases {
                tests.push(some_inner(case, index)?);
            }
            disjoin(tests)
        }
        _ => Err(unsupported("expected Some(true), Some(false), or Some(_)")),
    }
}

fn some_either(index: usize) -> ArmTest {
    ArmTest::When(Expr::Or(
        Box::new(Expr::Is(index, Value::Option(Some(false)))),
        Box::new(Expr::Is(index, Value::Option(Some(true)))),
    ))
}

fn tuple_pattern(
    pat: &syn::PatTuple,
    places: &[Place],
    ctx: &MatchCtx<'_>,
) -> Result<ArmTest, FrontendError> {
    if pat
        .elems
        .iter()
        .any(|element| matches!(element, Pat::Rest(_)))
    {
        return Err(unsupported("rest patterns in match are not supported"));
    }
    if pat.elems.len() != places.len() {
        return Err(unsupported("tuple pattern does not match the scrutinee"));
    }
    let mut tests = Vec::with_capacity(places.len());
    for (element, place) in pat.elems.iter().zip(places.iter()) {
        tests.push(pattern_test(element, std::slice::from_ref(place), ctx)?);
    }
    Ok(meet(tests))
}

fn meet(tests: Vec<ArmTest>) -> ArmTest {
    let mut acc = None;
    for test in tests {
        if let ArmTest::When(predicate) = test {
            acc = Some(match acc {
                None => predicate,
                Some(earlier) => Expr::And(Box::new(earlier), Box::new(predicate)),
            });
        }
    }
    match acc {
        None => ArmTest::Irrefutable,
        Some(predicate) => ArmTest::When(predicate),
    }
}

fn disjoin(tests: Vec<ArmTest>) -> Result<ArmTest, FrontendError> {
    if tests.is_empty() {
        return Err(pattern_error());
    }
    if tests
        .iter()
        .any(|test| matches!(test, ArmTest::Irrefutable))
    {
        return Ok(ArmTest::Irrefutable);
    }
    let mut acc = None;
    for test in tests {
        let ArmTest::When(predicate) = test else {
            continue;
        };
        acc = Some(match acc {
            None => predicate,
            Some(earlier) => Expr::Or(Box::new(earlier), Box::new(predicate)),
        });
    }
    acc.map(ArmTest::When).ok_or_else(pattern_error)
}

fn conjoin(mut parts: Vec<Expr>) -> Option<Expr> {
    let mut acc = parts.pop()?;
    while let Some(next) = parts.pop() {
        acc = Expr::And(Box::new(next), Box::new(acc));
    }
    Some(acc)
}

/// A plain binding of the whole parameter.
fn whole_binding(pat: &Pat, places: &[Place], ctx: &MatchCtx<'_>) -> Option<String> {
    match pat {
        Pat::Paren(paren) => whole_binding(&paren.pat, places, ctx),
        Pat::Type(ascribed) => whole_binding(&ascribed.pat, places, ctx),
        Pat::Ident(ident) => {
            let place = places.first().filter(|_| places.len() == 1)?;
            let Place::Param(index) = place else {
                return None;
            };
            let ty = ctx.signature.param_types().get(*index)?;
            if ident.by_ref.is_none()
                && ident.mutability.is_none()
                && ident.subpat.is_none()
                && names_value(&ident.ident.to_string(), ty)
            {
                return None;
            }
            Some(ident.ident.to_string())
        }
        _ => None,
    }
}

fn names_value(name: &str, ty: &Ty) -> bool {
    match ty {
        Ty::Option(_) => name == "None" || name == "Some",
        Ty::Enum { variants, .. } => variants
            .iter()
            .any(|variant| variant.is_unit() && same_name(&variant.name, name)),
        _ => false,
    }
}

fn guard_predicate(
    guard: &RustExpr,
    binding: Option<&str>,
    places: &[Place],
    ctx: &MatchCtx<'_>,
) -> Result<Expr, FrontendError> {
    let mut guard = guard.clone();
    if let Some(from) = binding
        && let Some(place) = places.first().filter(|_| places.len() == 1)
        && let Place::Param(index) = place
        && let Some(to) = ctx.signature.params().get(*index)
    {
        GuardRename { from, to }.visit_expr_mut(&mut guard);
    }
    parse_condition(&guard, ctx.signature, ctx.allow_ordering)
}

struct GuardRename<'a> {
    from: &'a str,
    to: &'a str,
}

impl syn::visit_mut::VisitMut for GuardRename<'_> {
    fn visit_expr_path_mut(&mut self, path: &mut syn::ExprPath) {
        if !path.attrs.is_empty() || path.qself.is_some() {
            return;
        }
        let Some(ident) = path.path.get_ident() else {
            return;
        };
        if !same_name(&ident.to_string(), self.from) {
            return;
        }
        if let Some(segment) = path.path.segments.first_mut() {
            segment.ident = ident_from_param_name(self.to);
        }
    }
}

fn ident_from_param_name(name: &str) -> syn::Ident {
    let span = proc_macro2::Span::call_site();
    if let Some(bare) = name.strip_prefix("r#") {
        syn::Ident::new_raw(bare, span)
    } else {
        syn::Ident::new(name, span)
    }
}

fn ensure_no_pat_attrs(pat: &Pat) -> Result<(), FrontendError> {
    let attrs = match pat {
        Pat::Const(inner) => &inner.attrs,
        Pat::Ident(inner) => &inner.attrs,
        Pat::Lit(inner) => &inner.attrs,
        Pat::Macro(inner) => &inner.attrs,
        Pat::Or(inner) => &inner.attrs,
        Pat::Paren(inner) => &inner.attrs,
        Pat::Path(inner) => &inner.attrs,
        Pat::Range(inner) => &inner.attrs,
        Pat::Reference(inner) => &inner.attrs,
        Pat::Rest(inner) => &inner.attrs,
        Pat::Slice(inner) => &inner.attrs,
        Pat::Struct(inner) => &inner.attrs,
        Pat::Tuple(inner) => &inner.attrs,
        Pat::TupleStruct(inner) => &inner.attrs,
        Pat::Type(inner) => &inner.attrs,
        Pat::Wild(inner) => &inner.attrs,
        // `Pat` is non-exhaustive. Unknown variants have no attribute
        // list this pass can read; pattern lowering rejects them later.
        _ => return Ok(()),
    };
    if attrs.is_empty() {
        Ok(())
    } else {
        Err(unsupported("attributes on match patterns are unsupported"))
    }
}

fn scrutinee_error() -> FrontendError {
    unsupported(
        "match scrutinee must be a parameter, a remainder of a parameter, or a tuple of those",
    )
}

fn pattern_error() -> FrontendError {
    unsupported("this match pattern cannot be read as a predicate")
}

fn coverage_error() -> FrontendError {
    unsupported(
        "match patterns do not cover the scrutinee; a wildcard, a binding, or a complete match of a finite parameter is required",
    )
}

/// Comparing two slice elements is not a rectangular cell.
const INDEX_PAIR: &str = "comparing two slice elements is not a rectangular cell";

/// A literal slice index is only compared with a literal.
const INDEX_LITERAL: &str = "a slice index is only compared with a literal";

/// A payload binder is only compared with a literal.
const PAYLOAD_LITERAL: &str = "the payload binding is only compared with a literal";

/// Why a tuple field is outside the payload this phase reads.
const PAYLOAD_FIELD: &str = "a tuple payload must be an integer, bool, char, &str, or String";

/// Why a struct-payload field is outside the vocabulary a struct field may use.
const STRUCT_FIELD: &str =
    "a struct payload field must be an integer, bool, char, &str, String, or a unit enum";

fn is_option_int(ty: &Ty) -> bool {
    ty.is_option_int()
}

fn is_dependent_sum(ty: &Ty) -> bool {
    is_option_int(ty) || matches!(ty, Ty::Result { .. })
}

fn sum_tags(ty: &Ty) -> &'static [TagKind] {
    if matches!(ty, Ty::Result { .. }) {
        &[TagKind::Ok, TagKind::Err]
    } else {
        &[TagKind::None, TagKind::Some]
    }
}

/// A tag is covered by a pure [`Expr::Tag`] (or an `||` of those), by `true`, or by that predicate conjoined with `true`.
fn split_sum<T>(
    mut arms: Vec<(ArmTest, T)>,
    index: usize,
    ty: &Ty,
) -> Result<(Vec<(Expr, T)>, T), FrontendError> {
    let tags = sum_tags(ty);
    let covered = tags.iter().all(|tag| {
        arms.iter()
            .any(|(test, _)| arm_covers_tag(test, index, *tag))
    });
    if !covered {
        return Err(coverage_error());
    }
    let Some((last, fallback)) = arms.pop() else {
        return Err(coverage_error());
    };
    if !matches!(last, ArmTest::When(_)) {
        return Err(coverage_error());
    }
    let mut checked = Vec::with_capacity(arms.len());
    for (test, body) in arms {
        let ArmTest::When(predicate) = test else {
            return Err(coverage_error());
        };
        checked.push((predicate, body));
    }
    Ok((checked, fallback))
}

fn arm_covers_tag(test: &ArmTest, index: usize, tag: TagKind) -> bool {
    match test {
        ArmTest::Irrefutable => true,
        ArmTest::When(expr) => expr_covers_tag(expr, index, tag),
    }
}

fn expr_covers_tag(expr: &Expr, index: usize, tag: TagKind) -> bool {
    match expr {
        Expr::Lit(true) => true,
        Expr::Tag { param, kind } => *param == index && *kind == tag,
        Expr::Or(left, right) => {
            expr_covers_tag(left, index, tag) || expr_covers_tag(right, index, tag)
        }
        Expr::And(left, right) => match (left.as_ref(), right.as_ref()) {
            (other, Expr::Lit(true)) | (Expr::Lit(true), other) => {
                expr_covers_tag(other, index, tag)
            }
            _ => false,
        },
        _ => false,
    }
}

/// A name bound to one payload of an `Option<integer>`, a `Result`, or an enum field.
#[derive(Clone)]
struct PayloadBind {
    param: usize,
    name: String,
    side: PayloadSide,
    ty: Ty,
}

fn payload_binds(pat: &Pat, places: &[Place], ctx: &MatchCtx<'_>) -> Vec<PayloadBind> {
    if let Some(bind) = payload_bind(pat, places, ctx) {
        return vec![bind];
    }
    enum_payload_binds(pat, places, ctx).unwrap_or_default()
}

/// One binder per named field of an enum tuple pattern.
fn enum_payload_binds(pat: &Pat, places: &[Place], ctx: &MatchCtx<'_>) -> Option<Vec<PayloadBind>> {
    let place = places.first().filter(|_| places.len() == 1)?;
    let Place::Param(index) = place else {
        return None;
    };
    let Ty::Enum { name, variants } = ctx.signature.param_types().get(*index)? else {
        return None;
    };
    let Pat::TupleStruct(tuple) = peel_pat(pat) else {
        return None;
    };
    if tuple.qself.is_some() {
        return None;
    }
    let (ordinal, variant) = enum_variant_of(&tuple.path, name, variants)?;
    if variant.payload.is_empty() || tuple.elems.len() != variant.payload.len() {
        return None;
    }
    let side_index = u8::try_from(ordinal).ok()?;
    let mut binds = Vec::new();
    for (field, (element, payload_ty)) in tuple.elems.iter().zip(&variant.payload).enumerate() {
        let field_index = u8::try_from(field).ok()?;
        let side = PayloadSide::enum_field(side_index, field_index);
        if let Some(binder) = payload_binder_name(element, payload_ty) {
            binds.push(PayloadBind {
                param: *index,
                name: binder,
                side,
                ty: payload_ty.clone(),
            });
            continue;
        }
        if let Some(nested) = nested_enum_binds(element, payload_ty, *index, side) {
            binds.extend(nested);
        }
    }
    Some(binds)
}

/// Binders inside `Ev::One(Tok::Num(n))`. The outer pattern is not itself a binder.
fn nested_enum_binds(
    pat: &Pat,
    payload: &Ty,
    param: usize,
    outer: PayloadSide,
) -> Option<Vec<PayloadBind>> {
    let Ty::Enum { name, variants } = payload else {
        return None;
    };
    let Pat::TupleStruct(tuple) = peel_pat(pat) else {
        return None;
    };
    if tuple.qself.is_some() {
        return None;
    }
    let (ordinal, variant) = enum_variant_of(&tuple.path, name, variants)?;
    if variant.payload.is_empty() || tuple.elems.len() != variant.payload.len() {
        return None;
    }
    let inner_variant = u8::try_from(ordinal).ok()?;
    let mut binds = Vec::new();
    for (field, (element, inner_ty)) in tuple.elems.iter().zip(&variant.payload).enumerate() {
        let Some(binder) = payload_binder_name(element, inner_ty) else {
            continue;
        };
        let field_index = u8::try_from(field).ok()?;
        binds.push(PayloadBind {
            param,
            name: binder,
            side: outer.with_nest(PayloadNest::Enum {
                variant: inner_variant,
                field: field_index,
            }),
            ty: inner_ty.clone(),
        });
    }
    Some(binds)
}

fn payload_bind(pat: &Pat, places: &[Place], ctx: &MatchCtx<'_>) -> Option<PayloadBind> {
    let place = places.first().filter(|_| places.len() == 1)?;
    let Place::Param(index) = place else {
        return None;
    };
    let ty = ctx.signature.param_types().get(*index)?;
    let Pat::TupleStruct(tuple) = peel_pat(pat) else {
        return None;
    };
    let (side, payload, inner) = payload_constructor(tuple, ty)?;
    let name = payload_binder_name(inner, payload)?;
    Some(PayloadBind {
        param: *index,
        name,
        side,
        ty: payload.clone(),
    })
}

fn payload_constructor<'a>(
    pat: &'a syn::PatTupleStruct,
    ty: &'a Ty,
) -> Option<(PayloadSide, &'a Ty, &'a Pat)> {
    if pat.qself.is_some() || pat.elems.len() != 1 {
        return None;
    }
    let inner = pat.elems.first()?;
    match ty {
        Ty::Option(payload) if payload.is_int() && is_some_path(&pat.path) => {
            Some((PayloadSide::Some, payload.as_ref(), inner))
        }
        Ty::Option(mid) if ty.is_nested_option_int() && is_some_path(&pat.path) => {
            let Pat::TupleStruct(inner_some) = peel_pat(inner) else {
                return None;
            };
            if !is_some_path(&inner_some.path) || inner_some.elems.len() != 1 {
                return None;
            }
            let Ty::Option(payload) = mid.as_ref() else {
                return None;
            };
            let binder = inner_some.elems.first()?;
            Some((PayloadSide::Some, payload.as_ref(), binder))
        }
        Ty::Result { ok, .. } if constructor_path(&pat.path, "Ok", "Result") => {
            Some((PayloadSide::Ok, ok.as_ref(), inner))
        }
        Ty::Result { err, .. } if constructor_path(&pat.path, "Err", "Result") => {
            Some((PayloadSide::Err, err.as_ref(), inner))
        }
        Ty::Enum { name, variants } => {
            let (ordinal, variant) = enum_variant_of(&pat.path, name, variants)?;
            // Multi-field patterns bind through `enum_payload_binds`.
            if variant.payload.len() != 1 {
                return None;
            }
            let payload = variant.payload.first()?;
            let side = PayloadSide::enum_field(u8::try_from(ordinal).ok()?, 0);
            Some((side, payload, inner))
        }
        Ty::Bool
        | Ty::Option(_)
        | Ty::Int { .. }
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

fn constructor_path(path: &syn::Path, name: &str, qualifier_name: &str) -> bool {
    if path
        .segments
        .iter()
        .any(|segment| !matches!(segment.arguments, syn::PathArguments::None))
    {
        return false;
    }
    let segments: Vec<_> = path.segments.iter().collect();
    match segments.as_slice() {
        [segment] => segment.ident == name,
        [qualifier, segment] => qualifier.ident == qualifier_name && segment.ident == name,
        _ => false,
    }
}

fn payload_binder_name(pat: &Pat, payload: &Ty) -> Option<String> {
    match peel_pat(pat) {
        Pat::Paren(paren) => payload_binder_name(&paren.pat, payload),
        Pat::Ident(ident)
            if ident.by_ref.is_none() && ident.mutability.is_none() && ident.subpat.is_none() =>
        {
            let name = ident.ident.to_string();
            if payload_variant(payload, &name).is_some() {
                None
            } else {
                Some(name)
            }
        }
        _ => None,
    }
}

fn payload_variant(payload: &Ty, name: &str) -> Option<Value> {
    let Ty::Enum {
        name: enum_name,
        variants,
    } = payload
    else {
        return None;
    };
    variants
        .iter()
        .any(|variant| variant.is_unit() && same_name(&variant.name, name))
        .then(|| Value::Variant(format!("{enum_name}::{name}")))
}

fn payload_pattern(
    pat: &Pat,
    index: usize,
    side: PayloadSide,
    payload: &Ty,
) -> Result<ArmTest, FrontendError> {
    match peel_pat(pat) {
        Pat::Wild(_) => Ok(tag_test(index, side)),
        Pat::Paren(paren) => payload_pattern(&paren.pat, index, side, payload),
        Pat::Ident(ident) => {
            if ident.by_ref.is_some() || ident.mutability.is_some() {
                return Err(pattern_error());
            }
            if let Some((_, sub)) = &ident.subpat {
                return payload_pattern(sub, index, side, payload);
            }
            if let Some(value) = payload_variant(payload, &ident.ident.to_string()) {
                return Ok(ArmTest::When(Expr::PayloadIs {
                    param: index,
                    side,
                    value,
                }));
            }
            Ok(tag_test(index, side))
        }
        Pat::Lit(lit) => payload_lit_pattern(lit, index, side, payload),
        Pat::Path(path) => {
            let Some(value) = enum_from_path(&path.path, payload) else {
                return Err(unsupported(PAYLOAD_LITERAL));
            };
            Ok(ArmTest::When(Expr::PayloadIs {
                param: index,
                side,
                value,
            }))
        }
        Pat::Tuple(tuple) if tuple.elems.is_empty() && matches!(payload, Ty::Unit) => {
            Ok(tag_test(index, side))
        }
        Pat::Or(or_pattern) => {
            let mut tests = Vec::new();
            for case in &or_pattern.cases {
                tests.push(payload_pattern(case, index, side, payload)?);
            }
            disjoin(tests)
        }
        _ => Err(unsupported(PAYLOAD_LITERAL)),
    }
}

fn payload_lit_pattern(
    lit: &syn::ExprLit,
    index: usize,
    side: PayloadSide,
    payload: &Ty,
) -> Result<ArmTest, FrontendError> {
    let expr = if payload.is_int() {
        let Some(value) = lit_int(&lit.lit, payload) else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        Expr::PayloadEq {
            param: index,
            side,
            value,
        }
    } else if payload.is_bool() {
        let Lit::Bool(value) = &lit.lit else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        Expr::PayloadIs {
            param: index,
            side,
            value: Value::Bool(value.value()),
        }
    } else if payload.is_char() {
        let Lit::Char(value) = &lit.lit else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        Expr::PayloadEq {
            param: index,
            side,
            value: crate::ir::code_point(value.value()),
        }
    } else if payload.is_str_carrier() {
        let Lit::Str(value) = &lit.lit else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        Expr::PayloadIs {
            param: index,
            side,
            value: Value::Str(value.value()),
        }
    } else {
        return Err(unsupported(PAYLOAD_LITERAL));
    };
    Ok(ArmTest::When(expr))
}

fn tag_test(index: usize, side: PayloadSide) -> ArmTest {
    ArmTest::When(Expr::Tag {
        param: index,
        kind: tag_kind(side),
    })
}

fn tag_kind(side: PayloadSide) -> TagKind {
    match side {
        PayloadSide::Some => TagKind::Some,
        PayloadSide::Ok => TagKind::Ok,
        PayloadSide::Err => TagKind::Err,
        PayloadSide::Enum { variant, field, .. } => {
            panic!(
                "variant {variant} field {field} is an enum payload, not an Option or Result tag"
            )
        }
    }
}

fn path_is_none(path: &syn::Path) -> bool {
    if path
        .segments
        .iter()
        .any(|segment| !matches!(segment.arguments, syn::PathArguments::None))
    {
        return false;
    }
    if path.is_ident("None") {
        return true;
    }
    let segments: Vec<_> = path.segments.iter().collect();
    matches!(
        segments.as_slice(),
        [qualifier, variant] if qualifier.ident == "Option" && variant.ident == "None"
    )
}

fn parse_arm_bool(
    body: &RustExpr,
    ctx: &MatchCtx<'_>,
    binds: &[PayloadBind],
) -> Result<Expr, FrontendError> {
    if binds.is_empty() {
        parse_condition(body, ctx.signature, ctx.allow_ordering)
    } else {
        parse_payloads_expr(body, binds, ctx)
    }
}

fn parse_matches_macro(
    mac: &syn::ExprMacro,
    signature: &Signature,
    allow_ordering: bool,
) -> Result<Expr, FrontendError> {
    let Some(segment) = mac.mac.path.segments.last() else {
        return Err(condition_error());
    };
    if segment.ident == "panic"
        || segment.ident == "todo"
        || segment.ident == "unimplemented"
        || segment.ident == "unreachable"
    {
        return Err(unsupported(
            "a Boolean body has no panics result, so this panic was not split into a cell",
        ));
    }
    if segment.ident != "matches" {
        return Err(condition_error());
    }
    let parsed = syn::parse2::<MatchesArgs>(mac.mac.tokens.clone())
        .map_err(|error| unsupported(format!("matches! could not be read: {error}")))?;
    let ctx = MatchCtx {
        signature,
        allow_ordering,
    };
    let places = match_places(&parsed.scrutinee, &ctx)?;
    let pattern = pattern_test(&parsed.pat, &places, &ctx)?;
    let binds = payload_binds(&parsed.pat, &places, &ctx);
    let test = match &parsed.guard {
        None => pattern,
        Some(guard) => {
            let guard = if binds.is_empty() {
                let binding = whole_binding(&parsed.pat, &places, &ctx);
                guard_predicate(guard, binding.as_deref(), &places, &ctx)?
            } else {
                parse_payloads_expr(guard, &binds, &ctx)?
            };
            match pattern {
                ArmTest::Irrefutable => ArmTest::When(guard),
                ArmTest::When(predicate) => {
                    ArmTest::When(Expr::And(Box::new(predicate), Box::new(guard)))
                }
            }
        }
    };
    match test {
        ArmTest::Irrefutable => Ok(Expr::Lit(true)),
        ArmTest::When(predicate) => Ok(predicate),
    }
}

struct MatchesArgs {
    scrutinee: RustExpr,
    pat: Pat,
    guard: Option<RustExpr>,
}

impl syn::parse::Parse for MatchesArgs {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let scrutinee = input.parse()?;
        let _: Token![,] = input.parse()?;
        let pat = Pat::parse_multi(input)?;
        let guard = if input.peek(Token![if]) {
            let _: Token![if] = input.parse()?;
            Some(input.parse()?)
        } else {
            None
        };
        if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        }
        if !input.is_empty() {
            return Err(input.error("unexpected tokens after matches!"));
        }
        Ok(Self {
            scrutinee,
            pat,
            guard,
        })
    }
}

fn parse_payloads_expr(
    expr: &RustExpr,
    binds: &[PayloadBind],
    ctx: &MatchCtx<'_>,
) -> Result<Expr, FrontendError> {
    if !binds.iter().any(|bind| mentions_binder(expr, &bind.name)) {
        return parse_condition(expr, ctx.signature, ctx.allow_ordering);
    }
    match strip_expr(expr) {
        RustExpr::Paren(paren) if paren.attrs.is_empty() => {
            parse_payloads_expr(&paren.expr, binds, ctx)
        }
        RustExpr::Group(group) if group.attrs.is_empty() => {
            parse_payloads_expr(&group.expr, binds, ctx)
        }
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Not(_)) => Ok(
            Expr::Not(Box::new(parse_payloads_expr(&unary.expr, binds, ctx)?)),
        ),
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Deref(_)) => {
            parse_payloads_expr(&unary.expr, binds, ctx)
        }
        RustExpr::Binary(binary) if binary.attrs.is_empty() => match &binary.op {
            BinOp::And(_) => Ok(Expr::And(
                Box::new(parse_payloads_expr(&binary.left, binds, ctx)?),
                Box::new(parse_payloads_expr(&binary.right, binds, ctx)?),
            )),
            BinOp::Or(_) => Ok(Expr::Or(
                Box::new(parse_payloads_expr(&binary.left, binds, ctx)?),
                Box::new(parse_payloads_expr(&binary.right, binds, ctx)?),
            )),
            BinOp::Eq(_) => payloads_equality(&binary.left, &binary.right, binds, false),
            BinOp::Ne(_) => payloads_equality(&binary.left, &binary.right, binds, true),
            BinOp::Gt(_) => payload_order(&binary.left, &binary.right, binds, CmpOp::Gt),
            BinOp::Ge(_) => payload_order(&binary.left, &binary.right, binds, CmpOp::Ge),
            BinOp::Lt(_) => payload_order(&binary.left, &binary.right, binds, CmpOp::Lt),
            BinOp::Le(_) => payload_order(&binary.left, &binary.right, binds, CmpOp::Le),
            _ => Err(unsupported(PAYLOAD_LITERAL)),
        },
        RustExpr::Path(_) => {
            let Some(bind) = binds
                .iter()
                .find(|bind| binder_path(expr, &bind.name) && bind.ty.is_bool())
            else {
                return Err(unsupported(PAYLOAD_LITERAL));
            };
            Ok(Expr::PayloadIs {
                param: bind.param,
                side: bind.side,
                value: Value::Bool(true),
            })
        }
        RustExpr::Block(block) if block.attrs.is_empty() && block.label.is_none() => {
            parse_payloads_expr(block_tail(&block.block)?, binds, ctx)
        }
        _ => Err(unsupported(PAYLOAD_LITERAL)),
    }
}

fn payloads_equality(
    left: &RustExpr,
    right: &RustExpr,
    binds: &[PayloadBind],
    negate: bool,
) -> Result<Expr, FrontendError> {
    let left_bind = projected_bind(left, binds);
    let right_bind = projected_bind(right, binds);
    match (left_bind.as_ref(), right_bind.as_ref()) {
        (Some(left_bind), Some(right_bind)) => {
            if left_bind.param != right_bind.param {
                return Err(unsupported(PAYLOAD_LITERAL));
            }
            let (left_side, right_side) = if left_bind.side <= right_bind.side {
                (left_bind.side, right_bind.side)
            } else {
                (right_bind.side, left_bind.side)
            };
            Ok(Expr::PayloadSame {
                param: left_bind.param,
                left: left_side,
                right: right_side,
                negate,
            })
        }
        (Some(bind), None) => {
            let predicate = payload_eq_literal(right, bind)?;
            Ok(if negate {
                Expr::Not(Box::new(predicate))
            } else {
                predicate
            })
        }
        (None, Some(bind)) => {
            let predicate = payload_eq_literal(left, bind)?;
            Ok(if negate {
                Expr::Not(Box::new(predicate))
            } else {
                predicate
            })
        }
        (None, None) => Err(unsupported(PAYLOAD_LITERAL)),
    }
}

fn mentions_binder(expr: &RustExpr, binder: &str) -> bool {
    struct Find<'a> {
        binder: &'a str,
        found: bool,
    }
    impl<'ast> Visit<'ast> for Find<'_> {
        fn visit_expr(&mut self, expr: &'ast RustExpr) {
            if self.found {
                return;
            }
            if binder_path(expr, self.binder) {
                self.found = true;
                return;
            }
            syn::visit::visit_expr(self, expr);
        }
    }
    let mut find = Find {
        binder,
        found: false,
    };
    find.visit_expr(expr);
    find.found
}

fn binder_path(expr: &RustExpr, binder: &str) -> bool {
    match strip_expr(expr) {
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Deref(_)) => {
            binder_path(&unary.expr, binder)
        }
        RustExpr::Reference(reference) if reference.attrs.is_empty() => {
            binder_path(&reference.expr, binder)
        }
        RustExpr::Path(path) => {
            path.attrs.is_empty()
                && path.qself.is_none()
                && path
                    .path
                    .get_ident()
                    .is_some_and(|ident| same_name(&ident.to_string(), binder))
        }
        _ => false,
    }
}

fn payload_order(
    left: &RustExpr,
    right: &RustExpr,
    binds: &[PayloadBind],
    op: CmpOp,
) -> Result<Expr, FrontendError> {
    let left_bind = projected_bind(left, binds);
    let right_bind = projected_bind(right, binds);
    let (bind, literal, op) = match (left_bind, right_bind) {
        (Some(bind), None) => (bind, right, op),
        (None, Some(bind)) => (bind, left, op.flipped()),
        (Some(_), Some(_)) | (None, None) => return Err(unsupported(PAYLOAD_LITERAL)),
    };
    if bind.ty.is_char() {
        let Some(ch) = char_literal(literal) else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        return Ok(Expr::PayloadCmp {
            param: bind.param,
            side: bind.side,
            op,
            value: crate::ir::code_point(ch),
        });
    }
    if !bind.ty.is_int() {
        return Err(unsupported(PAYLOAD_LITERAL));
    }
    let Some(value) = int_literal(literal, &bind.ty) else {
        return Err(unsupported(PAYLOAD_LITERAL));
    };
    Ok(Expr::PayloadCmp {
        param: bind.param,
        side: bind.side,
        op,
        value,
    })
}

/// The binder this expression names, stepped into a struct field when it reads one.
fn projected_bind(expr: &RustExpr, binds: &[PayloadBind]) -> Option<PayloadBind> {
    binds.iter().find_map(|bind| project_one(expr, bind))
}

fn project_one(expr: &RustExpr, bind: &PayloadBind) -> Option<PayloadBind> {
    match strip_expr(expr) {
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Deref(_)) => {
            project_one(&unary.expr, bind)
        }
        RustExpr::Reference(reference) if reference.attrs.is_empty() => {
            project_one(&reference.expr, bind)
        }
        RustExpr::Path(_) if binder_path(expr, &bind.name) => Some(bind.clone()),
        RustExpr::Field(field) if field.attrs.is_empty() => project_field(field, bind),
        _ => None,
    }
}

fn project_field(field: &syn::ExprField, bind: &PayloadBind) -> Option<PayloadBind> {
    let Ty::Record { fields, .. } = &bind.ty else {
        return None;
    };
    if !binder_path(&field.base, &bind.name) {
        return None;
    }
    let syn::Member::Named(member) = &field.member else {
        return None;
    };
    let name = member.to_string();
    let index = fields
        .iter()
        .position(|(field_name, _)| same_name(field_name, &name))?;
    let (_, ty) = fields.get(index)?;
    let nest = PayloadNest::Struct(u8::try_from(index).ok()?);
    Some(PayloadBind {
        param: bind.param,
        name: bind.name.clone(),
        side: bind.side.with_nest(nest),
        ty: ty.clone(),
    })
}

fn payload_eq_literal(literal: &RustExpr, bind: &PayloadBind) -> Result<Expr, FrontendError> {
    if matches!(bind.ty, Ty::Unit) {
        if unit_literal(literal) {
            return Ok(Expr::Tag {
                param: bind.param,
                kind: tag_kind(bind.side),
            });
        }
        return Err(unsupported(PAYLOAD_LITERAL));
    }
    if bind.ty.is_int() {
        let Some(value) = int_literal(literal, &bind.ty) else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        return Ok(Expr::PayloadEq {
            param: bind.param,
            side: bind.side,
            value,
        });
    }
    if bind.ty.is_char() {
        let Some(ch) = char_literal(literal) else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        return Ok(Expr::PayloadEq {
            param: bind.param,
            side: bind.side,
            value: crate::ir::code_point(ch),
        });
    }
    if bind.ty.is_str_carrier() {
        let Some(text) = string_payload_literal(literal) else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        return Ok(Expr::PayloadIs {
            param: bind.param,
            side: bind.side,
            value: Value::Str(text),
        });
    }
    let Some(value) = literal_value(literal, &bind.ty, true) else {
        return Err(unsupported(PAYLOAD_LITERAL));
    };
    Ok(Expr::PayloadIs {
        param: bind.param,
        side: bind.side,
        value,
    })
}

fn parse_tag_method(
    call: &syn::ExprMethodCall,
    signature: &Signature,
) -> Result<Option<Expr>, FrontendError> {
    if call.turbofish.is_some() || !call.args.is_empty() {
        return Ok(None);
    }
    let name = call.method.to_string();
    if !matches!(name.as_str(), "is_some" | "is_none" | "is_ok" | "is_err") {
        return Ok(None);
    }
    let Some(index) = parameter_index(&call.receiver, signature) else {
        return Ok(None);
    };
    let Some(ty) = signature.param_types().get(index) else {
        return Ok(None);
    };
    if !(ty.is_option_bool() || is_option_int(ty) || matches!(ty, Ty::Result { .. })) {
        return Ok(None);
    }
    let expr = match (name.as_str(), ty) {
        ("is_none", ty) if ty.is_option_bool() => Expr::Is(index, Value::Option(None)),
        ("is_some", ty) if ty.is_option_bool() => Expr::Or(
            Box::new(Expr::Is(index, Value::Option(Some(false)))),
            Box::new(Expr::Is(index, Value::Option(Some(true)))),
        ),
        ("is_none", ty) if is_option_int(ty) => Expr::Tag {
            param: index,
            kind: TagKind::None,
        },
        ("is_some", ty) if is_option_int(ty) => Expr::Tag {
            param: index,
            kind: TagKind::Some,
        },
        ("is_ok", Ty::Result { .. }) => Expr::Tag {
            param: index,
            kind: TagKind::Ok,
        },
        ("is_err", Ty::Result { .. }) => Expr::Tag {
            param: index,
            kind: TagKind::Err,
        },
        _ => {
            return Err(unsupported(format!(
                "method `{name}` is not a supported observation"
            )));
        }
    };
    Ok(Some(expr))
}

#[derive(Clone, Copy)]
struct SliceIndex {
    param: usize,
    index: Option<u32>,
}

fn slice_index_of(expr: &RustExpr, signature: &Signature) -> Option<SliceIndex> {
    let RustExpr::Index(index) = strip_expr(expr) else {
        return None;
    };
    if !index.attrs.is_empty() {
        return None;
    }
    let param = slice_param(&index.expr, signature)?;
    Some(SliceIndex {
        param,
        index: literal_index(&index.index),
    })
}

fn parse_index_order(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    op: CmpOp,
) -> Result<Option<Expr>, FrontendError> {
    match (
        slice_index_of(left, signature),
        slice_index_of(right, signature),
    ) {
        (None, None) => Ok(None),
        (Some(_), Some(_)) => Err(unsupported(INDEX_PAIR)),
        (Some(index), None) => Ok(Some(index_order(index, right, op, signature)?)),
        (None, Some(index)) => Ok(Some(index_order(index, left, op.flipped(), signature)?)),
    }
}

fn index_order(
    index: SliceIndex,
    literal: &RustExpr,
    op: CmpOp,
    signature: &Signature,
) -> Result<Expr, FrontendError> {
    let Some(position) = index.index else {
        return Err(unsupported(POSITION_LIMIT));
    };
    let Some(Ty::Slice { elem, .. }) = signature.param_types().get(index.param) else {
        return Err(unsupported(INDEX_LITERAL));
    };
    if !elem.is_int() {
        return Err(unsupported(INDEX_LITERAL));
    }
    let Some(value) = int_literal(literal, elem) else {
        return Err(unsupported(INDEX_LITERAL));
    };
    Ok(Expr::IndexCmp {
        param: index.param,
        index: position,
        op,
        value,
    })
}

fn parse_index_eq(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Option<Expr>, FrontendError> {
    let expr = match (
        slice_index_of(left, signature),
        slice_index_of(right, signature),
    ) {
        (None, None) => return Ok(None),
        (Some(_), Some(_)) => return Err(unsupported(INDEX_PAIR)),
        (Some(index), None) => index_eq(index, right, signature)?,
        (None, Some(index)) => index_eq(index, left, signature)?,
    };
    Ok(Some(if negate {
        Expr::Not(Box::new(expr))
    } else {
        expr
    }))
}

fn index_eq(
    index: SliceIndex,
    literal: &RustExpr,
    signature: &Signature,
) -> Result<Expr, FrontendError> {
    let Some(position) = index.index else {
        return Err(unsupported(POSITION_LIMIT));
    };
    let Some(Ty::Slice { elem, .. }) = signature.param_types().get(index.param) else {
        return Err(unsupported(INDEX_LITERAL));
    };
    let value = if elem.is_int() {
        let Some(number) = int_literal(literal, elem) else {
            return Err(unsupported(INDEX_LITERAL));
        };
        Value::Int(number)
    } else if elem.is_bool() {
        let Ok(bit) = bool_literal(literal) else {
            return Err(unsupported(INDEX_LITERAL));
        };
        Value::Bool(bit)
    } else {
        return Err(unsupported(INDEX_LITERAL));
    };
    Ok(Expr::IndexEq {
        param: index.param,
        index: position,
        value,
    })
}

fn parse_sum_equality(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Option<Expr>, FrontendError> {
    let (index, ty, literal) = match (sum_param(left, signature), sum_param(right, signature)) {
        (None, None) => return Ok(None),
        (Some(_), Some(_)) => {
            return Err(unsupported(
                "comparisons between parameters are unsupported",
            ));
        }
        (Some((index, ty)), None) => (index, ty, right),
        (None, Some((index, ty))) => (index, ty, left),
    };
    let predicate = sum_comparison(index, ty, literal)?;
    Ok(Some(if negate {
        Expr::Not(Box::new(predicate))
    } else {
        predicate
    }))
}

fn sum_param<'a>(expr: &RustExpr, signature: &'a Signature) -> Option<(usize, &'a Ty)> {
    let index = parameter_index(expr, signature)?;
    let ty = signature.param_types().get(index)?;
    is_dependent_sum(ty).then_some((index, ty))
}

fn sum_comparison(param: usize, ty: &Ty, literal: &RustExpr) -> Result<Expr, FrontendError> {
    match ty {
        Ty::Option(inner) if inner.is_int() => option_int_comparison(param, inner, literal),
        Ty::Result { ok, err } => result_comparison(param, ok, err, literal),
        _ => Err(unsupported(PAYLOAD_LITERAL)),
    }
}

fn option_int_comparison(param: usize, inner: &Ty, expr: &RustExpr) -> Result<Expr, FrontendError> {
    let expr = strip_expr(expr);
    if let RustExpr::Path(path) = expr
        && path.attrs.is_empty()
        && path.qself.is_none()
        && path_is_none(&path.path)
    {
        return Ok(Expr::Tag {
            param,
            kind: TagKind::None,
        });
    }
    if let RustExpr::Call(call) = expr
        && call.attrs.is_empty()
        && call_named(call.func.as_ref(), "Some")
    {
        let Some(argument) = call.args.first().filter(|_| call.args.len() == 1) else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        return payload_literal_expr(param, PayloadSide::Some, inner, argument);
    }
    Err(unsupported(PAYLOAD_LITERAL))
}

fn result_comparison(
    param: usize,
    ok: &Ty,
    err: &Ty,
    expr: &RustExpr,
) -> Result<Expr, FrontendError> {
    let RustExpr::Call(call) = strip_expr(expr) else {
        return Err(unsupported(PAYLOAD_LITERAL));
    };
    if !call.attrs.is_empty() {
        return Err(unsupported(PAYLOAD_LITERAL));
    }
    let (side, payload) = if call_named(call.func.as_ref(), "Ok") {
        (PayloadSide::Ok, ok)
    } else if call_named(call.func.as_ref(), "Err") {
        (PayloadSide::Err, err)
    } else {
        return Err(unsupported(PAYLOAD_LITERAL));
    };
    let Some(argument) = call.args.first().filter(|_| call.args.len() == 1) else {
        return Err(unsupported(PAYLOAD_LITERAL));
    };
    payload_literal_expr(param, side, payload, argument)
}

fn payload_literal_expr(
    param: usize,
    side: PayloadSide,
    payload: &Ty,
    argument: &RustExpr,
) -> Result<Expr, FrontendError> {
    if matches!(payload, Ty::Unit) {
        if unit_literal(argument) {
            return Ok(Expr::Tag {
                param,
                kind: tag_kind(side),
            });
        }
        return Err(unsupported(PAYLOAD_LITERAL));
    }
    if payload.is_int() {
        let Some(value) = int_literal(argument, payload) else {
            return Err(unsupported(PAYLOAD_LITERAL));
        };
        return Ok(Expr::PayloadEq { param, side, value });
    }
    let Some(value) = literal_value(argument, payload, true) else {
        return Err(unsupported(PAYLOAD_LITERAL));
    };
    Ok(Expr::PayloadIs { param, side, value })
}

fn call_named(func: &RustExpr, name: &str) -> bool {
    let RustExpr::Path(path) = func else {
        return false;
    };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return false;
    }
    let segments: Vec<_> = path.path.segments.iter().collect();
    match segments.as_slice() {
        [segment] => segment.ident == name,
        [qualifier, segment]
            if (qualifier.ident == "Option" || qualifier.ident == "Result")
                && segment.ident == name =>
        {
            true
        }
        _ => false,
    }
}

fn option_int_literal(expr: &RustExpr, inner: &Ty) -> Option<Value> {
    match strip_expr(expr) {
        RustExpr::Path(path)
            if path.attrs.is_empty() && path.qself.is_none() && path_is_none(&path.path) =>
        {
            Some(Value::OptionInt(None))
        }
        RustExpr::Call(call) if call.attrs.is_empty() && call_named(call.func.as_ref(), "Some") => {
            let argument = call.args.first().filter(|_| call.args.len() == 1)?;
            let value = int_literal(argument, inner)?;
            Some(Value::OptionInt(Some(value)))
        }
        _ => None,
    }
}

fn result_literal(expr: &RustExpr, ok: &Ty, err: &Ty) -> Option<Value> {
    let RustExpr::Call(call) = strip_expr(expr) else {
        return None;
    };
    if !call.attrs.is_empty() || call.args.len() != 1 {
        return None;
    }
    let argument = call.args.first()?;
    if call_named(call.func.as_ref(), "Ok") {
        return input_value(argument, ok).map(|value| Value::Ok(Box::new(value)));
    }
    if call_named(call.func.as_ref(), "Err") {
        return input_value(argument, err).map(|value| Value::Err(Box::new(value)));
    }
    None
}

fn unit_literal(expr: &RustExpr) -> bool {
    matches!(
        strip_expr(expr),
        RustExpr::Tuple(tuple) if tuple.attrs.is_empty() && tuple.elems.is_empty()
    )
}

/// Lowers `==` / `!=`.
fn parse_equality(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Expr, FrontendError> {
    if let Some(expr) = parse_bool_equality(left, right, signature, negate)? {
        return Ok(expr);
    }
    if let Some(expr) = parse_len_eq(left, right, signature, negate)? {
        return Ok(expr);
    }
    if let Some(expr) = parse_observation_equality(left, right, signature, negate)? {
        return Ok(expr);
    }
    if let Some(expr) = parse_index_eq(left, right, signature, negate)? {
        return Ok(expr);
    }
    if let Some(expr) = parse_sum_equality(left, right, signature, negate)? {
        return Ok(expr);
    }
    if let Some(expr) = parse_slice_equality(left, right, signature)? {
        return Ok(expr);
    }
    if let Some(expr) = parse_remainder(left, right, signature, negate)? {
        return Ok(expr);
    }
    if let Some(expr) = parse_method_equality(left, right, signature, negate)? {
        return Ok(expr);
    }
    parse_point_predicate(left, right, signature, negate)
}

/// Lowers `param == true` / `false` (either side, either polarity)
fn parse_bool_equality(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Option<Expr>, FrontendError> {
    for (parameter, other) in [(left, right), (right, left)] {
        let Some(index) = bool_parameter(parameter, signature) else {
            continue;
        };
        if bool_parameter(other, signature).is_some() {
            return Err(unsupported(NON_INTEGER_AXES));
        }
        let Ok(literal) = bool_literal(other) else {
            continue;
        };
        let variable = Expr::Var(index);
        // `== true` and `!= false` keep the parameter; the other two
        // polarities negate it.
        let keep = literal != negate;
        return Ok(Some(if keep {
            variable
        } else {
            Expr::Not(Box::new(variable))
        }));
    }
    Ok(None)
}

fn bool_parameter(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let name = axis_name(expr)?;
    let index = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))?;
    signature
        .param_types()
        .get(index)
        .is_some_and(Ty::is_bool)
        .then_some(index)
}

/// Lowers `(param % k) == c` and `param.rem_euclid(k) == c`.
fn parse_remainder(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Option<Expr>, FrontendError> {
    match (
        remainder_operand(left, signature)?,
        remainder_operand(right, signature)?,
    ) {
        (Some(operand), _) => remainder_predicate(operand, right, signature, negate),
        (None, Some(operand)) => remainder_predicate(operand, left, signature, negate),
        (None, None) => Ok(None),
    }
}

#[derive(Clone, Copy)]
struct RemainderOperand {
    index: usize,
    modulus: i64,
    kind: RemKind,
}

fn remainder_operand(
    expr: &RustExpr,
    signature: &Signature,
) -> Result<Option<RemainderOperand>, FrontendError> {
    match expr {
        RustExpr::Paren(paren) if paren.attrs.is_empty() => {
            remainder_operand(&paren.expr, signature)
        }
        RustExpr::Group(group) if group.attrs.is_empty() => {
            remainder_operand(&group.expr, signature)
        }
        RustExpr::Binary(binary)
            if binary.attrs.is_empty() && matches!(binary.op, BinOp::Rem(_)) =>
        {
            remainder_from_param(&binary.left, &binary.right, signature, RemKind::Trunc)
        }
        RustExpr::MethodCall(call)
            if call.attrs.is_empty() && call.method == "rem_euclid" && call.args.len() == 1 =>
        {
            let Some(modulus_expr) = call.args.first() else {
                return Ok(None);
            };
            remainder_from_param(&call.receiver, modulus_expr, signature, RemKind::Euclid)
        }
        _ => Ok(None),
    }
}

fn remainder_from_param(
    parameter: &RustExpr,
    modulus_expr: &RustExpr,
    signature: &Signature,
    kind: RemKind,
) -> Result<Option<RemainderOperand>, FrontendError> {
    let Some(name) = axis_name(parameter) else {
        return Ok(None);
    };
    let Some(index) = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))
    else {
        return Ok(None);
    };
    let Some(ty) = signature.param_types().get(index) else {
        return Ok(None);
    };
    if !ty.is_int() {
        return Err(unsupported(
            "remainder predicates are supported on integer parameters only",
        ));
    }
    let Some(modulus) = int_literal(modulus_expr, ty) else {
        return Err(unsupported(
            "expected a remainder modulus that is an integer literal",
        ));
    };
    let Ok(modulus) = i64::try_from(modulus) else {
        return Err(unsupported("the remainder modulus does not fit in i64"));
    };
    if modulus <= 0 {
        return Err(unsupported("expected a positive remainder modulus"));
    }
    Ok(Some(RemainderOperand {
        index,
        modulus,
        kind,
    }))
}

fn remainder_predicate(
    operand: RemainderOperand,
    residue_expr: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Option<Expr>, FrontendError> {
    let Some(ty) = signature.param_types().get(operand.index) else {
        return Err(unsupported("remainder parameter is out of range"));
    };
    let Some(residue) = int_literal(residue_expr, ty) else {
        return Err(unsupported(
            "expected a remainder compared against an integer literal",
        ));
    };
    let Ok(residue) = i64::try_from(residue) else {
        return Err(unsupported("the remainder residue does not fit in i64"));
    };
    let predicate = Expr::Rem {
        param: operand.index,
        modulus: operand.modulus,
        residue,
        kind: operand.kind,
    };
    Ok(Some(if negate {
        Expr::Not(Box::new(predicate))
    } else {
        predicate
    }))
}

/// Lowers `param == literal` (or `!=`) for a non-Boolean parameter to a point predicate.
fn parse_point_predicate(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Expr, FrontendError> {
    let relation = if negate { RelOp::Ne } else { RelOp::Eq };
    if let Some(expr) = try_relational(left, right, signature, relation)? {
        return Ok(expr);
    }
    for (parameter, literal) in [(left, right), (right, left)] {
        let Some(name) = axis_name(parameter) else {
            continue;
        };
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
        if !ty.supports_point_predicates() {
            continue;
        }
        let Some(value) = literal_value(literal, ty, true) else {
            if ty.is_float() {
                return Err(unsupported(float_observation_reason(literal, ty)));
            }
            if ty.is_string() {
                return Err(unsupported(STRING_PURITY));
            }
            continue;
        };
        let predicate = Expr::Is(index, value);
        return Ok(if negate {
            Expr::Not(Box::new(predicate))
        } else {
            predicate
        });
    }
    if mentions_float_param(left, signature) || mentions_float_param(right, signature) {
        return Err(unsupported(FLOAT_PURITY));
    }
    Err(unsupported("only && and || are supported binary operators"))
}

/// Reads a test's expected value as a literal of the return type.
fn expected_value(expr: &RustExpr, ty: &Ty) -> Result<Value, FrontendError> {
    match ty {
        Ty::Bool => bool_literal(expr).map(Value::Bool),
        Ty::Option(inner) => option_expected(expr, inner),
        Ty::Result { ok, err } => result_expected(expr, ok, err),
        Ty::Enum { name, .. } => enum_literal(expr, ty).ok_or_else(|| {
            unsupported(format!(
                "expected a variant of enum `{name}` as the expected value"
            ))
        }),
        Ty::Int { .. } => int_literal(expr, ty)
            .map(Value::Int)
            .ok_or_else(|| unsupported("expected an integer literal as the expected value")),
        Ty::Str => string_literal(expr)
            .map(Value::Str)
            .ok_or_else(|| unsupported("expected a string literal as the expected value")),
        Ty::Char => char_literal(expr)
            .map(Value::Char)
            .ok_or_else(|| unsupported("expected a char literal as the expected value")),
        Ty::String => string_expected(expr),
        Ty::Float { width } => float_expected(expr, *width),
        Ty::Record { name, fields, form } => match form {
            RecordForm::Struct => record_expected(expr, name, fields),
            RecordForm::Tuple => tuple_expected(expr, fields),
        },
        Ty::Slice { elem, form } => match form {
            SeqForm::Vec => read_owned_vec(expr, elem)
                .map(Value::Slice)
                .map_err(|_| unsupported("expected a `vec!` literal as the expected value")),
            SeqForm::Slice | SeqForm::RefVec => Err(unsupported(
                "this return type has no literal expected value",
            )),
        },
        Ty::Unit => Err(unsupported(
            "this return type has no literal expected value",
        )),
    }
}

/// `None` or `Some(payload)` as the expected value of an `Option` return.
fn option_expected(expr: &RustExpr, inner: &Ty) -> Result<Value, FrontendError> {
    let expr = strip_expr(expr);
    if let RustExpr::Path(path) = expr
        && path.attrs.is_empty()
        && path.qself.is_none()
        && path_is_none(&path.path)
    {
        return Ok(option_none(inner));
    }
    if let RustExpr::Call(call) = expr
        && call.attrs.is_empty()
        && call_named(call.func.as_ref(), "Some")
    {
        let argument = one_argument(call, "Some")?;
        let payload = expected_value(argument, inner)?;
        return Ok(pack_option(inner, Some(payload)));
    }
    Err(unsupported(
        "expected None or Some(...) as the expected value",
    ))
}

/// `Ok(payload)` or `Err(payload)` as the expected value of a `Result` return.
fn result_expected(expr: &RustExpr, ok: &Ty, err: &Ty) -> Result<Value, FrontendError> {
    let expr = strip_expr(expr);
    let RustExpr::Call(call) = expr else {
        return Err(unsupported(
            "expected Ok(...) or Err(...) as the expected value",
        ));
    };
    if !call.attrs.is_empty() {
        return Err(unsupported(
            "expected Ok(...) or Err(...) as the expected value",
        ));
    }
    let (ctor, payload_ty) = if call_named(call.func.as_ref(), "Ok") {
        (SumCtor::Ok, ok)
    } else if call_named(call.func.as_ref(), "Err") {
        (SumCtor::Err, err)
    } else {
        return Err(unsupported(
            "expected Ok(...) or Err(...) as the expected value",
        ));
    };
    let argument = one_argument(call, ctor.name())?;
    let payload = expected_value(argument, payload_ty)?;
    Ok(ctor.apply(payload_ty, payload))
}

/// A test's expected struct literal.
fn record_expected(
    expr: &RustExpr,
    name: &str,
    fields: &[(String, Ty)],
) -> Result<Value, FrontendError> {
    let expr = strip(expr);
    let RustExpr::Struct(literal) = expr else {
        return Err(unsupported(format!(
            "expected a `{name}` literal as the expected value"
        )));
    };
    let declared: Vec<&str> = fields.iter().map(|(field, _)| field.as_str()).collect();
    let aligned = aligned_struct_fields(literal, name, &declared)?;
    let mut values = Vec::with_capacity(fields.len());
    for ((field_name, field_ty), field_expr) in fields.iter().zip(aligned) {
        values.push((field_name.clone(), expected_value(field_expr, field_ty)?));
    }
    Ok(Value::Record {
        name: name.to_owned(),
        fields: values,
        form: RecordForm::Struct,
    })
}

/// A test's expected tuple.
fn tuple_expected(expr: &RustExpr, fields: &[(String, Ty)]) -> Result<Value, FrontendError> {
    let expr = strip(expr);
    let RustExpr::Tuple(tuple) = expr else {
        return Err(unsupported(
            "expected a tuple literal as the expected value",
        ));
    };
    if !tuple.attrs.is_empty() || tuple.elems.len() != fields.len() {
        return Err(unsupported(
            "expected a tuple literal as the expected value",
        ));
    }
    let mut values = Vec::with_capacity(fields.len());
    for ((field_name, field_ty), element) in fields.iter().zip(&tuple.elems) {
        values.push((field_name.clone(), expected_value(element, field_ty)?));
    }
    Ok(Value::Record {
        name: String::new(),
        fields: values,
        form: RecordForm::Tuple,
    })
}

/// A `String` expectation: a string literal, or `String::from` / `to_string` / `to_owned` of one.
fn string_expected(expr: &RustExpr) -> Result<Value, FrontendError> {
    if let Some(value) = owned_string_literal(expr) {
        return Ok(value);
    }
    if let Some(text) = string_literal(expr) {
        return Ok(Value::Str(text));
    }
    Err(unsupported(
        "expected a string literal, String::from, to_string, or to_owned as the expected value",
    ))
}

/// Lowers `param <op> literal` (or the mirrored form) for an integer parameter to an ordering predicate, on the precondition path.
fn parse_ordering_predicate(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    op: CmpOp,
) -> Result<Expr, FrontendError> {
    for (parameter, literal, op) in [(left, right, op), (right, left, op.flipped())] {
        let Some(name) = axis_name(parameter) else {
            continue;
        };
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
        if ty.is_float() {
            return Err(unsupported(FLOAT_PURITY));
        }
        if ty.is_char() {
            let Some(ch) = char_literal(literal) else {
                continue;
            };
            return Ok(Expr::Cmp(index, op, crate::ir::code_point(ch)));
        }
        let Some(value) = int_literal(literal, ty) else {
            continue;
        };
        return Ok(Expr::Cmp(index, op, value));
    }
    if let Some(expr) = try_relational(left, right, signature, rel_from_cmp(op))? {
        return Ok(expr);
    }
    if mentions_float_param(left, signature) || mentions_float_param(right, signature) {
        return Err(unsupported(FLOAT_PURITY));
    }
    Err(unsupported(
        "expected an integer parameter compared against an integer literal",
    ))
}

/// A sum of integer parameters is an octagon bound, not a difference constraint.
const SUM_ATOM: &str = "a sum of integer parameters is outside difference constraints";

/// bool, char, and string axes are not difference constraints.
const NON_INTEGER_AXES: &str =
    "comparisons between bool, char, or string parameters are outside difference constraints";

fn rel_from_cmp(op: CmpOp) -> RelOp {
    match op {
        CmpOp::Lt => RelOp::Lt,
        CmpOp::Le => RelOp::Le,
        CmpOp::Gt => RelOp::Gt,
        CmpOp::Ge => RelOp::Ge,
    }
}

/// Two integer axes become a relation. A sum, or a pair of bool, char, or string axes, is a distinct limit.
fn try_relational(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    op: RelOp,
) -> Result<Option<Expr>, FrontendError> {
    if param_sum(left, signature) || param_sum(right, signature) {
        return Err(unsupported(SUM_ATOM));
    }
    if let (Some((left_index, _)), Some((right_index, _))) =
        (int_axis(left, signature), int_axis(right, signature))
    {
        return Ok(Some(Expr::Rel(left_index, op, right_index)));
    }
    if non_integer_axis(left, signature) && non_integer_axis(right, signature) {
        return Err(unsupported(NON_INTEGER_AXES));
    }
    Ok(None)
}

/// `+` whose both sides mention an integer parameter, including `a + b + c`.
fn param_sum(expr: &RustExpr, signature: &Signature) -> bool {
    let RustExpr::Binary(binary) = strip_expr(expr) else {
        return false;
    };
    if !binary.attrs.is_empty() || !matches!(binary.op, BinOp::Add(_)) {
        return false;
    }
    mentions_int_axis(&binary.left, signature) && mentions_int_axis(&binary.right, signature)
}

fn mentions_int_axis(expr: &RustExpr, signature: &Signature) -> bool {
    if int_axis(expr, signature).is_some() {
        return true;
    }
    let RustExpr::Binary(binary) = strip_expr(expr) else {
        return false;
    };
    binary.attrs.is_empty()
        && matches!(binary.op, BinOp::Add(_))
        && (mentions_int_axis(&binary.left, signature)
            || mentions_int_axis(&binary.right, signature))
}

fn non_integer_axis(expr: &RustExpr, signature: &Signature) -> bool {
    let Some(index) = parameter_index(expr, signature) else {
        return false;
    };
    signature
        .param_types()
        .get(index)
        .is_some_and(|ty| ty.is_bool() || ty.is_char() || ty.is_string() || matches!(ty, Ty::Str))
}

/// Reads a literal of the given type, in predicate or body position.
fn literal_value(expr: &RustExpr, ty: &Ty, within_domain: bool) -> Option<Value> {
    match ty {
        Ty::Bool => bool_literal(expr).ok().map(Value::Bool),
        Ty::Option(inner) if inner.is_bool() => option_literal(expr),
        Ty::Enum { .. } => enum_literal(expr, ty),
        Ty::Int { domain, .. } => int_literal(expr, ty)
            .filter(|value| !within_domain || domain.contains(*value))
            .map(Value::Int),
        Ty::Str | Ty::String => string_literal(expr).map(Value::Str),
        Ty::Char => char_literal(expr).map(Value::Char),
        Ty::Float { width } => match float_token_status(expr, *width) {
            FloatToken::Point(point) => Some(Value::Float(point)),
            FloatToken::NonFinite | FloatToken::Absent => None,
        },
        Ty::Option(_) if ty.is_flat_option() => flat_option_literal(expr, ty),
        Ty::Option(_) if ty.is_nested_option_int() => nest_int_literal(expr, ty),
        Ty::Record { .. } => record_literal(expr, ty),
        Ty::Slice { .. } | Ty::Option(_) | Ty::Result { .. } | Ty::Unit => None,
    }
}

/// Reads a string literal, including raw strings.
pub(crate) fn string_literal(expr: &RustExpr) -> Option<String> {
    match expr {
        RustExpr::Lit(lit) if lit.attrs.is_empty() => match &lit.lit {
            Lit::Str(value) => Some(value.value()),
            _ => None,
        },
        _ => None,
    }
}

/// Reads an integer constant of the parameter's type.
pub(crate) fn int_literal(expr: &RustExpr, ty: &Ty) -> Option<i128> {
    let Ty::Int { name, .. } = ty else {
        return None;
    };
    let limits = integer_type_bounds(name)?;
    if let RustExpr::Lit(lit) = strip(expr)
        && lit.attrs.is_empty()
        && let Lit::Int(value) = &lit.lit
    {
        let suffix = value.suffix();
        if !suffix.is_empty() && suffix != name {
            return None;
        }
    }
    accept_carrier(const_int(expr)?, limits)
}

/// Keeps `value` when it fits in `i64`, or when `limits` contain it.
fn accept_carrier(value: i128, limits: crate::ir::IntLimits) -> Option<i128> {
    if i64::try_from(value).is_ok() || limits.contains(value) {
        Some(value)
    } else {
        None
    }
}

/// Evaluates a constant integer expression in the `i128` carrier.
pub(crate) fn const_int(expr: &RustExpr) -> Option<i128> {
    match strip(expr) {
        RustExpr::Lit(lit) if lit.attrs.is_empty() => literal_int(&lit.lit),
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Neg(_)) => {
            const_int(&unary.expr)?.checked_neg()
        }
        RustExpr::Paren(paren) if paren.attrs.is_empty() => const_int(&paren.expr),
        RustExpr::Group(group) if group.attrs.is_empty() => const_int(&group.expr),
        RustExpr::Binary(binary) if binary.attrs.is_empty() => {
            let left = const_int(&binary.left)?;
            let right = const_int(&binary.right)?;
            match &binary.op {
                BinOp::Add(_) => left.checked_add(right),
                BinOp::Sub(_) => left.checked_sub(right),
                BinOp::Mul(_) => left.checked_mul(right),
                BinOp::Div(_) => left.checked_div(right),
                BinOp::Rem(_) => left.checked_rem(right),
                BinOp::Shl(_) => {
                    let amount = u32::try_from(right).ok()?;
                    left.checked_shl(amount)
                }
                BinOp::Shr(_) => {
                    let amount = u32::try_from(right).ok()?;
                    left.checked_shr(amount)
                }
                _ => None,
            }
        }
        RustExpr::Path(path) => associated_int(path),
        _ => None,
    }
}

fn literal_int(lit: &Lit) -> Option<i128> {
    let Lit::Int(value) = lit else {
        return None;
    };
    let parsed = value.base10_parse::<i128>().ok()?;
    let suffix = value.suffix();
    if suffix.is_empty() {
        return Some(parsed);
    }
    integer_type_bounds(suffix)?
        .contains(parsed)
        .then_some(parsed)
}

fn associated_int(path: &syn::ExprPath) -> Option<i128> {
    if !path.attrs.is_empty() || path.qself.is_some() {
        return None;
    }
    let segments: Vec<_> = path.path.segments.iter().collect();
    let [type_name, assoc] = segments.as_slice() else {
        return None;
    };
    if !matches!(type_name.arguments, PathArguments::None)
        || !matches!(assoc.arguments, PathArguments::None)
    {
        return None;
    }
    let limits = integer_type_bounds(&type_name.ident.to_string())?;
    match assoc.ident.to_string().as_str() {
        "MIN" => Some(limits.min),
        "MAX" => limits.max,
        _ => None,
    }
}

/// An integer parameter of the target function, identified from the signature at the syntax level, before any domain is known.
struct IntParam {
    name: String,
    type_min: i128,
    type_max: Option<i128>,
}

/// Finds the target signature's integer parameters at the syntax level.
fn int_params_of(function: &ItemFn) -> Vec<IntParam> {
    let mut params = Vec::new();
    for arg in &function.sig.inputs {
        let FnArg::Typed(arg) = arg else { continue };
        let Pat::Ident(pattern) = arg.pat.as_ref() else {
            continue;
        };
        let Type::Path(path) = arg.ty.as_ref() else {
            continue;
        };
        if path.qself.is_some() || path.path.segments.len() != 1 {
            continue;
        }
        let Some(segment) = path.path.segments.last() else {
            continue;
        };
        if !matches!(segment.arguments, syn::PathArguments::None) {
            continue;
        }
        let type_name = segment.ident.to_string();
        let Some(limits) = integer_type_bounds(&type_name) else {
            continue;
        };
        params.push(IntParam {
            name: pattern.ident.to_string(),
            type_min: limits.min,
            type_max: limits.max,
        });
    }
    params
}

/// One leading `assert!` or `debug_assert!`.
struct LeadingGuard {
    condition: RustExpr,
    /// `debug_assert!` does not panic in release, so it stays a precondition.
    debug: bool,
}

/// A guard atom, remembering which macro it came from.
#[derive(Clone)]
struct TaggedAtom {
    expr: RustExpr,
    debug: bool,
}

/// Splits a body into its leading precondition guards and the remaining statements.
fn split_guards(function: &ItemFn) -> Result<(Vec<LeadingGuard>, &[Stmt]), FrontendError> {
    let mut guards = Vec::new();
    let mut rest = function.block.stmts.as_slice();
    while let Some((stmt, tail)) = rest.split_first() {
        let Stmt::Macro(statement) = stmt else { break };
        if !statement.attrs.is_empty() {
            break;
        }
        let mac = &statement.mac;
        let debug = mac.path.is_ident("debug_assert");
        if !(mac.path.is_ident("assert") || debug) {
            break;
        }
        let args = Punctuated::<RustExpr, Token![,]>::parse_terminated
            .parse2(mac.tokens.clone())
            .map_err(|_| {
                unsupported("could not read a precondition assert in the function body")
            })?;
        let Some(condition) = args.into_iter().next() else {
            return Err(unsupported(
                "empty precondition assert in the function body",
            ));
        };
        guards.push(LeadingGuard { condition, debug });
        rest = tail;
    }
    Ok((guards, rest))
}

/// Bounds for one integer parameter, accumulated in `i128` so the `bound + 1` adjustments for strict comparisons cannot overflow.
#[derive(Default)]
struct Bounds {
    min: Option<i128>,
    max: Option<i128>,
    mentioned: bool,
}

/// What guard analysis extracted: completed integer domains, and the remaining condition atoms to lower as the Boolean precondition.
struct GuardOutcome {
    domains: Vec<(String, i128, i128)>,
    bool_atoms: Vec<TaggedAtom>,
}

/// Reads precondition guards into integer domains plus Boolean atoms.
fn analyze_guards(
    guards: &[LeadingGuard],
    int_params: &[IntParam],
) -> Result<GuardOutcome, FrontendError> {
    let mut bounds: Vec<Bounds> = int_params.iter().map(|_| Bounds::default()).collect();
    let mut bound_atoms: Vec<Vec<TaggedAtom>> = int_params.iter().map(|_| Vec::new()).collect();
    let mut bool_atoms = Vec::new();
    for guard in guards {
        let mut atoms = Vec::new();
        split_conjunction(&guard.condition, &mut atoms);
        for atom in atoms {
            let tagged = TaggedAtom {
                expr: atom,
                debug: guard.debug,
            };
            match int_atom(&tagged.expr, int_params, &mut bounds)? {
                Some(index) => {
                    if let Some(collected) = bound_atoms.get_mut(index) {
                        collected.push(tagged);
                    }
                }
                None => bool_atoms.push(tagged),
            }
        }
    }
    let mut domains = Vec::new();
    for (param, (collected, atoms)) in int_params.iter().zip(bounds.iter().zip(&bound_atoms)) {
        if !collected.mentioned {
            continue;
        }
        let (Some(min), Some(max)) = (collected.min, collected.max) else {
            // A partially bounded parameter keeps its guard atoms as
            // precondition conditions and takes an inferred domain:
            // the bounds filter rows, the point set carries the
            // candidate checks.
            bool_atoms.extend(atoms.iter().cloned());
            continue;
        };
        let min = min.max(param.type_min);
        let max = match param.type_max {
            Some(type_max) => max.min(type_max),
            None => max,
        };
        if min > max {
            return Err(unsupported(format!(
                "the precondition of `{}` admits no values",
                param.name
            )));
        }
        domains.push((param.name.clone(), min, max));
    }
    Ok(GuardOutcome {
        domains,
        bool_atoms,
    })
}

/// Splits a guard condition into its top-level `&&` conjuncts.
fn split_conjunction(expr: &RustExpr, atoms: &mut Vec<RustExpr>) {
    match expr {
        RustExpr::Paren(paren) => split_conjunction(&paren.expr, atoms),
        RustExpr::Group(group) => split_conjunction(&group.expr, atoms),
        RustExpr::Binary(binary) if matches!(binary.op, BinOp::And(_)) => {
            split_conjunction(&binary.left, atoms);
            split_conjunction(&binary.right, atoms);
        }
        _ => atoms.push(expr.clone()),
    }
}

/// Consumes one atom as an integer bound, returning the index of the parameter it bounds when it was one.
fn int_atom(
    atom: &RustExpr,
    int_params: &[IntParam],
    bounds: &mut [Bounds],
) -> Result<Option<usize>, FrontendError> {
    if let RustExpr::MethodCall(call) = atom {
        if call.method == "contains" && call.args.len() == 1 {
            if let Some((lo, hi)) = range_bounds(&call.receiver) {
                if let Some(index) = call
                    .args
                    .first()
                    .and_then(|arg| param_index(arg, int_params))
                {
                    let Some(entry) = bounds.get_mut(index) else {
                        return Ok(None);
                    };
                    entry.mentioned = true;
                    if let Some(lo) = lo {
                        entry.min = Some(entry.min.map_or(lo, |held| held.max(lo)));
                    }
                    if let Some(hi) = hi {
                        entry.max = Some(entry.max.map_or(hi, |held| held.min(hi)));
                    }
                    return Ok(Some(index));
                }
            }
        }
    }
    if let RustExpr::Binary(binary) = atom {
        if matches!(
            binary.op,
            BinOp::Ge(_) | BinOp::Gt(_) | BinOp::Le(_) | BinOp::Lt(_) | BinOp::Eq(_)
        ) {
            if let (Some(index), Some(value)) = (
                param_index(&binary.left, int_params),
                guard_literal(&binary.right),
            ) {
                if let Some(entry) = bounds.get_mut(index) {
                    apply_comparison(entry, &binary.op, value, false);
                }
                return Ok(Some(index));
            }
            if let (Some(value), Some(index)) = (
                guard_literal(&binary.left),
                param_index(&binary.right, int_params),
            ) {
                if let Some(entry) = bounds.get_mut(index) {
                    apply_comparison(entry, &binary.op, value, true);
                }
                return Ok(Some(index));
            }
        }
        if matches!(binary.op, BinOp::Ne(_)) {
            // A point exclusion, not a bound: leave it to the Boolean
            // precondition, which is evaluated per domain row.
            return Ok(None);
        }
    }
    if let Some(param) = int_params
        .iter()
        .find(|param| mentions_ident(atom, &param.name))
    {
        return Err(unsupported(format!(
            "could not read the precondition for parameter `{}`: only comparisons and range containment can bound an integer parameter",
            param.name
        )));
    }
    Ok(None)
}

/// Applies one comparison to a parameter's bounds.
fn apply_comparison(entry: &mut Bounds, op: &BinOp, value: i128, flipped: bool) {
    entry.mentioned = true;
    let (min, max) = match (op, flipped) {
        (BinOp::Ge(_), false) | (BinOp::Le(_), true) => (Some(value), None),
        (BinOp::Gt(_), false) | (BinOp::Lt(_), true) => (Some(value.saturating_add(1)), None),
        (BinOp::Le(_), false) | (BinOp::Ge(_), true) => (None, Some(value)),
        (BinOp::Lt(_), false) | (BinOp::Gt(_), true) => (None, Some(value.saturating_sub(1))),
        (BinOp::Eq(_), _) => (Some(value), Some(value)),
        _ => (None, None),
    };
    if let Some(min) = min {
        entry.min = Some(entry.min.map_or(min, |held| held.max(min)));
    }
    if let Some(max) = max {
        entry.max = Some(entry.max.map_or(max, |held| held.min(max)));
    }
}

/// Reads the bounds of a range expression with integer literal ends.
fn range_bounds(expr: &RustExpr) -> Option<(Option<i128>, Option<i128>)> {
    let expr = match expr {
        RustExpr::Paren(paren) => &paren.expr,
        other => other,
    };
    let RustExpr::Range(range) = expr else {
        return None;
    };
    let lo = match &range.start {
        None => None,
        Some(start) => Some(guard_literal(start)?),
    };
    let hi = match (&range.end, range.limits) {
        (None, _) => None,
        (Some(end), syn::RangeLimits::Closed(_)) => Some(guard_literal(end)?),
        (Some(end), syn::RangeLimits::HalfOpen(_)) => Some(guard_literal(end)?.saturating_sub(1)),
    };
    Some((lo, hi))
}

/// Resolves an expression that is just an integer parameter's name, optionally behind a reference or parentheses, to its index.
fn param_index(expr: &RustExpr, int_params: &[IntParam]) -> Option<usize> {
    let expr = match expr {
        RustExpr::Reference(reference) => &reference.expr,
        RustExpr::Paren(paren) => &paren.expr,
        other => other,
    };
    let RustExpr::Path(path) = expr else {
        return None;
    };
    if !path.attrs.is_empty() || path.qself.is_some() || path.path.segments.len() != 1 {
        return None;
    }
    let name = path.path.segments.last()?.ident.to_string();
    int_params.iter().position(|param| param.name == name)
}

/// Reads an integer constant in a guard.
fn guard_literal(expr: &RustExpr) -> Option<i128> {
    const_int(expr)
}

/// Whether an expression mentions the given identifier anywhere in the shapes a guard atom can take.
fn mentions_ident(expr: &RustExpr, name: &str) -> bool {
    match expr {
        RustExpr::Path(path) => path
            .path
            .segments
            .iter()
            .any(|segment| segment.ident == name),
        RustExpr::Binary(binary) => {
            mentions_ident(&binary.left, name) || mentions_ident(&binary.right, name)
        }
        RustExpr::Unary(unary) => mentions_ident(&unary.expr, name),
        RustExpr::Paren(paren) => mentions_ident(&paren.expr, name),
        RustExpr::Group(group) => mentions_ident(&group.expr, name),
        RustExpr::Reference(reference) => mentions_ident(&reference.expr, name),
        RustExpr::MethodCall(call) => {
            mentions_ident(&call.receiver, name)
                || call.args.iter().any(|arg| mentions_ident(arg, name))
        }
        RustExpr::Call(call) => {
            mentions_ident(&call.func, name)
                || call.args.iter().any(|arg| mentions_ident(arg, name))
        }
        RustExpr::Range(range) => {
            range
                .start
                .as_deref()
                .is_some_and(|end| mentions_ident(end, name))
                || range
                    .end
                    .as_deref()
                    .is_some_and(|end| mentions_ident(end, name))
        }
        _ => false,
    }
}

/// Collects the integer literals the function body compares against the named parameter, in ascending order without duplicates.
fn body_comparison_literals(function: &ItemFn, param: &str) -> Vec<i128> {
    let mut literals = Vec::new();
    for stmt in &function.block.stmts {
        collect_stmt_literals(stmt, param, &mut literals);
    }
    literals.sort_unstable();
    literals.dedup();
    literals
}

/// Collects comparison literals from one statement.
fn collect_stmt_literals(stmt: &Stmt, param: &str, literals: &mut Vec<i128>) {
    match stmt {
        Stmt::Expr(expr, _) => collect_expr_literals(expr, param, literals),
        Stmt::Local(local) => {
            if let Some(init) = &local.init {
                collect_expr_literals(&init.expr, param, literals);
                if let Some((_, diverge)) = &init.diverge {
                    collect_expr_literals(diverge, param, literals);
                }
            }
        }
        Stmt::Macro(statement) => {
            // Only assert macros are read; their condition is the
            // first macro argument, as in the guard split.
            let mac = &statement.mac;
            if mac.path.is_ident("assert") || mac.path.is_ident("debug_assert") {
                if let Ok(args) =
                    Punctuated::<RustExpr, Token![,]>::parse_terminated.parse2(mac.tokens.clone())
                {
                    if let Some(condition) = args.into_iter().next() {
                        collect_expr_literals(&condition, param, literals);
                    }
                }
            }
        }
        Stmt::Item(_) => {}
    }
}

/// Collects comparison literals from one expression.
fn collect_expr_literals(expr: &RustExpr, param: &str, literals: &mut Vec<i128>) {
    match expr {
        RustExpr::Binary(binary) => {
            if matches!(
                binary.op,
                BinOp::Eq(_)
                    | BinOp::Ne(_)
                    | BinOp::Gt(_)
                    | BinOp::Ge(_)
                    | BinOp::Lt(_)
                    | BinOp::Le(_)
            ) {
                for (side, other) in [(&binary.left, &binary.right), (&binary.right, &binary.left)]
                {
                    if is_param_expr(side, param)
                        && let Some(value) = guard_literal(other)
                    {
                        literals.push(value);
                    }
                }
            }
            collect_expr_literals(&binary.left, param, literals);
            collect_expr_literals(&binary.right, param, literals);
        }
        RustExpr::MethodCall(call) => {
            if call.method == "contains"
                && call
                    .args
                    .first()
                    .is_some_and(|arg| is_param_expr(arg, param))
            {
                if let Some((lo, hi)) = range_bounds(&call.receiver) {
                    literals.extend([lo, hi].into_iter().flatten());
                }
            }
            collect_expr_literals(&call.receiver, param, literals);
            for arg in &call.args {
                collect_expr_literals(arg, param, literals);
            }
        }
        RustExpr::Paren(paren) => collect_expr_literals(&paren.expr, param, literals),
        RustExpr::Group(group) => collect_expr_literals(&group.expr, param, literals),
        RustExpr::Unary(unary) => collect_expr_literals(&unary.expr, param, literals),
        RustExpr::Reference(reference) => {
            collect_expr_literals(&reference.expr, param, literals);
        }
        RustExpr::Call(call) => {
            collect_expr_literals(&call.func, param, literals);
            for arg in &call.args {
                collect_expr_literals(arg, param, literals);
            }
        }
        RustExpr::Block(block) => {
            for stmt in &block.block.stmts {
                collect_stmt_literals(stmt, param, literals);
            }
        }
        RustExpr::If(if_expr) => {
            collect_expr_literals(&if_expr.cond, param, literals);
            for stmt in &if_expr.then_branch.stmts {
                collect_stmt_literals(stmt, param, literals);
            }
            if let Some((_, else_branch)) = &if_expr.else_branch {
                collect_expr_literals(else_branch, param, literals);
            }
        }
        RustExpr::Match(match_expr) => {
            collect_expr_literals(&match_expr.expr, param, literals);
            for arm in &match_expr.arms {
                collect_pattern_literals(&arm.pat, &match_expr.expr, param, literals);
                if let Some((_, guard)) = &arm.guard {
                    collect_expr_literals(guard, param, literals);
                }
                collect_expr_literals(&arm.body, param, literals);
            }
        }
        _ => collect_composite_literals(expr, param, literals),
    }
}

/// Comparison literals inside composite literals: tuple and struct
/// elements, array elements, and `vec!` elements seed the domain too.
fn collect_composite_literals(expr: &RustExpr, param: &str, literals: &mut Vec<i128>) {
    match expr {
        RustExpr::Tuple(tuple) => {
            for element in &tuple.elems {
                collect_expr_literals(element, param, literals);
            }
        }
        RustExpr::Struct(strukt) => {
            for field in &strukt.fields {
                collect_expr_literals(&field.expr, param, literals);
            }
        }
        RustExpr::Array(array) => {
            for element in &array.elems {
                collect_expr_literals(element, param, literals);
            }
        }
        RustExpr::Macro(mac) if mac.mac.path.is_ident("vec") => {
            use syn::parse::Parser as _;
            if let Some((element, _)) = vec_repeat_parts(&mac.mac.tokens) {
                collect_expr_literals(&element, param, literals);
            } else if let Ok(parsed) =
                Punctuated::<RustExpr, Token![,]>::parse_terminated.parse2(mac.mac.tokens.clone())
            {
                for element in &parsed {
                    collect_expr_literals(element, param, literals);
                }
            }
        }
        _ => {}
    }
}

/// Whether an expression is just the named parameter, optionally behind a reference or parentheses.
fn is_param_expr(expr: &RustExpr, param: &str) -> bool {
    axis_name(expr).is_some_and(|name| same_name(&name, param))
}

/// Which scrutinee slot is the named parameter.
enum LiteralSlot {
    Param,
    Other,
}

fn scrutinee_slots(expr: &RustExpr, param: &str) -> Vec<LiteralSlot> {
    match strip_expr(expr) {
        RustExpr::Tuple(tuple) if tuple.attrs.is_empty() => tuple
            .elems
            .iter()
            .map(|element| {
                if is_param_expr(element, param) {
                    LiteralSlot::Param
                } else {
                    LiteralSlot::Other
                }
            })
            .collect(),
        other if is_param_expr(other, param) => vec![LiteralSlot::Param],
        _ => vec![LiteralSlot::Other],
    }
}

fn collect_pattern_literals(
    pat: &Pat,
    scrutinee: &RustExpr,
    param: &str,
    literals: &mut Vec<i128>,
) {
    let slots = scrutinee_slots(scrutinee, param);
    collect_pat_literals(pat, &slots, literals);
}

fn collect_pat_literals(pat: &Pat, slots: &[LiteralSlot], literals: &mut Vec<i128>) {
    match pat {
        Pat::Ident(ident) => {
            if let Some((_, sub)) = &ident.subpat {
                collect_pat_literals(sub, slots, literals);
            }
        }
        Pat::Paren(paren) => collect_pat_literals(&paren.pat, slots, literals),
        Pat::Type(ascribed) => collect_pat_literals(&ascribed.pat, slots, literals),
        Pat::Reference(reference) => collect_pat_literals(&reference.pat, slots, literals),
        Pat::Or(or_pattern) => {
            for case in &or_pattern.cases {
                collect_pat_literals(case, slots, literals);
            }
        }
        Pat::Tuple(tuple) if tuple.elems.len() == slots.len() => {
            for (element, slot) in tuple.elems.iter().zip(slots) {
                collect_pat_literals(element, std::slice::from_ref(slot), literals);
            }
        }
        Pat::Lit(lit) => push_slot_int(slots, &lit.lit, literals),
        Pat::Range(range) => {
            if matches!(slots.first(), Some(LiteralSlot::Param)) && slots.len() == 1 {
                if let Some(start) = &range.start {
                    push_expr_int(start, literals);
                }
                if let Some(end) = &range.end {
                    push_expr_int(end, literals);
                }
            }
        }
        Pat::TupleStruct(tuple) => {
            for element in &tuple.elems {
                collect_pat_literals(element, slots, literals);
            }
        }
        _ => {}
    }
}

fn push_slot_int(slots: &[LiteralSlot], lit: &Lit, literals: &mut Vec<i128>) {
    if slots.len() != 1 || !matches!(slots.first(), Some(LiteralSlot::Param)) {
        return;
    }
    if !matches!(lit, Lit::Int(_)) {
        return;
    }
    if let Some(parsed) = literal_int(lit) {
        literals.push(parsed);
    }
}

fn push_expr_int(expr: &RustExpr, literals: &mut Vec<i128>) {
    if let Some(value) = guard_literal(expr) {
        literals.push(value);
    }
}

/// Reads an enum variant literal: `Enum::Variant`, or `Enum::Variant(...)` for a tuple payload.
fn enum_literal(expr: &RustExpr, ty: &Ty) -> Option<Value> {
    let Ty::Enum { name, variants } = ty else {
        return None;
    };
    let expr = strip_expr(expr);
    if let RustExpr::Path(path) = expr {
        if !path.attrs.is_empty() || path.qself.is_some() || path.path.segments.len() != 2 {
            return None;
        }
        let (_, variant) = enum_variant_of(&path.path, name, variants)?;
        if !variant.is_unit() {
            return None;
        }
        return Some(Value::Variant(format!("{name}::{}", variant.name)));
    }
    let RustExpr::Call(call) = expr else {
        return None;
    };
    if !call.attrs.is_empty() {
        return None;
    }
    let RustExpr::Path(path) = call.func.as_ref() else {
        return None;
    };
    if !path.attrs.is_empty() || path.qself.is_some() || path.path.segments.len() != 2 {
        return None;
    }
    let (_, variant) = enum_variant_of(&path.path, name, variants)?;
    if variant.is_unit() || call.args.len() != variant.payload.len() {
        return None;
    }
    let mut payloads = Vec::with_capacity(variant.payload.len());
    for (argument, payload_ty) in call.args.iter().zip(&variant.payload) {
        payloads.push(field_literal(argument, payload_ty)?);
    }
    Some(Value::WithPayload {
        path: format!("{name}::{}", variant.name),
        payloads,
    })
}

/// A field literal, including `String::from` and `"..." .to_string()` for a string field.
///
/// `Box::new(...)` is peeled. The type was already stored without `Box`.
fn field_literal(expr: &RustExpr, ty: &Ty) -> Option<Value> {
    if let Some(inner) = box_new_arg(expr) {
        return field_literal(inner, ty);
    }
    if ty.is_str_carrier()
        && let Some(value) = owned_string_literal(expr)
    {
        return Some(value);
    }
    carried_literal(expr, ty)
}

/// The argument of `Box::new(...)`, including a turbofish on `Box` or `new`.
///
/// `std::boxed::Box::new` is left unread: this peel is the transparent
/// `Box` the payload type already erased.
fn box_new_arg(expr: &RustExpr) -> Option<&RustExpr> {
    let RustExpr::Call(call) = strip_expr(expr) else {
        return None;
    };
    if !call.attrs.is_empty() || call.args.len() != 1 {
        return None;
    }
    let RustExpr::Path(path) = call.func.as_ref() else {
        return None;
    };
    if !path.attrs.is_empty() || path.qself.is_some() || path.path.segments.len() != 2 {
        return None;
    }
    let mut segments = path.path.segments.iter();
    let outer = segments.next()?;
    let method = segments.next()?;
    if outer.ident != "Box" || method.ident != "new" {
        return None;
    }
    call.args.first()
}

/// `Name { field: literal, ... }` in any field order, with no `..`.
fn record_literal(expr: &RustExpr, ty: &Ty) -> Option<Value> {
    let Ty::Record {
        name,
        fields,
        form: RecordForm::Struct,
    } = ty
    else {
        return None;
    };
    let RustExpr::Struct(literal) = strip_expr(expr) else {
        return None;
    };
    if literal.dot2_token.is_some()
        || literal.rest.is_some()
        || !literal.attrs.is_empty()
        || literal.qself.is_some()
        || literal.fields.len() != fields.len()
    {
        return None;
    }
    let ident = literal.path.get_ident()?;
    if !same_name(&ident.to_string(), name) {
        return None;
    }
    let mut values = Vec::with_capacity(fields.len());
    for (field_name, field_ty) in fields {
        let mut found = None;
        for field in &literal.fields {
            let syn::Member::Named(member) = &field.member else {
                return None;
            };
            if !same_name(&member.to_string(), field_name) {
                continue;
            }
            if found.is_some() || !field.attrs.is_empty() {
                return None;
            }
            found = Some(&field.expr);
        }
        let expr = found?;
        values.push((field_name.clone(), field_literal(expr, field_ty)?));
    }
    Some(Value::Record {
        name: name.clone(),
        fields: values,
        form: RecordForm::Struct,
    })
}

/// A string literal, or the same text written with `String::from` / `to_string` / `to_owned`.
fn string_payload_literal(expr: &RustExpr) -> Option<String> {
    if let Some(text) = string_literal(strip_expr(expr)) {
        return Some(text);
    }
    match owned_string_literal(expr)? {
        Value::Str(text) => Some(text),
        Value::Bool(_)
        | Value::Option(_)
        | Value::Variant(_)
        | Value::WithPayload { .. }
        | Value::Int(_)
        | Value::Slice(_)
        | Value::OptionInt(_)
        | Value::Ok(_)
        | Value::Err(_)
        | Value::Unit
        | Value::Char(_)
        | Value::Float(_)
        | Value::Fin(_)
        | Value::NestInt(_)
        | Value::Record { .. }
        | Value::Panic => None,
    }
}

/// A literal of `ty` that belongs to the type's carrier, not to an inferred row set.
fn carried_literal(expr: &RustExpr, ty: &Ty) -> Option<Value> {
    let value = literal_value(expr, ty, false)?;
    match (ty, &value) {
        (Ty::Int { name, .. }, Value::Int(number)) => integer_type_bounds(name)?
            .contains(*number)
            .then_some(value),
        _ => Some(value),
    }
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

pub(crate) fn bool_literal(expr: &RustExpr) -> Result<bool, FrontendError> {
    if let RustExpr::Lit(expr) = expr
        && expr.attrs.is_empty()
        && let Lit::Bool(value) = &expr.lit
    {
        return Ok(value.value);
    }
    Err(unsupported("expected a literal bool"))
}

/// Read the tests in a tests source for the target signature.
///
/// # Errors
///
/// Returns [`FrontendError::Parse`] for malformed Rust, or
/// [`FrontendError::Unsupported`] for excessive nesting or a file
/// attribute other than inner documentation (`//!`, `#![doc = ...]`)
/// or a crate-level lint level (`allow`, `warn`, `deny`, `forbid`).
/// A shebang is ignored. Only source-level failures are fatal.
pub fn parse_tests(source: &str, target: &Signature) -> Result<ParsedTests, FrontendError> {
    let file = parse_file(source)?;
    let mut reader = TestReader::new(target);
    reader.read_context(&file.items);
    Ok(ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    })
}

/// Read the tests embedded in an implementation source: `#[test]`
///
/// # Errors
///
/// Returns the same source-level failures as [`parse_tests`].
pub fn parse_embedded_tests(
    source: &str,
    target: &Signature,
) -> Result<ParsedTests, FrontendError> {
    let file = parse_file(source)?;
    let mut reader = TestReader::new(target);
    reader.read_embedded(&file.items);
    Ok(ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    })
}

/// Read the tests embedded in modules of an implementation source,
/// skipping its top-level test functions.
///
/// # Errors
///
/// Returns the same source-level failures as [`parse_tests`].
pub fn parse_embedded_module_tests(
    source: &str,
    target: &Signature,
) -> Result<ParsedTests, FrontendError> {
    let file = parse_file(source)?;
    let mut reader = TestReader::new(target);
    reader.read_embedded_modules(&file.items);
    Ok(ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    })
}

/// Read a source's tests and its module-embedded tests over one
/// parse: the pair ([`parse_tests`], [`parse_embedded_module_tests`])
/// without paying for the parse twice.
///
/// # Errors
///
/// Returns the same source-level failures as [`parse_tests`].
pub fn parse_tests_and_embedded_modules(
    source: &str,
    target: &Signature,
) -> Result<(ParsedTests, ParsedTests), FrontendError> {
    let file = parse_file(source)?;
    let mut reader = TestReader::new(target);
    reader.read_context(&file.items);
    let plain = ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    };
    let mut reader = TestReader::new(target);
    reader.read_embedded_modules(&file.items);
    let embedded = ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    };
    Ok((plain, embedded))
}

/// Read tests that call `target` as an `&self` method.
///
/// `implementation` supplies constructors of `type_name` whose body is
/// one struct literal. A call is a sample when the receiver is a struct
/// literal, one of those constructors, or an enum variant. A receiver
/// this reader cannot rebuild is skipped, not dropped.
///
/// # Errors
///
/// Returns the same source-level failures as [`parse_tests`].
pub fn parse_tests_for_method(
    source: &str,
    target: &Signature,
    implementation: &str,
    type_name: &str,
) -> Result<ParsedTests, FrontendError> {
    let file = parse_file(source)?;
    let mut reader = method_reader(target, implementation, type_name);
    reader.read_context(&file.items);
    Ok(ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    })
}

/// Read embedded tests that call `target` as an `&self` method.
///
/// # Errors
///
/// Returns the same source-level failures as [`parse_tests`].
pub fn parse_embedded_tests_for_method(
    source: &str,
    target: &Signature,
    implementation: &str,
    type_name: &str,
) -> Result<ParsedTests, FrontendError> {
    let file = parse_file(source)?;
    let mut reader = method_reader(target, implementation, type_name);
    reader.read_embedded(&file.items);
    Ok(ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    })
}

/// Read module-embedded tests that call `target` as an `&self` method.
///
/// # Errors
///
/// Returns the same source-level failures as [`parse_tests`].
pub fn parse_embedded_module_tests_for_method(
    source: &str,
    target: &Signature,
    implementation: &str,
    type_name: &str,
) -> Result<ParsedTests, FrontendError> {
    let file = parse_file(source)?;
    let mut reader = method_reader(target, implementation, type_name);
    reader.read_embedded_modules(&file.items);
    Ok(ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    })
}

/// Read a source's tests and its module-embedded tests as `&self` calls.
///
/// # Errors
///
/// Returns the same source-level failures as [`parse_tests`].
pub fn parse_tests_and_embedded_modules_for_method(
    source: &str,
    target: &Signature,
    implementation: &str,
    type_name: &str,
) -> Result<(ParsedTests, ParsedTests), FrontendError> {
    let file = parse_file(source)?;
    let mut reader = method_reader(target, implementation, type_name);
    reader.read_context(&file.items);
    let plain = ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    };
    let mut reader = method_reader(target, implementation, type_name);
    reader.read_embedded_modules(&file.items);
    let embedded = ParsedTests {
        cases: reader.cases,
        skipped: reader.skipped,
    };
    Ok((plain, embedded))
}

fn method_reader<'a>(
    target: &'a Signature,
    implementation: &str,
    type_name: &str,
) -> TestReader<'a> {
    TestReader::for_method(
        target,
        ReceiverTables {
            type_name: type_name.to_owned(),
            constructors: ctor_templates(implementation, type_name),
        },
    )
}

/// Constructors the method-call reader may inline, for one self type.
struct ReceiverTables {
    type_name: String,
    constructors: Vec<CtorTemplate>,
}

/// An associated function whose body is a single struct literal.
struct CtorTemplate {
    name: String,
    params: Vec<String>,
    body: RustExpr,
}

fn ctor_templates(source: &str, type_name: &str) -> Vec<CtorTemplate> {
    let Ok(file) = parse_file(source) else {
        return Vec::new();
    };
    let mut templates = Vec::new();
    for item in &file.items {
        let Item::Impl(imp) = item else {
            continue;
        };
        let Some(self_ty) = inherent_self_ident(imp) else {
            continue;
        };
        if !same_name(&self_ty.to_string(), type_name) {
            continue;
        }
        for impl_item in &imp.items {
            let syn::ImplItem::Fn(function) = impl_item else {
                continue;
            };
            if has_receiver(&function.sig) || !signature_is_plain(&function.sig) {
                continue;
            }
            let Some(params) = plain_param_names(&function.sig) else {
                continue;
            };
            let Some(literal) = tail_struct_literal(&function.block) else {
                continue;
            };
            if !path_is_type_or_self(&literal.path, type_name) {
                continue;
            }
            let mut body = RustExpr::Struct(literal);
            RewriteSelf { type_name: self_ty }.visit_expr_mut(&mut body);
            templates.push(CtorTemplate {
                name: function.sig.ident.to_string(),
                params,
                body,
            });
        }
    }
    templates
}

fn signature_is_plain(signature: &syn::Signature) -> bool {
    signature.generics.params.is_empty() && signature.generics.where_clause.is_none()
}

fn plain_param_names(signature: &syn::Signature) -> Option<Vec<String>> {
    let mut names = Vec::new();
    for arg in &signature.inputs {
        let FnArg::Typed(arg) = arg else {
            return None;
        };
        let Pat::Ident(pattern) = peel_pat(&arg.pat) else {
            return None;
        };
        if !pattern.attrs.is_empty()
            || pattern.by_ref.is_some()
            || pattern.mutability.is_some()
            || pattern.subpat.is_some()
        {
            return None;
        }
        names.push(pattern.ident.to_string());
    }
    Some(names)
}

fn tail_struct_literal(block: &syn::Block) -> Option<syn::ExprStruct> {
    let [statement] = block.stmts.as_slice() else {
        return None;
    };
    let Stmt::Expr(expr, _) = statement else {
        return None;
    };
    let mut expr = strip(expr);
    if let RustExpr::Return(ret) = expr {
        expr = strip(ret.expr.as_deref()?);
    }
    let RustExpr::Struct(literal) = expr else {
        return None;
    };
    if literal.dot2_token.is_some() || literal.rest.is_some() || !literal.attrs.is_empty() {
        return None;
    }
    Some(literal.clone())
}

fn path_is_type_or_self(path: &syn::Path, type_name: &str) -> bool {
    let Some(ident) = path.get_ident() else {
        return false;
    };
    ident == "Self" || same_name(&ident.to_string(), type_name)
}

/// The names visible in one module of a tests source, resolved against the target: `use` aliases, single-assertion helpers that can be inlined, and functions that involve the target in a shape that cannot (whose call sites are reported as skipped).
#[derive(Default)]
struct Scope {
    /// Visible name → item name it refers to, one step.
    aliases: HashMap<String, String>,
    /// Inlinable helpers by visible name.
    helpers: HashMap<String, Helper>,
    /// Names of functions involving the target in an uninlinable shape.
    tainted: HashSet<String>,
}

/// A non-`#[test]` function whose body is a single assertion involving the target: at a call site, its parameters are replaced by the call's arguments and the assertion is read as a case.
struct Helper {
    /// Parameter names in declaration order.
    params: Vec<String>,
    /// The body's single assertion macro.
    assertion: Macro,
}

/// Accumulates the cases and skipped tests of one source.
struct TestReader<'a> {
    target: &'a Signature,
    cases: Vec<TestCase>,
    skipped: Vec<SkippedTest>,
    /// Set when calls are `receiver.method(...)`. `None` keeps the free-function reader.
    receivers: Option<ReceiverTables>,
}

/// Names bound by `let` and by `for` patterns in one test function.
#[derive(Clone, Default)]
struct Env {
    bindings: HashMap<String, Bound>,
}

#[derive(Clone)]
enum Bound {
    Expr(Box<RustExpr>),
    Rows(Vec<RustExpr>),
}

impl Env {
    fn insert(&mut self, name: impl Into<String>, bound: Bound) {
        self.bindings.insert(name.into(), bound);
    }

    fn get(&self, name: &str) -> Option<&Bound> {
        self.bindings.get(name)
    }

    fn remove(&mut self, name: &str) {
        self.bindings.remove(name);
    }

    /// Expressions that should replace names inside an assertion.
    fn expr_map(&self) -> HashMap<String, RustExpr> {
        self.bindings
            .iter()
            .filter_map(|(name, bound)| match bound {
                Bound::Expr(expr) => Some((name.clone(), (**expr).clone())),
                Bound::Rows(_) => None,
            })
            .collect()
    }
}

impl Bound {
    fn involves_target(&self, scope: &Scope, target: &str) -> bool {
        match self {
            Self::Expr(expr) => expr_mentions(expr, scope, target),
            Self::Rows(_) => false,
        }
    }
}

impl<'a> TestReader<'a> {
    fn new(target: &'a Signature) -> Self {
        Self {
            target,
            cases: Vec::new(),
            skipped: Vec::new(),
            receivers: None,
        }
    }

    fn for_method(target: &'a Signature, tables: ReceiverTables) -> Self {
        Self {
            target,
            cases: Vec::new(),
            skipped: Vec::new(),
            receivers: Some(tables),
        }
    }

    fn skip(&mut self, reason: SkippedReason, test: Option<String>) {
        self.skipped.push(SkippedTest { reason, test });
    }

    /// Reads one module's items as a test context: the whole of a tests file, or one module inside it, or a `#[cfg(test)]` module of an implementation file.
    fn read_context(&mut self, items: &[Item]) {
        let mut scope = Scope::default();
        for item in items {
            if let Item::Use(import) = item {
                collect_aliases(&import.tree, &mut scope.aliases);
            }
        }
        for item in items {
            if let Item::Fn(function) = item
                && !is_test_like(function)
            {
                register_helper(
                    function,
                    &mut scope,
                    self.target.name(),
                    self.receivers.is_some(),
                );
            }
        }
        for item in items {
            match item {
                Item::Fn(function) if is_test_like(function) => {
                    self.read_test_fn(function, &scope);
                }
                Item::Mod(module) => {
                    if let Some((_, inner)) = &module.content {
                        self.read_context(inner);
                    }
                }
                Item::Macro(invocation)
                    if tokens_mention_target(
                        &invocation.mac.tokens,
                        &scope,
                        self.target.name(),
                    ) =>
                {
                    self.skip(SkippedReason::MacroGenerated, None);
                }
                _ => {}
            }
        }
    }

    /// Reads the embedded tests of an implementation file: stray top-level `#[test]` functions, and `#[cfg(test)]` modules (which are full test contexts) wherever they appear.
    /// Reads only the tests inside modules, skipping top-level test
    /// functions: for whole-project collection, where the top level
    /// of every file is also read as a plain test source.
    fn read_embedded_modules(&mut self, items: &[Item]) {
        for item in items {
            if let Item::Mod(module) = item
                && let Some((_, inner)) = &module.content
            {
                if is_test_module(module) {
                    self.read_context(inner);
                } else {
                    self.read_embedded(inner);
                }
            }
        }
    }

    fn read_embedded(&mut self, items: &[Item]) {
        let mut scope = Scope::default();
        for item in items {
            if let Item::Use(import) = item {
                collect_aliases(&import.tree, &mut scope.aliases);
            }
        }
        for item in items {
            match item {
                Item::Fn(function) if is_test_like(function) => {
                    self.read_test_fn(function, &scope);
                }
                Item::Mod(module) => {
                    if let Some((_, inner)) = &module.content {
                        if is_test_module(module) {
                            self.read_context(inner);
                        } else {
                            self.read_embedded(inner);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn read_test_fn(&mut self, function: &ItemFn, scope: &Scope) {
        let name = function.sig.ident.to_string();
        if has_attr(function, "should_panic") {
            // A Boolean target has no panic result, so the test stays a
            // skipped sample. A valued target's direct call is a witness
            // of the panics result.
            if !self.target.return_ty().is_bool() && self.read_panic_witness(function, scope) {
                return;
            }
            if self.mentions_target(&function.block, scope) {
                self.skip(SkippedReason::ShouldPanic, Some(name));
            }
            return;
        }
        // Attribute frameworks generate or parameterize the test, so
        // its assertions are not plain cases even when they are
        // written as statements.
        for (framework, reason) in TEST_FRAMEWORKS {
            if has_attr(function, framework) {
                if self.mentions_target(&function.block, scope) {
                    self.skip(reason, Some(name));
                }
                return;
            }
        }
        if !function.sig.inputs.is_empty() {
            // A #[test] function with parameters is property-style:
            // it names a family of inputs, not one case.
            if self.mentions_target(&function.block, scope) {
                self.skip(SkippedReason::PropertyTest, Some(name));
            }
            return;
        }
        let cases_before = self.cases.len();
        let skipped_before = self.skipped.len();
        let mut env = Env::default();
        for statement in &function.block.stmts {
            self.read_statement(statement, scope, &name, &mut env);
        }
        if self.cases.len() == cases_before
            && self.skipped.len() == skipped_before
            && self.mentions_target(&function.block, scope)
        {
            // A mention the statement walk did not classify (an
            // assertion inside an `if`, for example). Literal lets
            // and literal `for` tables record their own cases.
            self.skip(SkippedReason::NonLiteralArguments, Some(name));
        }
    }

    /// Records each literal direct call in a `#[should_panic]` test as a panic witness.
    ///
    /// Returns false when no such call was read, or when a call's arguments
    /// are not literals. Partial cases are not kept.
    fn read_panic_witness(&mut self, function: &ItemFn, scope: &Scope) -> bool {
        let mut recorded = Vec::new();
        for statement in &function.block.stmts {
            let Stmt::Expr(expr, _) = statement else {
                continue;
            };
            let Some(call) = as_target_call(expr, scope, self.target) else {
                continue;
            };
            let Ok(inputs) = self.read_inputs(call) else {
                return false;
            };
            recorded.push(TestCase {
                inputs,
                expected: Value::Panic,
                negative: false,
            });
        }
        if recorded.is_empty() {
            return false;
        }
        self.cases.extend(recorded);
        true
    }

    fn read_statement(&mut self, statement: &Stmt, scope: &Scope, test: &str, env: &mut Env) {
        match statement {
            Stmt::Local(local) => Self::bind_local(local, env),
            Stmt::Macro(statement) if statement.attrs.is_empty() => {
                self.read_assertion(&statement.mac, scope, test, None, env);
            }
            Stmt::Expr(expr, _) => self.read_expr_statement(expr, scope, test, env),
            _ => {}
        }
    }

    fn read_expr_statement(&mut self, expr: &RustExpr, scope: &Scope, test: &str, env: &mut Env) {
        match expr {
            RustExpr::Macro(expression) if expression.attrs.is_empty() => {
                self.read_assertion(&expression.mac, scope, test, None, env);
            }
            RustExpr::Call(call) => self.read_helper_call(call, scope, test, env),
            RustExpr::Assign(assign) if self.receivers.is_some() => {
                Self::bind_assign(assign, env);
            }
            RustExpr::ForLoop(for_loop) => self.read_for_loop(for_loop, scope, test, env),
            RustExpr::While(while_loop) => {
                self.skip_unreadable_body(&while_loop.body, scope, env, test);
            }
            RustExpr::Loop(loop_expr) => {
                self.skip_unreadable_body(&loop_expr.body, scope, env, test);
            }
            RustExpr::Block(block) if block.attrs.is_empty() && block.label.is_none() => {
                let outer = env.clone();
                for statement in &block.block.stmts {
                    self.read_statement(statement, scope, test, env);
                }
                *env = outer;
            }
            RustExpr::Paren(paren) => self.read_expr_statement(&paren.expr, scope, test, env),
            RustExpr::Group(group) => self.read_expr_statement(&group.expr, scope, test, env),
            _ => {}
        }
    }

    /// Reads a statement-position call to a helper: inlinable helpers are expanded once, uninlinable ones are skipped, and any other call is setup code that does not mention the target.
    fn read_helper_call(&mut self, call: &ExprCall, scope: &Scope, test: &str, env: &Env) {
        let Some(name) = callee_name(&call.func) else {
            return;
        };
        let helper = scope.helpers.get(&name).or_else(|| {
            scope
                .aliases
                .get(&name)
                .and_then(|original| scope.helpers.get(original))
        });
        if let Some(helper) = helper {
            if call.args.len() != helper.params.len() {
                self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
                return;
            }
            let substitution: HashMap<String, RustExpr> = helper
                .params
                .iter()
                .cloned()
                .zip(call.args.iter().cloned())
                .collect();
            let assertion = helper.assertion.clone();
            self.read_assertion(&assertion, scope, test, Some(&substitution), env);
            return;
        }
        let tainted = scope.tainted.contains(&name)
            || scope
                .aliases
                .get(&name)
                .is_some_and(|original| scope.tainted.contains(original));
        if tainted {
            self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
        }
    }

    /// Reads one assertion macro, optionally after substituting a helper's parameters with its call-site arguments.
    fn read_assertion(
        &mut self,
        mac: &Macro,
        scope: &Scope,
        test: &str,
        substitution: Option<&HashMap<String, RustExpr>>,
        env: &Env,
    ) {
        let Some(kind) = assert_kind(mac) else {
            if tokens_mention_target(&mac.tokens, scope, self.target.name()) {
                self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
            }
            return;
        };
        let parsed = Punctuated::<RustExpr, Token![,]>::parse_terminated.parse2(mac.tokens.clone());
        let Ok(parsed) = parsed else {
            self.skip(SkippedReason::Unparseable, Some(test.to_owned()));
            return;
        };
        let mut args: Vec<RustExpr> = parsed.into_iter().collect();
        if let Some(substitution) = substitution {
            for arg in &mut args {
                substitute(arg, substitution);
            }
        }
        // Close `let` and `for` names after helper parameters, so a
        // helper argument that is itself a bound name resolves too.
        let env_map = env.expr_map();
        if !env_map.is_empty() {
            for arg in &mut args {
                substitute(arg, &env_map);
            }
        }
        match kind {
            AssertionKind::Equality { negative } => {
                self.read_equality(&args, negative, scope, test);
            }
            AssertionKind::Plain => self.read_plain_assert(&args, scope, test),
        }
    }

    fn read_equality(&mut self, args: &[RustExpr], negative: bool, scope: &Scope, test: &str) {
        let (Some(left), Some(right)) = (args.first(), args.get(1)) else {
            self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
            return;
        };
        let left_owned = self.method_as_call(left);
        let right_owned = self.method_as_call(right);
        let left_call = left_owned
            .as_ref()
            .or_else(|| as_target_call(left, scope, self.target));
        let right_call = right_owned
            .as_ref()
            .or_else(|| as_target_call(right, scope, self.target));
        match (left_call, right_call) {
            (Some(call), None) => {
                if self.mentions_expr(right, scope) {
                    self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
                } else {
                    self.read_case(call, right, negative, test);
                }
            }
            (None, Some(call)) => {
                if self.mentions_expr(left, scope) {
                    self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
                } else {
                    self.read_case(call, left, negative, test);
                }
            }
            (Some(_), Some(_)) => {
                self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
            }
            (None, None) => {
                if self.mentions_expr(left, scope)
                    || self.mentions_expr(right, scope)
                    || calls_helper(left, scope)
                    || calls_helper(right, scope)
                {
                    self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
                }
            }
        }
    }

    fn read_plain_assert(&mut self, args: &[RustExpr], scope: &Scope, test: &str) {
        let Some(condition) = args.first() else {
            self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
            return;
        };
        let (expr, expected) = match strip(condition) {
            RustExpr::Unary(unary) if matches!(unary.op, UnOp::Not(_)) => {
                (unary.expr.as_ref(), false)
            }
            _ => (condition, true),
        };
        if let Some(call) = self.method_as_call(expr) {
            self.record_bool_call(&call, expected, test);
            return;
        }
        if let Some(call) = as_target_call(expr, scope, self.target) {
            self.record_bool_call(call, expected, test);
            return;
        }
        self.skip_unreadable_assert(condition, scope, test);
    }

    fn record_bool_call(&mut self, call: &ExprCall, expected: bool, test: &str) {
        if !self.target.return_ty().is_bool() {
            self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
            return;
        }
        match self.read_inputs(call) {
            Ok(inputs) => self.cases.push(TestCase {
                inputs,
                expected: Value::Bool(expected),
                negative: false,
            }),
            Err(reason) => self.skip(reason, Some(test.to_owned())),
        }
    }

    /// `receiver.name(...)` as a call whose first argument is the receiver.
    ///
    /// A constructor that returns a struct literal is inlined first.
    /// Anything else is left in place so the ordinary reader can accept
    /// an enum variant or reject an unreadable value.
    fn method_as_call(&self, expr: &RustExpr) -> Option<ExprCall> {
        let tables = self.receivers.as_ref()?;
        let RustExpr::MethodCall(call) = strip(expr) else {
            return None;
        };
        if !call.attrs.is_empty() || call.turbofish.is_some() {
            return None;
        }
        if !same_name(&call.method.to_string(), self.target.name()) {
            return None;
        }
        let receiver = inline_receiver(strip(&call.receiver), tables);
        Some(call_with_receiver(&call.method, receiver, &call.args))
    }

    /// Records a plain `assert!` whose condition involves the target (or a helper involving it) in a shape other than a direct, possibly negated call.
    fn skip_unreadable_assert(&mut self, condition: &RustExpr, scope: &Scope, test: &str) {
        if self.mentions_expr(condition, scope) || calls_helper(condition, scope) {
            self.skip(SkippedReason::UnsupportedAssertion, Some(test.to_owned()));
        }
    }

    fn read_case(&mut self, call: &ExprCall, expected: &RustExpr, negative: bool, test: &str) {
        let inputs = match self.read_inputs(call) {
            Ok(inputs) => inputs,
            Err(reason) => {
                self.skip(reason, Some(test.to_owned()));
                return;
            }
        };
        match expected_value(expected, self.target.return_ty()) {
            Ok(expected) => self.cases.push(TestCase {
                inputs,
                expected,
                negative,
            }),
            Err(error) => {
                let reason = if not_a_float_point(&error) {
                    SkippedReason::NotAFloatPoint
                } else {
                    SkippedReason::NonLiteralArguments
                };
                self.skip(reason, Some(test.to_owned()));
            }
        }
    }

    /// Reads a target call's arguments as literal input values.
    fn read_inputs(&self, call: &ExprCall) -> Result<Vec<Value>, SkippedReason> {
        if self.target.arg_shapes.is_empty() {
            if call.args.len() != self.target.arity() {
                return Err(SkippedReason::UnsupportedAssertion);
            }
            return call
                .args
                .iter()
                .zip(self.target.param_types())
                .map(|(argument, ty)| read_argument(argument, ty))
                .collect();
        }
        if call.args.len() != self.target.arg_shapes.len() {
            return Err(SkippedReason::UnsupportedAssertion);
        }
        let mut values = Vec::new();
        let mut types = self.target.param_types();
        for (argument, shape) in call.args.iter().zip(&self.target.arg_shapes) {
            let (read, rest) = read_shaped(argument, shape, types)?;
            values.extend(read);
            types = rest;
        }
        if !types.is_empty() {
            return Err(SkippedReason::NonLiteralArguments);
        }
        Ok(values)
    }

    /// Binds a `let` into the environment.
    fn bind_local(local: &syn::Local, env: &mut Env) {
        let Some(init) = &local.init else {
            forget_pattern(&local.pat, env);
            return;
        };
        let closed = close_expr(&init.expr, env);
        if init.diverge.is_some() {
            bind_pattern_to_expr(&local.pat, &closed, env);
            return;
        }
        if let Some(name) = plain_ident(&local.pat) {
            Self::bind_named(&name.to_string(), &closed, env);
            return;
        }
        if Self::bind_literal_tuple(&local.pat, &closed, env) {
            return;
        }
        bind_pattern_to_expr(&local.pat, &closed, env);
    }

    fn bind_assign(assign: &syn::ExprAssign, env: &mut Env) {
        if !assign.attrs.is_empty() {
            return;
        }
        let Some(name) = simple_ident(&assign.left) else {
            return;
        };
        let closed = close_expr(&assign.right, env);
        Self::bind_named(&name, &closed, env);
    }

    fn bind_named(name: &str, closed: &RustExpr, env: &mut Env) {
        let owned = name.to_owned();
        // `vec![1, 2]` parses as a table of rows, and rows are not
        // spliced into a later call. A sequence value has to stay an
        // expression so `let xs = vec![1, 2]; f(xs)` is read as the
        // literal. `for` still expands the comma form: the closed
        // expression is the macro, and [`table_rows`] reads it.
        if is_spliced_sequence(closed) {
            env.insert(owned, Bound::Expr(Box::new(closed.clone())));
            return;
        }
        if let Some(rows) = owned_literal_rows(closed) {
            env.insert(owned, Bound::Rows(rows));
            return;
        }
        if let Some(source) = simple_ident(closed)
            && let Some(rows) = copied_rows(env, &source)
        {
            env.insert(owned, Bound::Rows(rows));
            return;
        }
        env.insert(owned, Bound::Expr(Box::new(closed.clone())));
    }

    /// Binds `(a, b) = (lit, lit)`.
    fn bind_literal_tuple(pat: &Pat, closed: &RustExpr, env: &mut Env) -> bool {
        let Pat::Tuple(tuple) = peel_group(pat) else {
            return false;
        };
        let RustExpr::Tuple(rhs) = strip(closed) else {
            return false;
        };
        if tuple.elems.len() != rhs.elems.len() {
            return false;
        }
        let mut bound = Vec::new();
        for (element_pat, element) in tuple.elems.iter().zip(rhs.elems.iter()) {
            let element_pat = peel_group(element_pat);
            if matches!(element_pat, Pat::Wild(_)) {
                if !is_value_literal(element) {
                    return false;
                }
                continue;
            }
            let Some(name) = plain_ident(element_pat) else {
                return false;
            };
            if !is_value_literal(element) {
                return false;
            }
            bound.push((name.to_string(), strip(element).clone()));
        }
        for (name, element) in bound {
            env.insert(name, Bound::Expr(Box::new(element)));
        }
        true
    }

    fn read_for_loop(
        &mut self,
        for_loop: &syn::ExprForLoop,
        scope: &Scope,
        test: &str,
        env: &mut Env,
    ) {
        let closed = close_expr(&for_loop.expr, env);
        let Some(rows) = table_rows(&closed, env) else {
            self.skip_unreadable_body(&for_loop.body, scope, env, test);
            return;
        };
        // Each row starts from the bindings outside the loop.
        let outer = env.clone();
        for row in rows {
            *env = outer.clone();
            let closed_row = close_expr(&row, env);
            if Self::bind_row(&for_loop.pat, &closed_row, env) {
                for statement in &for_loop.body.stmts {
                    self.read_statement(statement, scope, test, env);
                }
            } else if self.body_involves_target(&for_loop.body, scope, &outer) {
                self.skip(SkippedReason::NonLiteralArguments, Some(test.to_owned()));
            }
        }
        *env = outer;
    }

    /// Binds one table row to the loop pattern.
    fn bind_row(pat: &Pat, row: &RustExpr, env: &mut Env) -> bool {
        let pat = peel_ref(pat);
        if let Some(name) = plain_ident(pat) {
            if !is_value_literal(row) {
                return false;
            }
            env.insert(name.to_string(), Bound::Expr(Box::new(row.clone())));
            return true;
        }
        if matches!(pat, Pat::Wild(_)) {
            return is_value_literal(row);
        }
        let Pat::Tuple(tuple) = pat else {
            return false;
        };
        let RustExpr::Tuple(rhs) = strip(row) else {
            return false;
        };
        if tuple.elems.len() != rhs.elems.len() {
            return false;
        }
        let mut bound = Vec::new();
        for (element_pat, element) in tuple.elems.iter().zip(rhs.elems.iter()) {
            let element_pat = peel_ref(element_pat);
            if !is_value_literal(element) {
                return false;
            }
            if matches!(element_pat, Pat::Wild(_)) {
                continue;
            }
            let Some(name) = plain_ident(element_pat) else {
                return false;
            };
            bound.push((name.to_string(), strip(element).clone()));
        }
        for (name, element) in bound {
            env.insert(name, Bound::Expr(Box::new(element)));
        }
        true
    }

    fn skip_unreadable_body(&mut self, body: &syn::Block, scope: &Scope, env: &Env, test: &str) {
        if self.body_involves_target(body, scope, env) {
            self.skip(SkippedReason::NonLiteralArguments, Some(test.to_owned()));
        }
    }

    fn body_involves_target(&self, body: &syn::Block, scope: &Scope, env: &Env) -> bool {
        self.mentions_target(body, scope)
            || block_calls_helper(body, scope)
            || block_uses_target_binding(body, scope, env, self.target.name())
    }

    fn mentions_target(&self, block: &syn::Block, scope: &Scope) -> bool {
        let mut visitor = self.mention(scope);
        visitor.visit_block(block);
        visitor.found
    }

    fn mentions_expr(&self, expr: &RustExpr, scope: &Scope) -> bool {
        let mut visitor = self.mention(scope);
        visitor.visit_expr(expr);
        visitor.found
    }

    fn mention<'b>(&'b self, scope: &'b Scope) -> TargetMention<'b> {
        TargetMention {
            scope,
            target: self.target.name(),
            found: false,
            method_calls: self.receivers.is_some(),
        }
    }
}

/// Substitutes names already bound in `env` and returns the closed expression.
fn close_expr(expr: &RustExpr, env: &Env) -> RustExpr {
    let mut closed = expr.clone();
    let map = env.expr_map();
    if !map.is_empty() {
        substitute(&mut closed, &map);
    }
    closed
}

/// Drops every name in the pattern so a later `let` without a value does not keep an earlier binding.
fn forget_pattern(pat: &Pat, env: &mut Env) {
    let mut names = Vec::new();
    binding_names(pat, &mut names);
    for name in names {
        env.remove(&name);
    }
}

/// Points every name in the pattern at one expression.
fn bind_pattern_to_expr(pat: &Pat, expr: &RustExpr, env: &mut Env) {
    let mut names = Vec::new();
    binding_names(pat, &mut names);
    for name in names {
        env.insert(name, Bound::Expr(Box::new(expr.clone())));
    }
}

fn copied_rows(env: &Env, name: &str) -> Option<Vec<RustExpr>> {
    match env.get(name) {
        Some(Bound::Rows(rows)) => Some(rows.clone()),
        Some(Bound::Expr(_)) | None => None,
    }
}

fn binding_names(pat: &Pat, names: &mut Vec<String>) {
    match pat {
        Pat::Type(typed) => binding_names(&typed.pat, names),
        Pat::Paren(paren) => binding_names(&paren.pat, names),
        Pat::Reference(reference) => binding_names(&reference.pat, names),
        Pat::Ident(ident) => names.push(ident.ident.to_string()),
        Pat::Tuple(tuple) => {
            for element in &tuple.elems {
                binding_names(element, names);
            }
        }
        Pat::Slice(slice) => {
            for element in &slice.elems {
                binding_names(element, names);
            }
        }
        _ => {}
    }
}

fn table_rows(expr: &RustExpr, env: &Env) -> Option<Vec<RustExpr>> {
    let expr = strip(expr);
    if let RustExpr::Reference(reference) = expr {
        return table_rows(&reference.expr, env);
    }
    if let Some(receiver) = iter_receiver(expr) {
        return table_rows(receiver, env);
    }
    if let Some(rows) = owned_literal_rows(expr) {
        return Some(rows);
    }
    let name = simple_ident(expr)?;
    match env.get(&name) {
        Some(Bound::Rows(rows)) => Some(rows.clone()),
        // A `vec!` bound as an expression (so a call can splice it)
        // is still a table when the loop names it without substitution.
        Some(Bound::Expr(expr)) => owned_literal_rows(expr),
        None => None,
    }
}

fn peel_group(pat: &Pat) -> &Pat {
    match pat {
        Pat::Type(typed) => peel_group(&typed.pat),
        Pat::Paren(paren) => peel_group(&paren.pat),
        other => other,
    }
}

fn peel_ref(pat: &Pat) -> &Pat {
    match peel_group(pat) {
        Pat::Reference(reference) => peel_ref(&reference.pat),
        other => other,
    }
}

/// A plain `name` or `mut name`, after type ascriptions and parentheses.
fn plain_ident(pat: &Pat) -> Option<&syn::Ident> {
    let Pat::Ident(ident) = peel_group(pat) else {
        return None;
    };
    if !ident.attrs.is_empty() || ident.by_ref.is_some() || ident.subpat.is_some() {
        return None;
    }
    Some(&ident.ident)
}

fn simple_ident(expr: &RustExpr) -> Option<String> {
    let RustExpr::Path(path) = strip(expr) else {
        return None;
    };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return None;
    }
    path.path.get_ident().map(ToString::to_string)
}

/// A scalar literal the assertion reader can accept: bool, integer (optionally negated), string, `None`, `Some(bool)`, or `Enum::Variant`.
fn is_value_literal(expr: &RustExpr) -> bool {
    let expr = strip(expr);
    if let RustExpr::Unary(unary) = expr
        && unary.attrs.is_empty()
        && matches!(unary.op, UnOp::Neg(_))
    {
        return matches!(strip(&unary.expr), RustExpr::Lit(literal)
            if literal.attrs.is_empty() && matches!(literal.lit, Lit::Int(_)));
    }
    if bool_literal(expr).is_ok()
        || string_literal(expr).is_some()
        || option_literal(expr).is_some()
    {
        return true;
    }
    if let RustExpr::Lit(literal) = expr
        && literal.attrs.is_empty()
        && matches!(literal.lit, Lit::Int(_))
    {
        return true;
    }
    if let RustExpr::Path(path) = expr
        && path.attrs.is_empty()
        && path.qself.is_none()
        && path.path.segments.len() == 2
        && path
            .path
            .segments
            .iter()
            .all(|segment| matches!(segment.arguments, syn::PathArguments::None))
    {
        return true;
    }
    false
}

fn owned_literal_rows(expr: &RustExpr) -> Option<Vec<RustExpr>> {
    match strip(expr) {
        RustExpr::Array(array) => Some(array.elems.iter().cloned().collect()),
        other => vec_elements(other),
    }
}

fn vec_elements(expr: &RustExpr) -> Option<Vec<RustExpr>> {
    let RustExpr::Macro(invocation) = expr else {
        return None;
    };
    let segment = invocation.mac.path.segments.last()?;
    if segment.ident != "vec" || !matches!(segment.arguments, syn::PathArguments::None) {
        return None;
    }
    let parsed = Punctuated::<RustExpr, Token![,]>::parse_terminated
        .parse2(invocation.mac.tokens.clone())
        .ok()?;
    Some(parsed.into_iter().collect())
}

/// The receiver of a bare `.iter()` or `.into_iter()` call.
fn iter_receiver(expr: &RustExpr) -> Option<&RustExpr> {
    let RustExpr::MethodCall(call) = expr else {
        return None;
    };
    if !call.args.is_empty() {
        return None;
    }
    if call.method != "iter" && call.method != "into_iter" {
        return None;
    }
    Some(&call.receiver)
}

fn expr_mentions(expr: &RustExpr, scope: &Scope, target: &str) -> bool {
    let mut visitor = TargetMention {
        scope,
        target,
        found: false,
        method_calls: false,
    };
    visitor.visit_expr(expr);
    visitor.found
}

fn block_calls_helper(block: &syn::Block, scope: &Scope) -> bool {
    struct Walk<'a> {
        scope: &'a Scope,
        found: bool,
    }
    impl<'ast> Visit<'ast> for Walk<'_> {
        fn visit_expr(&mut self, expr: &'ast RustExpr) {
            if self.found {
                return;
            }
            if calls_helper(expr, self.scope) {
                self.found = true;
                return;
            }
            syn::visit::visit_expr(self, expr);
        }
    }
    let mut walk = Walk {
        scope,
        found: false,
    };
    walk.visit_block(block);
    walk.found
}

fn block_uses_target_binding(block: &syn::Block, scope: &Scope, env: &Env, target: &str) -> bool {
    struct Walk<'a> {
        scope: &'a Scope,
        env: &'a Env,
        target: &'a str,
        found: bool,
    }
    impl<'ast> Visit<'ast> for Walk<'_> {
        fn visit_expr(&mut self, expr: &'ast RustExpr) {
            if self.found {
                return;
            }
            if let Some(name) = simple_ident(expr)
                && self
                    .env
                    .get(&name)
                    .is_some_and(|bound| bound.involves_target(self.scope, self.target))
            {
                self.found = true;
                return;
            }
            syn::visit::visit_expr(self, expr);
        }
    }
    let mut walk = Walk {
        scope,
        env,
        target,
        found: false,
    };
    walk.visit_block(block);
    walk.found
}

/// The assertion macros the reader models.
enum AssertionKind {
    /// `assert_eq!` (positive) or `assert_ne!` (negative).
    Equality { negative: bool },
    /// `assert!` around a call.
    Plain,
}

fn assert_kind(mac: &Macro) -> Option<AssertionKind> {
    let segment = mac.path.segments.last()?;
    if !matches!(segment.arguments, syn::PathArguments::None) {
        return None;
    }
    match segment.ident.to_string().as_str() {
        "assert_eq" => Some(AssertionKind::Equality { negative: false }),
        "assert_ne" => Some(AssertionKind::Equality { negative: true }),
        "assert" => Some(AssertionKind::Plain),
        _ => None,
    }
}

/// Whether a function carries an attribute whose path ends in the given name (`test`, `should_panic`, a framework's marker, ...).
fn has_attr(function: &ItemFn, name: &str) -> bool {
    function.attrs.iter().any(|attr| {
        attr.path()
            .segments
            .last()
            .is_some_and(|segment| segment.ident == name)
    })
}

/// Whether a function is a test: any attribute path ending in `test`, which covers `#[test]` and framework spellings such as `#[tokio::test]`.
pub(crate) fn is_test_fn(function: &ItemFn) -> bool {
    has_attr(function, "test")
}

/// Attribute frameworks that generate or parameterize a test, with the reason their tests are skipped.
const TEST_FRAMEWORKS: [(&str, SkippedReason); 4] = [
    ("rstest", SkippedReason::MacroGenerated),
    ("case", SkippedReason::MacroGenerated),
    ("test_case", SkippedReason::MacroGenerated),
    ("quickcheck", SkippedReason::PropertyTest),
];

/// Whether a function is read as a test rather than as a helper:
fn is_test_like(function: &ItemFn) -> bool {
    is_test_fn(function)
        || has_attr(function, "should_panic")
        || TEST_FRAMEWORKS
            .iter()
            .any(|(framework, _)| has_attr(function, framework))
}

/// Collects the `use ... as ...` aliases of one module.
fn collect_aliases(tree: &syn::UseTree, aliases: &mut HashMap<String, String>) {
    match tree {
        syn::UseTree::Rename(rename) => {
            aliases.insert(rename.rename.to_string(), rename.ident.to_string());
        }
        syn::UseTree::Path(path) => collect_aliases(&path.tree, aliases),
        syn::UseTree::Group(group) => {
            for item in &group.items {
                collect_aliases(item, aliases);
            }
        }
        syn::UseTree::Name(_) | syn::UseTree::Glob(_) => {}
    }
}

/// Registers a non-test function in the scope: as an inlinable helper when its body is a single assertion involving the target, or as tainted when its body involves the target in any other shape (calls to it from tests are then reported as skipped).
fn register_helper(function: &ItemFn, scope: &mut Scope, target: &str, method_calls: bool) {
    let name = function.sig.ident.to_string();
    if let Some(helper) = single_assertion_helper(function, scope, target) {
        scope.helpers.insert(name, helper);
        return;
    }
    let mut visitor = TargetMention {
        scope,
        target,
        found: false,
        method_calls,
    };
    visitor.visit_block(&function.block);
    if visitor.found {
        scope.tainted.insert(name);
    }
}

fn single_assertion_helper(function: &ItemFn, scope: &Scope, target: &str) -> Option<Helper> {
    let mut params = Vec::new();
    for arg in &function.sig.inputs {
        let FnArg::Typed(arg) = arg else {
            return None;
        };
        let Pat::Ident(pattern) = arg.pat.as_ref() else {
            return None;
        };
        params.push(pattern.ident.to_string());
    }
    let [statement] = function.block.stmts.as_slice() else {
        return None;
    };
    let mac = match statement {
        Stmt::Macro(statement) if statement.attrs.is_empty() => &statement.mac,
        Stmt::Expr(RustExpr::Macro(expression), _) if expression.attrs.is_empty() => {
            &expression.mac
        }
        _ => return None,
    };
    if assert_kind(mac).is_none() || !tokens_mention_target(&mac.tokens, scope, target) {
        return None;
    }
    Some(Helper {
        params,
        assertion: mac.clone(),
    })
}

/// Whether a name, followed through the module's aliases, resolves to the target function.
fn resolves_to_target(name: &str, scope: &Scope, target: &str) -> bool {
    let mut current: &str = name;
    for _ in 0..=scope.aliases.len() {
        if same_name(current, target) {
            return true;
        }
        let Some(next) = scope.aliases.get(current) else {
            return false;
        };
        current = next;
    }
    false
}

/// The callee name of a direct call: the single identifier of the path, or its last segment for a qualified spelling such as `super::f` or a turbofish spelling such as `f::<i64>`.
fn callee_name(func: &RustExpr) -> Option<String> {
    let RustExpr::Path(path) = func else {
        return None;
    };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return None;
    }
    if let Some(ident) = path.path.get_ident() {
        return Some(ident.to_string());
    }
    let segment = path.path.segments.last()?;
    // `f::<T>(...)` is a call of `f`. Parenthesized arguments are a
    // `Fn(...)` type, not a turbofish, and do not name a function.
    if matches!(segment.arguments, PathArguments::Parenthesized(_)) {
        return None;
    }
    Some(segment.ident.to_string())
}

/// If an expression is a direct call to the target (through an alias, if any), the call itself.
fn as_target_call<'e>(
    expr: &'e RustExpr,
    scope: &Scope,
    target: &Signature,
) -> Option<&'e ExprCall> {
    let RustExpr::Call(call) = strip(expr) else {
        return None;
    };
    if !call.attrs.is_empty() {
        return None;
    }
    let name = callee_name(&call.func)?;
    resolves_to_target(&name, scope, target.name()).then_some(call)
}

/// Whether an expression is a call to a helper (inlinable or tainted) of the scope, directly or through an alias.
fn calls_helper(expr: &RustExpr, scope: &Scope) -> bool {
    let RustExpr::Call(call) = strip(expr) else {
        return false;
    };
    let Some(name) = callee_name(&call.func) else {
        return false;
    };
    scope.helpers.contains_key(&name)
        || scope.tainted.contains(&name)
        || scope.aliases.get(&name).is_some_and(|original| {
            scope.helpers.contains_key(original) || scope.tainted.contains(original)
        })
}

/// Strips parentheses and invisible groups around an expression.
fn strip(expr: &RustExpr) -> &RustExpr {
    match expr {
        RustExpr::Paren(paren) => strip(&paren.expr),
        RustExpr::Group(group) => strip(&group.expr),
        other => other,
    }
}

/// Whether a token stream mentions the target, by name or through an alias, anywhere in its token trees.
fn tokens_mention_target(tokens: &proc_macro2::TokenStream, scope: &Scope, target: &str) -> bool {
    tokens.clone().into_iter().any(|tree| match tree {
        proc_macro2::TokenTree::Ident(ident) => {
            resolves_to_target(&ident.to_string(), scope, target)
        }
        proc_macro2::TokenTree::Group(group) => {
            tokens_mention_target(&group.stream(), scope, target)
        }
        _ => false,
    })
}

/// Finds calls to the target (and macros whose tokens mention it).
///
/// `method_calls` also treats `receiver.target(...)` as a mention.
/// Free-function reading leaves it false, so a method of the same
/// name is not a call of the free function.
struct TargetMention<'a> {
    scope: &'a Scope,
    target: &'a str,
    found: bool,
    method_calls: bool,
}

impl<'ast> Visit<'ast> for TargetMention<'_> {
    fn visit_expr_call(&mut self, node: &'ast ExprCall) {
        if callee_name(&node.func)
            .is_some_and(|name| resolves_to_target(&name, self.scope, self.target))
        {
            self.found = true;
        }
        syn::visit::visit_expr_call(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        if self.method_calls && same_name(&node.method.to_string(), self.target) {
            self.found = true;
        }
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_macro(&mut self, node: &'ast Macro) {
        if tokens_mention_target(&node.tokens, self.scope, self.target) {
            self.found = true;
        }
    }
}

/// Replaces a helper's parameter names with the expressions of one call site.
struct Substitution<'a> {
    values: &'a HashMap<String, RustExpr>,
}

impl VisitMut for Substitution<'_> {
    fn visit_expr_mut(&mut self, node: &mut RustExpr) {
        if let RustExpr::Path(path) = node
            && path.attrs.is_empty()
            && path.qself.is_none()
            && let Some(ident) = path.path.get_ident()
            && let Some(replacement) = self.values.get(&ident.to_string())
        {
            *node = replacement.clone();
            return;
        }
        syn::visit_mut::visit_expr_mut(self, node);
    }
}

fn substitute(expr: &mut RustExpr, values: &HashMap<String, RustExpr>) {
    Substitution { values }.visit_expr_mut(expr);
}

fn bare_segment_name(segment: &syn::PathSegment) -> Option<String> {
    if matches!(segment.arguments, PathArguments::None) {
        Some(segment.ident.to_string())
    } else {
        None
    }
}

/// `Type::name` or `name`, with no turbofish.
fn constructor_name(func: &RustExpr, type_name: &str) -> Option<String> {
    let RustExpr::Path(path) = func else {
        return None;
    };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return None;
    }
    let mut segments = path.path.segments.iter();
    let first = bare_segment_name(segments.next()?)?;
    match segments.next() {
        None => Some(first),
        Some(second) if segments.next().is_none() && same_name(&first, type_name) => {
            bare_segment_name(second)
        }
        Some(_) => None,
    }
}

/// Replaces `Type::ctor(...)` with the struct literal that `ctor` returns.
///
/// A call that is not such a constructor is returned unchanged.
fn inline_receiver(expr: &RustExpr, tables: &ReceiverTables) -> RustExpr {
    let expr = strip(expr);
    let RustExpr::Call(call) = expr else {
        return expr.clone();
    };
    if !call.attrs.is_empty() {
        return expr.clone();
    }
    let Some(name) = constructor_name(&call.func, &tables.type_name) else {
        return expr.clone();
    };
    let mut matched = None;
    for template in &tables.constructors {
        if !same_name(&template.name, &name) || template.params.len() != call.args.len() {
            continue;
        }
        if matched.is_some() {
            return expr.clone();
        }
        matched = Some(template);
    }
    let Some(template) = matched else {
        return expr.clone();
    };
    let substitution: HashMap<String, RustExpr> = template
        .params
        .iter()
        .cloned()
        .zip(call.args.iter().cloned())
        .collect();
    let mut body = template.body.clone();
    if !substitution.is_empty() {
        substitute(&mut body, &substitution);
    }
    body
}

fn call_with_receiver(
    name: &syn::Ident,
    receiver: RustExpr,
    args: &Punctuated<RustExpr, Token![,]>,
) -> ExprCall {
    let mut call_args = Punctuated::new();
    call_args.push(receiver);
    for arg in args {
        call_args.push(arg.clone());
    }
    ExprCall {
        attrs: Vec::new(),
        func: Box::new(RustExpr::Path(syn::ExprPath {
            attrs: Vec::new(),
            qself: None,
            path: syn::Path::from(name.clone()),
        })),
        paren_token: syn::token::Paren::default(),
        args: call_args,
    }
}

/// Reads one declared argument according to its shape, consuming the analysis types that shape owns.
fn read_shaped<'a>(
    argument: &RustExpr,
    shape: &ArgShape,
    types: &'a [Ty],
) -> Result<(Vec<Value>, &'a [Ty]), SkippedReason> {
    match shape {
        ArgShape::Leaf => {
            let (ty, rest) = types
                .split_first()
                .ok_or(SkippedReason::NonLiteralArguments)?;
            let value = read_argument(argument, ty)?;
            Ok((vec![value], rest))
        }
        ArgShape::Struct { name, fields } => read_struct_literal(argument, name, fields, types),
        ArgShape::Tuple(elements) => read_tuple_literal(argument, elements, types),
        ArgShape::Array(elements) => read_array_literal(argument, elements, types),
        ArgShape::Ref(inner) => read_ref_literal(argument, inner, types),
        ArgShape::Slice => read_slice_argument(argument, types),
    }
}

/// Reads `(literal, ...)` in element order, including a one-element tuple written with a trailing comma.
fn read_tuple_literal<'a>(
    argument: &RustExpr,
    elements: &[ArgShape],
    mut types: &'a [Ty],
) -> Result<(Vec<Value>, &'a [Ty]), SkippedReason> {
    let RustExpr::Tuple(literal) = strip(argument) else {
        return Err(SkippedReason::NonLiteralArguments);
    };
    if !literal.attrs.is_empty() || literal.elems.len() != elements.len() {
        return Err(SkippedReason::NonLiteralArguments);
    }
    let mut values = Vec::new();
    for (element, shape) in literal.elems.iter().zip(elements) {
        let (read, rest) = read_shaped(element, shape, types)?;
        values.extend(read);
        types = rest;
    }
    Ok((values, types))
}

/// Reads `[a, b, ...]` or the repeat form `[value; N]`.
fn read_array_literal<'a>(
    argument: &RustExpr,
    elements: &[ArgShape],
    mut types: &'a [Ty],
) -> Result<(Vec<Value>, &'a [Ty]), SkippedReason> {
    match strip(argument) {
        RustExpr::Array(literal) => {
            if !literal.attrs.is_empty() || literal.elems.len() != elements.len() {
                return Err(SkippedReason::NonLiteralArguments);
            }
            let mut values = Vec::new();
            for (element, shape) in literal.elems.iter().zip(elements) {
                let (read, rest) = read_shaped(element, shape, types)?;
                values.extend(read);
                types = rest;
            }
            Ok((values, types))
        }
        RustExpr::Repeat(repeat) => {
            if !repeat.attrs.is_empty() {
                return Err(SkippedReason::NonLiteralArguments);
            }
            let Some(len) = literal_index(&repeat.len).and_then(|len| usize::try_from(len).ok())
            else {
                return Err(SkippedReason::NonLiteralArguments);
            };
            if len != elements.len() {
                return Err(SkippedReason::NonLiteralArguments);
            }
            let mut values = Vec::new();
            for shape in elements {
                let (read, rest) = read_shaped(&repeat.expr, shape, types)?;
                values.extend(read);
                types = rest;
            }
            Ok((values, types))
        }
        _ => Err(SkippedReason::NonLiteralArguments),
    }
}

/// Reads `&literal`. A mutable reference is not a value of `&T`.
fn read_ref_literal<'a>(
    argument: &RustExpr,
    inner: &ArgShape,
    types: &'a [Ty],
) -> Result<(Vec<Value>, &'a [Ty]), SkippedReason> {
    let RustExpr::Reference(reference) = strip(argument) else {
        return Err(SkippedReason::NonLiteralArguments);
    };
    if !reference.attrs.is_empty() || reference.mutability.is_some() {
        return Err(SkippedReason::NonLiteralArguments);
    }
    read_shaped(&reference.expr, inner, types)
}

/// Reads `Name { field: literal, ... }` in declaration order.
fn read_struct_literal<'a>(
    argument: &RustExpr,
    name: &str,
    fields: &[(String, ArgShape)],
    mut types: &'a [Ty],
) -> Result<(Vec<Value>, &'a [Ty]), SkippedReason> {
    let RustExpr::Struct(literal) = strip(argument) else {
        return Err(SkippedReason::NonLiteralArguments);
    };
    if literal.dot2_token.is_some() || literal.rest.is_some() {
        return Err(SkippedReason::StructUpdate);
    }
    if !literal.attrs.is_empty() || literal.qself.is_some() {
        return Err(SkippedReason::NonLiteralArguments);
    }
    let Some(ident) = literal.path.get_ident() else {
        return Err(SkippedReason::NonLiteralArguments);
    };
    if !same_name(&ident.to_string(), name) || literal.fields.len() != fields.len() {
        return Err(SkippedReason::NonLiteralArguments);
    }
    let mut values = Vec::new();
    for (field_name, field_shape) in fields {
        let mut found = None;
        for field in &literal.fields {
            let syn::Member::Named(member) = &field.member else {
                return Err(SkippedReason::NonLiteralArguments);
            };
            if !same_name(&member.to_string(), field_name) {
                continue;
            }
            if found.is_some() || !field.attrs.is_empty() {
                return Err(SkippedReason::NonLiteralArguments);
            }
            found = Some(&field.expr);
        }
        let Some(expr) = found else {
            return Err(SkippedReason::NonLiteralArguments);
        };
        let (read, rest) = read_shaped(expr, field_shape, types)?;
        values.extend(read);
        types = rest;
    }
    Ok((values, types))
}

/// Reads one call argument as a literal value of the parameter's type.
fn input_value(argument: &RustExpr, ty: &Ty) -> Option<Value> {
    match ty {
        Ty::Bool => bool_literal(argument).ok().map(Value::Bool),
        Ty::Option(inner) if inner.is_bool() => option_literal(argument),
        Ty::Option(inner) if inner.is_int() => option_int_literal(argument, inner),
        Ty::Enum { .. } => enum_literal(argument, ty),
        Ty::Int { .. } => int_literal(argument, ty).map(Value::Int),
        Ty::Str => string_literal(argument).map(Value::Str),
        Ty::String => owned_string_literal(argument),
        Ty::Char => char_literal(argument).map(Value::Char),
        Ty::Float { width } => match float_token_status(argument, *width) {
            FloatToken::Point(point) => Some(Value::Float(point)),
            FloatToken::NonFinite | FloatToken::Absent => None,
        },
        Ty::Option(_) if ty.is_nested_option_int() => nest_int_literal(argument, ty),
        Ty::Option(_) if ty.is_flat_option() => flat_option_literal(argument, ty),
        Ty::Result { ok, err } => result_literal(argument, ok, err),
        Ty::Unit => unit_literal(argument).then_some(Value::Unit),
        Ty::Record { .. } => record_literal(argument, ty),
        Ty::Slice { .. } | Ty::Option(_) => None,
    }
}

/// Repeated slice literals longer than this are not allocated.
const SLICE_REPEAT_CAP: usize = 100_000;

/// String observations other than `==` / `!=` with a string literal.
const STRING_PURITY: &str = "String is compared only with string literals; len, starts_with, chars, and other observations are outside that lowering";

/// Float observations other than `==` / `!=` with a finite float literal.
const FLOAT_PURITY: &str = "a float is compared only with finite float literals; ordering, arithmetic, casts, and other observations are outside that lowering";

/// Equality against NaN. NaN is not a point, and the comparison does not split a cell.
const FLOAT_NAN: &str = "NaN is not a float point";

/// Equality against an infinity, or a literal that overflows to one.
const FLOAT_NON_FINITE: &str = "infinity is not a float point";

/// What a float-shaped expression contributed to a point predicate.
enum FloatToken {
    /// A finite point at the parameter's width.
    Point(FloatPoint),
    /// A float literal or infinity path that is not a point.
    NonFinite,
    /// Not a float literal of this width.
    Absent,
}

/// `f32::NAN` / `f64::NAN`, optionally under `std` or `core`.
enum FloatPathKind {
    Nan,
    Infinity,
}

/// Reads one call argument.
fn read_argument(argument: &RustExpr, ty: &Ty) -> Result<Value, SkippedReason> {
    if ty.is_float() && float_argument_is_non_finite(argument, ty) {
        return Err(SkippedReason::NotAFloatPoint);
    }
    input_value(argument, ty).ok_or(SkippedReason::NonLiteralArguments)
}

/// Whether an expected-value error names NaN or infinity.
fn not_a_float_point(error: &FrontendError) -> bool {
    match error {
        FrontendError::Unsupported(reason) => reason.contains("not a float point"),
        FrontendError::Parse(_) => false,
    }
}

/// A test argument that is NaN, an infinity path, or a non-finite literal.
fn float_argument_is_non_finite(expr: &RustExpr, ty: &Ty) -> bool {
    if float_path_kind_expr(expr).is_some() {
        return true;
    }
    let Some(width) = ty.float_width() else {
        return false;
    };
    matches!(float_token_status(expr, width), FloatToken::NonFinite)
}

/// Why `expr` is not a finite float point of `ty`.
fn float_observation_reason(expr: &RustExpr, ty: &Ty) -> &'static str {
    match float_path_kind_expr(expr) {
        Some(FloatPathKind::Nan) => return FLOAT_NAN,
        Some(FloatPathKind::Infinity) => return FLOAT_NON_FINITE,
        None => {}
    }
    let Some(width) = ty.float_width() else {
        return FLOAT_PURITY;
    };
    match float_token_status(expr, width) {
        FloatToken::NonFinite => FLOAT_NON_FINITE,
        FloatToken::Point(_) | FloatToken::Absent => FLOAT_PURITY,
    }
}

/// A finite float literal of `width`, including a leading minus.
fn float_token_status(expr: &RustExpr, width: FloatWidth) -> FloatToken {
    match strip(expr) {
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Neg(_)) => {
            match float_token_status(&unary.expr, width) {
                FloatToken::Point(point) => point
                    .negated()
                    .map_or(FloatToken::NonFinite, FloatToken::Point),
                other => other,
            }
        }
        RustExpr::Lit(lit) if lit.attrs.is_empty() => float_lit_status(&lit.lit, width),
        _ => FloatToken::Absent,
    }
}

fn float_lit_status(lit: &Lit, width: FloatWidth) -> FloatToken {
    let Lit::Float(token) = lit else {
        return FloatToken::Absent;
    };
    let suffix = token.suffix();
    if !suffix.is_empty() && suffix != width.name() {
        return FloatToken::Absent;
    }
    let parsed = match width {
        FloatWidth::F32 => token
            .base10_parse::<f32>()
            .ok()
            .and_then(FloatPoint::try_from_f32),
        FloatWidth::F64 => token
            .base10_parse::<f64>()
            .ok()
            .and_then(FloatPoint::try_from_f64),
    };
    match parsed {
        Some(point) => FloatToken::Point(point),
        None if token.base10_parse::<f64>().is_ok() => FloatToken::NonFinite,
        None => FloatToken::Absent,
    }
}

/// The expected value of an `f32` or `f64` return: one finite literal.
fn float_expected(expr: &RustExpr, width: FloatWidth) -> Result<Value, FrontendError> {
    if matches!(float_path_kind_expr(expr), Some(FloatPathKind::Nan)) {
        return Err(unsupported(FLOAT_NAN));
    }
    if matches!(float_path_kind_expr(expr), Some(FloatPathKind::Infinity)) {
        return Err(unsupported(FLOAT_NON_FINITE));
    }
    match float_token_status(expr, width) {
        FloatToken::Point(point) => Ok(Value::Float(point)),
        FloatToken::NonFinite => Err(unsupported(FLOAT_NON_FINITE)),
        FloatToken::Absent => Err(unsupported(
            "expected a finite float literal as the expected value",
        )),
    }
}

fn float_path_kind_expr(expr: &RustExpr) -> Option<FloatPathKind> {
    let RustExpr::Path(path) = strip(expr) else {
        return None;
    };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return None;
    }
    float_path_kind(&path.path)
}

fn float_path_kind(path: &syn::Path) -> Option<FloatPathKind> {
    if path
        .segments
        .iter()
        .any(|segment| !matches!(segment.arguments, syn::PathArguments::None))
    {
        return None;
    }
    let names: Vec<String> = path
        .segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    let (type_name, assoc) = match names.as_slice() {
        [type_name, assoc] | ["std" | "core", type_name, assoc] => (*type_name, *assoc),
        _ => return None,
    };
    if type_name != "f32" && type_name != "f64" {
        return None;
    }
    match assoc {
        "NAN" => Some(FloatPathKind::Nan),
        "INFINITY" | "NEG_INFINITY" => Some(FloatPathKind::Infinity),
        _ => None,
    }
}

/// Whether `expr` observes an `f32` or `f64` parameter, including through a cast, a method, or arithmetic wrapped around it.
fn mentions_float_param(expr: &RustExpr, signature: &Signature) -> bool {
    match strip(expr) {
        RustExpr::Path(_) => float_param(expr, signature).is_some(),
        RustExpr::Unary(unary) => mentions_float_param(&unary.expr, signature),
        RustExpr::Cast(cast) => mentions_float_param(&cast.expr, signature),
        RustExpr::Paren(paren) => mentions_float_param(&paren.expr, signature),
        RustExpr::Group(group) => mentions_float_param(&group.expr, signature),
        RustExpr::Binary(binary) => {
            mentions_float_param(&binary.left, signature)
                || mentions_float_param(&binary.right, signature)
        }
        RustExpr::MethodCall(call) => {
            float_param(&call.receiver, signature).is_some()
                || call
                    .args
                    .iter()
                    .any(|arg| mentions_float_param(arg, signature))
        }
        RustExpr::Call(call) => call
            .args
            .iter()
            .any(|arg| mentions_float_param(arg, signature)),
        RustExpr::Reference(reference) => mentions_float_param(&reference.expr, signature),
        _ => false,
    }
}

/// Index of an `f32` or `f64` parameter named by `expr`.
fn float_param(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let name = axis_name(expr)?;
    let index = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))?;
    signature
        .param_types()
        .get(index)
        .is_some_and(Ty::is_float)
        .then_some(index)
}

/// Detail shared by slice observations this tool does not decompose.
const POSITION_LIMIT: &str =
    "indexing a slice observes a position this tool does not decompose; 位置と順列の分解は作らない";

/// A `contains(&key)` atom mixed with anything else.
const RELATION_MIX: &str = "xs.contains(&key) is read only when the body is that comparison alone and key is not observed elsewhere";

fn condition_error() -> FrontendError {
    unsupported(
        "expected a parameter, Boolean literal, !, &&, ||, parentheses, or a match expression",
    )
}

fn tail_error(function: &ItemFn, signature: &Signature) -> FrontendError {
    let mut message = String::from("expected a single tail expression in the function body");
    if function_scans_slice(function, signature) {
        message.push_str("; 位置と順列の分解は作らない");
    }
    unsupported(message)
}

fn function_scans_slice(function: &ItemFn, signature: &Signature) -> bool {
    let mut scan = SliceScan {
        signature,
        found: false,
    };
    scan.visit_block(&function.block);
    scan.found
}

struct SliceScan<'a> {
    signature: &'a Signature,
    found: bool,
}

impl<'ast> Visit<'ast> for SliceScan<'_> {
    fn visit_expr(&mut self, expr: &'ast RustExpr) {
        if self.found {
            return;
        }
        match expr {
            RustExpr::Index(index) if slice_root(&index.expr, self.signature).is_some() => {
                // A literal index compared with a literal is a cell axis.
                // A variable index, and any index nested under this one,
                // stays a scan.
                if literal_index(&index.index).is_none() {
                    self.found = true;
                    return;
                }
                syn::visit::visit_expr(self, expr);
            }
            RustExpr::ForLoop(_) | RustExpr::While(_) | RustExpr::Loop(_)
                if rust_mentions_slice(expr, self.signature) =>
            {
                self.found = true;
            }
            _ => syn::visit::visit_expr(self, expr),
        }
    }
}

fn rust_mentions_slice(expr: &RustExpr, signature: &Signature) -> bool {
    let mut mention = SliceMention {
        signature,
        found: false,
    };
    mention.visit_expr(expr);
    mention.found
}

struct SliceMention<'a> {
    signature: &'a Signature,
    found: bool,
}

impl<'ast> Visit<'ast> for SliceMention<'_> {
    fn visit_expr(&mut self, expr: &'ast RustExpr) {
        if self.found {
            return;
        }
        if slice_param(expr, self.signature).is_some() {
            self.found = true;
            return;
        }
        syn::visit::visit_expr(self, expr);
    }
}

fn rejected_container(ty: &Type) -> Option<&'static str> {
    let Type::Path(path) = peel_type(ty) else {
        return None;
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return None;
    }
    let segment = path.path.segments.last()?;
    if segment.ident == "Box" {
        let PathArguments::AngleBracketed(arguments) = &segment.arguments else {
            return None;
        };
        let Some(GenericArgument::Type(inner)) = arguments.args.first() else {
            return None;
        };
        if matches!(peel_type(inner), Type::Slice(_)) {
            return Some("boxed slices are unsupported");
        }
    }
    None
}

fn expand_slice(name: &str, ty: &Type, enums: &[Ty]) -> Result<ExpandedParam, FrontendError> {
    let Type::Slice(slice) = peel_type(ty) else {
        return Err(unsupported(
            "bare slice parameters are unsupported; write a shared slice &[T]",
        ));
    };
    expand_sequence(name, &slice.elem, enums, SeqForm::Slice)
}

/// `Vec<T>` or, with [`SeqForm::RefVec`], the referent of `&Vec<T>`.
fn try_expand_vec(
    name: &str,
    ty: &Type,
    enums: &[Ty],
    form: SeqForm,
) -> Result<Option<ExpandedParam>, FrontendError> {
    let Some(element) = vec_type_argument(ty)? else {
        return Ok(None);
    };
    expand_sequence(name, element, enums, form).map(Some)
}

/// The `T` of a single-segment `Vec<T>`.
fn vec_type_argument(ty: &Type) -> Result<Option<&Type>, FrontendError> {
    let Type::Path(path) = peel_type(ty) else {
        return Ok(None);
    };
    if path.qself.is_some() || path.path.segments.len() != 1 {
        return Ok(None);
    }
    let Some(segment) = path.path.segments.last() else {
        return Ok(None);
    };
    if segment.ident != "Vec" {
        return Ok(None);
    }
    let PathArguments::AngleBracketed(arguments) = &segment.arguments else {
        return Err(unsupported("expected Vec<T> with one type argument"));
    };
    if arguments.args.len() != 1 {
        if arguments
            .args
            .iter()
            .any(|argument| matches!(argument, GenericArgument::Lifetime(_)))
        {
            return Err(unsupported("lifetime arguments on Vec are unsupported"));
        }
        return Err(unsupported("expected Vec<T> with one type argument"));
    }
    match arguments.args.first() {
        Some(GenericArgument::Type(element)) => Ok(Some(element)),
        Some(GenericArgument::Lifetime(_)) => {
            Err(unsupported("lifetime arguments on Vec are unsupported"))
        }
        Some(_) | None => Err(unsupported("expected Vec<T> with one type argument")),
    }
}

fn expand_sequence(
    name: &str,
    element: &Type,
    enums: &[Ty],
    form: SeqForm,
) -> Result<ExpandedParam, FrontendError> {
    let noun = match form {
        SeqForm::Slice => "slice",
        SeqForm::Vec | SeqForm::RefVec => "Vec",
    };
    let elem = slice_element_type(element, name, enums, noun)?;
    Ok(ExpandedParam {
        names: vec![name.to_owned()],
        types: vec![Ty::Slice {
            elem: Box::new(elem),
            form,
        }],
        literals: vec![Vec::new()],
        shape: ArgShape::Slice,
    })
}

fn slice_element_type(
    ty: &Type,
    name: &str,
    enums: &[Ty],
    noun: &str,
) -> Result<Ty, FrontendError> {
    let ty = peel_type(ty);
    if is_str_ref(ty) {
        return Err(unsupported(format!(
            "{noun} element of `&str` must be an integer or bool"
        )));
    }
    if matches!(
        ty,
        Type::Reference(_) | Type::Slice(_) | Type::Array(_) | Type::Tuple(_)
    ) {
        return Err(unsupported(format!(
            "{noun} element of `{name}` must be an integer or bool"
        )));
    }
    if let Type::Path(path) = ty
        && path
            .path
            .segments
            .last()
            .is_some_and(|segment| segment.ident == "Option")
    {
        return Err(unsupported(format!(
            "{noun} element of `Option` must be an integer or bool"
        )));
    }
    match parse_type(ty, name, enums, &[], &[]) {
        Ok(Ty::Bool) => Ok(Ty::Bool),
        Ok(ty @ Ty::Int { .. }) => Ok(ty),
        Ok(Ty::Enum {
            name: enum_name, ..
        }) => Err(unsupported(format!(
            "{noun} element of `{enum_name}` must be an integer or bool, not an enum"
        ))),
        Err(FrontendError::Unsupported(reason)) if reason.contains("does not fit in i128") => {
            Err(unsupported(reason))
        }
        Ok(_) | Err(FrontendError::Unsupported(_)) => Err(unsupported(format!(
            "{noun} element of `{name}` must be an integer or bool"
        ))),
        Err(parse @ FrontendError::Parse(_)) => Err(parse),
    }
}

pub(crate) fn char_literal(expr: &RustExpr) -> Option<char> {
    let RustExpr::Lit(literal) = strip_expr(expr) else {
        return None;
    };
    if !literal.attrs.is_empty() {
        return None;
    }
    let Lit::Char(value) = &literal.lit else {
        return None;
    };
    Some(value.value())
}

pub(crate) fn owned_string_literal(expr: &RustExpr) -> Option<Value> {
    match strip_expr(expr) {
        RustExpr::Call(call)
            if call.attrs.is_empty()
                && call.args.len() == 1
                && string_from_path(call.func.as_ref()) =>
        {
            let argument = call.args.first()?;
            string_literal(argument).map(Value::Str)
        }
        RustExpr::MethodCall(call)
            if call.attrs.is_empty()
                && call.turbofish.is_none()
                && call.args.is_empty()
                && (call.method == "to_string" || call.method == "to_owned") =>
        {
            string_literal(&call.receiver).map(Value::Str)
        }
        _ => None,
    }
}

fn string_from_path(func: &RustExpr) -> bool {
    let RustExpr::Path(path) = strip_expr(func) else {
        return false;
    };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return false;
    }
    // `String::from`, and the same call under a path prefix
    // (`std::string::String::from`, `alloc::string::String::from`).
    let mut segments = path.path.segments.iter();
    let Some(method) = segments.next_back() else {
        return false;
    };
    let Some(type_name) = segments.next_back() else {
        return false;
    };
    type_name.ident == "String" && method.ident == "from"
}

fn flat_option_literal(expr: &RustExpr, ty: &Ty) -> Option<Value> {
    let Ty::Option(inner) = ty else {
        return None;
    };
    match strip_expr(expr) {
        RustExpr::Path(path)
            if path.attrs.is_empty() && path.qself.is_none() && path_is_none(&path.path) =>
        {
            Some(Value::Fin(None))
        }
        RustExpr::Call(call)
            if call.attrs.is_empty()
                && call_named(call.func.as_ref(), "Some")
                && call.args.len() == 1 =>
        {
            let argument = call.args.first()?;
            let payload = input_value(argument, inner)?;
            Some(Value::Fin(Some(Box::new(payload))))
        }
        _ => None,
    }
}

fn nest_int_literal(expr: &RustExpr, ty: &Ty) -> Option<Value> {
    let Ty::Option(mid) = ty else {
        return None;
    };
    let Ty::Option(payload) = mid.as_ref() else {
        return None;
    };
    match strip_expr(expr) {
        RustExpr::Path(path)
            if path.attrs.is_empty() && path.qself.is_none() && path_is_none(&path.path) =>
        {
            Some(Value::NestInt(None))
        }
        RustExpr::Call(call)
            if call.attrs.is_empty()
                && call_named(call.func.as_ref(), "Some")
                && call.args.len() == 1 =>
        {
            let argument = call.args.first()?;
            match strip_expr(argument) {
                RustExpr::Path(path)
                    if path.attrs.is_empty()
                        && path.qself.is_none()
                        && path_is_none(&path.path) =>
                {
                    Some(Value::NestInt(Some(None)))
                }
                RustExpr::Call(inner)
                    if inner.attrs.is_empty()
                        && call_named(inner.func.as_ref(), "Some")
                        && inner.args.len() == 1 =>
                {
                    let number = inner
                        .args
                        .first()
                        .and_then(|argument| int_literal(argument, payload))?;
                    Some(Value::NestInt(Some(Some(number))))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn string_param(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let name = axis_name(expr)?;
    let index = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))?;
    signature
        .param_types()
        .get(index)
        .is_some_and(Ty::is_string)
        .then_some(index)
}

fn char_param(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let expr = match strip_expr(expr) {
        RustExpr::Reference(reference)
            if reference.attrs.is_empty() && reference.mutability.is_none() =>
        {
            strip_expr(&reference.expr)
        }
        other => other,
    };
    let name = axis_name(expr)?;
    let index = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))?;
    signature
        .param_types()
        .get(index)
        .is_some_and(Ty::is_char)
        .then_some(index)
}

fn char_range_contains(
    call: &syn::ExprMethodCall,
    signature: &Signature,
) -> Result<Option<Expr>, FrontendError> {
    let Some((start, end, limits)) = char_range_expr(&call.receiver) else {
        return Ok(None);
    };
    if call.args.len() != 1 {
        return Err(unsupported(
            "a char range contains expects one char parameter",
        ));
    }
    let Some(argument) = call.args.first() else {
        return Err(unsupported(
            "a char range contains expects one char parameter",
        ));
    };
    let Some(index) = char_param(argument, signature) else {
        return Err(unsupported(
            "a char range contains expects one char parameter",
        ));
    };
    let mut parts = Vec::new();
    if let Some(start) = start {
        parts.push(Expr::Cmp(index, CmpOp::Ge, crate::ir::code_point(start)));
    }
    if let Some(end) = end {
        let op = match limits {
            syn::RangeLimits::Closed(_) => CmpOp::Le,
            syn::RangeLimits::HalfOpen(_) => CmpOp::Lt,
        };
        parts.push(Expr::Cmp(index, op, crate::ir::code_point(end)));
    }
    let Some(predicate) = conjoin(parts) else {
        return Err(unsupported("expected a bounded char range"));
    };
    Ok(Some(predicate))
}

fn char_range_expr(expr: &RustExpr) -> Option<(Option<char>, Option<char>, syn::RangeLimits)> {
    let RustExpr::Range(range) = strip_expr(expr) else {
        return None;
    };
    if !range.attrs.is_empty() {
        return None;
    }
    let start = match &range.start {
        None => None,
        Some(bound) => Some(char_literal(bound)?),
    };
    let end = match &range.end {
        None => None,
        Some(bound) => Some(char_literal(bound)?),
    };
    if start.is_none() && end.is_none() {
        return None;
    }
    Some((start, end, range.limits))
}

fn parse_field_atom(field: &syn::ExprField, signature: &Signature) -> Result<Expr, FrontendError> {
    if !field.attrs.is_empty() {
        return Err(condition_error());
    }
    if string_param(&field.base, signature).is_some() {
        return Err(unsupported(STRING_PURITY));
    }
    if float_param(&field.base, signature).is_some() {
        return Err(unsupported(FLOAT_PURITY));
    }
    if slice_root(&field.base, signature).is_some() {
        let member = match &field.member {
            syn::Member::Named(name) => name.to_string(),
            syn::Member::Unnamed(index) => index.index.to_string(),
        };
        return Err(unsupported(format!(
            "field `{member}` on a slice is not a supported observation"
        )));
    }
    param_var(&RustExpr::Field(field.clone()), signature)
}

fn parse_index_atom(index: &syn::ExprIndex, signature: &Signature) -> Result<Expr, FrontendError> {
    if !index.attrs.is_empty() {
        return Err(condition_error());
    }
    if string_param(&index.expr, signature).is_some() {
        return Err(unsupported(STRING_PURITY));
    }
    if float_param(&index.expr, signature).is_some() {
        return Err(unsupported(FLOAT_PURITY));
    }
    if slice_root(&index.expr, signature).is_some() {
        return Err(unsupported(POSITION_LIMIT));
    }
    param_var(&RustExpr::Index(index.clone()), signature)
}

fn parse_method_atom(
    call: &syn::ExprMethodCall,
    signature: &Signature,
) -> Result<Expr, FrontendError> {
    if let Some(expr) = parse_tag_method(call, signature)? {
        return Ok(expr);
    }
    if let Some(expr) = int_method_atom(call, signature)? {
        return Ok(expr);
    }
    let name = call.method.to_string();
    if name == "contains"
        && let Some(expr) = char_range_contains(call, signature)?
    {
        return Ok(expr);
    }
    if string_param(&call.receiver, signature).is_some() {
        return Err(unsupported(format!(
            "String is compared only with string literals; method `{name}` is outside that lowering"
        )));
    }
    if float_param(&call.receiver, signature).is_some() {
        return Err(unsupported(FLOAT_PURITY));
    }
    if name == "all" || name == "any" {
        if let Some(param) = exact_iter(&call.receiver, signature) {
            return parse_quant(call, param, signature);
        }
        if slice_root(&call.receiver, signature).is_some() {
            return Err(unsupported(POSITION_LIMIT));
        }
    }
    let Some(param) = slice_param(&call.receiver, signature) else {
        if slice_root(&call.receiver, signature).is_some() {
            return Err(unsupported(POSITION_LIMIT));
        }
        return Err(condition_error());
    };
    if call.turbofish.is_some() {
        return Err(unsupported(format!(
            "method `{name}` on a slice is not a supported observation"
        )));
    }
    match name.as_str() {
        "is_empty" if call.args.is_empty() => Ok(Expr::LenEq { param, value: 0 }),
        "is_sorted" if call.args.is_empty() => Ok(Expr::Sorted(param)),
        "is_sorted_by" => parse_sorted_by(call, param),
        "contains" => parse_contains(call, param, signature),
        "len" if call.args.is_empty() => Err(unsupported(
            "slice length is read as a value, not as a comparison",
        )),
        "windows" | "first" | "last" | "filter" | "map" | "fold" | "iter" => {
            Err(unsupported(POSITION_LIMIT))
        }
        _ => Err(unsupported(format!(
            "method `{name}` on a slice is not a supported observation"
        ))),
    }
}

fn exact_iter(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let RustExpr::MethodCall(call) = strip_expr(expr) else {
        return None;
    };
    if !call.attrs.is_empty()
        || call.turbofish.is_some()
        || call.method != "iter"
        || !call.args.is_empty()
    {
        return None;
    }
    slice_param(&call.receiver, signature)
}

fn slice_param(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let name = axis_name(expr)?;
    let index = signature
        .params()
        .iter()
        .position(|param| same_name(param, &name))?;
    signature
        .param_types()
        .get(index)
        .is_some_and(|ty| matches!(ty, Ty::Slice { .. }))
        .then_some(index)
}

fn slice_root(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    match strip_expr(expr) {
        RustExpr::Reference(reference) if reference.attrs.is_empty() => {
            slice_root(&reference.expr, signature)
        }
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Deref(_)) => {
            slice_root(&unary.expr, signature)
        }
        RustExpr::Path(_) => slice_param(expr, signature),
        RustExpr::MethodCall(call) if call.attrs.is_empty() => {
            slice_root(&call.receiver, signature)
        }
        RustExpr::Field(field) if field.attrs.is_empty() => slice_root(&field.base, signature),
        RustExpr::Index(index) if index.attrs.is_empty() => slice_root(&index.expr, signature),
        _ => None,
    }
}

fn parse_order_or_len(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    op: CmpOp,
) -> Result<Expr, FrontendError> {
    if let Some(expr) = parse_len_cmp(left, right, signature, op)? {
        return Ok(expr);
    }
    if let Some(expr) = parse_index_order(left, right, signature, op)? {
        return Ok(expr);
    }
    if let Some(expr) = parse_method_ordering(left, right, signature, op)? {
        return Ok(expr);
    }
    if let Some(reason) =
        slice_side_reason(left, signature).or_else(|| slice_side_reason(right, signature))
    {
        return Err(unsupported(reason));
    }
    parse_ordering_predicate(left, right, signature, op)
}

fn parse_len_cmp(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    op: CmpOp,
) -> Result<Option<Expr>, FrontendError> {
    let Some((param, literal, mirrored)) = length_sides(left, right, signature)? else {
        return Ok(None);
    };
    let value = length_value(literal)?;
    let op = if mirrored { op.flipped() } else { op };
    Ok(Some(Expr::LenCmp { param, op, value }))
}

fn parse_len_eq(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Option<Expr>, FrontendError> {
    let Some((param, literal, _)) = length_sides(left, right, signature)? else {
        return Ok(None);
    };
    let value = length_value(literal)?;
    let eq = Expr::LenEq { param, value };
    Ok(Some(if negate { Expr::Not(Box::new(eq)) } else { eq }))
}

fn length_sides<'a>(
    left: &'a RustExpr,
    right: &'a RustExpr,
    signature: &Signature,
) -> Result<Option<(usize, &'a RustExpr, bool)>, FrontendError> {
    match (len_param(left, signature), len_param(right, signature)) {
        (None, None) => Ok(None),
        (Some(_), Some(_)) => Err(unsupported(
            "slice length is only compared with an integer literal",
        )),
        (Some(param), None) => Ok(Some((param, right, false))),
        (None, Some(param)) => Ok(Some((param, left, true))),
    }
}

fn len_param(expr: &RustExpr, signature: &Signature) -> Option<usize> {
    let RustExpr::MethodCall(call) = strip_expr(expr) else {
        return None;
    };
    if !call.attrs.is_empty()
        || call.turbofish.is_some()
        || call.method != "len"
        || !call.args.is_empty()
    {
        return None;
    }
    slice_param(&call.receiver, signature)
}

fn length_value(expr: &RustExpr) -> Result<i128, FrontendError> {
    if bool_literal(expr).is_ok() {
        return Err(unsupported(
            "slice length is read as a value, not as a comparison",
        ));
    }
    let Some(value) = length_literal(expr) else {
        return Err(unsupported(
            "slice length is only compared with an integer literal",
        ));
    };
    if value < 0 {
        return Err(unsupported(
            "slice length is only compared with a non-negative integer literal",
        ));
    }
    Ok(value)
}

fn length_literal(expr: &RustExpr) -> Option<i128> {
    let limits = integer_type_bounds("usize")?;
    let ty = Ty::Int {
        name: String::from("usize"),
        domain: IntDomain::from_limits(limits, &[]),
    };
    int_literal(expr, &ty)
}

fn slice_side_reason(expr: &RustExpr, signature: &Signature) -> Option<String> {
    let expr = strip_expr(expr);
    match expr {
        RustExpr::Index(index) if slice_root(&index.expr, signature).is_some() => {
            Some(POSITION_LIMIT.to_owned())
        }
        RustExpr::Field(field) if slice_root(&field.base, signature).is_some() => {
            let member = match &field.member {
                syn::Member::Named(name) => name.to_string(),
                syn::Member::Unnamed(index) => index.index.to_string(),
            };
            Some(format!(
                "field `{member}` on a slice is not a supported observation"
            ))
        }
        RustExpr::MethodCall(call) if slice_root(expr, signature).is_some() => {
            let name = call.method.to_string();
            if matches!(
                name.as_str(),
                "windows" | "first" | "last" | "filter" | "map" | "fold" | "iter" | "len"
            ) {
                Some(POSITION_LIMIT.to_owned())
            } else {
                Some(format!(
                    "method `{name}` on a slice is not a supported observation"
                ))
            }
        }
        RustExpr::Path(_) if slice_param(expr, signature).is_some() => {
            let name = axis_name(expr).unwrap_or_else(|| "_".to_owned());
            Some(format!(
                "parameter `{name}` is a slice and is not a Boolean value"
            ))
        }
        _ if slice_root(expr, signature).is_some() => Some(POSITION_LIMIT.to_owned()),
        _ => None,
    }
}

fn parse_observation_equality(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
    negate: bool,
) -> Result<Option<Expr>, FrontendError> {
    let left_obs = is_slice_observation(left, signature);
    let right_obs = is_slice_observation(right, signature);
    let (observation, other) = match (left_obs, right_obs) {
        (false, false) => return Ok(None),
        (true, true) => return Err(unsupported(RELATION_MIX)),
        (true, false) => (left, right),
        (false, true) => (right, left),
    };
    let Ok(literal) = bool_literal(other) else {
        return Err(unsupported(RELATION_MIX));
    };
    let atom = parse_condition(observation, signature, true)?;
    let keep = literal != negate;
    Ok(Some(if keep {
        atom
    } else {
        Expr::Not(Box::new(atom))
    }))
}

fn is_slice_observation(expr: &RustExpr, signature: &Signature) -> bool {
    let RustExpr::MethodCall(call) = strip_expr(expr) else {
        return false;
    };
    if call.method == "len" {
        return false;
    }
    slice_root(expr, signature).is_some()
}

fn parse_slice_equality(
    left: &RustExpr,
    right: &RustExpr,
    signature: &Signature,
) -> Result<Option<Expr>, FrontendError> {
    if let Some(reason) =
        slice_side_reason(left, signature).or_else(|| slice_side_reason(right, signature))
    {
        return Err(unsupported(reason));
    }
    Ok(None)
}

fn parse_sorted_by(call: &syn::ExprMethodCall, param: usize) -> Result<Expr, FrontendError> {
    let Some(argument) = call.args.first().filter(|_| call.args.len() == 1) else {
        return Err(standard_order_error());
    };
    if is_standard_order(argument) {
        Ok(Expr::Sorted(param))
    } else {
        Err(standard_order_error())
    }
}

fn standard_order_error() -> FrontendError {
    unsupported("is_sorted_by closure is not the element type's standard non-decreasing order")
}

fn is_standard_order(expr: &RustExpr) -> bool {
    let RustExpr::Closure(closure) = strip_expr(expr) else {
        return false;
    };
    if !closure.attrs.is_empty()
        || closure.constness.is_some()
        || closure.asyncness.is_some()
        || closure.capture.is_some()
        || closure.inputs.len() != 2
    {
        return false;
    }
    let Some(left_pat) = closure.inputs.first() else {
        return false;
    };
    let Some(right_pat) = closure.inputs.get(1) else {
        return false;
    };
    let Some(left) = closure_binder(left_pat) else {
        return false;
    };
    let Some(right) = closure_binder(right_pat) else {
        return false;
    };
    if left == right {
        return false;
    }
    standard_le(&closure.body, &left, &right)
}

fn standard_le(expr: &RustExpr, left: &str, right: &str) -> bool {
    let RustExpr::Binary(binary) = strip_expr(expr) else {
        return false;
    };
    match &binary.op {
        BinOp::Le(_) => binder_operand(&binary.left, left) && binder_operand(&binary.right, right),
        BinOp::Ge(_) => binder_operand(&binary.left, right) && binder_operand(&binary.right, left),
        _ => false,
    }
}

fn closure_binder(pat: &Pat) -> Option<String> {
    match peel_pat(pat) {
        Pat::Type(ascribed) => closure_binder(&ascribed.pat),
        Pat::Reference(reference) if reference.mutability.is_none() => {
            match peel_pat(&reference.pat) {
                Pat::Ident(ident)
                    if ident.by_ref.is_none()
                        && ident.mutability.is_none()
                        && ident.subpat.is_none() =>
                {
                    Some(ident.ident.to_string())
                }
                _ => None,
            }
        }
        Pat::Ident(ident)
            if ident.by_ref.is_none() && ident.mutability.is_none() && ident.subpat.is_none() =>
        {
            Some(ident.ident.to_string())
        }
        _ => None,
    }
}

fn binder_operand(expr: &RustExpr, binder: &str) -> bool {
    match strip_expr(expr) {
        RustExpr::Path(path) if path.attrs.is_empty() && path.qself.is_none() => {
            path.path.get_ident().is_some_and(|ident| ident == binder)
        }
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Deref(_)) => {
            binder_ident(&unary.expr, binder)
        }
        RustExpr::Reference(reference)
            if reference.attrs.is_empty() && reference.mutability.is_none() =>
        {
            binder_ident(&reference.expr, binder)
        }
        _ => false,
    }
}

fn binder_ident(expr: &RustExpr, binder: &str) -> bool {
    let RustExpr::Path(path) = strip_expr(expr) else {
        return false;
    };
    path.attrs.is_empty()
        && path.qself.is_none()
        && path.path.get_ident().is_some_and(|ident| ident == binder)
}

fn parse_contains(
    call: &syn::ExprMethodCall,
    param: usize,
    signature: &Signature,
) -> Result<Expr, FrontendError> {
    let Some(argument) = call.args.first().filter(|_| call.args.len() == 1) else {
        return Err(unsupported(
            "contains argument must be a reference to a literal or a parameter",
        ));
    };
    let RustExpr::Reference(reference) = strip_expr(argument) else {
        return Err(unsupported(
            "contains argument must be a reference to a literal or a parameter",
        ));
    };
    if !reference.attrs.is_empty() || reference.mutability.is_some() {
        return Err(unsupported(
            "contains argument must be a reference to a literal or a parameter",
        ));
    }
    let inner = strip_expr(&reference.expr);
    let Some(Ty::Slice { elem, .. }) = signature.param_types().get(param) else {
        return Err(condition_error());
    };
    if let Some(value) = literal_value(inner, elem, false) {
        if element_accepts(elem, &value) {
            return Ok(Expr::Contains { param, key: value });
        }
        return Err(unsupported(
            "contains key is not a value of the element type",
        ));
    }
    if matches!(strip_expr(inner), RustExpr::Lit(_)) {
        return Err(unsupported(
            "contains key is not a value of the element type",
        ));
    }
    if let Some(name) = axis_name(inner) {
        if let Some(key) = signature
            .params()
            .iter()
            .position(|parameter| same_name(parameter, &name))
        {
            let matches = signature
                .param_types()
                .get(key)
                .is_some_and(|ty| ty.same_type(elem));
            if !matches {
                return Err(unsupported(format!(
                    "contains key parameter `{name}` does not match the slice element type"
                )));
            }
            return Ok(Expr::ContainsParam { slice: param, key });
        }
    }
    Err(unsupported(
        "contains argument must be a reference to a literal or a parameter",
    ))
}

fn element_accepts(elem: &Ty, value: &Value) -> bool {
    match (elem, value) {
        (Ty::Bool, Value::Bool(_)) => true,
        (Ty::Int { name, .. }, Value::Int(number)) => {
            integer_type_bounds(name).is_some_and(|limits| limits.contains(*number))
        }
        _ => false,
    }
}

fn parse_quant(
    call: &syn::ExprMethodCall,
    param: usize,
    signature: &Signature,
) -> Result<Expr, FrontendError> {
    let kind = if call.method == "all" {
        QuantKind::All
    } else {
        QuantKind::Any
    };
    if call.turbofish.is_some() {
        return Err(unsupported(POSITION_LIMIT));
    }
    let Some(argument) = call.args.first().filter(|_| call.args.len() == 1) else {
        return Err(unsupported(POSITION_LIMIT));
    };
    let RustExpr::Closure(closure) = strip_expr(argument) else {
        return Err(unsupported(POSITION_LIMIT));
    };
    if !closure.attrs.is_empty()
        || closure.constness.is_some()
        || closure.asyncness.is_some()
        || closure.capture.is_some()
        || closure.inputs.len() != 1
    {
        return Err(unsupported(POSITION_LIMIT));
    }
    let Some(input) = closure.inputs.first() else {
        return Err(unsupported(POSITION_LIMIT));
    };
    let Some(binder) = closure_binder(input) else {
        return Err(unsupported(POSITION_LIMIT));
    };
    let Some(Ty::Slice { elem, .. }) = signature.param_types().get(param) else {
        return Err(condition_error());
    };
    let pred = parse_element_pred(&closure.body, &binder, elem, signature)?;
    Ok(Expr::Quant { param, kind, pred })
}

fn parse_element_pred(
    expr: &RustExpr,
    binder: &str,
    elem: &Ty,
    signature: &Signature,
) -> Result<ElementPred, FrontendError> {
    match strip_expr(expr) {
        RustExpr::Paren(paren) if paren.attrs.is_empty() => {
            parse_element_pred(&paren.expr, binder, elem, signature)
        }
        RustExpr::Group(group) if group.attrs.is_empty() => {
            parse_element_pred(&group.expr, binder, elem, signature)
        }
        RustExpr::Block(block) if block.attrs.is_empty() && block.label.is_none() => {
            parse_element_pred(block_tail(&block.block)?, binder, elem, signature)
        }
        RustExpr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Not(_)) => {
            if matches!(elem, Ty::Bool) && binder_operand(&unary.expr, binder) {
                return Ok(ElementPred::BoolIdent(Polarity::Negative));
            }
            Ok(ElementPred::Not(Box::new(parse_element_pred(
                &unary.expr,
                binder,
                elem,
                signature,
            )?)))
        }
        RustExpr::Binary(binary) if binary.attrs.is_empty() => {
            parse_element_binary(binary, binder, elem, signature)
        }
        RustExpr::Path(_) | RustExpr::Unary(_) | RustExpr::Reference(_)
            if matches!(elem, Ty::Bool) && binder_operand(expr, binder) =>
        {
            Ok(ElementPred::BoolIdent(Polarity::Positive))
        }
        _ => element_pred_error(expr, binder, elem, signature),
    }
}

fn parse_element_binary(
    binary: &syn::ExprBinary,
    binder: &str,
    elem: &Ty,
    signature: &Signature,
) -> Result<ElementPred, FrontendError> {
    match &binary.op {
        BinOp::And(_) => Ok(ElementPred::And(
            Box::new(parse_element_pred(&binary.left, binder, elem, signature)?),
            Box::new(parse_element_pred(&binary.right, binder, elem, signature)?),
        )),
        BinOp::Or(_) => Ok(ElementPred::Or(
            Box::new(parse_element_pred(&binary.left, binder, elem, signature)?),
            Box::new(parse_element_pred(&binary.right, binder, elem, signature)?),
        )),
        BinOp::Eq(_) => parse_element_eq(&binary.left, &binary.right, binder, elem, false),
        BinOp::Ne(_) => parse_element_eq(&binary.left, &binary.right, binder, elem, true),
        BinOp::Lt(_) => parse_element_cmp(&binary.left, &binary.right, binder, elem, CmpOp::Lt),
        BinOp::Le(_) => parse_element_cmp(&binary.left, &binary.right, binder, elem, CmpOp::Le),
        BinOp::Gt(_) => parse_element_cmp(&binary.left, &binary.right, binder, elem, CmpOp::Gt),
        BinOp::Ge(_) => parse_element_cmp(&binary.left, &binary.right, binder, elem, CmpOp::Ge),
        _ => element_pred_error(&RustExpr::Binary(binary.clone()), binder, elem, signature),
    }
}

fn parse_element_cmp(
    left: &RustExpr,
    right: &RustExpr,
    binder: &str,
    elem: &Ty,
    op: CmpOp,
) -> Result<ElementPred, FrontendError> {
    let (literal, op) = if binder_operand(left, binder) {
        (right, op)
    } else if binder_operand(right, binder) {
        (left, op.flipped())
    } else {
        return Err(unsupported(
            "an element comparison must name its binder and an integer literal",
        ));
    };
    let Some(value) = element_int(literal, elem) else {
        return Err(unsupported(
            "an element comparison must name its binder and an integer literal",
        ));
    };
    Ok(ElementPred::Cmp(op, value))
}

fn parse_element_eq(
    left: &RustExpr,
    right: &RustExpr,
    binder: &str,
    elem: &Ty,
    negate: bool,
) -> Result<ElementPred, FrontendError> {
    if let Some(pred) = element_remainder(left, right, binder, elem)? {
        return Ok(polarize(pred, negate));
    }
    if let Some(pred) = element_remainder(right, left, binder, elem)? {
        return Ok(polarize(pred, negate));
    }
    let literal = if binder_operand(left, binder) {
        right
    } else if binder_operand(right, binder) {
        left
    } else {
        return Err(unsupported(
            "an element comparison must name its binder and an integer literal",
        ));
    };
    let Some(value) = element_int(literal, elem) else {
        return Err(unsupported(
            "an element comparison must name its binder and an integer literal",
        ));
    };
    Ok(polarize(ElementPred::Eq(value), negate))
}

fn polarize(pred: ElementPred, negate: bool) -> ElementPred {
    if negate {
        ElementPred::Not(Box::new(pred))
    } else {
        pred
    }
}

fn element_remainder(
    operand: &RustExpr,
    residue_expr: &RustExpr,
    binder: &str,
    elem: &Ty,
) -> Result<Option<ElementPred>, FrontendError> {
    let (modulus_expr, kind) = match strip_expr(operand) {
        RustExpr::Binary(binary)
            if binary.attrs.is_empty()
                && matches!(binary.op, BinOp::Rem(_))
                && binder_operand(&binary.left, binder) =>
        {
            (binary.right.as_ref(), RemKind::Trunc)
        }
        RustExpr::MethodCall(call)
            if call.attrs.is_empty()
                && call.method == "rem_euclid"
                && call.turbofish.is_none()
                && call.args.len() == 1
                && binder_operand(&call.receiver, binder) =>
        {
            let Some(modulus) = call.args.first() else {
                return Ok(None);
            };
            (modulus, RemKind::Euclid)
        }
        _ => return Ok(None),
    };
    let Some(modulus) = element_int(modulus_expr, elem) else {
        return Err(unsupported(
            "expected a remainder modulus that is an integer literal",
        ));
    };
    let Ok(modulus) = i64::try_from(modulus) else {
        return Err(unsupported("the remainder modulus does not fit in i64"));
    };
    if modulus <= 0 {
        return Err(unsupported("expected a positive remainder modulus"));
    }
    let Some(residue) = element_int(residue_expr, elem) else {
        return Err(unsupported(
            "expected a remainder compared against an integer literal",
        ));
    };
    let Ok(residue) = i64::try_from(residue) else {
        return Err(unsupported("the remainder residue does not fit in i64"));
    };
    Ok(Some(ElementPred::Rem {
        modulus,
        residue,
        kind,
    }))
}

fn element_int(expr: &RustExpr, elem: &Ty) -> Option<i128> {
    let value = int_literal(expr, elem)?;
    element_accepts(elem, &Value::Int(value)).then_some(value)
}

fn element_pred_error(
    expr: &RustExpr,
    binder: &str,
    elem: &Ty,
    signature: &Signature,
) -> Result<ElementPred, FrontendError> {
    if mentions_other_param(expr, binder, signature) {
        return Err(unsupported(
            "element predicate mentions a name other than its binder",
        ));
    }
    if matches!(elem, Ty::Int { .. }) && binder_operand(expr, binder) {
        return Err(unsupported("an integer element is not a Boolean predicate"));
    }
    Err(unsupported(POSITION_LIMIT))
}

fn mentions_other_param(expr: &RustExpr, binder: &str, signature: &Signature) -> bool {
    let mut names = ForeignNames {
        binder,
        signature,
        found: false,
    };
    names.visit_expr(expr);
    names.found
}

struct ForeignNames<'a> {
    binder: &'a str,
    signature: &'a Signature,
    found: bool,
}

impl<'ast> Visit<'ast> for ForeignNames<'_> {
    fn visit_expr(&mut self, expr: &'ast RustExpr) {
        if self.found {
            return;
        }
        if let RustExpr::Path(path) = expr
            && path.attrs.is_empty()
            && path.qself.is_none()
            && let Some(ident) = path.path.get_ident()
        {
            let name = ident.to_string();
            if name != self.binder
                && self
                    .signature
                    .params()
                    .iter()
                    .any(|param| same_name(param, &name))
            {
                self.found = true;
                return;
            }
        }
        syn::visit::visit_expr(self, expr);
    }
}

fn relation_key(expr: &Expr, precondition: Option<&Expr>) -> Result<Option<usize>, FrontendError> {
    if count_contains_param(expr) == 0 {
        return Ok(None);
    }
    let peeled = peel_nots(expr);
    let Expr::ContainsParam { key, .. } = peeled else {
        return Err(unsupported(RELATION_MIX));
    };
    if count_contains_param(expr) != 1
        || precondition.is_some_and(|guard| expr_mentions_param(guard, *key))
    {
        return Err(unsupported(RELATION_MIX));
    }
    Ok(Some(*key))
}

fn peel_nots(expr: &Expr) -> &Expr {
    match expr {
        Expr::Not(inner) => peel_nots(inner),
        other => other,
    }
}

fn count_contains_param(expr: &Expr) -> usize {
    match expr {
        Expr::ContainsParam { .. } => 1,
        Expr::Not(inner) => count_contains_param(inner),
        Expr::And(left, right) | Expr::Or(left, right) => {
            count_contains_param(left).saturating_add(count_contains_param(right))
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
        | Expr::Quant { .. }
        | Expr::Tag { .. }
        | Expr::PayloadCmp { .. }
        | Expr::PayloadEq { .. }
        | Expr::PayloadIs { .. }
        | Expr::PayloadSame { .. }
        | Expr::IndexCmp { .. }
        | Expr::IndexEq { .. } => 0,
    }
}

fn expr_mentions_param(expr: &Expr, index: usize) -> bool {
    match expr {
        Expr::Var(param)
        | Expr::Is(param, _)
        | Expr::Cmp(param, _, _)
        | Expr::Rem { param, .. }
        | Expr::LenCmp { param, .. }
        | Expr::LenEq { param, .. }
        | Expr::Sorted(param)
        | Expr::Contains { param, .. }
        | Expr::Quant { param, .. }
        | Expr::Tag { param, .. }
        | Expr::PayloadCmp { param, .. }
        | Expr::PayloadEq { param, .. }
        | Expr::PayloadIs { param, .. }
        | Expr::PayloadSame { param, .. }
        | Expr::IndexCmp { param, .. }
        | Expr::IndexEq { param, .. } => *param == index,
        Expr::Rel(left, _, right) => *left == index || *right == index,
        Expr::ContainsParam { slice, key } => *slice == index || *key == index,
        Expr::Lit(_) => false,
        Expr::Not(inner) => expr_mentions_param(inner, index),
        Expr::And(left, right) | Expr::Or(left, right) => {
            expr_mentions_param(left, index) || expr_mentions_param(right, index)
        }
    }
}

fn read_slice_argument<'a>(
    argument: &RustExpr,
    types: &'a [Ty],
) -> Result<(Vec<Value>, &'a [Ty]), SkippedReason> {
    let (ty, rest) = types
        .split_first()
        .ok_or(SkippedReason::NonLiteralArguments)?;
    let Ty::Slice { elem, form } = ty else {
        return Err(SkippedReason::NonLiteralArguments);
    };
    let elements = match form {
        SeqForm::Slice => read_shared_slice(argument, elem)?,
        SeqForm::Vec => read_owned_vec(argument, elem)?,
        SeqForm::RefVec => read_ref_vec(argument, elem)?,
    };
    Ok((vec![Value::Slice(elements)], rest))
}

/// `&[a, b]` or `&[value; N]`. A `vec!` literal is not a slice value.
fn read_shared_slice(argument: &RustExpr, elem: &Ty) -> Result<Vec<Value>, SkippedReason> {
    let RustExpr::Reference(reference) = strip(argument) else {
        return Err(SkippedReason::NonLiteralArguments);
    };
    if !reference.attrs.is_empty() || reference.mutability.is_some() {
        return Err(SkippedReason::NonLiteralArguments);
    }
    match strip(&reference.expr) {
        RustExpr::Array(array) => {
            if !array.attrs.is_empty() {
                return Err(SkippedReason::NonLiteralArguments);
            }
            let mut elements = Vec::new();
            for element in &array.elems {
                elements
                    .push(input_value(element, elem).ok_or(SkippedReason::NonLiteralArguments)?);
            }
            Ok(elements)
        }
        RustExpr::Repeat(repeat) => repeat_values(&repeat.expr, &repeat.len, elem, &repeat.attrs),
        _ => Err(SkippedReason::NonLiteralArguments),
    }
}

/// `vec![a, b]`, `vec![value; N]`, `vec![]`, or `Vec::new()`.
fn read_owned_vec(argument: &RustExpr, elem: &Ty) -> Result<Vec<Value>, SkippedReason> {
    let argument = strip(argument);
    if vec_macro(argument).is_some() {
        return values_of_vec_macro(argument, elem);
    }
    if is_vec_new_call(argument) {
        return Ok(Vec::new());
    }
    Err(SkippedReason::NonLiteralArguments)
}

/// `&vec![...]` or `&Vec::new()`.
fn read_ref_vec(argument: &RustExpr, elem: &Ty) -> Result<Vec<Value>, SkippedReason> {
    let RustExpr::Reference(reference) = strip(argument) else {
        return Err(SkippedReason::NonLiteralArguments);
    };
    if !reference.attrs.is_empty() || reference.mutability.is_some() {
        return Err(SkippedReason::NonLiteralArguments);
    }
    read_owned_vec(&reference.expr, elem)
}

fn repeat_values(
    element: &RustExpr,
    len: &RustExpr,
    elem: &Ty,
    attrs: &[syn::Attribute],
) -> Result<Vec<Value>, SkippedReason> {
    if !attrs.is_empty() {
        return Err(SkippedReason::NonLiteralArguments);
    }
    let Some(len) = literal_index(len).and_then(|len| usize::try_from(len).ok()) else {
        return Err(SkippedReason::NonLiteralArguments);
    };
    if len > SLICE_REPEAT_CAP {
        return Err(SkippedReason::NonLiteralArguments);
    }
    let one = input_value(element, elem).ok_or(SkippedReason::NonLiteralArguments)?;
    Ok(vec![one; len])
}

/// `expr ; len`, with nothing left in the token stream.
fn parse_vec_repeat(input: syn::parse::ParseStream<'_>) -> syn::Result<(RustExpr, RustExpr)> {
    let element = input.parse()?;
    input.parse::<Token![;]>()?;
    let len = input.parse()?;
    if !input.is_empty() {
        return Err(input.error("trailing tokens after a vec repeat"));
    }
    Ok((element, len))
}

fn values_of_vec_macro(expr: &RustExpr, elem: &Ty) -> Result<Vec<Value>, SkippedReason> {
    let invocation = vec_macro(expr).ok_or(SkippedReason::NonLiteralArguments)?;
    let tokens = invocation.mac.tokens.clone();
    if let Ok((element, len)) = parse_vec_repeat.parse2(tokens.clone()) {
        return repeat_values(&element, &len, elem, &[]);
    }
    let parsed = Punctuated::<RustExpr, Token![,]>::parse_terminated
        .parse2(tokens)
        .map_err(|_| SkippedReason::NonLiteralArguments)?;
    let mut elements = Vec::new();
    for element in parsed {
        elements.push(input_value(&element, elem).ok_or(SkippedReason::NonLiteralArguments)?);
    }
    Ok(elements)
}

/// A bare `vec!` macro, not `std::vec!` and not a macro with arguments on the path.
fn vec_macro(expr: &RustExpr) -> Option<&syn::ExprMacro> {
    let RustExpr::Macro(invocation) = strip(expr) else {
        return None;
    };
    if !invocation.attrs.is_empty() {
        return None;
    }
    let path = &invocation.mac.path;
    if path.leading_colon.is_some() || path.segments.len() != 1 {
        return None;
    }
    let segment = path.segments.last()?;
    if segment.ident != "vec" || !matches!(segment.arguments, PathArguments::None) {
        return None;
    }
    Some(invocation)
}

/// `Vec::new()`, `Vec::<T>::new()`, or the same call under a path prefix such as `std::vec::Vec::new()`.
fn is_vec_new_call(expr: &RustExpr) -> bool {
    let RustExpr::Call(call) = strip(expr) else {
        return false;
    };
    if !call.attrs.is_empty() || !call.args.is_empty() {
        return false;
    }
    let RustExpr::Path(path) = strip(call.func.as_ref()) else {
        return false;
    };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return false;
    }
    let segments: Vec<_> = path.path.segments.iter().collect();
    let [prefix @ .., vec_seg, new_seg] = segments.as_slice() else {
        return false;
    };
    if vec_seg.ident != "Vec" || new_seg.ident != "new" {
        return false;
    }
    if !matches!(new_seg.arguments, PathArguments::None) {
        return false;
    }
    prefix
        .iter()
        .all(|segment| matches!(segment.arguments, PathArguments::None))
}

/// A sequence literal that must be spliced into a later call:
fn is_spliced_sequence(expr: &RustExpr) -> bool {
    let expr = strip(expr);
    if vec_macro(expr).is_some() || is_vec_new_call(expr) {
        return true;
    }
    let RustExpr::Reference(reference) = expr else {
        return false;
    };
    if !reference.attrs.is_empty() || reference.mutability.is_some() {
        return false;
    }
    let inner = strip(&reference.expr);
    vec_macro(inner).is_some() || is_vec_new_call(inner)
}
