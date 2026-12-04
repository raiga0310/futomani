//! Diagnosis of unit tests for a stateful type holding one map.
//!
//! The target is an in-memory store: a struct with a single
//! `HashMap` or `BTreeMap` field and methods over it. A test is a
//! straight-line trace from the constructor; every call to the
//! target method is a sample carrying the concrete pre-state the
//! setup built, the arguments, and the asserted return and
//! post-state observations. Exhaustiveness is judged over the
//! features the implementation distinguishes — for a key argument,
//! whether the key is present and, when it is, whether the stored
//! value equals the value argument — with one representative trace
//! per cell, never an enumeration of the state space.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use syn::{BinOp, Expr as RustExpr, ImplItem, Item, ItemFn, Pat, ReturnType, Stmt, Type};

use crate::contract::DiagnosticStatus;
use crate::frontend::{
    FrontendError, bool_literal, const_int, int_literal, is_test_fn, parse_type,
};
use crate::ir::{Arith, ArithOp, CmpOp, Ty, Value};
use crate::semantics::eval_arith;

/// The return shape of a state method.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StateReturn {
    /// `Option<i128>` (`Some` payload or `None`).
    OptionInt,
    /// A Boolean.
    Bool,
    /// An integer (including `usize`).
    Int,
    /// No value.
    Unit,
}

/// One method of the target type.
#[derive(Debug, Clone)]
pub struct StateMethod {
    /// The method name.
    pub name: String,
    /// Parameters after the receiver: name and type.
    pub params: Vec<(String, Ty)>,
    /// Whether the receiver is `&mut self` (or by value).
    pub mutable: bool,
    /// Whether the method takes a receiver at all.
    pub has_receiver: bool,
    /// The return shape.
    pub returns: StateReturn,
    /// The lowered body.
    pub body: StateBody,
}

/// The target type: one map field and its methods.
#[derive(Debug, Clone)]
pub struct StateImpl {
    /// The type name.
    pub type_name: String,
    /// The map field name.
    pub field: String,
    /// Key type.
    pub key_ty: Ty,
    /// Stored value type.
    pub value_ty: Ty,
    /// Associated functions with no receiver that build an empty store.
    pub constructors: Vec<String>,
    /// All readable methods, in source order.
    pub methods: Vec<StateMethod>,
}

impl StateImpl {
    /// Finds a method by name.
    #[must_use]
    pub fn method(&self, name: &str) -> Option<&StateMethod> {
        self.methods.iter().find(|method| method.name == name)
    }
}

/// A mutation of the map.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MapOp {
    /// `insert(key, value)`; returns the old value.
    Insert {
        /// Key expression over the method's parameters.
        key: Arith,
        /// Value expression over the method's parameters.
        value: Arith,
    },
    /// `remove(key)`; returns the old value.
    Remove {
        /// Key expression over the method's parameters.
        key: Arith,
    },
    /// `clear()`.
    Clear,
}

/// A read of the map with no effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MapObs {
    /// `get(key)`, as an optional integer.
    Get(Arith),
    /// `contains_key(key)`.
    Contains(Arith),
    /// `len()`.
    Len,
    /// `is_empty()`.
    IsEmpty,
}

/// The value an observation is compared against.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObsValue {
    /// A literal value.
    Literal(Value),
    /// A parameter of the method.
    Param(usize),
}

/// A condition over the pre-state and the method's parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StateCond {
    /// `contains_key(key)`.
    Contains(Arith),
    /// An observation equals a value.
    ObsEq(MapObs, ObsValue),
    /// `len()` compared against a literal.
    LenCmp(CmpOp, i128),
    /// A Boolean parameter.
    Param(usize),
    /// A Boolean literal.
    Lit(bool),
    /// Negation.
    Not(Box<StateCond>),
    /// Conjunction.
    And(Box<StateCond>, Box<StateCond>),
    /// Disjunction.
    Or(Box<StateCond>, Box<StateCond>),
}

/// How a block produces its return value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StateResult {
    /// The last mutation's own return (`insert` / `remove`).
    OpResult,
    /// A constant value.
    Const(Value),
    /// A parameter passed through.
    Param(usize),
    /// Integer arithmetic over the parameters.
    Arith(Arith),
    /// `Some` of integer arithmetic, for an optional-integer return.
    SomeArith(Arith),
    /// An observation's value.
    Observation(MapObs),
}

/// A lowered method body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StateBody {
    /// Mutations in order, then a result.
    Block {
        /// The mutations, in order.
        ops: Vec<MapOp>,
        /// How the return value is produced.
        result: StateResult,
    },
    /// Mutations, then a nested body.
    Seq {
        /// The mutations, in order.
        ops: Vec<MapOp>,
        /// The body that follows.
        rest: Box<StateBody>,
    },
    /// A branch on a state condition.
    If {
        /// The condition.
        cond: StateCond,
        /// Taken when the condition holds.
        then_body: Box<StateBody>,
        /// Taken otherwise.
        else_body: Box<StateBody>,
    },
}

/// Simulates a method body over a concrete state.
///
/// # Errors
///
/// Returns a message when arithmetic fails (overflow, division by zero).
pub fn simulate(
    body: &StateBody,
    state: &mut BTreeMap<i128, i128>,
    args: &[Value],
) -> Result<Value, String> {
    match body {
        StateBody::Block { ops, result } => {
            let mut last = Value::Unit;
            for op in ops {
                last = apply_op(op, state, args)?;
            }
            eval_result(result, state, args, &last)
        }
        StateBody::Seq { ops, rest } => {
            for op in ops {
                apply_op(op, state, args)?;
            }
            simulate(rest, state, args)
        }
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => {
            if eval_cond(cond, state, args) {
                simulate(then_body, state, args)
            } else {
                simulate(else_body, state, args)
            }
        }
    }
}

fn apply_op(op: &MapOp, state: &mut BTreeMap<i128, i128>, args: &[Value]) -> Result<Value, String> {
    match op {
        MapOp::Insert { key, value } => {
            let key = eval_key(key, args)?;
            let value = eval_arith(value, args)?;
            Ok(Value::OptionInt(state.insert(key, value)))
        }
        MapOp::Remove { key } => {
            let key = eval_key(key, args)?;
            Ok(Value::OptionInt(state.remove(&key)))
        }
        MapOp::Clear => {
            state.clear();
            Ok(Value::Unit)
        }
    }
}

fn eval_key(key: &Arith, args: &[Value]) -> Result<i128, String> {
    eval_arith(key, args)
}

fn eval_obs(obs: &MapObs, state: &BTreeMap<i128, i128>, args: &[Value]) -> Result<Value, String> {
    match obs {
        MapObs::Get(key) => {
            let key = eval_key(key, args)?;
            Ok(Value::OptionInt(state.get(&key).copied()))
        }
        MapObs::Contains(key) => {
            let key = eval_key(key, args)?;
            Ok(Value::Bool(state.contains_key(&key)))
        }
        MapObs::Len => Ok(Value::Int(i128::try_from(state.len()).unwrap_or(i128::MAX))),
        MapObs::IsEmpty => Ok(Value::Bool(state.is_empty())),
    }
}

fn eval_result(
    result: &StateResult,
    state: &BTreeMap<i128, i128>,
    args: &[Value],
    last_op: &Value,
) -> Result<Value, String> {
    match result {
        StateResult::OpResult => Ok(last_op.clone()),
        StateResult::Const(value) => Ok(value.clone()),
        StateResult::Param(index) => args
            .get(*index)
            .cloned()
            .ok_or_else(|| format!("parameter {index} is out of range")),
        StateResult::Arith(arith) => eval_arith(arith, args).map(Value::Int),
        StateResult::SomeArith(arith) => eval_arith(arith, args).map(|v| Value::OptionInt(Some(v))),
        StateResult::Observation(obs) => eval_obs(obs, state, args),
    }
}

fn eval_cond(cond: &StateCond, state: &BTreeMap<i128, i128>, args: &[Value]) -> bool {
    match cond {
        StateCond::Contains(key) => eval_key(key, args).is_ok_and(|key| state.contains_key(&key)),
        StateCond::ObsEq(obs, expected) => {
            let Ok(actual) = eval_obs(obs, state, args) else {
                return false;
            };
            let expected = match expected {
                ObsValue::Literal(value) => value.clone(),
                ObsValue::Param(index) => match args.get(*index) {
                    Some(Value::Int(value)) => Value::OptionInt(Some(*value)),
                    Some(other) => other.clone(),
                    None => return false,
                },
            };
            actual == expected
        }
        StateCond::LenCmp(op, literal) => {
            let len = i128::try_from(state.len()).unwrap_or(i128::MAX);
            match op {
                CmpOp::Lt => len < *literal,
                CmpOp::Le => len <= *literal,
                CmpOp::Gt => len > *literal,
                CmpOp::Ge => len >= *literal,
            }
        }
        StateCond::Param(index) => {
            matches!(args.get(*index), Some(Value::Bool(true)))
        }
        StateCond::Lit(value) => *value,
        StateCond::Not(inner) => !eval_cond(inner, state, args),
        StateCond::And(left, right) => {
            eval_cond(left, state, args) && eval_cond(right, state, args)
        }
        StateCond::Or(left, right) => eval_cond(left, state, args) || eval_cond(right, state, args),
    }
}

fn unsupported(message: impl Into<String>) -> FrontendError {
    FrontendError::Unsupported(message.into())
}

/// Parses the target type and the named method from an implementation source.
///
/// # Errors
///
/// Returns an error when the type is not a single-map struct, a method
/// uses types outside the state vocabulary, or the named method is not
/// a readable method of the type.
fn parse_state_type(source: &str, type_name: &str) -> Result<StateImpl, FrontendError> {
    let file = syn::parse_file(source).map_err(FrontendError::Parse)?;
    parse_state_type_in(&file, type_name)
}

/// [`parse_state_type`] over an already parsed file, so discovery
/// can try every struct in a file against one parse.
fn parse_state_type_in(file: &syn::File, type_name: &str) -> Result<StateImpl, FrontendError> {
    let mut map_field: Option<(String, Ty, Ty)> = None;
    for item in &file.items {
        let Item::Struct(strukt) = item else { continue };
        if strukt.ident != type_name {
            continue;
        }
        if !strukt.generics.params.is_empty() {
            return Err(unsupported(format!(
                "generic state type `{type_name}` is unsupported"
            )));
        }
        let syn::Fields::Named(named) = &strukt.fields else {
            return Err(unsupported(format!(
                "state type `{type_name}` must have named fields"
            )));
        };
        if named.named.len() != 1 {
            return Err(unsupported(format!(
                "state type `{type_name}` must have exactly one field holding the map"
            )));
        }
        let Some(field) = named.named.iter().next() else {
            return Err(unsupported("the map field is missing"));
        };
        let field_name = field
            .ident
            .as_ref()
            .map(ToString::to_string)
            .unwrap_or_default();
        let (key_ty, value_ty) = map_field_types(&field.ty, type_name)?;
        map_field = Some((field_name, key_ty, value_ty));
    }
    let Some((field, key_ty, value_ty)) = map_field else {
        return Err(unsupported(format!(
            "no struct `{type_name}` with a single HashMap or BTreeMap field"
        )));
    };
    let mut methods = Vec::new();
    let mut constructors = Vec::new();
    for item in &file.items {
        let Item::Impl(imp) = item else { continue };
        if imp.trait_.is_some() || !is_self_type(&imp.self_ty, type_name) {
            continue;
        }
        for impl_item in &imp.items {
            let ImplItem::Fn(method) = impl_item else {
                continue;
            };
            let has_receiver = method
                .sig
                .inputs
                .iter()
                .any(|input| matches!(input, syn::FnArg::Receiver(_)));
            if has_receiver {
                methods.push(parse_state_method(method, &field, type_name)?);
            } else if is_constructor(method, &field, type_name) {
                constructors.push(method.sig.ident.to_string());
            }
        }
    }
    if constructors.is_empty() {
        return Err(unsupported(format!(
            "state type `{type_name}` has no constructor building an empty map"
        )));
    }
    Ok(StateImpl {
        type_name: type_name.to_owned(),
        field,
        key_ty,
        value_ty,
        constructors,
        methods,
    })
}

/// Parses the target type and the named method from an implementation source.
///
/// With no type name, the type is discovered: every struct in the file
/// is tried, and the method must be readable on exactly one state type.
///
/// # Errors
///
/// Returns an error when no state type in the file qualifies, the type
/// is ambiguous, a method uses types outside the state vocabulary, or
/// the named method is not a readable method of the type.
pub fn parse_state_implementation(
    source: &str,
    type_name: Option<&str>,
    method_name: &str,
) -> Result<(StateImpl, usize), FrontendError> {
    if let Some(type_name) = type_name {
        let imp = parse_state_type(source, type_name)?;
        let target = imp
            .methods
            .iter()
            .position(|m| m.name == method_name)
            .ok_or_else(|| {
                unsupported(format!(
                    "state type `{type_name}` has no readable method `{method_name}`"
                ))
            })?;
        return Ok((imp, target));
    }
    let file = syn::parse_file(source).map_err(FrontendError::Parse)?;
    let mut parsed: Vec<StateImpl> = Vec::new();
    for item in &file.items {
        let Item::Struct(strukt) = item else { continue };
        let name = strukt.ident.to_string();
        if parsed.iter().any(|imp| imp.type_name == name) {
            continue;
        }
        if let Ok(imp) = parse_state_type_in(&file, &name) {
            parsed.push(imp);
        }
    }
    let candidates: Vec<&StateImpl> = parsed
        .iter()
        .filter(|imp| imp.method(method_name).is_some())
        .collect();
    match candidates.as_slice() {
        [imp] => {
            let target = imp
                .methods
                .iter()
                .position(|m| m.name == method_name)
                .unwrap_or(0);
            Ok(((*imp).clone(), target))
        }
        [] => {
            if let [only] = parsed.as_slice() {
                return Err(unsupported(format!(
                    "state type `{}` has no readable method `{method_name}`",
                    only.type_name
                )));
            }
            if parsed.is_empty() {
                return Err(unsupported(
                    "no struct with a single HashMap or BTreeMap field and an empty-map constructor",
                ));
            }
            let names = parsed
                .iter()
                .map(|imp| imp.type_name.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            Err(unsupported(format!(
                "no state type in the file has a readable method `{method_name}` (found: {names})"
            )))
        }
        several => {
            let names = several
                .iter()
                .map(|imp| imp.type_name.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            Err(unsupported(format!(
                "method `{method_name}` is readable on several state types ({names}); pass --type to choose"
            )))
        }
    }
}

/// Whether the source defines a free function with this name at the top level.
#[must_use]
pub fn has_free_function(source: &str, name: &str) -> bool {
    let Ok(file) = syn::parse_file(source) else {
        return false;
    };
    file.items
        .iter()
        .any(|item| matches!(item, Item::Fn(function) if function.sig.ident == name))
}

fn is_self_type(ty: &Type, type_name: &str) -> bool {
    let Type::Path(path) = ty else { return false };
    path.path
        .segments
        .last()
        .is_some_and(|segment| segment.ident == type_name || segment.ident == "Self")
}

fn map_field_types(ty: &Type, type_name: &str) -> Result<(Ty, Ty), FrontendError> {
    let Type::Path(path) = ty else {
        return Err(unsupported(format!(
            "the field of `{type_name}` must be a HashMap or BTreeMap"
        )));
    };
    let Some(segment) = path.path.segments.last() else {
        return Err(unsupported("expected a map field type"));
    };
    if segment.ident != "HashMap" && segment.ident != "BTreeMap" {
        return Err(unsupported(format!(
            "the field of `{type_name}` must be a HashMap or BTreeMap"
        )));
    }
    let syn::PathArguments::AngleBracketed(args) = &segment.arguments else {
        return Err(unsupported(
            "the map field needs explicit key and value types",
        ));
    };
    let types: Vec<&Type> = args
        .args
        .iter()
        .filter_map(|arg| match arg {
            syn::GenericArgument::Type(inner) => Some(inner),
            _ => None,
        })
        .collect();
    if types.len() != 2 {
        return Err(unsupported(
            "the map field needs explicit key and value types",
        ));
    }
    let [key_arg, value_arg] = types.as_slice() else {
        return Err(unsupported(
            "the map field needs explicit key and value types",
        ));
    };
    let key_ty = parse_type(key_arg, "key", &[], &[], &[])?;
    let value_ty = parse_type(value_arg, "value", &[], &[], &[])?;
    if !matches!(key_ty, Ty::Int { .. }) || !matches!(value_ty, Ty::Int { .. }) {
        return Err(unsupported(
            "map keys and values must be integer types for state diagnosis",
        ));
    }
    Ok((key_ty, value_ty))
}

fn is_constructor(method: &syn::ImplItemFn, field: &str, type_name: &str) -> bool {
    let Some(Stmt::Expr(tail, _)) = method.block.stmts.last() else {
        return false;
    };
    let RustExpr::Struct(literal) = tail else {
        return false;
    };
    let builds_type = literal
        .path
        .segments
        .last()
        .is_some_and(|segment| segment.ident == type_name || segment.ident == "Self");
    if !builds_type {
        return false;
    }
    literal.fields.iter().any(|assignment| {
        let syn::Member::Named(member) = &assignment.member else {
            return false;
        };
        if member != field {
            return false;
        }
        let RustExpr::Call(call) = &assignment.expr else {
            return false;
        };
        let RustExpr::Path(path) = call.func.as_ref() else {
            return false;
        };
        path.path
            .segments
            .last()
            .is_some_and(|segment| segment.ident == "new" || segment.ident == "default")
    })
}

struct MethodCtx {
    params: Vec<(String, Ty)>,
    field: String,
}

impl MethodCtx {
    fn param_index(&self, name: &str) -> Option<usize> {
        self.params.iter().position(|(param, _)| param == name)
    }

    fn int_param(&self, name: &str) -> Option<usize> {
        self.params
            .iter()
            .position(|(param, ty)| param == name && matches!(ty, Ty::Int { .. }))
    }
}

fn parse_state_method(
    method: &syn::ImplItemFn,
    field: &str,
    type_name: &str,
) -> Result<StateMethod, FrontendError> {
    let name = method.sig.ident.to_string();
    let mut params: Vec<(String, Ty)> = Vec::new();
    let mut has_receiver = false;
    let mut mutable = false;
    for input in &method.sig.inputs {
        match input {
            syn::FnArg::Receiver(receiver) => {
                has_receiver = true;
                mutable = receiver.mutability.is_some();
            }
            syn::FnArg::Typed(typed) => {
                let Pat::Ident(ident) = typed.pat.as_ref() else {
                    return Err(unsupported(format!(
                        "method `{name}` of `{type_name}` must use plain parameter names"
                    )));
                };
                let param_name = ident.ident.to_string();
                let ty = parse_type(&typed.ty, &param_name, &[], &[], &[])?;
                if !matches!(ty, Ty::Int { .. } | Ty::Bool) {
                    return Err(unsupported(format!(
                        "parameter `{param_name}` of method `{name}` must be an integer or bool"
                    )));
                }
                params.push((param_name, ty));
            }
        }
    }
    let returns = match &method.sig.output {
        ReturnType::Default => StateReturn::Unit,
        ReturnType::Type(_, ty) => {
            if is_self_type(ty, type_name) {
                StateReturn::Unit
            } else {
                let parsed = parse_type(ty, "return", &[], &[], &[])?;
                match parsed {
                    Ty::Bool => StateReturn::Bool,
                    Ty::Int { .. } => StateReturn::Int,
                    Ty::Option(inner) if matches!(inner.as_ref(), Ty::Int { .. }) => {
                        StateReturn::OptionInt
                    }
                    Ty::Unit => StateReturn::Unit,
                    _ => {
                        return Err(unsupported(format!(
                            "method `{name}` of `{type_name}` has an unsupported return type"
                        )));
                    }
                }
            }
        }
    };
    let ctx = MethodCtx {
        params: params.clone(),
        field: field.to_owned(),
    };
    let body = parse_state_block(&method.block.stmts, &ctx)?;
    Ok(StateMethod {
        name,
        params,
        mutable,
        has_receiver,
        returns,
        body,
    })
}

fn parse_state_block(stmts: &[Stmt], ctx: &MethodCtx) -> Result<StateBody, FrontendError> {
    let mut ops: Vec<MapOp> = Vec::new();
    let mut bindings: Vec<(String, RustExpr)> = Vec::new();
    let mut iter = stmts.iter().peekable();
    while let Some(stmt) = iter.next() {
        let is_last = iter.peek().is_none();
        match stmt {
            Stmt::Local(local) => {
                let Pat::Ident(ident) = &local.pat else {
                    return Err(unsupported(
                        "a let binding in a state method body must use a plain name",
                    ));
                };
                let Some(init) = &local.init else {
                    return Err(unsupported(
                        "a let binding in a state method body must have an initializer",
                    ));
                };
                if init.diverge.is_some() || map_obs_call(&init.expr, ctx)?.is_none() {
                    return Err(unsupported(
                        "a let binding in a state method body must bind a map observation",
                    ));
                }
                bindings.push((ident.ident.to_string(), (*init.expr).clone()));
            }
            Stmt::Expr(expr, Some(_)) => {
                let Some(op) = map_op_call(expr, ctx)? else {
                    return Err(unsupported(
                        "a statement in a state method body must mutate the map",
                    ));
                };
                ops.push(op);
            }
            Stmt::Expr(expr, None) => {
                if !is_last {
                    return Err(unsupported(
                        "only the last statement of a state method body may be an expression",
                    ));
                }
                let tail = substitute(expr, &bindings);
                return finish_body(ops, &tail, ctx);
            }
            _ => {
                return Err(unsupported(
                    "a state method body may only use map operations, observation bindings, and a tail expression",
                ));
            }
        }
    }
    if ops.is_empty() {
        return Err(unsupported("a state method body is empty"));
    }
    Ok(StateBody::Block {
        ops,
        result: StateResult::OpResult,
    })
}

fn finish_body(
    ops: Vec<MapOp>,
    tail: &RustExpr,
    ctx: &MethodCtx,
) -> Result<StateBody, FrontendError> {
    match tail {
        RustExpr::If(if_expr) => {
            let cond = parse_state_cond(&if_expr.cond, ctx)?;
            let then_body = parse_state_block(&if_expr.then_branch.stmts, ctx)?;
            let Some((_, else_expr)) = &if_expr.else_branch else {
                return Err(unsupported(
                    "an if in a state method body needs an else branch",
                ));
            };
            let else_body = match else_expr.as_ref() {
                RustExpr::Block(block) => parse_state_block(&block.block.stmts, ctx)?,
                other => finish_body(Vec::new(), other, ctx)?,
            };
            let branched = StateBody::If {
                cond,
                then_body: Box::new(then_body),
                else_body: Box::new(else_body),
            };
            if ops.is_empty() {
                Ok(branched)
            } else {
                Ok(StateBody::Seq {
                    ops,
                    rest: Box::new(branched),
                })
            }
        }
        RustExpr::Block(block) => {
            let inner = parse_state_block(&block.block.stmts, ctx)?;
            if ops.is_empty() {
                Ok(inner)
            } else {
                Ok(StateBody::Seq {
                    ops,
                    rest: Box::new(inner),
                })
            }
        }
        RustExpr::Paren(paren) => finish_body(ops, &paren.expr, ctx),
        _ => {
            if let Some(op) = map_op_call(tail, ctx)? {
                let mut all = ops;
                all.push(op);
                return Ok(StateBody::Block {
                    ops: all,
                    result: StateResult::OpResult,
                });
            }
            if let Some(obs) = map_obs_call(tail, ctx)? {
                return Ok(StateBody::Block {
                    ops,
                    result: StateResult::Observation(obs),
                });
            }
            let result = parse_state_result(tail, ctx)?;
            Ok(StateBody::Block { ops, result })
        }
    }
}

fn parse_state_result(expr: &RustExpr, ctx: &MethodCtx) -> Result<StateResult, FrontendError> {
    match expr {
        RustExpr::Lit(_) => {
            if let Ok(value) = bool_literal(expr) {
                return Ok(StateResult::Const(Value::Bool(value)));
            }
            if let Some(value) = const_int(expr) {
                return Ok(StateResult::Const(Value::Int(value)));
            }
            Err(unsupported(
                "expected a literal return in a state method body",
            ))
        }
        RustExpr::Path(path) => {
            let name = path
                .path
                .segments
                .last()
                .map(|segment| segment.ident.to_string())
                .unwrap_or_default();
            if name == "None" {
                return Ok(StateResult::Const(Value::OptionInt(None)));
            }
            match ctx.param_index(&name) {
                Some(index) => Ok(StateResult::Param(index)),
                None => Err(unsupported(format!(
                    "expected a parameter or literal return in a state method body, not `{name}`"
                ))),
            }
        }
        RustExpr::Call(call) => {
            let is_some = matches!(call.func.as_ref(), RustExpr::Path(path)
                if path.path.segments.last().is_some_and(|s| s.ident == "Some"));
            if is_some && call.args.len() == 1 {
                let Some(first) = call.args.iter().next() else {
                    return Err(unsupported("a `Some` return needs one argument"));
                };
                let inner = state_arith(first, ctx)?;
                return Ok(StateResult::SomeArith(inner));
            }
            Err(unsupported(
                "expected a literal, parameter, or map operation return in a state method body",
            ))
        }
        _ => match state_arith(expr, ctx) {
            Ok(arith) => Ok(StateResult::Arith(arith)),
            Err(error) => Err(error),
        },
    }
}

fn is_self_field(expr: &RustExpr, ctx: &MethodCtx) -> bool {
    let RustExpr::Field(field) = expr else {
        return false;
    };
    let is_self = matches!(field.base.as_ref(), RustExpr::Path(path)
        if path.path.segments.len() == 1
            && path.path.segments.iter().next().is_some_and(|segment| segment.ident == "self"));
    is_self && matches!(&field.member, syn::Member::Named(ident) if ident == &ctx.field)
}

fn strip_refs(expr: &RustExpr) -> &RustExpr {
    match expr {
        RustExpr::Reference(reference) => strip_refs(&reference.expr),
        RustExpr::Paren(paren) => strip_refs(&paren.expr),
        RustExpr::Group(group) => strip_refs(&group.expr),
        other => other,
    }
}

fn map_op_call(expr: &RustExpr, ctx: &MethodCtx) -> Result<Option<MapOp>, FrontendError> {
    let RustExpr::MethodCall(call) = strip_refs(expr) else {
        return Ok(None);
    };
    if !is_self_field(&call.receiver, ctx) {
        return Ok(None);
    }
    let method = call.method.to_string();
    match method.as_str() {
        "insert" if call.args.len() == 2 => {
            let mut args = call.args.iter();
            let (Some(key), Some(value)) = (args.next(), args.next()) else {
                return Err(unsupported("map operation `insert` needs two arguments"));
            };
            Ok(Some(MapOp::Insert {
                key: state_arith(key, ctx)?,
                value: state_arith(value, ctx)?,
            }))
        }
        "remove" if call.args.len() == 1 => {
            let Some(key) = call.args.iter().next() else {
                return Err(unsupported("map operation `remove` needs one argument"));
            };
            Ok(Some(MapOp::Remove {
                key: state_arith(key, ctx)?,
            }))
        }
        "clear" if call.args.is_empty() => Ok(Some(MapOp::Clear)),
        "insert" | "remove" | "clear" => Err(unsupported(format!(
            "map operation `{method}` is called with the wrong number of arguments"
        ))),
        _ => Ok(None),
    }
}

fn map_obs_call(expr: &RustExpr, ctx: &MethodCtx) -> Result<Option<MapObs>, FrontendError> {
    let RustExpr::MethodCall(call) = strip_refs(expr) else {
        return Ok(None);
    };
    let method = call.method.to_string();
    if (method == "copied" || method == "cloned") && call.args.is_empty() {
        if let Some(MapObs::Get(key)) = map_obs_call(&call.receiver, ctx)? {
            return Ok(Some(MapObs::Get(key)));
        }
        return Ok(None);
    }
    if !is_self_field(&call.receiver, ctx) {
        return Ok(None);
    }
    let first_arg = call.args.iter().next();
    match method.as_str() {
        "get" if call.args.len() == 1 => match first_arg {
            Some(key) => Ok(Some(MapObs::Get(state_arith(key, ctx)?))),
            None => Ok(None),
        },
        "contains_key" if call.args.len() == 1 => match first_arg {
            Some(key) => Ok(Some(MapObs::Contains(state_arith(key, ctx)?))),
            None => Ok(None),
        },
        "len" if call.args.is_empty() => Ok(Some(MapObs::Len)),
        "is_empty" if call.args.is_empty() => Ok(Some(MapObs::IsEmpty)),
        _ => Ok(None),
    }
}

fn state_arith(expr: &RustExpr, ctx: &MethodCtx) -> Result<Arith, FrontendError> {
    match strip_refs(expr) {
        expr @ RustExpr::Lit(_) => match const_int(expr) {
            Some(value) => Ok(Arith::Lit(value)),
            None => Err(unsupported(
                "expected an integer literal in a state method body",
            )),
        },
        RustExpr::Path(path) => {
            let name = path
                .path
                .segments
                .last()
                .map(|segment| segment.ident.to_string())
                .unwrap_or_default();
            match ctx.int_param(&name) {
                Some(index) => Ok(Arith::Param(index)),
                None => Err(unsupported(format!(
                    "`{name}` is not an integer parameter of the method"
                ))),
            }
        }
        RustExpr::Unary(unary) if matches!(unary.op, syn::UnOp::Neg(_)) => {
            Ok(Arith::Neg(Box::new(state_arith(&unary.expr, ctx)?)))
        }
        RustExpr::Binary(binary) => {
            let op = match binary.op {
                BinOp::Add(_) => ArithOp::Add,
                BinOp::Sub(_) => ArithOp::Sub,
                BinOp::Mul(_) => ArithOp::Mul,
                BinOp::Div(_) => ArithOp::Div,
                BinOp::Rem(_) => ArithOp::Rem,
                _ => {
                    return Err(unsupported(
                        "expected integer arithmetic in a state method body",
                    ));
                }
            };
            Ok(Arith::Bin(
                op,
                Box::new(state_arith(&binary.left, ctx)?),
                Box::new(state_arith(&binary.right, ctx)?),
            ))
        }
        _ => Err(unsupported(
            "expected an integer expression over the method parameters in a state method body",
        )),
    }
}

fn parse_state_cond(expr: &RustExpr, ctx: &MethodCtx) -> Result<StateCond, FrontendError> {
    match strip_refs(expr) {
        RustExpr::Unary(unary) if matches!(unary.op, syn::UnOp::Not(_)) => Ok(StateCond::Not(
            Box::new(parse_state_cond(&unary.expr, ctx)?),
        )),
        RustExpr::Binary(binary) => parse_binary_cond(binary, ctx),
        expr => {
            if let Some(obs) = map_obs_call(expr, ctx)? {
                return Ok(match obs {
                    MapObs::Contains(key) => StateCond::Contains(key),
                    MapObs::IsEmpty => {
                        StateCond::ObsEq(MapObs::IsEmpty, ObsValue::Literal(Value::Bool(true)))
                    }
                    _ => {
                        return Err(unsupported(
                            "only contains_key and is_empty observations can be conditions as they stand",
                        ));
                    }
                });
            }
            if let Ok(value) = bool_literal(expr) {
                return Ok(StateCond::Lit(value));
            }
            if let RustExpr::Path(path) = expr
                && let Some(name) = path.path.segments.last().map(|s| s.ident.to_string())
                && let Some(index) = ctx.param_index(&name)
                && ctx
                    .params
                    .get(index)
                    .is_some_and(|(_, ty)| matches!(ty, Ty::Bool))
            {
                return Ok(StateCond::Param(index));
            }
            Err(unsupported(
                "expected a condition over map observations in a state method body",
            ))
        }
    }
}

fn parse_binary_cond(
    binary: &syn::ExprBinary,
    ctx: &MethodCtx,
) -> Result<StateCond, FrontendError> {
    match binary.op {
        BinOp::And(_) => Ok(StateCond::And(
            Box::new(parse_state_cond(&binary.left, ctx)?),
            Box::new(parse_state_cond(&binary.right, ctx)?),
        )),
        BinOp::Or(_) => Ok(StateCond::Or(
            Box::new(parse_state_cond(&binary.left, ctx)?),
            Box::new(parse_state_cond(&binary.right, ctx)?),
        )),
        BinOp::Eq(_) | BinOp::Ne(_) => {
            let negate = matches!(binary.op, BinOp::Ne(_));
            for (obs_side, value_side) in
                [(&binary.left, &binary.right), (&binary.right, &binary.left)]
            {
                if let Some(obs) = map_obs_call(obs_side, ctx)? {
                    let cond = if let MapObs::Len = obs
                        && let Some(literal) = const_int(value_side)
                    {
                        StateCond::ObsEq(MapObs::Len, ObsValue::Literal(Value::Int(literal)))
                    } else {
                        StateCond::ObsEq(obs, obs_value(value_side, ctx)?)
                    };
                    return Ok(if negate {
                        StateCond::Not(Box::new(cond))
                    } else {
                        cond
                    });
                }
            }
            Err(unsupported(
                "an equality in a state method condition must compare a map observation",
            ))
        }
        BinOp::Gt(_) | BinOp::Ge(_) | BinOp::Lt(_) | BinOp::Le(_) => {
            let op = match binary.op {
                BinOp::Gt(_) => CmpOp::Gt,
                BinOp::Ge(_) => CmpOp::Ge,
                BinOp::Lt(_) => CmpOp::Lt,
                _ => CmpOp::Le,
            };
            if let Some(MapObs::Len) = map_obs_call(&binary.left, ctx)?
                && let Some(literal) = const_int(&binary.right)
            {
                return Ok(StateCond::LenCmp(op, literal));
            }
            if let Some(MapObs::Len) = map_obs_call(&binary.right, ctx)?
                && let Some(literal) = const_int(&binary.left)
            {
                let flipped = match op {
                    CmpOp::Gt => CmpOp::Lt,
                    CmpOp::Ge => CmpOp::Le,
                    CmpOp::Lt => CmpOp::Gt,
                    CmpOp::Le => CmpOp::Ge,
                };
                return Ok(StateCond::LenCmp(flipped, literal));
            }
            Err(unsupported(
                "an ordering in a state method condition must compare the map length",
            ))
        }
        _ => Err(unsupported(
            "expected a condition over map observations in a state method body",
        )),
    }
}

fn obs_value(expr: &RustExpr, ctx: &MethodCtx) -> Result<ObsValue, FrontendError> {
    match strip_refs(expr) {
        RustExpr::Path(path) => {
            let name = path
                .path
                .segments
                .last()
                .map(|segment| segment.ident.to_string())
                .unwrap_or_default();
            if name == "None" {
                return Ok(ObsValue::Literal(Value::OptionInt(None)));
            }
            if let Some(index) = ctx.param_index(&name) {
                return Ok(ObsValue::Param(index));
            }
            Err(unsupported(format!(
                "`{name}` is not a value the condition can compare against"
            )))
        }
        RustExpr::Call(call) => {
            let is_some = matches!(call.func.as_ref(), RustExpr::Path(path)
                if path.path.segments.last().is_some_and(|s| s.ident == "Some"));
            if is_some && call.args.len() == 1 {
                let Some(first) = call.args.iter().next() else {
                    return Err(unsupported("a `Some` comparison needs one argument"));
                };
                return match obs_value(first, ctx)? {
                    ObsValue::Param(index) => Ok(ObsValue::Param(index)),
                    ObsValue::Literal(Value::Int(value)) => {
                        Ok(ObsValue::Literal(Value::OptionInt(Some(value))))
                    }
                    ObsValue::Literal(_) => Err(unsupported(
                        "a `Some` comparison needs an integer or parameter",
                    )),
                };
            }
            Err(unsupported(
                "expected a literal or parameter in a state condition",
            ))
        }
        expr => {
            if let Ok(value) = bool_literal(expr) {
                return Ok(ObsValue::Literal(Value::Bool(value)));
            }
            if let Some(value) = const_int(expr) {
                return Ok(ObsValue::Literal(Value::Int(value)));
            }
            Err(unsupported(
                "expected a literal or parameter in a state condition",
            ))
        }
    }
}

fn substitute(expr: &RustExpr, bindings: &[(String, RustExpr)]) -> RustExpr {
    if let RustExpr::Path(path) = expr
        && path.path.segments.len() == 1
        && let Some((_, bound)) = bindings.iter().find(|(name, _)| {
            path.path
                .segments
                .iter()
                .next()
                .is_some_and(|segment| segment.ident == name.as_str())
        })
    {
        return bound.clone();
    }
    let mut expr = expr.clone();
    match &mut expr {
        RustExpr::Binary(binary) => {
            *binary.left = substitute(&binary.left, bindings);
            *binary.right = substitute(&binary.right, bindings);
        }
        RustExpr::Unary(unary) => {
            *unary.expr = substitute(&unary.expr, bindings);
        }
        RustExpr::Paren(paren) => {
            *paren.expr = substitute(&paren.expr, bindings);
        }
        RustExpr::Group(group) => {
            *group.expr = substitute(&group.expr, bindings);
        }
        RustExpr::Reference(reference) => {
            *reference.expr = substitute(&reference.expr, bindings);
        }
        RustExpr::MethodCall(call) => {
            *call.receiver = substitute(&call.receiver, bindings);
            for arg in &mut call.args {
                *arg = substitute(arg, bindings);
            }
        }
        RustExpr::Call(call) => {
            for arg in &mut call.args {
                *arg = substitute(arg, bindings);
            }
        }
        RustExpr::If(if_expr) => {
            *if_expr.cond = substitute(&if_expr.cond, bindings);
        }
        _ => {}
    }
    expr
}

/// One target-method call inside a trace.
#[derive(Debug, Clone)]
pub struct Sample {
    /// The test the sample came from.
    pub test: String,
    /// The concrete state before the call.
    pub pre: BTreeMap<i128, i128>,
    /// The call arguments.
    pub args: Vec<Value>,
    /// The asserted return value, when the call sits in an assertion.
    pub asserted: Option<Value>,
    /// Observations asserted after the call.
    pub post: Vec<PostObs>,
}

/// An observation asserted after a target call.
#[derive(Debug, Clone)]
pub struct PostObs {
    /// Index of the observing method in the implementation.
    pub method: usize,
    /// The observation call arguments.
    pub args: Vec<Value>,
    /// The asserted value.
    pub expected: Value,
}

/// The traces read from a tests source.
#[derive(Debug, Default)]
pub struct TraceSet {
    /// Samples for the target method.
    pub samples: Vec<Sample>,
    /// Setup assertions that contradict the state the setup builds.
    pub setup_failures: Vec<String>,
    /// How many traces were read.
    pub traces: usize,
    /// Why each unread trace was skipped.
    pub skipped: Vec<String>,
}

impl TraceSet {
    /// Merges another set of traces into this one.
    pub fn extend(&mut self, other: TraceSet) {
        self.samples.extend(other.samples);
        self.setup_failures.extend(other.setup_failures);
        self.traces = self.traces.saturating_add(other.traces);
        self.skipped.extend(other.skipped);
    }
}

/// Reads traces for the target method from a tests source.
///
/// # Errors
///
/// Returns an error only when the source does not parse; individual
/// tests that are not straight-line traces are skipped with a reason.
pub fn parse_state_traces(
    source: &str,
    imp: &StateImpl,
    target: usize,
) -> Result<TraceSet, FrontendError> {
    let file = syn::parse_file(source).map_err(FrontendError::Parse)?;
    let mut set = TraceSet::default();
    collect_traces(&file.items, imp, target, &mut set);
    Ok(set)
}

/// Collects traces from test functions at one item level, descending
/// into modules: unit tests conventionally live in a `#[cfg(test)]`
/// module inside the implementation file itself.
fn collect_traces(items: &[Item], imp: &StateImpl, target: usize, set: &mut TraceSet) {
    for item in items {
        match item {
            Item::Fn(function) => {
                if !is_test_fn(function) {
                    continue;
                }
                match read_trace(function, imp, target) {
                    Ok((samples, failures)) => {
                        set.samples.extend(samples);
                        set.setup_failures.extend(failures);
                        set.traces = set.traces.saturating_add(1);
                    }
                    Err(reason) => set
                        .skipped
                        .push(format!("{}: {reason}", function.sig.ident)),
                }
            }
            Item::Mod(module) => {
                if let Some((_, inner)) = &module.content {
                    collect_traces(inner, imp, target, set);
                }
            }
            _ => {}
        }
    }
}

fn read_trace(
    function: &ItemFn,
    imp: &StateImpl,
    target: usize,
) -> Result<(Vec<Sample>, Vec<String>), String> {
    let test = function.sig.ident.to_string();
    let mut stmts = function.block.stmts.iter();
    let Some(first) = stmts.next() else {
        return Err("the test is empty".to_string());
    };
    let receiver = constructor_binding(first, imp).ok_or_else(|| {
        format!(
            "the test does not start by constructing `{}`",
            imp.type_name
        )
    })?;
    let mut state: BTreeMap<i128, i128> = BTreeMap::new();
    let mut samples: Vec<Sample> = Vec::new();
    let mut failures: Vec<String> = Vec::new();
    for stmt in stmts {
        match stmt {
            Stmt::Expr(expr, _) => {
                if let Some((name, args)) = receiver_call(expr, &receiver) {
                    apply_call(
                        &test,
                        &name,
                        &args,
                        None,
                        imp,
                        target,
                        &mut state,
                        &mut samples,
                        &mut failures,
                    )?;
                } else if let Some(mac) = assert_macro(expr) {
                    apply_assert(
                        &test,
                        &mac.mac,
                        &receiver,
                        imp,
                        target,
                        &mut state,
                        &mut samples,
                        &mut failures,
                    )?;
                } else {
                    return Err(
                        "a statement is not a call on the store or an assertion".to_string()
                    );
                }
            }
            Stmt::Macro(stmt_macro) => {
                apply_assert(
                    &test,
                    &stmt_macro.mac,
                    &receiver,
                    imp,
                    target,
                    &mut state,
                    &mut samples,
                    &mut failures,
                )?;
            }
            Stmt::Local(local) => {
                let is_underscore = matches!(&local.pat, Pat::Wild(_));
                let Some(init) = &local.init else {
                    return Err("a let binding has no initializer".to_string());
                };
                if is_underscore && let Some((name, args)) = receiver_call(&init.expr, &receiver) {
                    apply_call(
                        &test,
                        &name,
                        &args,
                        None,
                        imp,
                        target,
                        &mut state,
                        &mut samples,
                        &mut failures,
                    )?;
                } else {
                    return Err("a let binding is not a discarded call on the store".to_string());
                }
            }
            Stmt::Item(_) => {
                return Err("the trace is not a straight line of calls and assertions".to_string());
            }
        }
    }
    Ok((samples, failures))
}

fn constructor_binding(stmt: &Stmt, imp: &StateImpl) -> Option<String> {
    let Stmt::Local(local) = stmt else {
        return None;
    };
    let Pat::Ident(ident) = &local.pat else {
        return None;
    };
    if ident.by_ref.is_some() {
        return None;
    }
    let init = local.init.as_ref()?;
    let RustExpr::Call(call) = init.expr.as_ref() else {
        return None;
    };
    if !call.args.is_empty() {
        return None;
    }
    let RustExpr::Path(path) = call.func.as_ref() else {
        return None;
    };
    let segments: Vec<&syn::PathSegment> = path.path.segments.iter().collect();
    let [.., owner, ctor] = segments.as_slice() else {
        return None;
    };
    let ctor_name = ctor.ident.to_string();
    if owner.ident != imp.type_name || !imp.constructors.contains(&ctor_name) {
        return None;
    }
    Some(ident.ident.to_string())
}

/// A method call on the receiver: the method name and its argument expressions.
fn receiver_call<'a>(expr: &'a RustExpr, receiver: &str) -> Option<(String, Vec<&'a RustExpr>)> {
    let expr = strip_refs(expr);
    let RustExpr::MethodCall(call) = expr else {
        return None;
    };
    let RustExpr::Path(path) = strip_refs(&call.receiver) else {
        return None;
    };
    let is_receiver = path.path.segments.len() == 1
        && path
            .path
            .segments
            .iter()
            .next()
            .is_some_and(|segment| segment.ident == receiver);
    if !is_receiver {
        return None;
    }
    Some((call.method.to_string(), call.args.iter().collect()))
}

fn assert_macro(expr: &RustExpr) -> Option<&syn::ExprMacro> {
    let RustExpr::Macro(mac) = strip_refs(expr) else {
        return None;
    };
    let name = mac.mac.path.segments.last()?.ident.to_string();
    (name == "assert_eq" || name == "assert").then_some(mac)
}

#[allow(
    clippy::too_many_arguments,
    reason = "the trace-walking context is threaded through every call"
)]
fn apply_call(
    test: &str,
    name: &str,
    arg_exprs: &[&RustExpr],
    asserted: Option<Value>,
    imp: &StateImpl,
    target: usize,
    state: &mut BTreeMap<i128, i128>,
    samples: &mut Vec<Sample>,
    failures: &mut Vec<String>,
) -> Result<(), String> {
    let Some(index) = imp.methods.iter().position(|m| m.name == name) else {
        return Err(format!(
            "the trace calls `{name}`, which is not a readable method"
        ));
    };
    let Some(method) = imp.methods.get(index) else {
        return Err("the method index is out of range".to_string());
    };
    let mut args = Vec::with_capacity(arg_exprs.len());
    for (expr, (_, ty)) in arg_exprs.iter().zip(&method.params) {
        args.push(arg_literal(expr, ty).ok_or_else(|| {
            format!("an argument to `{name}` is not a literal the trace reader supports")
        })?);
    }
    if args.len() != method.params.len() {
        return Err(format!(
            "`{name}` is called with the wrong number of arguments"
        ));
    }
    if index == target {
        let pre = state.clone();
        simulate(&method.body, state, &args)
            .map_err(|error| format!("simulating `{name}` failed: {error}"))?;
        samples.push(Sample {
            test: test.to_string(),
            pre,
            args,
            asserted,
            post: Vec::new(),
        });
        return Ok(());
    }
    if method_mutates(&method.body) {
        let result = simulate(&method.body, state, &args)
            .map_err(|error| format!("simulating `{name}` failed: {error}"))?;
        if let Some(expected) = asserted
            && result != expected
        {
            failures.push(format!(
                "{test}: setup call {name}({}) is asserted to return {}, but the state built so far gives {}",
                render_args(&args),
                expected.render(),
                result.render()
            ));
        }
        return Ok(());
    }
    let mut untouched = state.clone();
    let result = simulate(&method.body, &mut untouched, &args)
        .map_err(|error| format!("simulating `{name}` failed: {error}"))?;
    if let Some(expected) = asserted {
        if let Some(sample) = samples.last_mut() {
            sample.post.push(PostObs {
                method: index,
                args,
                expected,
            });
        } else if result != expected {
            failures.push(format!(
                "{test}: setup assertion {name}({}) == {} fails; the state built so far gives {}",
                render_args(&args),
                expected.render(),
                result.render()
            ));
        }
    }
    Ok(())
}

#[allow(
    clippy::too_many_arguments,
    reason = "the trace-walking context is threaded through every call"
)]
fn apply_assert_eq(
    test: &str,
    parts: &[proc_macro2::TokenStream],
    receiver: &str,
    imp: &StateImpl,
    target: usize,
    state: &mut BTreeMap<i128, i128>,
    samples: &mut Vec<Sample>,
    failures: &mut Vec<String>,
) -> Result<(), String> {
    let [left_tokens, right_tokens] = parts else {
        return Err("assert_eq! in a trace needs exactly two sides".to_string());
    };
    let left = syn::parse2::<RustExpr>(left_tokens.clone())
        .map_err(|_| "an assert_eq! side does not parse".to_string())?;
    let right = syn::parse2::<RustExpr>(right_tokens.clone())
        .map_err(|_| "an assert_eq! side does not parse".to_string())?;
    for (call_side, value_side) in [(&left, &right), (&right, &left)] {
        if let Some((method_name, arg_exprs)) = receiver_call(call_side, receiver) {
            let Some(method) = imp.methods.iter().find(|m| m.name == method_name) else {
                return Err(format!(
                    "the trace calls `{method_name}`, which is not a readable method"
                ));
            };
            let expected = return_literal(value_side, method.returns).ok_or_else(|| {
                "the asserted value is not a literal the trace reader supports".to_string()
            })?;
            return apply_call(
                test,
                &method_name,
                &arg_exprs,
                Some(expected),
                imp,
                target,
                state,
                samples,
                failures,
            );
        }
    }
    Err("assert_eq! in a trace must call a method on the store".to_string())
}

#[allow(
    clippy::too_many_arguments,
    reason = "the trace-walking context is threaded through every call"
)]
fn apply_assert(
    test: &str,
    mac: &syn::Macro,
    receiver: &str,
    imp: &StateImpl,
    target: usize,
    state: &mut BTreeMap<i128, i128>,
    samples: &mut Vec<Sample>,
    failures: &mut Vec<String>,
) -> Result<(), String> {
    let name = mac
        .path
        .segments
        .last()
        .map(|segment| segment.ident.to_string())
        .unwrap_or_default();
    let parts = split_macro_args(&mac.tokens);
    if name == "assert_eq" {
        return apply_assert_eq(
            test, &parts, receiver, imp, target, state, samples, failures,
        );
    }
    let [only] = parts.as_slice() else {
        return Err("assert! in a trace needs one condition".to_string());
    };
    let cond = syn::parse2::<RustExpr>(only.clone())
        .map_err(|_| "an assert! condition does not parse".to_string())?;
    match &cond {
        RustExpr::Binary(binary) if matches!(binary.op, BinOp::Eq(_) | BinOp::Ne(_)) => {
            let negate = matches!(binary.op, BinOp::Ne(_));
            for (call_side, value_side) in
                [(&binary.left, &binary.right), (&binary.right, &binary.left)]
            {
                if let Some((method_name, arg_exprs)) = receiver_call(call_side, receiver) {
                    let value = bool_literal(value_side)
                        .map_err(|_| "an assert! comparison needs a Boolean literal".to_string())?;
                    return apply_call(
                        test,
                        &method_name,
                        &arg_exprs,
                        Some(Value::Bool(value != negate)),
                        imp,
                        target,
                        state,
                        samples,
                        failures,
                    );
                }
            }
            Err("assert! must compare a call on the store".to_string())
        }
        RustExpr::Unary(unary) if matches!(unary.op, syn::UnOp::Not(_)) => {
            let Some((method_name, arg_exprs)) = receiver_call(&unary.expr, receiver) else {
                return Err("assert! in a trace must call a method on the store".to_string());
            };
            apply_call(
                test,
                &method_name,
                &arg_exprs,
                Some(Value::Bool(false)),
                imp,
                target,
                state,
                samples,
                failures,
            )
        }
        other => {
            let Some((method_name, arg_exprs)) = receiver_call(other, receiver) else {
                return Err("assert! in a trace must call a method on the store".to_string());
            };
            apply_call(
                test,
                &method_name,
                &arg_exprs,
                Some(Value::Bool(true)),
                imp,
                target,
                state,
                samples,
                failures,
            )
        }
    }
}

fn split_macro_args(tokens: &proc_macro2::TokenStream) -> Vec<proc_macro2::TokenStream> {
    use proc_macro2::TokenTree;
    let mut parts: Vec<Vec<TokenTree>> = vec![Vec::new()];
    for tree in tokens.clone() {
        if matches!(&tree, TokenTree::Punct(punct) if punct.as_char() == ',') {
            parts.push(Vec::new());
        } else if let Some(last) = parts.last_mut() {
            last.push(tree);
        }
    }
    parts
        .into_iter()
        .map(|trees| trees.into_iter().collect())
        .collect()
}

fn arg_literal(expr: &RustExpr, ty: &Ty) -> Option<Value> {
    match ty {
        Ty::Int { .. } => int_literal(expr, ty).map(Value::Int),
        Ty::Bool => bool_literal(expr).ok().map(Value::Bool),
        _ => None,
    }
}

fn return_literal(expr: &RustExpr, returns: StateReturn) -> Option<Value> {
    match returns {
        StateReturn::OptionInt => match strip_refs(expr) {
            RustExpr::Path(path)
                if path.path.segments.last().is_some_and(|s| s.ident == "None") =>
            {
                Some(Value::OptionInt(None))
            }
            RustExpr::Call(call) => {
                let is_some = matches!(call.func.as_ref(), RustExpr::Path(path)
                    if path.path.segments.last().is_some_and(|s| s.ident == "Some"));
                if is_some && call.args.len() == 1 {
                    call.args
                        .iter()
                        .next()
                        .and_then(const_int)
                        .map(|v| Value::OptionInt(Some(v)))
                } else {
                    None
                }
            }
            _ => None,
        },
        StateReturn::Bool => bool_literal(expr).ok().map(Value::Bool),
        StateReturn::Int => const_int(expr).map(Value::Int),
        StateReturn::Unit => match strip_refs(expr) {
            RustExpr::Tuple(tuple) if tuple.elems.is_empty() => Some(Value::Unit),
            _ => None,
        },
    }
}

fn method_mutates(body: &StateBody) -> bool {
    match body {
        StateBody::Block { ops, .. } => !ops.is_empty(),
        StateBody::Seq { .. } => true,
        StateBody::If {
            then_body,
            else_body,
            ..
        } => method_mutates(then_body) || method_mutates(else_body),
    }
}

fn render_args(args: &[Value]) -> String {
    args.iter()
        .map(Value::render)
        .collect::<Vec<_>>()
        .join(", ")
}

/// Whether the target key is present in the pre-state, refined by the stored value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Presence {
    /// The key is not in the map.
    Absent,
    /// The key is present (the method takes no value argument).
    Present,
    /// The key is present and stores the value argument.
    PresentSame,
    /// The key is present and stores a different value.
    PresentDifferent,
}

/// The feature vector a cell is identified by.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Features {
    presence: Option<Presence>,
    len_zero: Option<bool>,
}

/// One check of the state diagnosis.
#[derive(Debug, Clone, Serialize)]
pub struct StateCheck {
    /// The check outcome.
    pub status: DiagnosticStatus,
    /// Why the outcome is not settled, when it is not.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// Evidence lines.
    pub lines: Vec<String>,
}

impl StateCheck {
    fn settled(status: DiagnosticStatus, lines: Vec<String>) -> Self {
        StateCheck {
            status,
            reason: None,
            lines,
        }
    }

    fn unknown(reason: &str) -> Self {
        StateCheck {
            status: DiagnosticStatus::Unknown,
            reason: Some(reason.to_string()),
            lines: Vec::new(),
        }
    }
}

/// The diagnosis of one state method against its traces.
#[derive(Debug, Clone, Serialize)]
pub struct StateAnalysis {
    /// `Type::method` being diagnosed.
    pub target: String,
    /// The number of feature cells the implementation distinguishes.
    pub cells: usize,
    /// The number of samples read.
    pub samples: usize,
    /// The number of traces read.
    pub traces: usize,
    /// The number of traces skipped, with reasons in the trace set.
    pub skipped_traces: usize,
    /// A1: samples do not contradict each other.
    pub consistency: StateCheck,
    /// A2: setup assertions agree with the states the setups build.
    pub anchored_feasibility: StateCheck,
    /// Every cell is witnessed by a sample.
    pub partition_determination: StateCheck,
    /// C: the body, simulated, reproduces the asserted returns and observations.
    pub implementation_conformance: StateCheck,
}

fn key_param(body: &StateBody) -> Option<usize> {
    fn from_arith(arith: &Arith) -> Option<usize> {
        match arith {
            Arith::Param(index) => Some(*index),
            Arith::Neg(inner) => from_arith(inner),
            Arith::Bin(_, left, right) => from_arith(left).or_else(|| from_arith(right)),
            Arith::Lit(_) => None,
        }
    }
    fn from_obs(obs: &MapObs) -> Option<usize> {
        match obs {
            MapObs::Get(key) | MapObs::Contains(key) => from_arith(key),
            MapObs::Len | MapObs::IsEmpty => None,
        }
    }
    fn from_cond(cond: &StateCond) -> Option<usize> {
        match cond {
            StateCond::Contains(key) => from_arith(key),
            StateCond::ObsEq(obs, _) => from_obs(obs),
            StateCond::Not(inner) => from_cond(inner),
            StateCond::And(left, right) | StateCond::Or(left, right) => {
                from_cond(left).or_else(|| from_cond(right))
            }
            _ => None,
        }
    }
    match body {
        StateBody::Block { ops, result } => {
            for op in ops {
                match op {
                    MapOp::Insert { key, .. } | MapOp::Remove { key } => {
                        if let Some(index) = from_arith(key) {
                            return Some(index);
                        }
                    }
                    MapOp::Clear => {}
                }
            }
            match result {
                StateResult::Observation(obs) => from_obs(obs),
                _ => None,
            }
        }
        StateBody::Seq { ops, rest } => {
            for op in ops {
                match op {
                    MapOp::Insert { key, .. } | MapOp::Remove { key } => {
                        if let Some(index) = from_arith(key) {
                            return Some(index);
                        }
                    }
                    MapOp::Clear => {}
                }
            }
            key_param(rest)
        }
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => from_cond(cond)
            .or_else(|| key_param(then_body))
            .or_else(|| key_param(else_body)),
    }
}

fn value_param(body: &StateBody) -> Option<usize> {
    fn walk(body: &StateBody) -> Option<usize> {
        match body {
            StateBody::Block { ops, .. } | StateBody::Seq { ops, .. } => {
                for op in ops {
                    if let MapOp::Insert { value, .. } = op
                        && let Arith::Param(index) = value
                    {
                        return Some(*index);
                    }
                }
                match body {
                    StateBody::Seq { rest, .. } => walk(rest),
                    _ => None,
                }
            }
            StateBody::If {
                then_body,
                else_body,
                ..
            } => walk(then_body).or_else(|| walk(else_body)),
        }
    }
    walk(body)
}

/// Whether the stored value at the key can change the method's outcome.
///
/// True when an `insert`'s own return (the old value) flows out of the
/// body, or a condition compares the stored value against the value
/// parameter. A method that only branches on presence, like
/// `put_if_absent`, does not split the present cell by the stored value.
fn value_split(body: &StateBody, value_index: usize) -> bool {
    fn cond_splits(cond: &StateCond, value_index: usize) -> bool {
        match cond {
            StateCond::ObsEq(MapObs::Get(_), ObsValue::Param(index)) => *index == value_index,
            StateCond::Not(inner) => cond_splits(inner, value_index),
            StateCond::And(left, right) | StateCond::Or(left, right) => {
                cond_splits(left, value_index) || cond_splits(right, value_index)
            }
            _ => false,
        }
    }
    match body {
        StateBody::Block { ops, result } => {
            matches!(result, StateResult::OpResult)
                && ops.iter().any(|op| {
                    matches!(op, MapOp::Insert { value: Arith::Param(index), .. } if *index == value_index)
                })
        }
        StateBody::Seq { rest, .. } => value_split(rest, value_index),
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => {
            cond_splits(cond, value_index)
                || value_split(then_body, value_index)
                || value_split(else_body, value_index)
        }
    }
}

fn body_reads_len(body: &StateBody) -> bool {
    fn obs_reads(obs: &MapObs) -> bool {
        matches!(obs, MapObs::Len | MapObs::IsEmpty)
    }
    fn cond_reads(cond: &StateCond) -> bool {
        match cond {
            StateCond::ObsEq(obs, _) => obs_reads(obs),
            StateCond::LenCmp(..) => true,
            StateCond::Not(inner) => cond_reads(inner),
            StateCond::And(left, right) | StateCond::Or(left, right) => {
                cond_reads(left) || cond_reads(right)
            }
            _ => false,
        }
    }
    match body {
        StateBody::Block { result, .. } => match result {
            StateResult::Observation(obs) => obs_reads(obs),
            _ => false,
        },
        StateBody::Seq { rest, .. } => body_reads_len(rest),
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => cond_reads(cond) || body_reads_len(then_body) || body_reads_len(else_body),
    }
}

fn features_of(
    key_index: Option<usize>,
    value_index: Option<usize>,
    split: bool,
    reads_len: bool,
    sample: &Sample,
) -> Features {
    let presence = key_index.map(|index| {
        let key = match sample.args.get(index) {
            Some(Value::Int(value)) => *value,
            _ => 0,
        };
        match sample.pre.get(&key) {
            None => Presence::Absent,
            Some(stored) => match value_index {
                Some(value_idx) if split => match sample.args.get(value_idx) {
                    Some(Value::Int(value)) if *stored == *value => Presence::PresentSame,
                    _ => Presence::PresentDifferent,
                },
                _ => Presence::Present,
            },
        }
    });
    Features {
        presence,
        len_zero: reads_len.then_some(sample.pre.is_empty()),
    }
}

fn cell_set(key_index: Option<usize>, split: bool, reads_len: bool) -> BTreeSet<Features> {
    let presences: Vec<Option<Presence>> = match (key_index, split) {
        (None, _) => vec![None],
        (Some(_), true) => vec![
            Some(Presence::Absent),
            Some(Presence::PresentSame),
            Some(Presence::PresentDifferent),
        ],
        (Some(_), false) => vec![Some(Presence::Absent), Some(Presence::Present)],
    };
    let lens: Vec<Option<bool>> = if reads_len {
        vec![Some(true), Some(false)]
    } else {
        vec![None]
    };
    let mut cells = BTreeSet::new();
    for presence in &presences {
        for len_zero in &lens {
            cells.insert(Features {
                presence: *presence,
                len_zero: *len_zero,
            });
        }
    }
    cells
}

fn describe_cell(features: Features) -> String {
    let mut parts = Vec::new();
    match features.presence {
        Some(Presence::Absent) => parts.push("key absent".to_string()),
        Some(Presence::Present) => parts.push("key present".to_string()),
        Some(Presence::PresentSame) => {
            parts.push("key present, storing the value argument".to_string());
        }
        Some(Presence::PresentDifferent) => {
            parts.push("key present, storing a different value".to_string());
        }
        None => {}
    }
    match features.len_zero {
        Some(true) => parts.push("store empty".to_string()),
        Some(false) => parts.push("store non-empty".to_string()),
        None => {}
    }
    if parts.is_empty() {
        "any state".to_string()
    } else {
        parts.join(", ")
    }
}

/// Runs the state checks for the target method over the read traces.
#[must_use]
fn consistency_check(imp: &StateImpl, set: &TraceSet, sample_features: &[Features]) -> StateCheck {
    // A1: same features and arguments, different asserted outcomes.
    let mut groups: BTreeMap<(Features, Vec<Value>), Vec<&Sample>> = BTreeMap::new();
    for (sample, features) in set.samples.iter().zip(sample_features.iter()) {
        groups
            .entry((*features, sample.args.clone()))
            .or_default()
            .push(sample);
    }
    let mut a1_lines = Vec::new();
    for ((features, args), group) in &groups {
        let returns: BTreeSet<&Value> = group.iter().filter_map(|s| s.asserted.as_ref()).collect();
        if returns.len() > 1 {
            a1_lines.push(format!(
                "samples with {} and arguments ({}) assert different returns: {}",
                describe_cell(*features),
                render_args(args),
                returns
                    .iter()
                    .map(|v| v.render())
                    .collect::<Vec<_>>()
                    .join(" vs ")
            ));
        }
        let mut post: BTreeMap<(usize, Vec<Value>), BTreeSet<&Value>> = BTreeMap::new();
        for sample in group {
            for obs in &sample.post {
                post.entry((obs.method, obs.args.clone()))
                    .or_default()
                    .insert(&obs.expected);
            }
        }
        for ((obs_method, obs_args), expected) in &post {
            if expected.len() > 1 {
                let obs_name = imp
                    .methods
                    .get(*obs_method)
                    .map_or("?", |method| method.name.as_str());
                a1_lines.push(format!(
                    "samples with {} assert different post-observations for {obs_name}({})",
                    describe_cell(*features),
                    render_args(obs_args)
                ));
            }
        }
    }
    StateCheck::settled(
        if a1_lines.is_empty() {
            DiagnosticStatus::Satisfied
        } else {
            DiagnosticStatus::Violated
        },
        a1_lines,
    )
}

fn partition_check(
    imp: &StateImpl,
    method: &StateMethod,
    cells: &BTreeSet<Features>,
    sample_features: &[Features],
    set: &TraceSet,
) -> StateCheck {
    // Partition: every cell witnessed by a sample.
    let witnessed: BTreeSet<Features> = sample_features.iter().copied().collect();
    let missing: Vec<&Features> = cells.difference(&witnessed).collect();
    let mut partition_lines = Vec::new();
    for cell in &missing {
        partition_lines.push(format!("unwitnessed cell: {}", describe_cell(**cell)));
        partition_lines.push(format!("proposal: {}", proposal(imp, method, **cell, set)));
    }
    StateCheck::settled(
        if missing.is_empty() && !set.samples.is_empty() {
            DiagnosticStatus::Satisfied
        } else {
            DiagnosticStatus::Violated
        },
        partition_lines,
    )
}

fn conformance_check(imp: &StateImpl, method: &StateMethod, set: &TraceSet) -> StateCheck {
    // C: simulate the body and compare with the asserted outcomes.
    let mut c_lines = Vec::new();
    let checked = set
        .samples
        .iter()
        .filter(|sample| sample.asserted.is_some() || !sample.post.is_empty())
        .count();
    for sample in &set.samples {
        if sample.asserted.is_none() && sample.post.is_empty() {
            continue;
        }
        let mut post_state = sample.pre.clone();
        match simulate(&method.body, &mut post_state, &sample.args) {
            Ok(result) => {
                if let Some(expected) = &sample.asserted
                    && result != *expected
                {
                    c_lines.push(format!(
                        "{}: {}({}) is asserted to return {}, but the implementation gives {}",
                        sample.test,
                        method.name,
                        render_args(&sample.args),
                        expected.render(),
                        result.render()
                    ));
                }
                for obs in &sample.post {
                    let Some(obs_method) = imp.methods.get(obs.method) else {
                        continue;
                    };
                    let mut state = post_state.clone();
                    match simulate(&obs_method.body, &mut state, &obs.args) {
                    Ok(actual) if actual == obs.expected => {}
                    Ok(actual) => c_lines.push(format!(
                        "{}: after {}({}), {}({}) is asserted to be {}, but the implementation gives {}",
                        sample.test,
                        method.name,
                        render_args(&sample.args),
                        obs_method.name,
                        render_args(&obs.args),
                        obs.expected.render(),
                        actual.render()
                    )),
                    Err(error) => c_lines.push(format!(
                        "{}: simulating {} after the call failed: {error}",
                        sample.test, obs_method.name
                    )),
                }
                }
            }
            Err(error) => c_lines.push(format!(
                "{}: simulating {}({}) failed: {error}",
                sample.test,
                method.name,
                render_args(&sample.args)
            )),
        }
    }
    if !c_lines.is_empty() {
        StateCheck::settled(DiagnosticStatus::Violated, c_lines)
    } else if checked == 0 {
        StateCheck::unknown("no sample asserts a return value or a post-state observation")
    } else {
        StateCheck::settled(DiagnosticStatus::Satisfied, Vec::new())
    }
}

/// Runs the state checks for the target method over the read traces.
#[must_use]
pub fn analyze_state(imp: &StateImpl, method: &StateMethod, set: &TraceSet) -> StateAnalysis {
    let key_index = key_param(&method.body);
    let value_index = value_param(&method.body);
    let reads_len = body_reads_len(&method.body)
        || matches!(
            method.body,
            StateBody::Block {
                result: StateResult::Observation(MapObs::Len | MapObs::IsEmpty),
                ..
            }
        );
    let split = value_index.is_some_and(|index| value_split(&method.body, index));
    let cells = cell_set(key_index, split, reads_len);
    let sample_features: Vec<Features> = set
        .samples
        .iter()
        .map(|sample| features_of(key_index, value_index, split, reads_len, sample))
        .collect();

    let consistency = consistency_check(imp, set, &sample_features);

    // A2: setup assertions against the states the setups build.
    let anchored_feasibility = if !set.setup_failures.is_empty() {
        StateCheck::settled(DiagnosticStatus::Violated, set.setup_failures.clone())
    } else if set.traces == 0 {
        StateCheck::unknown("no traces were read")
    } else {
        StateCheck::settled(DiagnosticStatus::Satisfied, Vec::new())
    };

    let partition = partition_check(imp, method, &cells, &sample_features, set);

    let conformance = conformance_check(imp, method, set);

    StateAnalysis {
        target: format!("{}::{}", imp.type_name, method.name),
        cells: cells.len(),
        samples: set.samples.len(),
        traces: set.traces,
        skipped_traces: set.skipped.len(),
        consistency,
        anchored_feasibility,
        partition_determination: partition,
        implementation_conformance: conformance,
    }
}

fn proposal(imp: &StateImpl, method: &StateMethod, cell: Features, set: &TraceSet) -> String {
    let value_rep = set
        .samples
        .iter()
        .find_map(|s| s.args.get(1).cloned())
        .unwrap_or(Value::Int(10));
    let mut setup = String::new();
    match cell.presence {
        Some(Presence::PresentSame | Presence::PresentDifferent) => {
            let stored = if cell.presence == Some(Presence::PresentSame) {
                value_rep.clone()
            } else {
                match value_rep {
                    Value::Int(value) => {
                        Value::Int(value.checked_add(1).unwrap_or(value.saturating_sub(1)))
                    }
                    _ => Value::Int(0),
                }
            };
            setup = format!(
                "build a store holding the key (for example insert it first, storing {})",
                stored.render()
            );
        }
        Some(Presence::Present) => {
            setup = "build a store holding the key (insert it first)".to_string();
        }
        Some(Presence::Absent) => {
            setup = "use a store without the key (for example a fresh store)".to_string();
        }
        None => {}
    }
    if cell.len_zero == Some(false) && cell.presence == Some(Presence::Absent) {
        setup = "use a store with at least one other entry, without the key".to_string();
    }
    if setup.is_empty() {
        setup = "use a fresh store".to_string();
    }
    format!(
        "{setup}; then call {}(..) and observe its return value and the store afterwards ({} on {})",
        method.name, "get / len", imp.type_name
    )
}

/// Renders the state diagnosis as the text report.
#[must_use]
pub fn render_state_text(analysis: &StateAnalysis) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let _ = writeln!(out, "Target: {} (method)", analysis.target);
    let _ = writeln!(
        out,
        "Decomposition: {} cells (state features), {} samples from {} traces",
        analysis.cells, analysis.samples, analysis.traces
    );
    let sections = [
        ("A1. Test Consistency", &analysis.consistency),
        ("A2. Anchored feasibility", &analysis.anchored_feasibility),
        ("Partition determination", &analysis.partition_determination),
        (
            "C. Implementation–Test Conformance",
            &analysis.implementation_conformance,
        ),
    ];
    for (label, check) in sections {
        let _ = writeln!(out, "{label}: {}", check.status);
        if let Some(reason) = &check.reason {
            let _ = writeln!(out, "  reason: {reason}");
        }
        for line in &check.lines {
            let _ = writeln!(out, "  - {line}");
        }
    }
    out
}
