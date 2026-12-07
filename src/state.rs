//! Diagnosis of unit tests for a stateful type.
//!
//! The target is a struct with at most one `HashMap` or `BTreeMap`
//! field, at least one field in all, and methods over that state.
//! Scalar fields (an integer, `bool`, `char`, or string) may stand
//! alone or sit beside the map. A struct with no fields is not a
//! state type. Map keys and values are integers or strings.
//! A test is a trace from a constructor. A `for _ in 0..N` loop whose
//! body is only calls on that receiver is unrolled, at most 64 times;
//! a larger bound is unrolled up to that cap and reported as truncated.
//! Any other loop skips the trace with a reason. Every call to the
//! target method is a sample carrying the concrete pre-state the setup
//! built, the arguments, and the asserted return and post-state
//! observations. Exhaustiveness is judged over the
//! features the implementation distinguishes — for a key argument,
//! whether the key is present and, when it is, whether the stored
//! value equals the value argument; for a scalar field the body
//! reads, the cut that field's predicate draws — with one
//! representative trace per cell. A field the body does not read is
//! not a cell. A scalar guard that does not consult the map does not
//! multiply the key cells on that side.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use syn::{BinOp, Expr as RustExpr, ImplItem, Item, ItemFn, Pat, ReturnType, Stmt, Type};

use crate::contract::DiagnosticStatus;
use crate::frontend::{
    FrontendError, bool_literal, char_literal, const_int, int_literal, is_test_fn,
    owned_string_literal, parse_type, string_literal,
};
use crate::ir::{Arith, ArithOp, CmpOp, Ty, Value};
use crate::semantics::eval_arith;

/// Whether stored map values are integers or strings.
///
/// A missing key still has to become `None` of the right optional
/// shape, so the kind lives on the store rather than on a present entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MapValueKind {
    /// Integer values. Observations use [`Value::OptionInt`].
    Int,
    /// String values. Observations use [`Value::Fin`].
    Str,
}

/// The concrete store a trace builds: one map and the scalar fields.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Store {
    /// Map entries. Keys and values are [`Value::Int`] or [`Value::Str`].
    pub entries: BTreeMap<Value, Value>,
    /// Scalar fields by name, including fields the target body ignores.
    pub scalars: BTreeMap<String, Value>,
    kind: MapValueKind,
}

impl Store {
    fn empty(kind: MapValueKind) -> Self {
        Store {
            entries: BTreeMap::new(),
            scalars: BTreeMap::new(),
            kind,
        }
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn optional(&self, value: Option<Value>) -> Value {
        match self.kind {
            MapValueKind::Str => Value::Fin(value.map(Box::new)),
            MapValueKind::Int => match value {
                Some(Value::Int(number)) => Value::OptionInt(Some(number)),
                None => Value::OptionInt(None),
                Some(other) => Value::Fin(Some(Box::new(other))),
            },
        }
    }
}

/// An expression over parameters, literals, and scalar fields.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScalarExpr {
    /// Integer arithmetic over parameters and integer literals.
    Int(Arith),
    /// A string literal.
    StrLit(String),
    /// A `&str` or `String` parameter.
    StrParam(usize),
    /// A Boolean literal.
    Bool(bool),
    /// A character literal.
    Char(char),
    /// The current value of a scalar field.
    Field(String),
    /// Integer arithmetic that may read scalar fields.
    Calc(ArithOp, Box<ScalarExpr>, Box<ScalarExpr>),
    /// Negation of an integer scalar expression.
    Neg(Box<ScalarExpr>),
    /// Boolean negation of a scalar expression.
    Not(Box<ScalarExpr>),
}

/// The return shape of a state method.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StateReturn {
    /// `Option` of an integer (`Some` payload or `None`).
    OptionInt,
    /// `Option` of a string (`Some` payload or `None`).
    OptionStr,
    /// A Boolean.
    Bool,
    /// An integer (including `usize`).
    Int,
    /// No value.
    Unit,
}

/// A scalar field beside the map.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarField {
    /// The field name.
    pub name: String,
    /// An integer, `bool`, `char`, or string.
    pub ty: Ty,
}

/// How one constructor initializes the scalar fields. The map starts empty.
#[derive(Debug, Clone, PartialEq, Eq)]
struct CtorSpec {
    name: String,
    params: Vec<(String, Ty)>,
    /// Scalar field name and the expression that initializes it.
    inits: Vec<(String, ScalarExpr)>,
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

/// The target type: at most one map field, its scalar fields, and its methods.
#[derive(Debug, Clone)]
pub struct StateImpl {
    /// The type name.
    pub type_name: String,
    /// The map field name.
    ///
    /// Empty when the type has no map. A scalar-only struct is still a
    /// state type when it has at least one scalar field.
    pub field: String,
    /// Key type. An integer or a string, or [`Ty::Unit`] when there is no map.
    pub key_ty: Ty,
    /// Stored value type. An integer or a string, or [`Ty::Unit`] when there is no map.
    pub value_ty: Ty,
    /// Scalar fields beside the map, in source order.
    ///
    /// A field the target body does not read stays here so constructors
    /// can still initialize it. It does not become a cell.
    pub scalars: Vec<ScalarField>,
    /// Associated functions with no receiver that build an empty map.
    pub constructors: Vec<String>,
    /// All readable methods, in source order.
    pub methods: Vec<StateMethod>,
    /// How each constructor initializes the scalar fields.
    ctor_specs: Vec<CtorSpec>,
}

impl StateImpl {
    /// Finds a method by name.
    #[must_use]
    pub fn method(&self, name: &str) -> Option<&StateMethod> {
        self.methods.iter().find(|method| method.name == name)
    }

    fn value_kind(&self) -> MapValueKind {
        if self.value_ty.is_str_carrier() {
            MapValueKind::Str
        } else {
            MapValueKind::Int
        }
    }

    fn scalar_ty(&self, name: &str) -> Option<&Ty> {
        self.scalars
            .iter()
            .find(|field| field.name == name)
            .map(|field| &field.ty)
    }

    fn has_map(&self) -> bool {
        !self.field.is_empty()
    }
}

/// A mutation of the map or of a scalar field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MapOp {
    /// `insert(key, value)`; returns the old value.
    Insert {
        /// Key expression over the method's parameters.
        key: ScalarExpr,
        /// Value expression over the method's parameters.
        value: ScalarExpr,
    },
    /// `remove(key)`; returns the old value.
    Remove {
        /// Key expression over the method's parameters.
        key: ScalarExpr,
    },
    /// `clear()`.
    Clear,
    /// `self.field = expr`, including `+=` and `-=` rewritten as arithmetic.
    SetField {
        /// The scalar field name.
        name: String,
        /// The value written.
        value: ScalarExpr,
    },
}

/// A read of the map with no effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MapObs {
    /// `get(key)`, as an optional integer or string.
    Get(ScalarExpr),
    /// `contains_key(key)`.
    Contains(ScalarExpr),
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

/// How a scalar field is compared with a literal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FieldOp {
    /// `==`.
    Eq,
    /// `!=`.
    Ne,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

/// One cut on a scalar field: against a literal, or against a parameter.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FieldAtom {
    field: String,
    op: FieldOp,
    literal: Value,
    /// Parameter name when the cut compares the field with an argument.
    ///
    /// `literal` is unused in that case.
    param: Option<String>,
}

/// A condition over the pre-state and the method's parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StateCond {
    /// `contains_key(key)`.
    Contains(ScalarExpr),
    /// An observation equals a value.
    ObsEq(MapObs, ObsValue),
    /// `len()` compared against a literal.
    LenCmp(CmpOp, i128),
    /// A scalar field compared with a literal.
    Field {
        /// The field name.
        name: String,
        /// The comparison.
        op: FieldOp,
        /// The literal.
        literal: Value,
    },
    /// A scalar field compared with a parameter of the same kind.
    FieldParam {
        /// The field name.
        name: String,
        /// The comparison.
        op: FieldOp,
        /// Index of the parameter.
        param: usize,
        /// The parameter's name, kept for the cell label.
        param_name: String,
    },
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
    /// The current value of a scalar field.
    Field(String),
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

/// Simulates a method body over a concrete store.
///
/// # Errors
///
/// Returns a message when arithmetic fails (overflow, division by zero)
/// or a scalar expression does not have the value the operation needs.
pub fn simulate(body: &StateBody, state: &mut Store, args: &[Value]) -> Result<Value, String> {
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

fn apply_op(op: &MapOp, state: &mut Store, args: &[Value]) -> Result<Value, String> {
    match op {
        MapOp::Insert { key, value } => {
            let key = eval_key(key, state, args)?;
            let value = eval_stored(value, state, args)?;
            let old = state.entries.insert(key, value);
            Ok(state.optional(old))
        }
        MapOp::Remove { key } => {
            let key = eval_key(key, state, args)?;
            let old = state.entries.remove(&key);
            Ok(state.optional(old))
        }
        MapOp::Clear => {
            state.entries.clear();
            Ok(Value::Unit)
        }
        MapOp::SetField { name, value } => {
            let value = eval_scalar(value, state, args)?;
            state.scalars.insert(name.clone(), value);
            Ok(Value::Unit)
        }
    }
}

fn eval_key(key: &ScalarExpr, state: &Store, args: &[Value]) -> Result<Value, String> {
    match eval_scalar(key, state, args)? {
        value @ (Value::Int(_) | Value::Str(_)) => Ok(value),
        other => Err(format!(
            "a map key must be an integer or a string, not {}",
            other.render()
        )),
    }
}

fn eval_stored(expr: &ScalarExpr, state: &Store, args: &[Value]) -> Result<Value, String> {
    match eval_scalar(expr, state, args)? {
        value @ (Value::Int(_) | Value::Str(_)) => Ok(value),
        other => Err(format!(
            "a map value must be an integer or a string, not {}",
            other.render()
        )),
    }
}

fn eval_scalar(expr: &ScalarExpr, store: &Store, args: &[Value]) -> Result<Value, String> {
    match expr {
        ScalarExpr::Int(arith) => eval_arith(arith, args).map(Value::Int),
        ScalarExpr::StrLit(text) => Ok(Value::Str(text.clone())),
        ScalarExpr::StrParam(index) => match args.get(*index) {
            Some(Value::Str(text)) => Ok(Value::Str(text.clone())),
            Some(other) => Err(format!(
                "parameter {index} must be a string, not {}",
                other.render()
            )),
            None => Err(format!("parameter {index} is out of range")),
        },
        ScalarExpr::Bool(value) => Ok(Value::Bool(*value)),
        ScalarExpr::Char(value) => Ok(Value::Char(*value)),
        ScalarExpr::Field(name) => store
            .scalars
            .get(name)
            .cloned()
            .ok_or_else(|| format!("scalar field `{name}` has no value")),
        ScalarExpr::Neg(inner) => {
            let value = expect_int(eval_scalar(inner, store, args)?)?;
            value
                .checked_neg()
                .map(Value::Int)
                .ok_or_else(|| format!("arithmetic overflow evaluating the negation of {value}"))
        }
        ScalarExpr::Not(inner) => match eval_scalar(inner, store, args)? {
            Value::Bool(value) => Ok(Value::Bool(!value)),
            other => Err(format!("expected a bool, not {}", other.render())),
        },
        ScalarExpr::Calc(op, left, right) => {
            let left = expect_int(eval_scalar(left, store, args)?)?;
            let right = expect_int(eval_scalar(right, store, args)?)?;
            let result = match op {
                ArithOp::Add => left.checked_add(right),
                ArithOp::Sub => left.checked_sub(right),
                ArithOp::Mul => left.checked_mul(right),
                ArithOp::Div => left.checked_div(right),
                ArithOp::Rem => left.checked_rem(right),
            };
            result.map(Value::Int).ok_or_else(|| {
                format!(
                    "arithmetic overflow or division by zero evaluating {left} {} {right}",
                    op.rust_source()
                )
            })
        }
    }
}

fn expect_int(value: Value) -> Result<i128, String> {
    match value {
        Value::Int(number) => Ok(number),
        other => Err(format!("expected an integer, not {}", other.render())),
    }
}

fn eval_obs(obs: &MapObs, state: &Store, args: &[Value]) -> Result<Value, String> {
    match obs {
        MapObs::Get(key) => {
            let key = eval_key(key, state, args)?;
            Ok(state.optional(state.entries.get(&key).cloned()))
        }
        MapObs::Contains(key) => {
            let key = eval_key(key, state, args)?;
            Ok(Value::Bool(state.entries.contains_key(&key)))
        }
        MapObs::Len => Ok(Value::Int(i128::try_from(state.len()).unwrap_or(i128::MAX))),
        MapObs::IsEmpty => Ok(Value::Bool(state.is_empty())),
    }
}

fn eval_result(
    result: &StateResult,
    state: &Store,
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
        StateResult::SomeArith(arith) => {
            eval_arith(arith, args).map(|value| state.optional(Some(Value::Int(value))))
        }
        StateResult::Observation(obs) => eval_obs(obs, state, args),
        StateResult::Field(name) => state
            .scalars
            .get(name)
            .cloned()
            .ok_or_else(|| format!("scalar field `{name}` has no value")),
    }
}

fn eval_cond(cond: &StateCond, state: &Store, args: &[Value]) -> bool {
    match cond {
        StateCond::Contains(key) => {
            eval_key(key, state, args).is_ok_and(|key| state.entries.contains_key(&key))
        }
        StateCond::ObsEq(obs, expected) => {
            let Ok(actual) = eval_obs(obs, state, args) else {
                return false;
            };
            let expected = match expected {
                ObsValue::Literal(value) => value.clone(),
                ObsValue::Param(index) => match args.get(*index) {
                    Some(Value::Int(value)) if matches!(state.kind, MapValueKind::Int) => {
                        state.optional(Some(Value::Int(*value)))
                    }
                    Some(Value::Str(value)) => state.optional(Some(Value::Str(value.clone()))),
                    Some(other) => other.clone(),
                    None => return false,
                },
            };
            actual == expected
        }
        StateCond::LenCmp(op, literal) => {
            let len = i128::try_from(state.len()).unwrap_or(i128::MAX);
            cmp_int(*op, len, *literal)
        }
        StateCond::Field { name, op, literal } => state
            .scalars
            .get(name)
            .is_some_and(|actual| field_holds(*op, actual, literal)),
        StateCond::FieldParam {
            name, op, param, ..
        } => {
            let Some(actual) = state.scalars.get(name) else {
                return false;
            };
            let Some(argument) = args.get(*param) else {
                return false;
            };
            field_holds(*op, actual, argument)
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

fn cmp_int(op: CmpOp, left: i128, right: i128) -> bool {
    match op {
        CmpOp::Lt => left < right,
        CmpOp::Le => left <= right,
        CmpOp::Gt => left > right,
        CmpOp::Ge => left >= right,
    }
}

fn field_holds(op: FieldOp, actual: &Value, literal: &Value) -> bool {
    match op {
        FieldOp::Eq => actual == literal,
        FieldOp::Ne => actual != literal,
        FieldOp::Lt | FieldOp::Le | FieldOp::Gt | FieldOp::Ge => {
            let (Value::Int(left), Value::Int(right)) = (actual, literal) else {
                return false;
            };
            let cmp = match op {
                FieldOp::Lt => CmpOp::Lt,
                FieldOp::Le => CmpOp::Le,
                FieldOp::Gt => CmpOp::Gt,
                FieldOp::Ge => CmpOp::Ge,
                FieldOp::Eq | FieldOp::Ne => return false,
            };
            cmp_int(cmp, *left, *right)
        }
    }
}

fn none_value(returns: StateReturn) -> Value {
    match returns {
        StateReturn::OptionStr => Value::Fin(None),
        _ => Value::OptionInt(None),
    }
}

fn string_text(expr: &RustExpr) -> Option<String> {
    if let Some(Value::Str(text)) = owned_string_literal(strip_refs(expr)) {
        return Some(text);
    }
    string_literal(strip_refs(expr))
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
    let mut found: Option<(String, Ty, Ty, Vec<ScalarField>)> = None;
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
        let named = named_state_fields(&strukt.fields, type_name)?;
        found = Some(split_state_fields(&named.named, type_name)?);
    }
    let Some((field, key_ty, value_ty, scalars)) = found else {
        return Err(unsupported(format!("no struct `{type_name}`")));
    };
    let mut methods = Vec::new();
    let mut constructors = Vec::new();
    let mut ctor_specs = Vec::new();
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
                methods.push(parse_state_method(method, &field, &scalars, type_name)?);
            } else if let Some(spec) = parse_constructor(method, &field, &scalars, type_name)? {
                constructors.push(spec.name.clone());
                ctor_specs.push(spec);
            }
        }
    }
    if constructors.is_empty() {
        let reason = if field.is_empty() {
            format!("state type `{type_name}` has no constructor")
        } else {
            format!("state type `{type_name}` has no constructor building an empty map")
        };
        return Err(unsupported(reason));
    }
    Ok(StateImpl {
        type_name: type_name.to_owned(),
        field,
        key_ty,
        value_ty,
        scalars,
        constructors,
        methods,
        ctor_specs,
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
                    "no struct with at most one HashMap or BTreeMap field, at least one field, and a constructor",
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

/// `Option<String>` is outside the free-function vocabulary, so the
/// state return parser accepts a string payload before the shared
/// type parser sees the wrapper.
fn parse_state_return(
    ty: &Type,
    method: &str,
    type_name: &str,
) -> Result<StateReturn, FrontendError> {
    if let Some(inner) = option_argument(ty)
        && let Ok(parsed) = parse_type(inner, "return", &[], &[], &[])
        && is_string_ty(&parsed)
    {
        return Ok(StateReturn::OptionStr);
    }
    let parsed = parse_type(ty, "return", &[], &[], &[])?;
    match parsed {
        Ty::Bool => Ok(StateReturn::Bool),
        Ty::Int { .. } => Ok(StateReturn::Int),
        Ty::Option(inner) if matches!(inner.as_ref(), Ty::Int { .. }) => Ok(StateReturn::OptionInt),
        Ty::Unit => Ok(StateReturn::Unit),
        _ => Err(unsupported(format!(
            "method `{method}` of `{type_name}` has an unsupported return type"
        ))),
    }
}

fn option_argument(ty: &Type) -> Option<&Type> {
    let Type::Path(path) = ty else {
        return None;
    };
    if path.qself.is_some() {
        return None;
    }
    let segment = path.path.segments.last()?;
    if segment.ident != "Option" {
        return None;
    }
    let syn::PathArguments::AngleBracketed(arguments) = &segment.arguments else {
        return None;
    };
    let mut inners = arguments.args.iter().filter_map(|argument| match argument {
        syn::GenericArgument::Type(inner) => Some(inner),
        _ => None,
    });
    let inner = inners.next()?;
    inners.next().is_none().then_some(inner)
}

fn is_self_type(ty: &Type, type_name: &str) -> bool {
    let Type::Path(path) = ty else { return false };
    path.path
        .segments
        .last()
        .is_some_and(|segment| segment.ident == type_name || segment.ident == "Self")
}

/// Named fields of a state struct.
///
/// A unit struct, an empty struct, and an empty tuple struct are not
/// state types. A tuple struct that does have fields stays out for the
/// older reason: state fields are named.
fn named_state_fields<'a>(
    fields: &'a syn::Fields,
    type_name: &str,
) -> Result<&'a syn::FieldsNamed, FrontendError> {
    match fields {
        syn::Fields::Named(named) if !named.named.is_empty() => Ok(named),
        syn::Fields::Unit | syn::Fields::Named(_) => Err(unsupported(no_fields_reason(type_name))),
        syn::Fields::Unnamed(unnamed) if unnamed.unnamed.is_empty() => {
            Err(unsupported(no_fields_reason(type_name)))
        }
        syn::Fields::Unnamed(_) => Err(unsupported(format!(
            "state type `{type_name}` must have named fields"
        ))),
    }
}

fn no_fields_reason(type_name: &str) -> String {
    format!("a type with no fields is not a state type; `{type_name}` has no fields")
}

/// Splits the struct into its map field, if it has one, and its scalar fields.
///
/// Zero maps is a state type when at least one scalar field remains.
/// Two maps stay outside the vocabulary.
fn split_state_fields(
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
    type_name: &str,
) -> Result<(String, Ty, Ty, Vec<ScalarField>), FrontendError> {
    let mut maps: Vec<(String, &Type)> = Vec::new();
    let mut scalars = Vec::new();
    for field in fields {
        let name = field
            .ident
            .as_ref()
            .map(ToString::to_string)
            .unwrap_or_default();
        if map_type_name(&field.ty).is_some() {
            maps.push((name, &field.ty));
            continue;
        }
        let ty = parse_type(&field.ty, &name, &[], &[], &[])?;
        if is_scalar_ty(&ty) {
            scalars.push(ScalarField { name, ty });
            continue;
        }
        return Err(unsupported(format!(
            "field `{name}` of `{type_name}` is not a HashMap, a BTreeMap, or a scalar (integer, bool, char, or string)"
        )));
    }
    if maps.len() > 1 {
        return Err(unsupported(format!(
            "state type `{type_name}` has {} map fields; diagnosis covers one HashMap or BTreeMap, with scalar fields beside it",
            maps.len()
        )));
    }
    let Some((field_name, field_ty)) = maps.into_iter().next() else {
        if scalars.is_empty() {
            return Err(unsupported(no_fields_reason(type_name)));
        }
        return Ok((String::new(), Ty::Unit, Ty::Unit, scalars));
    };
    let (key_ty, value_ty) = map_field_types(field_ty, type_name)?;
    Ok((field_name, key_ty, value_ty, scalars))
}

fn map_type_name(ty: &Type) -> Option<String> {
    let Type::Path(path) = ty else {
        return None;
    };
    let segment = path.path.segments.last()?;
    let name = segment.ident.to_string();
    (name == "HashMap" || name == "BTreeMap").then_some(name)
}

fn is_scalar_ty(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Str | Ty::String
    )
}

fn is_string_ty(ty: &Ty) -> bool {
    ty.is_str_carrier()
}

fn map_field_types(ty: &Type, type_name: &str) -> Result<(Ty, Ty), FrontendError> {
    let Type::Path(path) = ty else {
        return Err(unsupported(format!(
            "the map field of `{type_name}` must be a HashMap or BTreeMap"
        )));
    };
    let Some(segment) = path.path.segments.last() else {
        return Err(unsupported("expected a map field type"));
    };
    if segment.ident != "HashMap" && segment.ident != "BTreeMap" {
        return Err(unsupported(format!(
            "the map field of `{type_name}` must be a HashMap or BTreeMap"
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
    let [key_arg, value_arg] = types.as_slice() else {
        return Err(unsupported(
            "the map field needs explicit key and value types",
        ));
    };
    let key_ty = parse_type(key_arg, "key", &[], &[], &[])?;
    let value_ty = parse_type(value_arg, "value", &[], &[], &[])?;
    if !matches!(key_ty, Ty::Int { .. }) && !is_string_ty(&key_ty) {
        return Err(unsupported(
            "a map key must be an integer or a string (`String` or `&str`)",
        ));
    }
    if !matches!(value_ty, Ty::Int { .. }) && !is_string_ty(&value_ty) {
        return Err(unsupported(
            "a map value must be an integer or a string (`String` or `&str`)",
        ));
    }
    Ok((key_ty, value_ty))
}

/// Reads a constructor when `method` builds `Self` with an empty map.
///
/// Returns `Ok(None)` when the function is not a constructor. A function
/// that does build `Self` but whose field initializers are not concrete
/// is an error: the trace would otherwise start from an unknown store.
fn parse_constructor(
    method: &syn::ImplItemFn,
    map_field: &str,
    scalars: &[ScalarField],
    type_name: &str,
) -> Result<Option<CtorSpec>, FrontendError> {
    let Some(Stmt::Expr(tail, _)) = method.block.stmts.last() else {
        return Ok(None);
    };
    let RustExpr::Struct(literal) = tail else {
        return Ok(None);
    };
    let builds_type = literal
        .path
        .segments
        .last()
        .is_some_and(|segment| segment.ident == type_name || segment.ident == "Self");
    if !builds_type {
        return Ok(None);
    }
    if literal.rest.is_some() {
        return Err(unsupported(format!(
            "constructor `{}` of `{type_name}` must initialize every field",
            method.sig.ident
        )));
    }
    let params = constructor_params(method, type_name)?;
    let ctx = MethodCtx {
        params: params.clone(),
        field: map_field.to_owned(),
        scalars: scalars
            .iter()
            .map(|field| (field.name.clone(), field.ty.clone()))
            .collect(),
        returns: StateReturn::Unit,
    };
    let requires_map = !map_field.is_empty();
    let mut saw_map = false;
    let mut inits = Vec::new();
    for assignment in &literal.fields {
        let syn::Member::Named(member) = &assignment.member else {
            return Err(unsupported("a state constructor initializes named fields"));
        };
        let name = member.to_string();
        if requires_map && name == map_field {
            if !is_empty_map_init(&assignment.expr) {
                return Err(unsupported(format!(
                    "constructor `{}` of `{type_name}` must build an empty map with `new` or `default`",
                    method.sig.ident
                )));
            }
            saw_map = true;
            continue;
        }
        if ctx.scalar_ty(&name).is_none() {
            return Err(unsupported(format!(
                "constructor `{}` initializes unknown field `{name}`",
                method.sig.ident
            )));
        }
        inits.push((name, scalar_expr(&assignment.expr, &ctx)?));
    }
    if requires_map && !saw_map {
        return Err(unsupported(format!(
            "constructor `{}` of `{type_name}` must initialize the map field `{map_field}`",
            method.sig.ident
        )));
    }
    for field in scalars {
        if !inits.iter().any(|(name, _)| name == &field.name) {
            return Err(unsupported(format!(
                "constructor `{}` of `{type_name}` does not initialize `{}`",
                method.sig.ident, field.name
            )));
        }
    }
    Ok(Some(CtorSpec {
        name: method.sig.ident.to_string(),
        params,
        inits,
    }))
}

fn constructor_params(
    method: &syn::ImplItemFn,
    type_name: &str,
) -> Result<Vec<(String, Ty)>, FrontendError> {
    let mut params = Vec::new();
    for input in &method.sig.inputs {
        match input {
            syn::FnArg::Receiver(_) => {
                return Err(unsupported(format!(
                    "`{}` of `{type_name}` takes a receiver, so it is not a constructor",
                    method.sig.ident
                )));
            }
            syn::FnArg::Typed(typed) => {
                let Pat::Ident(ident) = typed.pat.as_ref() else {
                    return Err(unsupported(format!(
                        "constructor `{}` of `{type_name}` must use plain parameter names",
                        method.sig.ident
                    )));
                };
                let name = ident.ident.to_string();
                let ty = parse_type(&typed.ty, &name, &[], &[], &[])?;
                if !is_param_ty(&ty) {
                    return Err(unsupported(format!(
                        "parameter `{name}` of constructor `{}` must be an integer, bool, char, or string",
                        method.sig.ident
                    )));
                }
                params.push((name, ty));
            }
        }
    }
    Ok(params)
}

fn is_empty_map_init(expr: &RustExpr) -> bool {
    let RustExpr::Call(call) = expr else {
        return false;
    };
    if !call.args.is_empty() {
        return false;
    }
    let RustExpr::Path(path) = call.func.as_ref() else {
        return false;
    };
    path.path
        .segments
        .last()
        .is_some_and(|segment| segment.ident == "new" || segment.ident == "default")
}

fn is_param_ty(ty: &Ty) -> bool {
    is_scalar_ty(ty)
}

struct MethodCtx {
    params: Vec<(String, Ty)>,
    field: String,
    scalars: Vec<(String, Ty)>,
    returns: StateReturn,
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

    fn string_param(&self, name: &str) -> Option<usize> {
        self.params
            .iter()
            .position(|(param, ty)| param == name && is_string_ty(ty))
    }

    fn scalar_ty(&self, name: &str) -> Option<&Ty> {
        self.scalars
            .iter()
            .find(|(field, _)| field == name)
            .map(|(_, ty)| ty)
    }
}

fn parse_state_method(
    method: &syn::ImplItemFn,
    field: &str,
    scalars: &[ScalarField],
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
                if !is_param_ty(&ty) {
                    return Err(unsupported(format!(
                        "parameter `{param_name}` of method `{name}` must be an integer, bool, char, or string"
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
                parse_state_return(ty, &name, type_name)?
            }
        }
    };
    let ctx = MethodCtx {
        params: params.clone(),
        field: field.to_owned(),
        scalars: scalars
            .iter()
            .map(|scalar| (scalar.name.clone(), scalar.ty.clone()))
            .collect(),
        returns,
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
                if let Some(op) = map_op_call(expr, ctx)? {
                    ops.push(op);
                } else if let Some(op) = field_update(expr, ctx)? {
                    ops.push(op);
                } else {
                    return Err(unsupported(
                        "a statement in a state method body must mutate the map or assign a scalar field",
                    ));
                }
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
                return Ok(StateResult::Const(none_value(ctx.returns)));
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
                if let Some(text) = string_text(first) {
                    return Ok(StateResult::Const(Value::Fin(Some(Box::new(Value::Str(
                        text,
                    ))))));
                }
                let inner = state_arith(first, ctx)?;
                return Ok(StateResult::SomeArith(inner));
            }
            Err(unsupported(
                "expected a literal, parameter, or map operation return in a state method body",
            ))
        }
        _ => {
            if let Some(name) = self_scalar(expr, ctx) {
                return Ok(StateResult::Field(name));
            }
            match state_arith(expr, ctx) {
                Ok(arith) => Ok(StateResult::Arith(arith)),
                Err(error) => Err(error),
            }
        }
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
                key: scalar_expr(key, ctx)?,
                value: scalar_expr(value, ctx)?,
            }))
        }
        "remove" if call.args.len() == 1 => {
            let Some(key) = call.args.iter().next() else {
                return Err(unsupported("map operation `remove` needs one argument"));
            };
            Ok(Some(MapOp::Remove {
                key: scalar_expr(key, ctx)?,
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
            Some(key) => Ok(Some(MapObs::Get(scalar_expr(key, ctx)?))),
            None => Ok(None),
        },
        "contains_key" if call.args.len() == 1 => match first_arg {
            Some(key) => Ok(Some(MapObs::Contains(scalar_expr(key, ctx)?))),
            None => Ok(None),
        },
        "len" if call.args.is_empty() => Ok(Some(MapObs::Len)),
        "is_empty" if call.args.is_empty() => Ok(Some(MapObs::IsEmpty)),
        _ => Ok(None),
    }
}

/// `self.field = expr`, or `self.field += expr` / `-=` over an integer field.
fn field_update(expr: &RustExpr, ctx: &MethodCtx) -> Result<Option<MapOp>, FrontendError> {
    let expr = strip_refs(expr);
    match expr {
        RustExpr::Assign(assign) => {
            let Some(name) = self_scalar(&assign.left, ctx) else {
                return Ok(None);
            };
            let value = scalar_expr(&assign.right, ctx).map_err(|error| {
                unsupported(format!(
                    "assigning `{name}` is tracked only from a literal, a parameter, the field's current value, or integer arithmetic over those ({error})"
                ))
            })?;
            Ok(Some(MapOp::SetField { name, value }))
        }
        RustExpr::Binary(binary)
            if matches!(binary.op, BinOp::AddAssign(_) | BinOp::SubAssign(_)) =>
        {
            let Some(name) = self_scalar(&binary.left, ctx) else {
                return Ok(None);
            };
            let rhs = scalar_expr(&binary.right, ctx).map_err(|error| {
                unsupported(format!(
                    "updating `{name}` is tracked only from a literal, a parameter, or integer arithmetic ({error})"
                ))
            })?;
            let op = if matches!(binary.op, BinOp::AddAssign(_)) {
                ArithOp::Add
            } else {
                ArithOp::Sub
            };
            Ok(Some(MapOp::SetField {
                name: name.clone(),
                value: ScalarExpr::Calc(op, Box::new(ScalarExpr::Field(name)), Box::new(rhs)),
            }))
        }
        _ => Ok(None),
    }
}

/// A scalar expression: a literal, a parameter, a scalar field, or integer arithmetic.
fn scalar_expr(expr: &RustExpr, ctx: &MethodCtx) -> Result<ScalarExpr, FrontendError> {
    let stripped = strip_refs(expr);
    if let Ok(value) = bool_literal(stripped) {
        return Ok(ScalarExpr::Bool(value));
    }
    if let Some(value) = char_literal(stripped) {
        return Ok(ScalarExpr::Char(value));
    }
    if let Some(Value::Str(text)) = owned_string_literal(stripped) {
        return Ok(ScalarExpr::StrLit(text));
    }
    if let Some(text) = string_literal(stripped) {
        return Ok(ScalarExpr::StrLit(text));
    }
    if let Some(name) = self_scalar(stripped, ctx) {
        return Ok(ScalarExpr::Field(name));
    }
    if let RustExpr::Path(path) = stripped
        && path.path.segments.len() == 1
        && let Some(segment) = path.path.segments.last()
    {
        let name = segment.ident.to_string();
        if let Some(index) = ctx.string_param(&name) {
            return Ok(ScalarExpr::StrParam(index));
        }
    }
    if let RustExpr::Unary(unary) = stripped {
        if matches!(unary.op, syn::UnOp::Not(_)) {
            return Ok(ScalarExpr::Not(Box::new(scalar_expr(&unary.expr, ctx)?)));
        }
        if matches!(unary.op, syn::UnOp::Neg(_)) {
            return Ok(ScalarExpr::Neg(Box::new(scalar_expr(&unary.expr, ctx)?)));
        }
    }
    if let RustExpr::Binary(binary) = stripped
        && let Some(op) = arith_op(binary.op)
    {
        return Ok(ScalarExpr::Calc(
            op,
            Box::new(scalar_expr(&binary.left, ctx)?),
            Box::new(scalar_expr(&binary.right, ctx)?),
        ));
    }
    match state_arith(stripped, ctx) {
        Ok(arith) => Ok(ScalarExpr::Int(arith)),
        Err(error) => Err(error),
    }
}

fn arith_op(op: BinOp) -> Option<ArithOp> {
    match op {
        BinOp::Add(_) => Some(ArithOp::Add),
        BinOp::Sub(_) => Some(ArithOp::Sub),
        BinOp::Mul(_) => Some(ArithOp::Mul),
        BinOp::Div(_) => Some(ArithOp::Div),
        BinOp::Rem(_) => Some(ArithOp::Rem),
        _ => None,
    }
}

fn self_scalar(expr: &RustExpr, ctx: &MethodCtx) -> Option<String> {
    let RustExpr::Field(field) = strip_refs(expr) else {
        return None;
    };
    let is_self = matches!(field.base.as_ref(), RustExpr::Path(path)
        if path.path.segments.len() == 1
            && path.path.segments.iter().next().is_some_and(|segment| segment.ident == "self"));
    if !is_self {
        return None;
    }
    let syn::Member::Named(name) = &field.member else {
        return None;
    };
    let name = name.to_string();
    ctx.scalar_ty(&name).is_some().then_some(name)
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
            if let Some(name) = self_scalar(expr, ctx)
                && matches!(ctx.scalar_ty(&name), Some(Ty::Bool))
            {
                return Ok(StateCond::Field {
                    name,
                    op: FieldOp::Eq,
                    literal: Value::Bool(true),
                });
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
            if let Some(cond) = field_equality(binary, ctx, negate)? {
                return Ok(cond);
            }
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
                "an equality in a state method condition must compare a map observation or a scalar field",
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
            if let Some(cond) = field_order(binary, ctx, op)? {
                return Ok(cond);
            }
            Err(unsupported(
                "an ordering in a state method condition must compare the map length or an integer scalar field",
            ))
        }
        _ => Err(unsupported(
            "expected a condition over map observations in a state method body",
        )),
    }
}

fn field_equality(
    binary: &syn::ExprBinary,
    ctx: &MethodCtx,
    negate: bool,
) -> Result<Option<StateCond>, FrontendError> {
    for (field_side, value_side) in [
        (binary.left.as_ref(), binary.right.as_ref()),
        (binary.right.as_ref(), binary.left.as_ref()),
    ] {
        let Some(name) = self_scalar(field_side, ctx) else {
            continue;
        };
        let op = if negate { FieldOp::Ne } else { FieldOp::Eq };
        let ty = ctx.scalar_ty(&name);
        return match field_literal(value_side, ty) {
            Ok(literal) => Ok(Some(StateCond::Field { name, op, literal })),
            Err(error) => match field_param(value_side, ty, ctx) {
                Some((index, param_name)) => Ok(Some(StateCond::FieldParam {
                    name,
                    op,
                    param: index,
                    param_name,
                })),
                None => Err(error),
            },
        };
    }
    Ok(None)
}

/// A parameter of the same kind as the field, named by a plain path.
fn field_param(expr: &RustExpr, ty: Option<&Ty>, ctx: &MethodCtx) -> Option<(usize, String)> {
    let ty = ty?;
    let RustExpr::Path(path) = strip_refs(expr) else {
        return None;
    };
    if path.path.segments.len() != 1 {
        return None;
    }
    let param_name = path.path.segments.last()?.ident.to_string();
    let index = ctx.param_index(&param_name)?;
    let param_ty = &ctx.params.get(index)?.1;
    let compatible = matches!(
        (ty, param_ty),
        (Ty::Int { .. }, Ty::Int { .. })
            | (Ty::Bool, Ty::Bool)
            | (Ty::Char, Ty::Char)
            | (Ty::Str | Ty::String, Ty::Str | Ty::String)
    );
    compatible.then_some((index, param_name))
}

fn field_order(
    binary: &syn::ExprBinary,
    ctx: &MethodCtx,
    op: CmpOp,
) -> Result<Option<StateCond>, FrontendError> {
    if let Some(name) = self_scalar(&binary.left, ctx) {
        if !matches!(ctx.scalar_ty(&name), Some(Ty::Int { .. })) {
            return Err(unsupported(
                "only an integer scalar field is ordered against a literal",
            ));
        }
        let literal = order_literal(&binary.right)?;
        return Ok(Some(StateCond::Field {
            name,
            op: field_op(op),
            literal,
        }));
    }
    if let Some(name) = self_scalar(&binary.right, ctx) {
        if !matches!(ctx.scalar_ty(&name), Some(Ty::Int { .. })) {
            return Err(unsupported(
                "only an integer scalar field is ordered against a literal",
            ));
        }
        let literal = order_literal(&binary.left)?;
        let flipped = match op {
            CmpOp::Gt => CmpOp::Lt,
            CmpOp::Ge => CmpOp::Le,
            CmpOp::Lt => CmpOp::Gt,
            CmpOp::Le => CmpOp::Ge,
        };
        return Ok(Some(StateCond::Field {
            name,
            op: field_op(flipped),
            literal,
        }));
    }
    Ok(None)
}

fn order_literal(expr: &RustExpr) -> Result<Value, FrontendError> {
    const_int(expr).map(Value::Int).ok_or_else(|| {
        unsupported("an integer scalar field is compared only with an integer literal")
    })
}

fn field_op(op: CmpOp) -> FieldOp {
    match op {
        CmpOp::Lt => FieldOp::Lt,
        CmpOp::Le => FieldOp::Le,
        CmpOp::Gt => FieldOp::Gt,
        CmpOp::Ge => FieldOp::Ge,
    }
}

fn field_literal(expr: &RustExpr, ty: Option<&Ty>) -> Result<Value, FrontendError> {
    let Some(ty) = ty else {
        return Err(unsupported("the scalar field has no type"));
    };
    match ty {
        Ty::Int { .. } => const_int(expr).map(Value::Int).ok_or_else(|| {
            unsupported("an integer scalar field is compared only with an integer literal")
        }),
        Ty::Bool => bool_literal(expr)
            .ok()
            .map(Value::Bool)
            .ok_or_else(|| unsupported("a bool scalar field is compared only with a bool literal")),
        Ty::Char => char_literal(expr)
            .map(Value::Char)
            .ok_or_else(|| unsupported("a char scalar field is compared only with a char literal")),
        Ty::Str | Ty::String => string_text(expr).map(Value::Str).ok_or_else(|| {
            unsupported("a string scalar field is compared only with a string literal")
        }),
        _ => Err(unsupported(
            "a scalar field must be an integer, bool, char, or string",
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
                return Ok(ObsValue::Literal(none_value(ctx.returns)));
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
                        Ok(ObsValue::Literal(match ctx.returns {
                            StateReturn::OptionStr => Value::Fin(Some(Box::new(Value::Int(value)))),
                            _ => Value::OptionInt(Some(value)),
                        }))
                    }
                    ObsValue::Literal(Value::Str(text)) => Ok(ObsValue::Literal(Value::Fin(Some(
                        Box::new(Value::Str(text)),
                    )))),
                    ObsValue::Literal(_) => Err(unsupported(
                        "a `Some` comparison needs an integer, a string, or a parameter",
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
            if let Some(text) = string_text(expr) {
                return Ok(ObsValue::Literal(Value::Str(text)));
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
    pub pre: Store,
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
    /// Literal loops unrolled only up to the cap of 64.
    ///
    /// One note per loop, in source order. Empty when every unrolled
    /// loop ran to its written bound.
    pub truncated_loops: Vec<String>,
}

impl TraceSet {
    /// Merges another set of traces into this one.
    pub fn extend(&mut self, other: TraceSet) {
        self.samples.extend(other.samples);
        self.setup_failures.extend(other.setup_failures);
        self.traces = self.traces.saturating_add(other.traces);
        self.skipped.extend(other.skipped);
        self.truncated_loops.extend(other.truncated_loops);
    }
}

/// Most iterations a `for _ in 0..N` trace loop is unrolled.
///
/// A larger bound is unrolled up to this cap and the trace set records
/// that the loop was truncated. The same cap bounds a repeated-call
/// proposal for an unwitnessed cell.
const LOOP_UNROLL_LIMIT: usize = 64;

/// Reads traces for the target method from a tests source.
///
/// # Errors
///
/// Returns an error only when the source does not parse. A test that
/// is not a readable trace, including a loop this reader does not
/// unroll, is skipped with a reason. A literal loop past the unroll
/// cap is still read, and the trace set records that it was truncated.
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
                    Ok(read) => {
                        set.samples.extend(read.samples);
                        set.setup_failures.extend(read.failures);
                        set.truncated_loops.extend(read.truncated);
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

/// Samples, setup disagreements, and truncation notes of one trace.
struct TraceRead {
    samples: Vec<Sample>,
    failures: Vec<String>,
    truncated: Vec<String>,
}

/// What one statement did to the trace.
enum StmtEffect {
    /// The statement was read.
    Read,
    /// A local binding that is not a discarded call. It is not
    /// substituted; the trace is rejected after later loops report.
    OpaqueLet,
}

fn read_trace(function: &ItemFn, imp: &StateImpl, target: usize) -> Result<TraceRead, String> {
    let test = function.sig.ident.to_string();
    let mut stmts = function.block.stmts.iter();
    let Some(first) = stmts.next() else {
        return Err("the test is empty".to_string());
    };
    let (receiver, mut state) = constructor_binding(first, imp).ok_or_else(|| {
        format!(
            "the test does not start by constructing `{}`",
            imp.type_name
        )
    })?;
    let mut read = TraceRead {
        samples: Vec::new(),
        failures: Vec::new(),
        truncated: Vec::new(),
    };
    let mut opaque_let = false;
    for stmt in stmts {
        if let StmtEffect::OpaqueLet =
            read_stmt(stmt, &test, &receiver, imp, target, &mut state, &mut read)?
        {
            opaque_let = true;
        }
    }
    if opaque_let {
        return Err("a let binding is not a discarded call on the store".to_string());
    }
    Ok(read)
}

fn read_stmt(
    stmt: &Stmt,
    test: &str,
    receiver: &str,
    imp: &StateImpl,
    target: usize,
    state: &mut Store,
    read: &mut TraceRead,
) -> Result<StmtEffect, String> {
    match stmt {
        Stmt::Expr(expr, _) => {
            if is_loop(expr) {
                read_loop(
                    expr,
                    test,
                    receiver,
                    imp,
                    target,
                    state,
                    &mut read.samples,
                    &mut read.failures,
                    &mut read.truncated,
                )?;
                return Ok(StmtEffect::Read);
            }
            if let Some((name, args)) = receiver_call(expr, receiver) {
                apply_call(
                    test,
                    &name,
                    &args,
                    None,
                    imp,
                    target,
                    state,
                    &mut read.samples,
                    &mut read.failures,
                )?;
            } else if let Some(mac) = assert_macro(expr) {
                apply_assert(
                    test,
                    &mac.mac,
                    receiver,
                    imp,
                    target,
                    state,
                    &mut read.samples,
                    &mut read.failures,
                )?;
            } else {
                return Err("a statement is not a call on the store or an assertion".to_string());
            }
        }
        Stmt::Macro(stmt_macro) => {
            apply_assert(
                test,
                &stmt_macro.mac,
                receiver,
                imp,
                target,
                state,
                &mut read.samples,
                &mut read.failures,
            )?;
        }
        Stmt::Local(local) => {
            let is_underscore = matches!(&local.pat, Pat::Wild(_));
            let Some(init) = &local.init else {
                return Err("a let binding has no initializer".to_string());
            };
            if is_underscore && let Some((name, args)) = receiver_call(&init.expr, receiver) {
                apply_call(
                    test,
                    &name,
                    &args,
                    None,
                    imp,
                    target,
                    state,
                    &mut read.samples,
                    &mut read.failures,
                )?;
            } else {
                return Ok(StmtEffect::OpaqueLet);
            }
        }
        Stmt::Item(_) => {
            return Err("the trace is not a straight line of calls and assertions".to_string());
        }
    }
    Ok(StmtEffect::Read)
}

fn is_loop(expr: &RustExpr) -> bool {
    matches!(
        strip_refs(expr),
        RustExpr::ForLoop(_) | RustExpr::While(_) | RustExpr::Loop(_)
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "the trace-walking context is threaded through every call"
)]
fn read_loop(
    expr: &RustExpr,
    test: &str,
    receiver: &str,
    imp: &StateImpl,
    target: usize,
    state: &mut Store,
    samples: &mut Vec<Sample>,
    failures: &mut Vec<String>,
    truncated: &mut Vec<String>,
) -> Result<(), String> {
    match strip_refs(expr) {
        RustExpr::ForLoop(for_loop) => read_for_loop(
            for_loop, test, receiver, imp, target, state, samples, failures, truncated,
        ),
        _ => Err(
            "a loop is not read as a trace; the setup has to be a straight line of calls"
                .to_string(),
        ),
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "the trace-walking context is threaded through every call"
)]
fn read_for_loop(
    for_loop: &syn::ExprForLoop,
    test: &str,
    receiver: &str,
    imp: &StateImpl,
    target: usize,
    state: &mut Store,
    samples: &mut Vec<Sample>,
    failures: &mut Vec<String>,
    truncated: &mut Vec<String>,
) -> Result<(), String> {
    let pattern = for_loop.pat.as_ref();
    if let Some(name) = loop_variable(pattern) {
        return Err(format!(
            "the loop variable `{name}` is used, so the loop is not unrolled"
        ));
    }
    if !matches!(pattern, Pat::Wild(_)) {
        return Err("the loop variable is used, so the loop is not unrolled".to_string());
    }
    let Some(end) = literal_zero_range_end(&for_loop.expr) else {
        return Err(
            "the loop range is not an integer literal `0..N`, so the loop is not unrolled"
                .to_string(),
        );
    };
    if !for_loop
        .body
        .stmts
        .iter()
        .all(|stmt| receiver_call_stmt(stmt, receiver).is_some())
    {
        return Err(
            "the loop body is not a straight line of calls on the store, so the loop is not unrolled"
                .to_string(),
        );
    }
    let (times, cut) = unroll_count(end);
    for _ in 0..times {
        for stmt in &for_loop.body.stmts {
            let Some((name, args)) = receiver_call_stmt(stmt, receiver) else {
                return Err(
                    "the loop body is not a straight line of calls on the store, so the loop is not unrolled"
                        .to_string(),
                );
            };
            apply_call(
                test, &name, &args, None, imp, target, state, samples, failures,
            )?;
        }
    }
    if cut {
        truncated.push(format!(
            "{test}: `for _ in 0..{end}` unrolled {times} of {end} iterations (truncated)"
        ));
    }
    Ok(())
}

/// The name bound by a `for` pattern, when the pattern is a single identifier.
fn loop_variable(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(ident) => Some(ident.ident.to_string()),
        _ => None,
    }
}

/// The exclusive end of `0..N` when both ends are integer literals.
fn literal_zero_range_end(expr: &RustExpr) -> Option<i128> {
    let RustExpr::Range(range) = strip_refs(expr) else {
        return None;
    };
    if !range.attrs.is_empty() || !matches!(range.limits, syn::RangeLimits::HalfOpen(_)) {
        return None;
    }
    let start = range.start.as_deref()?;
    if plain_int_literal(start)? != 0 {
        return None;
    }
    plain_int_literal(range.end.as_deref()?)
}

/// An integer literal, not an arithmetic expression or a named constant.
fn plain_int_literal(expr: &RustExpr) -> Option<i128> {
    match strip_refs(expr) {
        RustExpr::Lit(lit) if lit.attrs.is_empty() => const_int(expr),
        RustExpr::Paren(paren) if paren.attrs.is_empty() => plain_int_literal(&paren.expr),
        RustExpr::Group(group) if group.attrs.is_empty() => plain_int_literal(&group.expr),
        _ => None,
    }
}

/// How many iterations to run, and whether the written bound was cut.
fn unroll_count(end: i128) -> (usize, bool) {
    if end <= 0 {
        return (0, false);
    }
    match usize::try_from(end) {
        Ok(count) if count > LOOP_UNROLL_LIMIT => (LOOP_UNROLL_LIMIT, true),
        Ok(count) => (count, false),
        Err(_) => (LOOP_UNROLL_LIMIT, true),
    }
}

/// A receiver call in one statement of a loop body.
fn receiver_call_stmt<'a>(stmt: &'a Stmt, receiver: &str) -> Option<(String, Vec<&'a RustExpr>)> {
    match stmt {
        Stmt::Expr(expr, _) => receiver_call(expr, receiver),
        Stmt::Local(local) => {
            if !matches!(&local.pat, Pat::Wild(_)) {
                return None;
            }
            let init = local.init.as_ref()?;
            if init.diverge.is_some() {
                return None;
            }
            receiver_call(&init.expr, receiver)
        }
        Stmt::Macro(_) | Stmt::Item(_) => None,
    }
}

fn constructor_binding(stmt: &Stmt, imp: &StateImpl) -> Option<(String, Store)> {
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
    let RustExpr::Path(path) = call.func.as_ref() else {
        return None;
    };
    let segments: Vec<&syn::PathSegment> = path.path.segments.iter().collect();
    let [.., owner, ctor] = segments.as_slice() else {
        return None;
    };
    let ctor_name = ctor.ident.to_string();
    if owner.ident != imp.type_name {
        return None;
    }
    let spec = imp.ctor_specs.iter().find(|spec| spec.name == ctor_name)?;
    if call.args.len() != spec.params.len() {
        return None;
    }
    let mut args = Vec::with_capacity(spec.params.len());
    for (expr, (_, ty)) in call.args.iter().zip(&spec.params) {
        args.push(arg_literal(expr, ty)?);
    }
    let mut state = Store::empty(imp.value_kind());
    for (name, init) in &spec.inits {
        let value = eval_scalar(init, &state, &args).ok()?;
        state.scalars.insert(name.clone(), value);
    }
    Some((ident.ident.to_string(), state))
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
    state: &mut Store,
    samples: &mut Vec<Sample>,
    failures: &mut Vec<String>,
) -> Result<(), String> {
    if let Some(actual) = undeclared_map_query(name, arg_exprs, state, imp) {
        // The impl did not declare `len` or `is_empty`. The only length
        // the model has is the map's, which is what those calls observe
        // in a store trace. A declared method is simulated instead.
        if let Some(expected) = asserted
            && actual != expected
        {
            let place = if samples.is_empty() {
                "setup"
            } else {
                "post-state"
            };
            failures.push(format!(
                "{test}: {place} observation {name}() is asserted to be {}, but the map gives {}",
                expected.render(),
                actual.render()
            ));
        }
        return Ok(());
    }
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
    state: &mut Store,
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
            let expected = if let Some(value) =
                undeclared_query_literal(&method_name, &arg_exprs, value_side, imp)
            {
                value
            } else {
                let Some(method) = imp.methods.iter().find(|m| m.name == method_name) else {
                    return Err(format!(
                        "the trace calls `{method_name}`, which is not a readable method"
                    ));
                };
                return_literal(value_side, method.returns).ok_or_else(|| {
                    "the asserted value is not a literal the trace reader supports".to_string()
                })?
            };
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
    state: &mut Store,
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
        Ty::Bool => bool_literal(strip_refs(expr)).ok().map(Value::Bool),
        Ty::Char => char_literal(expr).map(Value::Char),
        Ty::Str | Ty::String => string_text(expr).map(Value::Str),
        _ => None,
    }
}

fn return_literal(expr: &RustExpr, returns: StateReturn) -> Option<Value> {
    match returns {
        StateReturn::OptionInt => option_literal(expr, MapValueKind::Int),
        StateReturn::OptionStr => option_literal(expr, MapValueKind::Str),
        StateReturn::Bool => bool_literal(strip_refs(expr)).ok().map(Value::Bool),
        StateReturn::Int => const_int(expr).map(Value::Int),
        StateReturn::Unit => match strip_refs(expr) {
            RustExpr::Tuple(tuple) if tuple.elems.is_empty() => Some(Value::Unit),
            _ => None,
        },
    }
}

fn option_literal(expr: &RustExpr, kind: MapValueKind) -> Option<Value> {
    match strip_refs(expr) {
        RustExpr::Path(path) if path.path.segments.last().is_some_and(|s| s.ident == "None") => {
            Some(match kind {
                MapValueKind::Int => Value::OptionInt(None),
                MapValueKind::Str => Value::Fin(None),
            })
        }
        RustExpr::Call(call) => {
            let is_some = matches!(call.func.as_ref(), RustExpr::Path(path)
                if path.path.segments.last().is_some_and(|s| s.ident == "Some"));
            if !is_some || call.args.len() != 1 {
                return None;
            }
            let arg = call.args.iter().next()?;
            match kind {
                MapValueKind::Int => const_int(arg).map(|value| Value::OptionInt(Some(value))),
                MapValueKind::Str => {
                    string_text(arg).map(|text| Value::Fin(Some(Box::new(Value::Str(text)))))
                }
            }
        }
        _ => None,
    }
}

/// `len()` / `is_empty()` when the impl does not declare them.
///
/// A declared method is left to simulation, so a `len` that returns
/// something other than the map length still wins. With no declaration,
/// the call observes the one map: that is the length the decomposition
/// already uses.
fn undeclared_map_query(
    name: &str,
    arg_exprs: &[&RustExpr],
    state: &Store,
    imp: &StateImpl,
) -> Option<Value> {
    if !arg_exprs.is_empty() || imp.methods.iter().any(|method| method.name == name) {
        return None;
    }
    match name {
        "len" => Some(Value::Int(i128::try_from(state.len()).unwrap_or(i128::MAX))),
        "is_empty" => Some(Value::Bool(state.is_empty())),
        _ => None,
    }
}

fn undeclared_query_literal(
    name: &str,
    arg_exprs: &[&RustExpr],
    expr: &RustExpr,
    imp: &StateImpl,
) -> Option<Value> {
    if !arg_exprs.is_empty() || imp.methods.iter().any(|method| method.name == name) {
        return None;
    }
    match name {
        "len" => const_int(expr).map(Value::Int),
        "is_empty" => bool_literal(strip_refs(expr)).ok().map(Value::Bool),
        _ => None,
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
///
/// Scalar atoms are the cuts of the branch that reached this cell.
/// `presence` and `len_zero` are set only when that branch consults
/// the key or the length. A guard that does not consult them leaves
/// those axes unset, so the product is not materialized.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Features {
    scalars: Vec<FieldAtom>,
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
    /// Literal loops unrolled only up to the cap of 64.
    ///
    /// One note per loop. Empty when every unrolled loop ran to its
    /// written bound, and omitted from JSON in that case.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub truncated_loops: Vec<String>,
}

fn expr_param(expr: &ScalarExpr) -> Option<usize> {
    match expr {
        ScalarExpr::Int(arith) => arith_param(arith),
        ScalarExpr::StrParam(index) => Some(*index),
        ScalarExpr::Calc(_, left, right) => expr_param(left).or_else(|| expr_param(right)),
        ScalarExpr::Neg(inner) | ScalarExpr::Not(inner) => expr_param(inner),
        ScalarExpr::StrLit(_)
        | ScalarExpr::Bool(_)
        | ScalarExpr::Char(_)
        | ScalarExpr::Field(_) => None,
    }
}

fn arith_param(arith: &Arith) -> Option<usize> {
    match arith {
        Arith::Param(index) => Some(*index),
        Arith::Neg(inner) | Arith::Wide(inner) => arith_param(inner),
        Arith::Bin(_, left, right) => arith_param(left).or_else(|| arith_param(right)),
        Arith::Lit(_) => None,
    }
}

fn key_param(body: &StateBody) -> Option<usize> {
    fn from_obs(obs: &MapObs) -> Option<usize> {
        match obs {
            MapObs::Get(key) | MapObs::Contains(key) => expr_param(key),
            MapObs::Len | MapObs::IsEmpty => None,
        }
    }
    fn from_cond(cond: &StateCond) -> Option<usize> {
        match cond {
            StateCond::Contains(key) => expr_param(key),
            StateCond::ObsEq(obs, _) => from_obs(obs),
            StateCond::Not(inner) => from_cond(inner),
            StateCond::And(left, right) | StateCond::Or(left, right) => {
                from_cond(left).or_else(|| from_cond(right))
            }
            StateCond::Field { .. }
            | StateCond::FieldParam { .. }
            | StateCond::LenCmp(..)
            | StateCond::Param(_)
            | StateCond::Lit(_) => None,
        }
    }
    match body {
        StateBody::Block { ops, result } => {
            for op in ops {
                match op {
                    MapOp::Insert { key, .. } | MapOp::Remove { key } => {
                        if let Some(index) = expr_param(key) {
                            return Some(index);
                        }
                    }
                    MapOp::Clear | MapOp::SetField { .. } => {}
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
                        if let Some(index) = expr_param(key) {
                            return Some(index);
                        }
                    }
                    MapOp::Clear | MapOp::SetField { .. } => {}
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
                        && let Some(index) = expr_param(value)
                    {
                        return Some(index);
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
                    matches!(op, MapOp::Insert { value, .. } if expr_param(value) == Some(value_index))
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

fn features_of(imp: &StateImpl, body: &StateBody, sample: &Sample) -> Features {
    walk_features(imp, body, sample, Vec::new(), None)
}

fn cell_set(imp: &StateImpl, body: &StateBody) -> BTreeSet<Features> {
    cells_under(imp, body, Vec::new(), None)
}

fn walk_features(
    imp: &StateImpl,
    body: &StateBody,
    sample: &Sample,
    prefix: Vec<FieldAtom>,
    forced_key: Option<usize>,
) -> Features {
    match body {
        StateBody::Seq { ops, rest } => {
            let forced = forced_key.or_else(|| ops_key(ops));
            walk_features(imp, rest, sample, prefix, forced)
        }
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => {
            if let Some((yes, no)) = scalar_split(imp, cond) {
                if eval_cond(cond, &sample.pre, &sample.args) {
                    let mut next = prefix;
                    next.push(yes);
                    walk_features(imp, then_body, sample, next, forced_key)
                } else {
                    let mut next = prefix;
                    next.push(no);
                    walk_features(imp, else_body, sample, next, forced_key)
                }
            } else {
                region_feature(imp, body, sample, prefix, forced_key)
            }
        }
        StateBody::Block { .. } => region_feature(imp, body, sample, prefix, forced_key),
    }
}

fn cells_under(
    imp: &StateImpl,
    body: &StateBody,
    prefix: Vec<FieldAtom>,
    forced_key: Option<usize>,
) -> BTreeSet<Features> {
    match body {
        StateBody::Seq { ops, rest } => {
            let forced = forced_key.or_else(|| ops_key(ops));
            cells_under(imp, rest, prefix, forced)
        }
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => {
            if let Some((yes, no)) = scalar_split(imp, cond) {
                let mut then_prefix = prefix.clone();
                then_prefix.push(yes);
                let mut else_prefix = prefix;
                else_prefix.push(no);
                let mut cells = cells_under(imp, then_body, then_prefix, forced_key);
                cells.extend(cells_under(imp, else_body, else_prefix, forced_key));
                cells
            } else {
                region_cells(imp, body, &prefix, forced_key)
            }
        }
        StateBody::Block { .. } => region_cells(imp, body, &prefix, forced_key),
    }
}

fn ops_key(ops: &[MapOp]) -> Option<usize> {
    ops.iter().find_map(|op| match op {
        MapOp::Insert { key, .. } | MapOp::Remove { key } => expr_param(key),
        MapOp::Clear | MapOp::SetField { .. } => None,
    })
}

fn region_feature(
    imp: &StateImpl,
    body: &StateBody,
    sample: &Sample,
    mut prefix: Vec<FieldAtom>,
    forced_key: Option<usize>,
) -> Features {
    let shape = region_shape(body, forced_key);
    let presence = shape
        .key
        .map(|index| presence_of(sample, index, shape.value, shape.split));
    for name in distinguished_bools(imp, body, &prefix) {
        let Some(Value::Bool(value)) = sample.pre.scalars.get(&name) else {
            continue;
        };
        prefix.push(literal_atom(name, FieldOp::Eq, Value::Bool(*value)));
    }
    finish_features(Features {
        scalars: prefix,
        presence,
        len_zero: shape.len.then_some(sample.pre.is_empty()),
    })
}

fn region_cells(
    imp: &StateImpl,
    body: &StateBody,
    prefix: &[FieldAtom],
    forced_key: Option<usize>,
) -> BTreeSet<Features> {
    let shape = region_shape(body, forced_key);
    let presences: Vec<Option<Presence>> = match (shape.key, shape.split) {
        (None, _) => vec![None],
        (Some(_), true) => vec![
            Some(Presence::Absent),
            Some(Presence::PresentSame),
            Some(Presence::PresentDifferent),
        ],
        (Some(_), false) => vec![Some(Presence::Absent), Some(Presence::Present)],
    };
    let lens: Vec<Option<bool>> = if shape.len {
        vec![Some(true), Some(false)]
    } else {
        vec![None]
    };
    let bool_rows = bool_rows(&distinguished_bools(imp, body, prefix));
    let mut cells = BTreeSet::new();
    for presence in presences {
        for len_zero in &lens {
            for extra in &bool_rows {
                let mut scalars = prefix.to_vec();
                scalars.extend(extra.iter().cloned());
                cells.insert(finish_features(Features {
                    scalars,
                    presence,
                    len_zero: *len_zero,
                }));
            }
        }
    }
    cells
}

fn literal_atom(field: String, op: FieldOp, literal: Value) -> FieldAtom {
    FieldAtom {
        field,
        op,
        literal,
        param: None,
    }
}

/// Bool fields a map-less body reads, and whose pre-state the result still depends on.
///
/// A pure scalar `if` already splits those fields, so a field named in
/// `prefix` is left alone. A map-bearing type keeps the Phase 40 cells:
/// a bool read that is not a predicate does not add a cell there.
fn distinguished_bools(imp: &StateImpl, body: &StateBody, prefix: &[FieldAtom]) -> Vec<String> {
    if imp.has_map() {
        return Vec::new();
    }
    let mut reads = Vec::new();
    collect_bool_reads(body, imp, &mut reads);
    reads.sort();
    reads.dedup();
    reads.retain(|name| !prefix.iter().any(|atom| &atom.field == name));
    reads
}

fn collect_bool_reads(body: &StateBody, imp: &StateImpl, out: &mut Vec<String>) {
    match body {
        StateBody::Block { ops, result } => {
            for op in ops {
                if let MapOp::SetField { value, .. } = op {
                    push_bool_fields(value, imp, out);
                }
            }
            if let StateResult::Field(name) = result {
                let overwritten = ops.iter().any(|op| {
                    matches!(op, MapOp::SetField { name: written, value }
                        if written == name && !expr_mentions(value, name))
                });
                if !overwritten && is_bool_field(imp, name) {
                    out.push(name.clone());
                }
            }
        }
        StateBody::Seq { ops, rest } => {
            for op in ops {
                if let MapOp::SetField { value, .. } = op {
                    push_bool_fields(value, imp, out);
                }
            }
            collect_bool_reads(rest, imp, out);
        }
        StateBody::If {
            then_body,
            else_body,
            ..
        } => {
            collect_bool_reads(then_body, imp, out);
            collect_bool_reads(else_body, imp, out);
        }
    }
}

fn is_bool_field(imp: &StateImpl, name: &str) -> bool {
    matches!(imp.scalar_ty(name), Some(Ty::Bool))
}

fn push_bool_fields(expr: &ScalarExpr, imp: &StateImpl, out: &mut Vec<String>) {
    match expr {
        ScalarExpr::Field(name) if is_bool_field(imp, name) => out.push(name.clone()),
        ScalarExpr::Not(inner) | ScalarExpr::Neg(inner) => push_bool_fields(inner, imp, out),
        ScalarExpr::Calc(_, left, right) => {
            push_bool_fields(left, imp, out);
            push_bool_fields(right, imp, out);
        }
        ScalarExpr::Int(_)
        | ScalarExpr::StrLit(_)
        | ScalarExpr::StrParam(_)
        | ScalarExpr::Bool(_)
        | ScalarExpr::Char(_)
        | ScalarExpr::Field(_) => {}
    }
}

fn expr_mentions(expr: &ScalarExpr, name: &str) -> bool {
    match expr {
        ScalarExpr::Field(field) => field == name,
        ScalarExpr::Not(inner) | ScalarExpr::Neg(inner) => expr_mentions(inner, name),
        ScalarExpr::Calc(_, left, right) => expr_mentions(left, name) || expr_mentions(right, name),
        ScalarExpr::Int(_)
        | ScalarExpr::StrLit(_)
        | ScalarExpr::StrParam(_)
        | ScalarExpr::Bool(_)
        | ScalarExpr::Char(_) => false,
    }
}

/// One row per combination of the bool fields. No fields yields one empty row,
/// so the caller still emits the map cells.
fn bool_rows(names: &[String]) -> Vec<Vec<FieldAtom>> {
    let mut rows = vec![Vec::new()];
    for name in names {
        let mut next = Vec::new();
        for row in &rows {
            for value in [false, true] {
                let mut extended = row.clone();
                extended.push(literal_atom(name.clone(), FieldOp::Eq, Value::Bool(value)));
                next.push(extended);
            }
        }
        rows = next;
    }
    rows
}

struct RegionShape {
    key: Option<usize>,
    value: Option<usize>,
    split: bool,
    len: bool,
}

fn region_shape(body: &StateBody, forced_key: Option<usize>) -> RegionShape {
    let value = value_param(body);
    RegionShape {
        key: forced_key.or_else(|| key_param(body)),
        split: value.is_some_and(|index| value_split(body, index)),
        value,
        len: body_reads_len(body),
    }
}

fn presence_of(
    sample: &Sample,
    key_index: usize,
    value_index: Option<usize>,
    split: bool,
) -> Presence {
    let key = sample.args.get(key_index).and_then(map_slot);
    let stored = key.as_ref().and_then(|key| sample.pre.entries.get(key));
    match stored {
        None => Presence::Absent,
        Some(stored) => match value_index {
            Some(value_idx) if split => {
                let same = sample
                    .args
                    .get(value_idx)
                    .is_some_and(|argument| argument == stored);
                if same {
                    Presence::PresentSame
                } else {
                    Presence::PresentDifferent
                }
            }
            _ => Presence::Present,
        },
    }
}

fn map_slot(value: &Value) -> Option<Value> {
    match value {
        Value::Int(number) => Some(Value::Int(*number)),
        Value::Str(text) => Some(Value::Str(text.clone())),
        _ => None,
    }
}

fn finish_features(mut features: Features) -> Features {
    features.scalars.sort();
    features
}

/// The two atoms a pure scalar condition contributes: the side where it
/// holds, and the side where it does not.
fn scalar_split(imp: &StateImpl, cond: &StateCond) -> Option<(FieldAtom, FieldAtom)> {
    match cond {
        StateCond::Field { name, op, literal } => {
            let unsigned_zero = imp.scalar_ty(name).is_some_and(is_unsigned_int)
                && matches!(literal, Value::Int(0))
                && *op == FieldOp::Eq;
            let (other_op, other_literal) = complement(*op, literal, unsigned_zero);
            Some((
                literal_atom(name.clone(), *op, literal.clone()),
                literal_atom(name.clone(), other_op, other_literal),
            ))
        }
        StateCond::FieldParam {
            name,
            op,
            param_name,
            ..
        } => {
            let (other_op, _) = complement(*op, &Value::Unit, false);
            let yes = FieldAtom {
                field: name.clone(),
                op: *op,
                literal: Value::Unit,
                param: Some(param_name.clone()),
            };
            let no = FieldAtom {
                field: name.clone(),
                op: other_op,
                literal: Value::Unit,
                param: Some(param_name.clone()),
            };
            Some((yes, no))
        }
        StateCond::Not(inner) => {
            let (yes, no) = scalar_split(imp, inner)?;
            Some((no, yes))
        }
        StateCond::Contains(_)
        | StateCond::ObsEq(..)
        | StateCond::LenCmp(..)
        | StateCond::Param(_)
        | StateCond::Lit(_)
        | StateCond::And(..)
        | StateCond::Or(..) => None,
    }
}

fn is_unsigned_int(ty: &Ty) -> bool {
    matches!(ty, Ty::Int { name, .. } if name.starts_with('u'))
}

fn complement(op: FieldOp, literal: &Value, unsigned_zero: bool) -> (FieldOp, Value) {
    if unsigned_zero {
        return (FieldOp::Gt, Value::Int(0));
    }
    if let (FieldOp::Eq, Value::Bool(value)) = (op, literal) {
        return (FieldOp::Eq, Value::Bool(!value));
    }
    let flipped = match op {
        FieldOp::Eq => FieldOp::Ne,
        FieldOp::Ne => FieldOp::Eq,
        FieldOp::Lt => FieldOp::Ge,
        FieldOp::Le => FieldOp::Gt,
        FieldOp::Gt => FieldOp::Le,
        FieldOp::Ge => FieldOp::Lt,
    };
    (flipped, literal.clone())
}

fn describe_cell(features: &Features) -> String {
    let mut parts: Vec<String> = features.scalars.iter().map(describe_atom).collect();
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

fn describe_atom(atom: &FieldAtom) -> String {
    let op = match atom.op {
        FieldOp::Eq => "==",
        FieldOp::Ne => "!=",
        FieldOp::Lt => "<",
        FieldOp::Le => "<=",
        FieldOp::Gt => ">",
        FieldOp::Ge => ">=",
    };
    if let Some(param) = &atom.param {
        return format!("{} {op} parameter `{param}`", atom.field);
    }
    match (&atom.op, &atom.literal) {
        (FieldOp::Eq, Value::Bool(true)) => atom.field.clone(),
        (FieldOp::Eq, Value::Bool(false)) => format!("!{}", atom.field),
        _ => format!("{} {op} {}", atom.field, atom.literal.render()),
    }
}

/// Runs the state checks for the target method over the read traces.
#[must_use]
fn consistency_check(imp: &StateImpl, set: &TraceSet, sample_features: &[Features]) -> StateCheck {
    // A1: same features and arguments, different asserted outcomes.
    let mut groups: BTreeMap<(Features, Vec<Value>), Vec<&Sample>> = BTreeMap::new();
    for (sample, features) in set.samples.iter().zip(sample_features.iter()) {
        groups
            .entry((features.clone(), sample.args.clone()))
            .or_default()
            .push(sample);
    }
    let mut a1_lines = Vec::new();
    for ((features, args), group) in &groups {
        let returns: BTreeSet<&Value> = group.iter().filter_map(|s| s.asserted.as_ref()).collect();
        if returns.len() > 1 {
            a1_lines.push(format!(
                "samples with {} and arguments ({}) assert different returns: {}",
                describe_cell(features),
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
                    describe_cell(features),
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
    let witnessed: BTreeSet<Features> = sample_features.iter().cloned().collect();
    let missing: Vec<&Features> = cells.difference(&witnessed).collect();
    let mut partition_lines = Vec::new();
    for cell in &missing {
        partition_lines.push(format!("unwitnessed cell: {}", describe_cell(cell)));
        partition_lines.push(format!("proposal: {}", proposal(imp, method, cell, set)));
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
    let cells = cell_set(imp, &method.body);
    let sample_features: Vec<Features> = set
        .samples
        .iter()
        .map(|sample| features_of(imp, &method.body, sample))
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
        truncated_loops: set.truncated_loops.clone(),
    }
}

fn proposal(imp: &StateImpl, method: &StateMethod, cell: &Features, set: &TraceSet) -> String {
    let mut parts = Vec::new();
    if !cell.scalars.is_empty() {
        parts.push(scalar_setup(imp, method, cell));
    }
    if let Some(setup) = key_setup(cell, set) {
        parts.push(setup);
    }
    if parts.is_empty() {
        parts.push("use a fresh store".to_string());
    }
    let observe = if imp.has_map() {
        format!(
            "then call {}(..) and observe its return value and the store afterwards (get / len on {})",
            method.name, imp.type_name
        )
    } else {
        format!(
            "then call {}(..) and observe its return value and the fields of {} afterwards",
            method.name, imp.type_name
        )
    };
    format!("{}; {observe}", parts.join("; "))
}

fn key_setup(cell: &Features, set: &TraceSet) -> Option<String> {
    let value_rep = set
        .samples
        .iter()
        .find_map(|sample| sample.args.get(1).cloned())
        .unwrap_or(Value::Int(10));
    match cell.presence {
        Some(Presence::PresentSame) => Some(format!(
            "build a store holding the key (for example insert it first, storing {})",
            value_rep.render()
        )),
        Some(Presence::PresentDifferent) => Some(format!(
            "build a store holding the key (for example insert it first, storing {})",
            different_value(&value_rep).render()
        )),
        Some(Presence::Present) => {
            Some("build a store holding the key (insert it first)".to_string())
        }
        Some(Presence::Absent) if cell.len_zero == Some(false) => {
            Some("use a store with at least one other entry, without the key".to_string())
        }
        Some(Presence::Absent) => {
            Some("use a store without the key (for example a fresh store)".to_string())
        }
        None if cell.len_zero == Some(false) => Some("use a non-empty store".to_string()),
        None if cell.len_zero == Some(true) => Some("use an empty store".to_string()),
        None => None,
    }
}

fn different_value(value: &Value) -> Value {
    match value {
        Value::Int(number) => Value::Int(number.checked_add(1).unwrap_or(number.saturating_sub(1))),
        Value::Str(text) => Value::Str(format!("{text}2")),
        Value::Bool(flag) => Value::Bool(!flag),
        Value::Char(ch) => Value::Char(if *ch == 'a' { 'b' } else { 'a' }),
        other => other.clone(),
    }
}

fn scalar_setup(imp: &StateImpl, method: &StateMethod, cell: &Features) -> String {
    if let Some(constructed) = constructor_proposal(imp, &cell.scalars) {
        return constructed;
    }
    let scalar_only = cell.presence.is_none() && cell.len_zero.is_none();
    if scalar_only && let Some(repeated) = repeated_setup(imp, method, &cell.scalars) {
        return repeated;
    }
    format!("reach a state where {}", describe_atoms(&cell.scalars))
}

fn describe_atoms(atoms: &[FieldAtom]) -> String {
    atoms
        .iter()
        .map(describe_atom)
        .collect::<Vec<_>>()
        .join(" and ")
}

fn constructor_proposal(imp: &StateImpl, atoms: &[FieldAtom]) -> Option<String> {
    for spec in &imp.ctor_specs {
        let mut args = vec![None; spec.params.len()];
        if !sketch_args(spec, atoms, &mut args) {
            continue;
        }
        let rendered = args
            .iter()
            .map(|arg| match arg {
                Some(value) => value.render(),
                None => "0".to_string(),
            })
            .collect::<Vec<_>>()
            .join(", ");
        return Some(format!(
            "construct `{}::{}({rendered})` so that {}",
            imp.type_name,
            spec.name,
            describe_atoms(atoms)
        ));
    }
    None
}

/// A zero-argument setup call which, repeated from a parameterless
/// constructor, lands in the cell. The search stops at the unroll cap.
fn repeated_setup(imp: &StateImpl, target: &StateMethod, atoms: &[FieldAtom]) -> Option<String> {
    if atoms.is_empty() || atoms.iter().any(|atom| atom.param.is_some()) {
        return None;
    }
    let mut best: Option<(&CtorSpec, &StateMethod, usize)> = None;
    for spec in &imp.ctor_specs {
        if !spec.params.is_empty() {
            continue;
        }
        let Some(start) = store_from_spec(imp, spec) else {
            continue;
        };
        for candidate in &imp.methods {
            if candidate.name == target.name
                || !candidate.params.is_empty()
                || !candidate.has_receiver
                || !method_mutates(&candidate.body)
            {
                continue;
            }
            let mut state = start.clone();
            for times in 1..=LOOP_UNROLL_LIMIT {
                if simulate(&candidate.body, &mut state, &[]).is_err() {
                    break;
                }
                if scalars_hold(&state, atoms) {
                    let replace = best
                        .as_ref()
                        .is_none_or(|(_, _, best_times)| times < *best_times);
                    if replace {
                        best = Some((spec, candidate, times));
                    }
                    break;
                }
            }
        }
    }
    let (spec, candidate, times) = best?;
    Some(format!(
        "construct `{}::{}()`, then call `{}()` × {times} so that {}",
        imp.type_name,
        spec.name,
        candidate.name,
        describe_atoms(atoms)
    ))
}

fn store_from_spec(imp: &StateImpl, spec: &CtorSpec) -> Option<Store> {
    let mut state = Store::empty(imp.value_kind());
    for (name, init) in &spec.inits {
        let value = eval_scalar(init, &state, &[]).ok()?;
        state.scalars.insert(name.clone(), value);
    }
    Some(state)
}

fn scalars_hold(state: &Store, atoms: &[FieldAtom]) -> bool {
    atoms.iter().all(|atom| {
        state
            .scalars
            .get(&atom.field)
            .is_some_and(|actual| field_holds(atom.op, actual, &atom.literal))
    })
}

fn sketch_args(spec: &CtorSpec, atoms: &[FieldAtom], args: &mut [Option<Value>]) -> bool {
    for atom in atoms {
        if atom.param.is_some() {
            return false;
        }
        let Some((_, init)) = spec.inits.iter().find(|(name, _)| name == &atom.field) else {
            return false;
        };
        match init {
            ScalarExpr::Int(Arith::Param(index)) | ScalarExpr::StrParam(index) => {
                let Some(value) = witness_literal(atom) else {
                    return false;
                };
                let Some(slot) = args.get_mut(*index) else {
                    return false;
                };
                if let Some(existing) = slot
                    && existing != &value
                {
                    return false;
                }
                *slot = Some(value);
            }
            other => {
                let Some(value) = const_scalar(other) else {
                    return false;
                };
                if !field_holds(atom.op, &value, &atom.literal) {
                    return false;
                }
            }
        }
    }
    true
}

fn const_scalar(expr: &ScalarExpr) -> Option<Value> {
    match expr {
        ScalarExpr::Int(Arith::Lit(number)) => Some(Value::Int(*number)),
        ScalarExpr::StrLit(text) => Some(Value::Str(text.clone())),
        ScalarExpr::Bool(value) => Some(Value::Bool(*value)),
        ScalarExpr::Char(value) => Some(Value::Char(*value)),
        ScalarExpr::Not(inner) => match const_scalar(inner) {
            Some(Value::Bool(value)) => Some(Value::Bool(!value)),
            _ => None,
        },
        ScalarExpr::Int(_)
        | ScalarExpr::StrParam(_)
        | ScalarExpr::Field(_)
        | ScalarExpr::Calc(..)
        | ScalarExpr::Neg(_) => None,
    }
}

fn witness_literal(atom: &FieldAtom) -> Option<Value> {
    match atom.op {
        FieldOp::Eq => Some(atom.literal.clone()),
        FieldOp::Ne => Some(different_value(&atom.literal)),
        FieldOp::Gt | FieldOp::Ge | FieldOp::Lt | FieldOp::Le => {
            let Value::Int(number) = atom.literal else {
                return None;
            };
            let value = match atom.op {
                FieldOp::Gt => number.checked_add(1)?,
                FieldOp::Lt => number.checked_sub(1)?,
                FieldOp::Ge | FieldOp::Le => number,
                FieldOp::Eq | FieldOp::Ne => return None,
            };
            Some(Value::Int(value))
        }
    }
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
    for note in &analysis.truncated_loops {
        let _ = writeln!(out, "Truncated: {note}");
    }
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
