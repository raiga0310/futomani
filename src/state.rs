//! Diagnosis of unit tests for a stateful type.
//!
//! The target is a struct with at least one field and methods over that
//! state. Each `HashMap` or `BTreeMap` field is its own component, and so
//! is a same-crate struct whose methods match the map vocabulary by
//! signature (insert a key, get a key, remove a key, length). A custom
//! collection is simulated as an abstract map: get returns the first
//! value inserted for a key, and length is a feature only when the
//! declared `len` is that key count. Scalar fields (an integer, `bool`,
//! `char`, or string) may stand alone or sit beside the maps. A struct
//! with no fields is not a state type. Map keys and values are integers
//! or strings. A single standard map keeps the cells it had when one
//! map was the whole vocabulary.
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
//! A return written as a shape of the scalar fields and the arguments
//! — the field, the field plus or minus a literal, the field plus an
//! argument, or other arithmetic over those — is judged by that shape.
//! Samples in one cell may therefore return different numbers when
//! their pre-states differ. A Boolean comparison stays a feature cut.
//! When the comparison reads a field after an update, the cut is
//! rewritten onto the pre-state so it agrees with simulation.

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
/// shape, so the kind lives on the component rather than on a present entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MapValueKind {
    /// Integer values. Observations use [`Value::OptionInt`].
    Int,
    /// String values. Observations use [`Value::Fin`].
    Str,
}

/// How one map component behaves under insert and `len`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MapModel {
    /// `HashMap` or `BTreeMap`. Insert replaces. `len` is the key count.
    Std,
    /// A same-crate struct read as an abstract map.
    ///
    /// Get returns the first value inserted for a key. A later insert
    /// does not replace it. `len_is_key_count` is whether every
    /// length method on the struct returns that key count.
    Abstract {
        /// Use length as a feature only when this is true.
        len_is_key_count: bool,
    },
}

/// One map-like field: a standard map, or a custom collection.
#[derive(Debug, Clone, PartialEq, Eq)]
struct MapComponent {
    /// The field name on the state struct.
    name: String,
    /// Key type. An integer or a string.
    key_ty: Ty,
    /// Stored value type. An integer or a string.
    value_ty: Ty,
    /// Standard overwrite map, or an abstract custom collection.
    model: MapModel,
    /// Why length is not a feature, when the collection declares a `len`
    /// that is not the abstract map's key count.
    len_note: Option<String>,
    /// Method names whose signature is an insert.
    insert: Vec<String>,
    /// Method names whose signature is a get.
    get: Vec<String>,
    /// Method names whose signature is a remove.
    remove: Vec<String>,
    /// `clear` on a standard map. Custom collections are not given this
    /// name: a zero-argument `&mut self` method is too easy to misread.
    clear: Vec<String>,
    /// `contains_key` on a standard map.
    contains: Vec<String>,
    /// Method names whose signature is a length.
    len: Vec<String>,
    /// `is_empty` on a standard map.
    is_empty: Vec<String>,
}

impl MapComponent {
    fn value_kind(&self) -> MapValueKind {
        if self.value_ty.is_str_carrier() {
            MapValueKind::Str
        } else {
            MapValueKind::Int
        }
    }

    fn first_wins(&self) -> bool {
        matches!(self.model, MapModel::Abstract { .. })
    }

    /// Whether a body that reads `len` may split cells on emptiness.
    fn len_is_feature(&self) -> bool {
        match self.model {
            MapModel::Std => true,
            MapModel::Abstract { len_is_key_count } => len_is_key_count,
        }
    }

    fn std(name: String, key_ty: Ty, value_ty: Ty) -> Self {
        MapComponent {
            name,
            key_ty,
            value_ty,
            model: MapModel::Std,
            len_note: None,
            insert: vec!["insert".to_string()],
            get: vec!["get".to_string()],
            remove: vec!["remove".to_string()],
            clear: vec!["clear".to_string()],
            contains: vec!["contains_key".to_string()],
            len: vec!["len".to_string()],
            is_empty: vec!["is_empty".to_string()],
        }
    }
}

/// The entries of one component inside a [`Store`].
#[derive(Debug, Clone, PartialEq, Eq)]
struct MapSlot {
    entries: BTreeMap<Value, Value>,
    kind: MapValueKind,
    /// Keep the first value written for a key.
    first: bool,
}

impl MapSlot {
    fn empty(component: &MapComponent) -> Self {
        MapSlot {
            entries: BTreeMap::new(),
            kind: component.value_kind(),
            first: component.first_wins(),
        }
    }

    fn optional(&self, value: Option<Value>) -> Value {
        optional_value(self.kind, value)
    }
}

fn optional_value(kind: MapValueKind, value: Option<Value>) -> Value {
    match kind {
        MapValueKind::Str => Value::Fin(value.map(Box::new)),
        MapValueKind::Int => match value {
            Some(Value::Int(number)) => Value::OptionInt(Some(number)),
            None => Value::OptionInt(None),
            Some(other) => Value::Fin(Some(Box::new(other))),
        },
    }
}

/// The concrete store a trace builds: one slot per map component, plus scalars.
///
/// [`Store::entries`] mirrors the sole component when the type has exactly
/// one map, which is the store a single-map diagnosis has always exposed.
/// With several maps the field stays empty; each component lives in `maps`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Store {
    /// Entries of the sole map component.
    ///
    /// Keys and values are [`Value::Int`] or [`Value::Str`]. Empty when
    /// the type has no map or more than one.
    pub entries: BTreeMap<Value, Value>,
    /// Scalar fields by name, including fields the target body ignores.
    pub scalars: BTreeMap<String, Value>,
    kind: MapValueKind,
    maps: BTreeMap<String, MapSlot>,
}

impl Store {
    fn from_components(components: &[MapComponent]) -> Self {
        let mut maps = BTreeMap::new();
        for component in components {
            maps.insert(component.name.clone(), MapSlot::empty(component));
        }
        let kind = components
            .first()
            .map_or(MapValueKind::Int, MapComponent::value_kind);
        let mut store = Store {
            entries: BTreeMap::new(),
            scalars: BTreeMap::new(),
            kind,
            maps,
        };
        store.sync_primary();
        store
    }

    fn sync_primary(&mut self) {
        if self.maps.len() == 1 {
            if let Some(slot) = self.maps.values().next() {
                self.entries.clone_from(&slot.entries);
                self.kind = slot.kind;
            }
        }
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Most cells a product of component features is allowed to build.
///
/// The same cap the anchored decomposition uses. A larger product is not
/// built, and the report says so instead of dropping cells quietly.
const STATE_CELL_CAP: usize = 4096;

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

/// The target type: its map components, its scalar fields, and its methods.
#[derive(Debug, Clone)]
pub struct StateImpl {
    /// The type name.
    pub type_name: String,
    /// The first map component's field name.
    ///
    /// Empty when the type has no map. A scalar-only struct is still a
    /// state type when it has at least one scalar field. With several
    /// maps this is the first component, so a non-empty name still means
    /// the type has a map.
    pub field: String,
    /// Key type of [`Self::field`]. An integer or a string, or [`Ty::Unit`]
    /// when there is no map.
    pub key_ty: Ty,
    /// Stored value type of [`Self::field`]. An integer or a string, or
    /// [`Ty::Unit`] when there is no map.
    pub value_ty: Ty,
    /// Scalar fields beside the maps, in source order.
    ///
    /// A field the target body does not read stays here so constructors
    /// can still initialize it. It does not become a cell.
    pub scalars: Vec<ScalarField>,
    /// Associated functions with no receiver that build empty maps.
    pub constructors: Vec<String>,
    /// All readable methods, in source order.
    pub methods: Vec<StateMethod>,
    /// How each constructor initializes the scalar fields.
    ctor_specs: Vec<CtorSpec>,
    /// Map components in source order. Empty for a scalar-only type.
    maps: Vec<MapComponent>,
}

impl StateImpl {
    /// Finds a method by name.
    #[must_use]
    pub fn method(&self, name: &str) -> Option<&StateMethod> {
        self.methods.iter().find(|method| method.name == name)
    }

    fn scalar_ty(&self, name: &str) -> Option<&Ty> {
        self.scalars
            .iter()
            .find(|field| field.name == name)
            .map(|field| &field.ty)
    }

    fn has_map(&self) -> bool {
        !self.maps.is_empty()
    }
}

/// A mutation of one map component or of a scalar field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MapOp {
    /// `insert(key, value)`.
    ///
    /// A standard map returns the old value and replaces it. An abstract
    /// collection keeps the first value and returns no replaced value.
    Insert {
        /// The map component's field name.
        field: String,
        /// Key expression over the method's parameters.
        key: ScalarExpr,
        /// Value expression over the method's parameters.
        value: ScalarExpr,
    },
    /// `remove(key)`; returns the old value.
    Remove {
        /// The map component's field name.
        field: String,
        /// Key expression over the method's parameters.
        key: ScalarExpr,
    },
    /// `clear()`.
    Clear {
        /// The map component's field name.
        field: String,
    },
    /// `self.field = expr`, including `+=` and `-=` rewritten as arithmetic.
    SetField {
        /// The scalar field name.
        name: String,
        /// The value written.
        value: ScalarExpr,
    },
}

/// A read of one map component with no effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MapObs {
    /// `get(key)`, as an optional integer or string.
    Get {
        /// The map component's field name.
        field: String,
        /// Key expression over the method's parameters.
        key: ScalarExpr,
    },
    /// `contains_key(key)`.
    Contains {
        /// The map component's field name.
        field: String,
        /// Key expression over the method's parameters.
        key: ScalarExpr,
    },
    /// `len()`.
    Len {
        /// The map component's field name.
        field: String,
    },
    /// `is_empty()`.
    IsEmpty {
        /// The map component's field name.
        field: String,
    },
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
    /// `contains_key(key)` on one component.
    Contains {
        /// The map component's field name.
        field: String,
        /// Key expression over the method's parameters.
        key: ScalarExpr,
    },
    /// An observation equals a value.
    ObsEq(MapObs, ObsValue),
    /// `len()` of one component compared against a literal.
    LenCmp {
        /// The map component's field name.
        field: String,
        /// The comparison.
        op: CmpOp,
        /// The literal length.
        literal: i128,
    },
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
        MapOp::Insert { field, key, value } => {
            let key = eval_key(key, state, args)?;
            let value = eval_stored(value, state, args)?;
            with_slot(state, field, |slot| {
                let old = if slot.first && slot.entries.contains_key(&key) {
                    None
                } else {
                    slot.entries.insert(key, value)
                };
                Ok(slot.optional(old))
            })
        }
        MapOp::Remove { field, key } => {
            let key = eval_key(key, state, args)?;
            with_slot(state, field, |slot| {
                let old = slot.entries.remove(&key);
                Ok(slot.optional(old))
            })
        }
        MapOp::Clear { field } => with_slot(state, field, |slot| {
            slot.entries.clear();
            Ok(Value::Unit)
        }),
        MapOp::SetField { name, value } => {
            let value = eval_scalar(value, state, args)?;
            state.scalars.insert(name.clone(), value);
            Ok(Value::Unit)
        }
    }
}

/// Mutates one component and, when it is the only map, mirrors it into [`Store::entries`].
fn with_slot<T>(
    state: &mut Store,
    field: &str,
    body: impl FnOnce(&mut MapSlot) -> Result<T, String>,
) -> Result<T, String> {
    let mirror = state.maps.len() == 1;
    let (result, snapshot) = {
        let Some(slot) = state.maps.get_mut(field) else {
            return Err(format!("map field `{field}` is not in the store"));
        };
        let result = body(slot)?;
        let snapshot = mirror.then(|| (slot.entries.clone(), slot.kind));
        (result, snapshot)
    };
    if let Some((entries, kind)) = snapshot {
        state.entries = entries;
        state.kind = kind;
    }
    Ok(result)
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

fn slot_of<'a>(state: &'a Store, field: &str) -> Result<&'a MapSlot, String> {
    state
        .maps
        .get(field)
        .ok_or_else(|| format!("map field `{field}` is not in the store"))
}

fn eval_obs(obs: &MapObs, state: &Store, args: &[Value]) -> Result<Value, String> {
    match obs {
        MapObs::Get { field, key } => {
            let key = eval_key(key, state, args)?;
            let slot = slot_of(state, field)?;
            Ok(slot.optional(slot.entries.get(&key).cloned()))
        }
        MapObs::Contains { field, key } => {
            let key = eval_key(key, state, args)?;
            let slot = slot_of(state, field)?;
            Ok(Value::Bool(slot.entries.contains_key(&key)))
        }
        MapObs::Len { field } => {
            let slot = slot_of(state, field)?;
            Ok(Value::Int(
                i128::try_from(slot.entries.len()).unwrap_or(i128::MAX),
            ))
        }
        MapObs::IsEmpty { field } => {
            let slot = slot_of(state, field)?;
            Ok(Value::Bool(slot.entries.is_empty()))
        }
    }
}

fn obs_field(obs: &MapObs) -> &str {
    match obs {
        MapObs::Get { field, .. }
        | MapObs::Contains { field, .. }
        | MapObs::Len { field }
        | MapObs::IsEmpty { field } => field,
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
            eval_arith(arith, args).map(|value| optional_value(state.kind, Some(Value::Int(value))))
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
        StateCond::Contains { field, key } => eval_key(key, state, args).is_ok_and(|key| {
            state
                .maps
                .get(field)
                .is_some_and(|slot| slot.entries.contains_key(&key))
        }),
        StateCond::ObsEq(obs, expected) => {
            let Ok(actual) = eval_obs(obs, state, args) else {
                return false;
            };
            let kind = state
                .maps
                .get(obs_field(obs))
                .map_or(state.kind, |slot| slot.kind);
            let expected = match expected {
                ObsValue::Literal(value) => value.clone(),
                ObsValue::Param(index) => match args.get(*index) {
                    Some(Value::Int(value)) if matches!(kind, MapValueKind::Int) => {
                        optional_value(kind, Some(Value::Int(*value)))
                    }
                    Some(Value::Str(value)) => {
                        optional_value(kind, Some(Value::Str(value.clone())))
                    }
                    Some(other) => other.clone(),
                    None => return false,
                },
            };
            actual == expected
        }
        StateCond::LenCmp { field, op, literal } => {
            let len = state.maps.get(field).map_or(0, |slot| {
                i128::try_from(slot.entries.len()).unwrap_or(i128::MAX)
            });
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
/// Returns an error when the type is not a state struct, a method uses
/// types outside the state vocabulary, or the named method is not a
/// readable method of the type.
fn parse_state_type(
    source: &str,
    type_name: &str,
    tests: &str,
) -> Result<StateImpl, FrontendError> {
    let file = syn::parse_file(source).map_err(FrontendError::Parse)?;
    let file = crate::frontend::specialize_named_type(&file, type_name, tests)?;
    parse_state_type_in(&file, type_name)
}

/// [`parse_state_type`] over an already parsed file, so discovery
/// can try every struct in a file against one parse.
fn parse_state_type_in(file: &syn::File, type_name: &str) -> Result<StateImpl, FrontendError> {
    let mut found: Option<(Vec<MapComponent>, Vec<ScalarField>)> = None;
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
        found = Some(split_state_fields(file, &named.named, type_name)?);
    }
    let Some((maps, scalars)) = found else {
        return Err(unsupported(format!("no struct `{type_name}`")));
    };
    let (field, key_ty, value_ty) = match maps.first() {
        Some(component) => (
            component.name.clone(),
            component.key_ty.clone(),
            component.value_ty.clone(),
        ),
        None => (String::new(), Ty::Unit, Ty::Unit),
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
                methods.push(parse_state_method(method, &maps, &scalars, type_name)?);
            } else if let Some(spec) = parse_constructor(method, &maps, &scalars, type_name)? {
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
        maps,
    })
}

/// Parses the target type and the named method from an implementation source.
///
/// A generic type is specialized from `tests` first, the way the other
/// routes instantiate generics. With no type name, the type is discovered:
/// every struct in the file is tried, and the method must be readable on
/// exactly one state type.
///
/// # Errors
///
/// Returns an error when no state type in the file qualifies, the type
/// is ambiguous, a method uses types outside the state vocabulary, or
/// the named method is not a readable method of the type.
pub fn parse_state_implementation(
    source: &str,
    tests: &str,
    type_name: Option<&str>,
    method_name: &str,
) -> Result<(StateImpl, usize), FrontendError> {
    if let Some(type_name) = type_name {
        let imp = parse_state_type(source, type_name, tests)?;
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
    let mut declared_failures: Vec<FrontendError> = Vec::new();
    for item in &file.items {
        let Item::Struct(strukt) = item else { continue };
        let name = strukt.ident.to_string();
        if parsed.iter().any(|imp| imp.type_name == name) {
            continue;
        }
        let specialized = match crate::frontend::specialize_named_type(&file, &name, tests) {
            Ok(specialized) => specialized,
            Err(error) => {
                if struct_declares_method(&file, &name, method_name) {
                    declared_failures.push(error);
                }
                continue;
            }
        };
        match parse_state_type_in(&specialized, &name) {
            Ok(imp) => parsed.push(imp),
            Err(error) if struct_declares_method(&file, &name, method_name) => {
                declared_failures.push(error);
            }
            Err(_) => {}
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
            if declared_failures.len() == 1 {
                return Err(declared_failures.remove(0));
            }
            if declared_failures.len() > 1 {
                let reasons = declared_failures
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ");
                return Err(unsupported(reasons));
            }
            if let [only] = parsed.as_slice() {
                return Err(unsupported(format!(
                    "state type `{}` has no readable method `{method_name}`",
                    only.type_name
                )));
            }
            if parsed.is_empty() {
                return Err(unsupported(
                    "no struct with a map or scalar field and a constructor",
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

/// Whether `method_name` is an `&mut self` or by-value method of a state type.
///
/// A state type here has every field in the component vocabulary and at
/// least one constructor. The state route keeps that method when the
/// body cannot be read, so the report names the body instead of the
/// `&self` route's receiver boundary. A type with fields but no
/// constructor stays on that boundary.
#[must_use]
pub fn mutable_state_target(source: &str, type_name: Option<&str>, method_name: &str) -> bool {
    let Ok(file) = syn::parse_file(source) else {
        return false;
    };
    file.items.iter().any(|item| {
        let Item::Struct(strukt) = item else {
            return false;
        };
        let name = strukt.ident.to_string();
        if type_name.is_some_and(|wanted| wanted != name) {
            return false;
        }
        if !method_is_mutable_or_value(&file, &name, method_name) {
            return false;
        }
        let Ok(named) = named_state_fields(&strukt.fields, &name) else {
            return false;
        };
        let Ok((maps, scalars)) = split_state_fields(&file, &named.named, &name) else {
            return false;
        };
        has_state_constructor(&file, &name, &maps, &scalars)
    })
}

/// `&mut self` or `self` by value, not shared `&self`.
fn method_is_mutable_or_value(file: &syn::File, type_name: &str, method_name: &str) -> bool {
    file.items.iter().any(|item| {
        let Item::Impl(imp) = item else {
            return false;
        };
        if imp.trait_.is_some() || !is_self_type(&imp.self_ty, type_name) {
            return false;
        }
        imp.items.iter().any(|impl_item| {
            let ImplItem::Fn(method) = impl_item else {
                return false;
            };
            if method.sig.ident != method_name {
                return false;
            }
            let Some(syn::FnArg::Receiver(receiver)) = method.sig.inputs.first() else {
                return false;
            };
            receiver.mutability.is_some() || receiver.reference.is_none()
        })
    })
}

fn has_state_constructor(
    file: &syn::File,
    type_name: &str,
    maps: &[MapComponent],
    scalars: &[ScalarField],
) -> bool {
    file.items.iter().any(|item| {
        let Item::Impl(imp) = item else {
            return false;
        };
        if imp.trait_.is_some() || !is_self_type(&imp.self_ty, type_name) {
            return false;
        }
        imp.items.iter().any(|impl_item| {
            let ImplItem::Fn(method) = impl_item else {
                return false;
            };
            let has_receiver = method
                .sig
                .inputs
                .iter()
                .any(|input| matches!(input, syn::FnArg::Receiver(_)));
            if has_receiver {
                return false;
            }
            matches!(
                parse_constructor(method, maps, scalars, type_name),
                Ok(Some(_))
            )
        })
    })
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

fn struct_declares_method(file: &syn::File, type_name: &str, method_name: &str) -> bool {
    file.items.iter().any(|item| {
        let Item::Impl(imp) = item else {
            return false;
        };
        if imp.trait_.is_some() || !is_self_type(&imp.self_ty, type_name) {
            return false;
        }
        imp.items.iter().any(|impl_item| {
            matches!(impl_item, ImplItem::Fn(method) if method.sig.ident == method_name)
        })
    })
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

/// Splits the struct into map components and scalar fields.
///
/// Zero maps is a state type when at least one scalar field remains.
/// A same-crate struct is a map component when its methods match the
/// map vocabulary by signature. A type that does not match falls through
/// to the shared type parser, which is the existing rejection.
fn split_state_fields(
    file: &syn::File,
    fields: &syn::punctuated::Punctuated<syn::Field, syn::token::Comma>,
    type_name: &str,
) -> Result<(Vec<MapComponent>, Vec<ScalarField>), FrontendError> {
    let mut maps = Vec::new();
    let mut scalars = Vec::new();
    for field in fields {
        let name = field
            .ident
            .as_ref()
            .map(ToString::to_string)
            .unwrap_or_default();
        if map_type_name(&field.ty).is_some() {
            let (key_ty, value_ty) = map_field_types(&field.ty, type_name, &name)?;
            maps.push(MapComponent::std(name, key_ty, value_ty));
            continue;
        }
        if let Some(component) = custom_component(file, &name, &field.ty) {
            maps.push(component);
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
    if maps.is_empty() && scalars.is_empty() {
        return Err(unsupported(no_fields_reason(type_name)));
    }
    Ok((maps, scalars))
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

fn map_field_types(
    ty: &Type,
    type_name: &str,
    field_name: &str,
) -> Result<(Ty, Ty), FrontendError> {
    let Type::Path(path) = ty else {
        return Err(unsupported(format!(
            "the map field `{field_name}` of `{type_name}` must be a HashMap or BTreeMap"
        )));
    };
    let Some(segment) = path.path.segments.last() else {
        return Err(unsupported("expected a map field type"));
    };
    if segment.ident != "HashMap" && segment.ident != "BTreeMap" {
        return Err(unsupported(format!(
            "the map field `{field_name}` of `{type_name}` must be a HashMap or BTreeMap"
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

/// Which map operation a method's signature is, independent of its name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VocabOp {
    /// `&mut self`, a key, and a value. Returns `()` or `Option` of the value.
    Insert,
    /// `&self` and a key. Returns `Option` of the value.
    Get,
    /// `&mut self` and a key. Returns `()` or `Option` of the value.
    Remove,
    /// `&self` with no arguments. Returns an integer.
    Len,
}

/// One method of a candidate custom collection.
#[derive(Debug, Clone)]
struct VocabMethod {
    name: String,
    kind: VocabOp,
    key: Option<Ty>,
    value: Option<Ty>,
}

/// The return shapes the map vocabulary cares about.
enum RetKind {
    Unit,
    Option(Ty),
    Int,
    Other,
}

/// A same-crate struct whose methods match the map vocabulary by signature.
///
/// The method's name is not consulted. A struct qualifies when at least
/// one insert and one get agree on a single key type and value type.
/// Anything else returns `None`, and the caller keeps the ordinary
/// "not a state field" rejection.
fn custom_component(file: &syn::File, field_name: &str, ty: &Type) -> Option<MapComponent> {
    let struct_name = plain_type_name(ty)?;
    let declared = file.items.iter().any(|item| {
        matches!(item, Item::Struct(strukt) if strukt.ident == struct_name && strukt.generics.params.is_empty())
    });
    if !declared {
        return None;
    }
    let shapes = collection_methods(file, &struct_name);
    let mut carriers: Vec<(Ty, Ty)> = Vec::new();
    for insert in shapes.iter().filter(|shape| shape.kind == VocabOp::Insert) {
        let (Some(key), Some(value)) = (&insert.key, &insert.value) else {
            continue;
        };
        let agreed = shapes.iter().any(|shape| {
            shape.kind == VocabOp::Get
                && shape
                    .key
                    .as_ref()
                    .is_some_and(|get_key| same_carrier(get_key, key))
                && shape
                    .value
                    .as_ref()
                    .is_some_and(|get_value| same_carrier(get_value, value))
        });
        if agreed
            && !carriers.iter().any(|(seen_key, seen_value)| {
                same_carrier(seen_key, key) && same_carrier(seen_value, value)
            })
        {
            carriers.push((key.clone(), value.clone()));
        }
    }
    let [(key_ty, value_ty)] = carriers.as_slice() else {
        return None;
    };
    let names = |kind: VocabOp| {
        shapes
            .iter()
            .filter(|shape| shape.kind == kind && vocab_matches(shape, key_ty, value_ty))
            .map(|shape| shape.name.clone())
            .collect::<Vec<_>>()
    };
    let len_names = names(VocabOp::Len);
    let (len_is_key_count, len_note) = len_feature(file, &struct_name, field_name, &len_names);
    Some(MapComponent {
        name: field_name.to_string(),
        key_ty: key_ty.clone(),
        value_ty: value_ty.clone(),
        model: MapModel::Abstract { len_is_key_count },
        len_note,
        insert: names(VocabOp::Insert),
        get: names(VocabOp::Get),
        remove: names(VocabOp::Remove),
        clear: Vec::new(),
        contains: Vec::new(),
        len: len_names,
        is_empty: Vec::new(),
    })
}

/// Whether a classified method uses the chosen key and value.
fn vocab_matches(shape: &VocabMethod, key: &Ty, value: &Ty) -> bool {
    match shape.kind {
        VocabOp::Insert | VocabOp::Get => {
            shape
                .key
                .as_ref()
                .is_some_and(|seen| same_carrier(seen, key))
                && shape
                    .value
                    .as_ref()
                    .is_some_and(|seen| same_carrier(seen, value))
        }
        VocabOp::Remove => {
            shape
                .key
                .as_ref()
                .is_some_and(|seen| same_carrier(seen, key))
                && shape
                    .value
                    .as_ref()
                    .is_none_or(|seen| same_carrier(seen, value))
        }
        VocabOp::Len => true,
    }
}

fn plain_type_name(ty: &Type) -> Option<String> {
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
    Some(segment.ident.to_string())
}

fn same_carrier(left: &Ty, right: &Ty) -> bool {
    match (left, right) {
        (Ty::Int { name: left, .. }, Ty::Int { name: right, .. }) => left == right,
        (Ty::Str | Ty::String, Ty::Str | Ty::String) => true,
        _ => false,
    }
}

fn is_map_carrier(ty: &Ty) -> bool {
    matches!(ty, Ty::Int { .. }) || is_string_ty(ty)
}

fn collection_methods(file: &syn::File, struct_name: &str) -> Vec<VocabMethod> {
    let mut methods = Vec::new();
    for item in &file.items {
        let Item::Impl(imp) = item else { continue };
        if imp.trait_.is_some() || !is_self_type(&imp.self_ty, struct_name) {
            continue;
        }
        for impl_item in &imp.items {
            let ImplItem::Fn(method) = impl_item else {
                continue;
            };
            if let Some(vocab) = classify_method(method) {
                methods.push(vocab);
            }
        }
    }
    methods
}

fn classify_method(method: &syn::ImplItemFn) -> Option<VocabMethod> {
    let mut mutable = false;
    let mut saw_receiver = false;
    let mut params = Vec::new();
    for input in &method.sig.inputs {
        match input {
            syn::FnArg::Receiver(receiver) => {
                receiver.reference.as_ref()?;
                saw_receiver = true;
                mutable = receiver.mutability.is_some();
            }
            syn::FnArg::Typed(typed) => {
                let Pat::Ident(ident) = typed.pat.as_ref() else {
                    return None;
                };
                let ty = parse_type(&typed.ty, &ident.ident.to_string(), &[], &[], &[]).ok()?;
                params.push(ty);
            }
        }
    }
    if !saw_receiver {
        return None;
    }
    let ret = classify_return(&method.sig.output);
    let name = method.sig.ident.to_string();
    let key = params.first().cloned();
    let value = params.get(1).cloned();
    if mutable
        && params.len() == 2
        && key.as_ref().is_some_and(is_map_carrier)
        && value.as_ref().is_some_and(is_map_carrier)
        && match &ret {
            RetKind::Unit => true,
            RetKind::Option(inner) => value
                .as_ref()
                .is_some_and(|value| same_carrier(inner, value)),
            RetKind::Int | RetKind::Other => false,
        }
    {
        return Some(VocabMethod {
            name,
            kind: VocabOp::Insert,
            key,
            value,
        });
    }
    if !mutable
        && params.len() == 1
        && key.as_ref().is_some_and(is_map_carrier)
        && let RetKind::Option(inner) = &ret
        && is_map_carrier(inner)
    {
        return Some(VocabMethod {
            name,
            kind: VocabOp::Get,
            key,
            value: Some(inner.clone()),
        });
    }
    if mutable && params.len() == 1 && key.as_ref().is_some_and(is_map_carrier) {
        let value = match &ret {
            RetKind::Unit => None,
            RetKind::Option(inner) if is_map_carrier(inner) => Some(inner.clone()),
            RetKind::Option(_) | RetKind::Int | RetKind::Other => return None,
        };
        return Some(VocabMethod {
            name,
            kind: VocabOp::Remove,
            key,
            value,
        });
    }
    if !mutable && params.is_empty() && matches!(ret, RetKind::Int) {
        return Some(VocabMethod {
            name,
            kind: VocabOp::Len,
            key: None,
            value: None,
        });
    }
    None
}

fn classify_return(output: &ReturnType) -> RetKind {
    let ReturnType::Type(_, ty) = output else {
        return RetKind::Unit;
    };
    if matches!(ty.as_ref(), Type::Tuple(tuple) if tuple.elems.is_empty()) {
        return RetKind::Unit;
    }
    if let Some(inner) = option_argument(ty) {
        return match parse_type(inner, "return", &[], &[], &[]) {
            Ok(parsed) => RetKind::Option(parsed),
            Err(_) => RetKind::Other,
        };
    }
    match parse_type(ty, "return", &[], &[], &[]) {
        Ok(Ty::Int { .. }) => RetKind::Int,
        Ok(Ty::Unit) => RetKind::Unit,
        _ => RetKind::Other,
    }
}

/// Whether every declared length is the key count of an inner standard map.
///
/// An empty list is not a match: there is no `len` to use, and no note.
/// A `Vec`'s length, or any body that is not `self.<map>.len()`, does not
/// match, and the note says so.
fn len_feature(
    file: &syn::File,
    struct_name: &str,
    field_name: &str,
    len_names: &[String],
) -> (bool, Option<String>) {
    if len_names.is_empty() {
        return (false, None);
    }
    let mut failures = Vec::new();
    for name in len_names {
        if len_reads_std_map(file, struct_name, name) {
            continue;
        }
        failures.push(len_mismatch_note(file, struct_name, field_name, name));
    }
    if failures.is_empty() {
        (true, None)
    } else {
        (false, Some(failures.join("; ")))
    }
}

fn len_reads_std_map(file: &syn::File, struct_name: &str, method_name: &str) -> bool {
    let Some(storage) = len_storage_field(file, struct_name, method_name) else {
        return false;
    };
    struct_field_ty(file, struct_name, &storage).is_some_and(|ty| map_type_name(ty).is_some())
}

fn len_mismatch_note(
    file: &syn::File,
    struct_name: &str,
    field_name: &str,
    method_name: &str,
) -> String {
    let storage = len_storage_field(file, struct_name, method_name);
    let counts_entries = storage.as_ref().is_some_and(|name| {
        struct_field_ty(file, struct_name, name).is_some_and(|ty| {
            let Type::Path(path) = ty else {
                return false;
            };
            path.path
                .segments
                .last()
                .is_some_and(|segment| segment.ident == "Vec")
        })
    });
    if counts_entries && let Some(storage) = storage {
        format!(
            "`{field_name}` is an abstract map; `{struct_name}::{method_name}` counts entries of `{storage}`, not distinct keys, so length is not a feature"
        )
    } else {
        format!(
            "`{field_name}` is an abstract map; `{struct_name}::{method_name}` was not read as the number of distinct keys, so length is not a feature"
        )
    }
}

fn len_storage_field(file: &syn::File, struct_name: &str, method_name: &str) -> Option<String> {
    let method = find_impl_method(file, struct_name, method_name)?;
    let expr = match method.block.stmts.as_slice() {
        [Stmt::Expr(expr, _)] => peel_return(expr),
        _ => return None,
    };
    let RustExpr::MethodCall(call) = strip_refs(expr) else {
        return None;
    };
    if call.method != "len" || !call.args.is_empty() {
        return None;
    }
    let RustExpr::Field(field) = strip_refs(&call.receiver) else {
        return None;
    };
    let base_is_self = matches!(
        field.base.as_ref(),
        RustExpr::Path(path) if path.path.is_ident("self")
    );
    if !base_is_self {
        return None;
    }
    let syn::Member::Named(name) = &field.member else {
        return None;
    };
    Some(name.to_string())
}

fn peel_return(expr: &RustExpr) -> &RustExpr {
    match strip_refs(expr) {
        RustExpr::Return(ret) => ret.expr.as_deref().map_or(expr, strip_refs),
        other => other,
    }
}

fn find_impl_method<'a>(
    file: &'a syn::File,
    struct_name: &str,
    method_name: &str,
) -> Option<&'a syn::ImplItemFn> {
    for item in &file.items {
        let Item::Impl(imp) = item else { continue };
        if imp.trait_.is_some() || !is_self_type(&imp.self_ty, struct_name) {
            continue;
        }
        for impl_item in &imp.items {
            let ImplItem::Fn(method) = impl_item else {
                continue;
            };
            if method.sig.ident == method_name {
                return Some(method);
            }
        }
    }
    None
}

fn struct_field_ty<'a>(
    file: &'a syn::File,
    struct_name: &str,
    field_name: &str,
) -> Option<&'a Type> {
    for item in &file.items {
        let Item::Struct(strukt) = item else { continue };
        if strukt.ident != struct_name {
            continue;
        }
        let syn::Fields::Named(named) = &strukt.fields else {
            return None;
        };
        for field in &named.named {
            if field
                .ident
                .as_ref()
                .is_some_and(|ident| ident == field_name)
            {
                return Some(&field.ty);
            }
        }
    }
    None
}

/// Reads a constructor when `method` builds `Self` with an empty map.
///
/// Returns `Ok(None)` when the function is not a constructor. A function
/// that does build `Self` but whose field initializers are not concrete
/// is an error: the trace would otherwise start from an unknown store.
fn parse_constructor(
    method: &syn::ImplItemFn,
    maps: &[MapComponent],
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
        maps: maps.to_vec(),
        scalars: scalars
            .iter()
            .map(|field| (field.name.clone(), field.ty.clone()))
            .collect(),
        returns: StateReturn::Unit,
    };
    let mut saw_maps = Vec::new();
    let mut inits = Vec::new();
    for assignment in &literal.fields {
        let syn::Member::Named(member) = &assignment.member else {
            return Err(unsupported("a state constructor initializes named fields"));
        };
        let name = member.to_string();
        if maps.iter().any(|component| component.name == name) {
            if !is_empty_map_init(&assignment.expr) {
                return Err(unsupported(format!(
                    "constructor `{}` of `{type_name}` must build an empty map with `new` or `default`",
                    method.sig.ident
                )));
            }
            saw_maps.push(name);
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
    for component in maps {
        if !saw_maps.iter().any(|name| name == &component.name) {
            return Err(unsupported(format!(
                "constructor `{}` of `{type_name}` must initialize the map field `{}`",
                method.sig.ident, component.name
            )));
        }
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
    maps: Vec<MapComponent>,
    scalars: Vec<(String, Ty)>,
    returns: StateReturn,
}

impl MethodCtx {
    fn component(&self, name: &str) -> Option<&MapComponent> {
        self.maps.iter().find(|component| component.name == name)
    }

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
    maps: &[MapComponent],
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
        maps: maps.to_vec(),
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
            if ctx.returns == StateReturn::Bool
                && let Some(cond) = bool_comparison(tail, ctx)
            {
                let branched = StateBody::If {
                    cond,
                    then_body: Box::new(const_bool_body(true)),
                    else_body: Box::new(const_bool_body(false)),
                };
                return Ok(if ops.is_empty() {
                    branched
                } else {
                    StateBody::Seq {
                        ops,
                        rest: Box::new(branched),
                    }
                });
            }
            let result = parse_state_result(tail, ctx)?;
            Ok(StateBody::Block { ops, result })
        }
    }
}

/// `true` or `false`, as a block a comparison return lowers into.
fn const_bool_body(value: bool) -> StateBody {
    StateBody::Block {
        ops: Vec::new(),
        result: StateResult::Const(Value::Bool(value)),
    }
}

/// A Boolean comparison used as the method's return value.
///
/// A bare field or a Boolean literal stays a [`StateResult`]. Only an
/// ordering or equality becomes a feature cut, which is how a Boolean
/// `&mut` target was already split.
fn bool_comparison(expr: &RustExpr, ctx: &MethodCtx) -> Option<StateCond> {
    let RustExpr::Binary(binary) = strip_refs(expr) else {
        return None;
    };
    if !matches!(
        binary.op,
        BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_)
    ) {
        return None;
    }
    parse_state_cond(expr, ctx).ok()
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

/// The map component named by `self.field`, when `field` is one.
fn component_of_receiver(expr: &RustExpr, ctx: &MethodCtx) -> Option<String> {
    let RustExpr::Field(field) = expr else {
        return None;
    };
    let is_self = matches!(field.base.as_ref(), RustExpr::Path(path)
        if path.path.segments.len() == 1
            && path.path.segments.iter().next().is_some_and(|segment| segment.ident == "self"));
    if !is_self {
        return None;
    }
    let syn::Member::Named(ident) = &field.member else {
        return None;
    };
    let name = ident.to_string();
    ctx.component(&name).is_some().then_some(name)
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
    let Some(field) = component_of_receiver(&call.receiver, ctx) else {
        return Ok(None);
    };
    let Some(component) = ctx.component(&field) else {
        return Ok(None);
    };
    let method = call.method.to_string();
    if component.insert.iter().any(|name| name == &method) {
        if call.args.len() != 2 {
            return Err(unsupported(format!(
                "map operation `{method}` is called with the wrong number of arguments"
            )));
        }
        let mut args = call.args.iter();
        let (Some(key), Some(value)) = (args.next(), args.next()) else {
            return Err(unsupported("map operation `insert` needs two arguments"));
        };
        return Ok(Some(MapOp::Insert {
            field,
            key: scalar_expr(key, ctx)?,
            value: scalar_expr(value, ctx)?,
        }));
    }
    if component.remove.iter().any(|name| name == &method) {
        if call.args.len() != 1 {
            return Err(unsupported(format!(
                "map operation `{method}` is called with the wrong number of arguments"
            )));
        }
        let Some(key) = call.args.iter().next() else {
            return Err(unsupported("map operation `remove` needs one argument"));
        };
        return Ok(Some(MapOp::Remove {
            field,
            key: scalar_expr(key, ctx)?,
        }));
    }
    if component.clear.iter().any(|name| name == &method) {
        if !call.args.is_empty() {
            return Err(unsupported(format!(
                "map operation `{method}` is called with the wrong number of arguments"
            )));
        }
        return Ok(Some(MapOp::Clear { field }));
    }
    Ok(None)
}

fn map_obs_call(expr: &RustExpr, ctx: &MethodCtx) -> Result<Option<MapObs>, FrontendError> {
    let RustExpr::MethodCall(call) = strip_refs(expr) else {
        return Ok(None);
    };
    let method = call.method.to_string();
    if (method == "copied" || method == "cloned") && call.args.is_empty() {
        if let Some(MapObs::Get { field, key }) = map_obs_call(&call.receiver, ctx)? {
            return Ok(Some(MapObs::Get { field, key }));
        }
        return Ok(None);
    }
    let Some(field) = component_of_receiver(&call.receiver, ctx) else {
        return Ok(None);
    };
    let Some(component) = ctx.component(&field) else {
        return Ok(None);
    };
    let first_arg = call.args.iter().next();
    if component.get.iter().any(|name| name == &method) && call.args.len() == 1 {
        let Some(key) = first_arg else {
            return Ok(None);
        };
        return Ok(Some(MapObs::Get {
            field,
            key: scalar_expr(key, ctx)?,
        }));
    }
    if component.contains.iter().any(|name| name == &method) && call.args.len() == 1 {
        let Some(key) = first_arg else {
            return Ok(None);
        };
        return Ok(Some(MapObs::Contains {
            field,
            key: scalar_expr(key, ctx)?,
        }));
    }
    if component.len.iter().any(|name| name == &method) && call.args.is_empty() {
        return Ok(Some(MapObs::Len { field }));
    }
    if component.is_empty.iter().any(|name| name == &method) && call.args.is_empty() {
        return Ok(Some(MapObs::IsEmpty { field }));
    }
    Ok(None)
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
                    MapObs::Contains { field, key } => StateCond::Contains { field, key },
                    MapObs::IsEmpty { field } => StateCond::ObsEq(
                        MapObs::IsEmpty { field },
                        ObsValue::Literal(Value::Bool(true)),
                    ),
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
                    let cond = if let MapObs::Len { field } = &obs
                        && let Some(literal) = const_int(value_side)
                    {
                        StateCond::ObsEq(
                            MapObs::Len {
                                field: field.clone(),
                            },
                            ObsValue::Literal(Value::Int(literal)),
                        )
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
            if let Some(MapObs::Len { field }) = map_obs_call(&binary.left, ctx)?
                && let Some(literal) = const_int(&binary.right)
            {
                return Ok(StateCond::LenCmp { field, op, literal });
            }
            if let Some(MapObs::Len { field }) = map_obs_call(&binary.right, ctx)?
                && let Some(literal) = const_int(&binary.left)
            {
                let flipped = match op {
                    CmpOp::Gt => CmpOp::Lt,
                    CmpOp::Ge => CmpOp::Le,
                    CmpOp::Lt => CmpOp::Gt,
                    CmpOp::Le => CmpOp::Ge,
                };
                return Ok(StateCond::LenCmp {
                    field,
                    op: flipped,
                    literal,
                });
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
    // A type ascription (`let s: Store<i64> = ...`) wraps the binding;
    // the constructor call itself names the type, so it is unwrapped.
    let pat = match &local.pat {
        Pat::Type(ascribed) => &ascribed.pat,
        pat => pat,
    };
    let Pat::Ident(ident) = pat else {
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
    let mut state = Store::from_components(&imp.maps);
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
/// something other than the map length still wins. With no declaration
/// and exactly one map, the call observes that map. Several maps have
/// no single length to answer with, so the call is not invented.
fn undeclared_map_query(
    name: &str,
    arg_exprs: &[&RustExpr],
    state: &Store,
    imp: &StateImpl,
) -> Option<Value> {
    if !arg_exprs.is_empty() || imp.methods.iter().any(|method| method.name == name) {
        return None;
    }
    if imp.maps.len() != 1 {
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
/// Each consulted map component contributes a presence and, when the
/// body reads a length that is the key count, an emptiness bit. A
/// component the branch does not consult is left out of `maps`, so
/// an unread map does not multiply the cells.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Features {
    scalars: Vec<FieldAtom>,
    maps: Vec<MapFeat>,
}

/// Presence and emptiness of one map component inside a cell.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct MapFeat {
    /// The component's field name.
    field: String,
    /// Whether the key is present, when this branch consults a key.
    presence: Option<Presence>,
    /// Whether the component is empty, when length is a feature here.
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
    /// Why a component's length is not a feature, when that happens.
    ///
    /// Empty when every declared length is the key count (or no length
    /// is declared). Omitted from JSON in that case.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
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

fn key_param(body: &StateBody, field: &str) -> Option<usize> {
    fn from_obs(obs: &MapObs, field: &str) -> Option<usize> {
        match obs {
            MapObs::Get { field: name, key } | MapObs::Contains { field: name, key }
                if name == field =>
            {
                expr_param(key)
            }
            MapObs::Get { .. }
            | MapObs::Contains { .. }
            | MapObs::Len { .. }
            | MapObs::IsEmpty { .. } => None,
        }
    }
    fn from_cond(cond: &StateCond, field: &str) -> Option<usize> {
        match cond {
            StateCond::Contains { field: name, key } if name == field => expr_param(key),
            StateCond::ObsEq(obs, _) => from_obs(obs, field),
            StateCond::Not(inner) => from_cond(inner, field),
            StateCond::And(left, right) | StateCond::Or(left, right) => {
                from_cond(left, field).or_else(|| from_cond(right, field))
            }
            StateCond::Contains { .. }
            | StateCond::Field { .. }
            | StateCond::FieldParam { .. }
            | StateCond::LenCmp { .. }
            | StateCond::Param(_)
            | StateCond::Lit(_) => None,
        }
    }
    match body {
        StateBody::Block { ops, result } => {
            for op in ops {
                if let Some(index) = op_key_index(op, field) {
                    return Some(index);
                }
            }
            match result {
                StateResult::Observation(obs) => from_obs(obs, field),
                _ => None,
            }
        }
        StateBody::Seq { ops, rest } => {
            for op in ops {
                if let Some(index) = op_key_index(op, field) {
                    return Some(index);
                }
            }
            key_param(rest, field)
        }
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => from_cond(cond, field)
            .or_else(|| key_param(then_body, field))
            .or_else(|| key_param(else_body, field)),
    }
}

fn op_key_index(op: &MapOp, field: &str) -> Option<usize> {
    match op {
        MapOp::Insert {
            field: name, key, ..
        }
        | MapOp::Remove { field: name, key }
            if name == field =>
        {
            expr_param(key)
        }
        MapOp::Insert { .. }
        | MapOp::Remove { .. }
        | MapOp::Clear { .. }
        | MapOp::SetField { .. } => None,
    }
}

fn value_param(body: &StateBody, field: &str) -> Option<usize> {
    fn walk(body: &StateBody, field: &str) -> Option<usize> {
        match body {
            StateBody::Block { ops, .. } | StateBody::Seq { ops, .. } => {
                for op in ops {
                    if let MapOp::Insert {
                        field: name, value, ..
                    } = op
                        && name == field
                        && let Some(index) = expr_param(value)
                    {
                        return Some(index);
                    }
                }
                match body {
                    StateBody::Seq { rest, .. } => walk(rest, field),
                    _ => None,
                }
            }
            StateBody::If {
                then_body,
                else_body,
                ..
            } => walk(then_body, field).or_else(|| walk(else_body, field)),
        }
    }
    walk(body, field)
}

/// Whether the stored value at the key can change the method's outcome.
///
/// True when an `insert`'s own return (the old value) flows out of the
/// body, or a condition compares the stored value against the value
/// parameter. A method that only branches on presence, like
/// `put_if_absent`, does not split the present cell by the stored value.
fn value_split(body: &StateBody, field: &str, value_index: usize) -> bool {
    fn cond_splits(cond: &StateCond, field: &str, value_index: usize) -> bool {
        match cond {
            StateCond::ObsEq(MapObs::Get { field: name, .. }, ObsValue::Param(index)) => {
                name == field && *index == value_index
            }
            StateCond::Not(inner) => cond_splits(inner, field, value_index),
            StateCond::And(left, right) | StateCond::Or(left, right) => {
                cond_splits(left, field, value_index) || cond_splits(right, field, value_index)
            }
            StateCond::Contains { .. }
            | StateCond::ObsEq(..)
            | StateCond::LenCmp { .. }
            | StateCond::Field { .. }
            | StateCond::FieldParam { .. }
            | StateCond::Param(_)
            | StateCond::Lit(_) => false,
        }
    }
    match body {
        StateBody::Block { ops, result } => {
            matches!(result, StateResult::OpResult)
                && ops.iter().any(|op| {
                    matches!(op, MapOp::Insert { field: name, value, .. }
                        if name == field && expr_param(value) == Some(value_index))
                })
        }
        StateBody::Seq { rest, .. } => value_split(rest, field, value_index),
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => {
            cond_splits(cond, field, value_index)
                || value_split(then_body, field, value_index)
                || value_split(else_body, field, value_index)
        }
    }
}

fn body_reads_len(body: &StateBody, field: &str) -> bool {
    fn obs_reads(obs: &MapObs, field: &str) -> bool {
        match obs {
            MapObs::Len { field: name } | MapObs::IsEmpty { field: name } => name == field,
            MapObs::Get { .. } | MapObs::Contains { .. } => false,
        }
    }
    fn cond_reads(cond: &StateCond, field: &str) -> bool {
        match cond {
            StateCond::ObsEq(obs, _) => obs_reads(obs, field),
            StateCond::LenCmp { field: name, .. } => name == field,
            StateCond::Not(inner) => cond_reads(inner, field),
            StateCond::And(left, right) | StateCond::Or(left, right) => {
                cond_reads(left, field) || cond_reads(right, field)
            }
            StateCond::Contains { .. }
            | StateCond::Field { .. }
            | StateCond::FieldParam { .. }
            | StateCond::Param(_)
            | StateCond::Lit(_) => false,
        }
    }
    match body {
        StateBody::Block { result, .. } => match result {
            StateResult::Observation(obs) => obs_reads(obs, field),
            StateResult::OpResult
            | StateResult::Const(_)
            | StateResult::Param(_)
            | StateResult::Arith(_)
            | StateResult::SomeArith(_)
            | StateResult::Field(_) => false,
        },
        StateBody::Seq { rest, .. } => body_reads_len(rest, field),
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => {
            cond_reads(cond, field)
                || body_reads_len(then_body, field)
                || body_reads_len(else_body, field)
        }
    }
}

fn features_of(imp: &StateImpl, body: &StateBody, sample: &Sample) -> Features {
    let env = BTreeMap::new();
    walk_features(imp, body, sample, Vec::new(), &BTreeMap::new(), &env)
}

fn cell_set(imp: &StateImpl, body: &StateBody) -> Result<BTreeSet<Features>, String> {
    let env = BTreeMap::new();
    cells_under(imp, body, Vec::new(), &BTreeMap::new(), &env)
}

fn walk_features(
    imp: &StateImpl,
    body: &StateBody,
    sample: &Sample,
    prefix: Vec<FieldAtom>,
    forced: &BTreeMap<String, usize>,
    env: &BTreeMap<String, ScalarExpr>,
) -> Features {
    match body {
        StateBody::Seq { ops, rest } => {
            let owned = extend_keys(forced, ops);
            let next = owned.as_ref().unwrap_or(forced);
            let env = extend_env(env, ops);
            walk_features(imp, rest, sample, prefix, next, &env)
        }
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => {
            let shifted = shift_cond(cond, env);
            if let Some((yes, no)) = scalar_split(imp, &shifted) {
                if eval_cond(&shifted, &sample.pre, &sample.args) {
                    let mut next = prefix;
                    next.push(yes);
                    walk_features(imp, then_body, sample, next, forced, env)
                } else {
                    let mut next = prefix;
                    next.push(no);
                    walk_features(imp, else_body, sample, next, forced, env)
                }
            } else {
                region_feature(imp, body, sample, prefix, forced)
            }
        }
        StateBody::Block { .. } => region_feature(imp, body, sample, prefix, forced),
    }
}

fn cells_under(
    imp: &StateImpl,
    body: &StateBody,
    prefix: Vec<FieldAtom>,
    forced: &BTreeMap<String, usize>,
    env: &BTreeMap<String, ScalarExpr>,
) -> Result<BTreeSet<Features>, String> {
    match body {
        StateBody::Seq { ops, rest } => {
            let owned = extend_keys(forced, ops);
            let next = owned.as_ref().unwrap_or(forced);
            let env = extend_env(env, ops);
            cells_under(imp, rest, prefix, next, &env)
        }
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => {
            let shifted = shift_cond(cond, env);
            if let Some((yes, no)) = scalar_split(imp, &shifted) {
                let mut then_prefix = prefix.clone();
                then_prefix.push(yes);
                let mut else_prefix = prefix;
                else_prefix.push(no);
                let mut cells = cells_under(imp, then_body, then_prefix, forced, env)?;
                cells.extend(cells_under(imp, else_body, else_prefix, forced, env)?);
                guard_cap(imp, cells)
            } else {
                region_cells(imp, body, &prefix, forced)
            }
        }
        StateBody::Block { .. } => region_cells(imp, body, &prefix, forced),
    }
}

/// Keys written by the operations that precede a region, per component.
///
/// The first operation that names a parameter wins, matching the single
/// map's "the setup insert's key is the cell's key".
fn ops_keys(ops: &[MapOp]) -> BTreeMap<String, usize> {
    let mut keys = BTreeMap::new();
    for op in ops {
        let (field, key) = match op {
            MapOp::Insert { field, key, .. } | MapOp::Remove { field, key } => (field, key),
            MapOp::Clear { .. } | MapOp::SetField { .. } => continue,
        };
        let Some(index) = expr_param(key) else {
            continue;
        };
        keys.entry(field.clone()).or_insert(index);
    }
    keys
}

fn extend_keys(forced: &BTreeMap<String, usize>, ops: &[MapOp]) -> Option<BTreeMap<String, usize>> {
    let extra = ops_keys(ops);
    if extra.is_empty() {
        return None;
    }
    let mut merged = forced.clone();
    for (field, index) in extra {
        merged.entry(field).or_insert(index);
    }
    Some(merged)
}

fn region_feature(
    imp: &StateImpl,
    body: &StateBody,
    sample: &Sample,
    mut prefix: Vec<FieldAtom>,
    forced: &BTreeMap<String, usize>,
) -> Features {
    let mut maps = Vec::new();
    for shape in component_shapes(imp, body, forced) {
        let presence = shape
            .key
            .map(|index| presence_of(sample, &shape.field, index, shape.value, shape.split));
        let len_zero = shape
            .len
            .then(|| component_is_empty(&sample.pre, &shape.field));
        maps.push(MapFeat {
            field: shape.field,
            presence,
            len_zero,
        });
    }
    for name in distinguished_bools(imp, body, &prefix) {
        let Some(Value::Bool(value)) = sample.pre.scalars.get(&name) else {
            continue;
        };
        prefix.push(literal_atom(name, FieldOp::Eq, Value::Bool(*value)));
    }
    finish_features(Features {
        scalars: prefix,
        maps,
    })
}

fn region_cells(
    imp: &StateImpl,
    body: &StateBody,
    prefix: &[FieldAtom],
    forced: &BTreeMap<String, usize>,
) -> Result<BTreeSet<Features>, String> {
    let shapes = component_shapes(imp, body, forced);
    let axes: Vec<Vec<MapFeat>> = shapes.iter().map(feat_axis).collect();
    let extras = bool_rows(&distinguished_bools(imp, body, prefix));
    if shapes.len() > 1 {
        let mut count = 1usize;
        for axis in &axes {
            count = within_cap(count, axis.len()).ok_or_else(cap_reason)?;
        }
        within_cap(count, extras.len()).ok_or_else(cap_reason)?;
    }
    let mut cells = BTreeSet::new();
    for maps in map_rows(&axes) {
        for extra in &extras {
            let mut scalars = prefix.to_vec();
            scalars.extend(extra.iter().cloned());
            cells.insert(finish_features(Features {
                scalars,
                maps: maps.clone(),
            }));
        }
    }
    guard_cap(imp, cells)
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

/// One map component's contribution to a region.
struct CompShape {
    field: String,
    key: Option<usize>,
    value: Option<usize>,
    split: bool,
    len: bool,
}

/// Components this region consults. An unread map is omitted, so it does
/// not multiply the cells. Length is a feature only when it is the key count.
fn component_shapes(
    imp: &StateImpl,
    body: &StateBody,
    forced: &BTreeMap<String, usize>,
) -> Vec<CompShape> {
    let mut shapes = Vec::new();
    for component in &imp.maps {
        let key = forced
            .get(&component.name)
            .copied()
            .or_else(|| key_param(body, &component.name));
        let value = value_param(body, &component.name);
        let split = value.is_some_and(|index| value_split(body, &component.name, index));
        let len = body_reads_len(body, &component.name) && component.len_is_feature();
        if key.is_none() && !len {
            continue;
        }
        shapes.push(CompShape {
            field: component.name.clone(),
            key,
            value,
            split,
            len,
        });
    }
    shapes
}

fn feat_axis(shape: &CompShape) -> Vec<MapFeat> {
    let presences: Vec<Option<Presence>> = match (shape.key.is_some(), shape.split) {
        (false, _) => vec![None],
        (true, true) => vec![
            Some(Presence::Absent),
            Some(Presence::PresentSame),
            Some(Presence::PresentDifferent),
        ],
        (true, false) => vec![Some(Presence::Absent), Some(Presence::Present)],
    };
    let lens: Vec<Option<bool>> = if shape.len {
        vec![Some(true), Some(false)]
    } else {
        vec![None]
    };
    let mut feats = Vec::new();
    for presence in presences {
        for len_zero in &lens {
            feats.push(MapFeat {
                field: shape.field.clone(),
                presence,
                len_zero: *len_zero,
            });
        }
    }
    feats
}

fn map_rows(axes: &[Vec<MapFeat>]) -> Vec<Vec<MapFeat>> {
    let mut rows = vec![Vec::new()];
    for axis in axes {
        let mut next = Vec::new();
        for row in &rows {
            for feat in axis {
                let mut extended = row.clone();
                extended.push(feat.clone());
                next.push(extended);
            }
        }
        rows = next;
    }
    rows
}

fn cap_reason() -> String {
    format!("the cell product exceeds {STATE_CELL_CAP}, so the cells were not built")
}

fn within_cap(count: usize, factor: usize) -> Option<usize> {
    count
        .checked_mul(factor)
        .filter(|count| *count <= STATE_CELL_CAP)
}

fn guard_cap(imp: &StateImpl, cells: BTreeSet<Features>) -> Result<BTreeSet<Features>, String> {
    if imp.maps.len() > 1 && cells.len() > STATE_CELL_CAP {
        Err(cap_reason())
    } else {
        Ok(cells)
    }
}

fn presence_of(
    sample: &Sample,
    field: &str,
    key_index: usize,
    value_index: Option<usize>,
    split: bool,
) -> Presence {
    let key = sample.args.get(key_index).and_then(map_slot);
    let stored = key
        .as_ref()
        .and_then(|key| stored_value(&sample.pre, field, key));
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

fn stored_value<'a>(store: &'a Store, field: &str, key: &Value) -> Option<&'a Value> {
    if let Some(slot) = store.maps.get(field) {
        return slot.entries.get(key);
    }
    if store.maps.is_empty() {
        store.entries.get(key)
    } else {
        None
    }
}

fn component_is_empty(store: &Store, field: &str) -> bool {
    if let Some(slot) = store.maps.get(field) {
        slot.entries.is_empty()
    } else {
        store.entries.is_empty()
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
    features.maps.sort();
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
        StateCond::Contains { .. }
        | StateCond::ObsEq(..)
        | StateCond::LenCmp { .. }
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
    let qualify = features.maps.len() > 1;
    for feat in &features.maps {
        parts.extend(describe_map(feat, qualify));
    }
    if parts.is_empty() {
        "any state".to_string()
    } else {
        parts.join(", ")
    }
}

fn describe_map(feat: &MapFeat, qualify: bool) -> Vec<String> {
    let mut parts = Vec::new();
    match feat.presence {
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
    match feat.len_zero {
        Some(true) => parts.push("store empty".to_string()),
        Some(false) => parts.push("store non-empty".to_string()),
        None => {}
    }
    if qualify {
        for part in &mut parts {
            *part = format!("`{}`: {part}", feat.field);
        }
    }
    parts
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

/// How a group of samples with different raw returns is judged.
enum ReturnVerdict {
    /// Every asserted return matches the pre-state shape.
    Explained,
    /// The return is not a shape. Distinguish these pre-state fields.
    Refine(BTreeSet<String>),
    /// Compare the raw returns, as before.
    Raw,
}

/// Runs the state checks for the target method over the read traces.
#[must_use]
fn consistency_check(
    imp: &StateImpl,
    method: &StateMethod,
    set: &TraceSet,
    sample_features: &[Features],
) -> StateCheck {
    // A1: same features and arguments. A return that is a shape of the
    // pre-state is consistent when each sample matches that shape, so
    // different numbers from different pre-states are not a contradiction.
    // A return whose shape cannot be read is distinguished by the
    // concrete pre-state of the fields it depends on.
    let mut groups: BTreeMap<(Features, Vec<Value>), Vec<&Sample>> = BTreeMap::new();
    for (sample, features) in set.samples.iter().zip(sample_features.iter()) {
        groups
            .entry((features.clone(), sample.args.clone()))
            .or_default()
            .push(sample);
    }
    let mut a1_lines = Vec::new();
    for ((features, args), group) in &groups {
        if returns_conflict(method, group) {
            let returns: BTreeSet<&Value> = group
                .iter()
                .filter_map(|sample| sample.asserted.as_ref())
                .collect();
            a1_lines.push(format!(
                "samples with {} and arguments ({}) assert different returns: {}",
                describe_cell(features),
                render_args(args),
                returns
                    .iter()
                    .map(|value| value.render())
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
            if expected.len() > 1 && !post_matches_shape(imp, method, group, *obs_method, obs_args)
            {
                let obs_name = imp
                    .methods
                    .get(*obs_method)
                    .map_or("?", |observed| observed.name.as_str());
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

fn returns_conflict(method: &StateMethod, group: &[&Sample]) -> bool {
    let returns: BTreeSet<&Value> = group
        .iter()
        .filter_map(|sample| sample.asserted.as_ref())
        .collect();
    if returns.len() <= 1 {
        return false;
    }
    match return_verdict(method, group) {
        ReturnVerdict::Explained => false,
        ReturnVerdict::Refine(fields) => refined_returns_conflict(group, &fields),
        ReturnVerdict::Raw => true,
    }
}

fn return_verdict(method: &StateMethod, group: &[&Sample]) -> ReturnVerdict {
    let asserted: Vec<&Sample> = group
        .iter()
        .copied()
        .filter(|sample| sample.asserted.is_some())
        .collect();
    if asserted.is_empty() {
        return ReturnVerdict::Raw;
    }
    let mut unread = false;
    let mut matched = true;
    for sample in &asserted {
        let Some(expected) = sample.asserted.as_ref() else {
            continue;
        };
        match shape_along(&method.body, &sample.pre, &sample.args) {
            Some(shape) => {
                let agrees =
                    eval_scalar(&shape, &sample.pre, &sample.args).ok().as_ref() == Some(expected);
                matched &= agrees;
            }
            None => unread = true,
        }
    }
    if !unread && matched {
        return ReturnVerdict::Explained;
    }
    if unread && matched {
        // Every readable sample matches, and the unreadable ones are
        // separated by the fields their return depends on.
        if let Some(fields) = scalar_result_fields(&method.body)
            && !fields.is_empty()
        {
            return ReturnVerdict::Refine(fields);
        }
    }
    if unread
        && let Some(fields) = scalar_result_fields(&method.body)
        && !fields.is_empty()
        && asserted
            .iter()
            .all(|sample| shape_along(&method.body, &sample.pre, &sample.args).is_none())
    {
        return ReturnVerdict::Refine(fields);
    }
    ReturnVerdict::Raw
}

fn refined_returns_conflict(group: &[&Sample], fields: &BTreeSet<String>) -> bool {
    let mut buckets: BTreeMap<Vec<(String, Option<Value>)>, BTreeSet<&Value>> = BTreeMap::new();
    for sample in group {
        let Some(asserted) = sample.asserted.as_ref() else {
            continue;
        };
        let key = field_key(&sample.pre, fields);
        buckets.entry(key).or_default().insert(asserted);
    }
    buckets.values().any(|values| values.len() > 1)
}

fn field_key(store: &Store, fields: &BTreeSet<String>) -> Vec<(String, Option<Value>)> {
    fields
        .iter()
        .map(|name| (name.clone(), store.scalars.get(name).cloned()))
        .collect()
}

/// Whether differing post-observations are each the observer's shape
/// evaluated on the state the target left.
fn post_matches_shape(
    imp: &StateImpl,
    target: &StateMethod,
    group: &[&Sample],
    obs_index: usize,
    obs_args: &[Value],
) -> bool {
    let Some(observed) = imp.methods.get(obs_index) else {
        return false;
    };
    let relevant: Vec<&Sample> = group
        .iter()
        .copied()
        .filter(|sample| {
            sample
                .post
                .iter()
                .any(|obs| obs.method == obs_index && obs.args == obs_args)
        })
        .collect();
    if relevant.is_empty() {
        return true;
    }
    relevant.iter().all(|sample| {
        let Some(expected) = sample
            .post
            .iter()
            .find(|obs| obs.method == obs_index && obs.args == obs_args)
            .map(|obs| &obs.expected)
        else {
            return false;
        };
        let mut post = sample.pre.clone();
        if simulate(&target.body, &mut post, &sample.args).is_err() {
            return false;
        }
        let Some(shape) = shape_along(&observed.body, &post, obs_args) else {
            return false;
        };
        eval_scalar(&shape, &post, obs_args).ok().as_ref() == Some(expected)
    })
}

/// The return expression in terms of the state `shape_along` is given.
///
/// Field names in the result refer to that state, before this body's
/// own updates. `None` when the return is not a scalar shape (a map
/// operation, an observation, or a value this vocabulary does not write
/// as arithmetic over fields and arguments).
fn shape_along(body: &StateBody, state: &Store, args: &[Value]) -> Option<ScalarExpr> {
    shape_under(body, state, args, &BTreeMap::new())
}

fn shape_under(
    body: &StateBody,
    state: &Store,
    args: &[Value],
    env: &BTreeMap<String, ScalarExpr>,
) -> Option<ScalarExpr> {
    match body {
        StateBody::Block { ops, result } => {
            let env = extend_env(env, ops);
            shape_of_result(result, &env, args)
        }
        StateBody::Seq { ops, rest } => {
            let env = extend_env(env, ops);
            let mut concrete = state.clone();
            for op in ops {
                apply_op(op, &mut concrete, args).ok()?;
            }
            shape_under(rest, &concrete, args, &env)
        }
        StateBody::If {
            cond,
            then_body,
            else_body,
        } => {
            let branch = if eval_cond(cond, state, args) {
                then_body
            } else {
                else_body
            };
            shape_under(branch, state, args, env)
        }
    }
}

fn shape_of_result(
    result: &StateResult,
    env: &BTreeMap<String, ScalarExpr>,
    args: &[Value],
) -> Option<ScalarExpr> {
    match result {
        StateResult::Const(value) => const_shape(value),
        StateResult::Param(index) => param_shape(*index, args),
        StateResult::Arith(arith) => Some(ScalarExpr::Int(arith.clone())),
        StateResult::Field(name) => Some(
            env.get(name)
                .cloned()
                .unwrap_or_else(|| ScalarExpr::Field(name.clone())),
        ),
        StateResult::OpResult | StateResult::SomeArith(_) | StateResult::Observation(_) => None,
    }
}

fn const_shape(value: &Value) -> Option<ScalarExpr> {
    match value {
        Value::Int(number) => Some(ScalarExpr::Int(Arith::Lit(*number))),
        Value::Bool(flag) => Some(ScalarExpr::Bool(*flag)),
        Value::Char(ch) => Some(ScalarExpr::Char(*ch)),
        Value::Str(text) => Some(ScalarExpr::StrLit(text.clone())),
        Value::Option(_)
        | Value::Variant(_)
        | Value::WithPayload { .. }
        | Value::Slice(_)
        | Value::OptionInt(_)
        | Value::Ok(_)
        | Value::Err(_)
        | Value::Unit
        | Value::Float(_)
        | Value::Fin(_)
        | Value::NestInt(_)
        | Value::Record { .. }
        | Value::Panic => None,
    }
}

fn param_shape(index: usize, args: &[Value]) -> Option<ScalarExpr> {
    match args.get(index) {
        Some(Value::Str(_)) => Some(ScalarExpr::StrParam(index)),
        Some(Value::Int(_)) | None => Some(ScalarExpr::Int(Arith::Param(index))),
        Some(_) => None,
    }
}

/// Scalar fields a return depends on, when every branch returns a scalar.
///
/// `None` when a branch returns a map operation or an observation, so
/// those samples keep the raw comparison.
fn scalar_result_fields(body: &StateBody) -> Option<BTreeSet<String>> {
    let mut fields = BTreeSet::new();
    let mut saw_scalar = false;
    let mut saw_opaque = false;
    collect_result_fields(body, &mut fields, &mut saw_scalar, &mut saw_opaque);
    if saw_opaque || !saw_scalar {
        None
    } else {
        Some(fields)
    }
}

fn collect_result_fields(
    body: &StateBody,
    fields: &mut BTreeSet<String>,
    saw_scalar: &mut bool,
    saw_opaque: &mut bool,
) {
    match body {
        StateBody::Block { ops, result } => match result {
            StateResult::OpResult | StateResult::Observation(_) | StateResult::SomeArith(_) => {
                *saw_opaque = true;
            }
            StateResult::Const(_) | StateResult::Param(_) | StateResult::Arith(_) => {
                *saw_scalar = true;
            }
            StateResult::Field(name) => {
                *saw_scalar = true;
                fields.insert(name.clone());
                if let Some(value) = ops.iter().rev().find_map(|op| match op {
                    MapOp::SetField {
                        name: written,
                        value,
                    } if written == name => Some(value),
                    MapOp::Insert { .. }
                    | MapOp::Remove { .. }
                    | MapOp::Clear { .. }
                    | MapOp::SetField { .. } => None,
                }) {
                    push_expr_fields(value, fields);
                }
            }
        },
        StateBody::Seq { ops, rest } => {
            let before = fields.len();
            collect_result_fields(rest, fields, saw_scalar, saw_opaque);
            if fields.len() > before {
                for op in ops {
                    if let MapOp::SetField { name, value } = op
                        && fields.contains(name)
                    {
                        push_expr_fields(value, fields);
                    }
                }
            }
        }
        StateBody::If {
            then_body,
            else_body,
            ..
        } => {
            collect_result_fields(then_body, fields, saw_scalar, saw_opaque);
            collect_result_fields(else_body, fields, saw_scalar, saw_opaque);
        }
    }
}

fn push_expr_fields(expr: &ScalarExpr, fields: &mut BTreeSet<String>) {
    match expr {
        ScalarExpr::Field(name) => {
            fields.insert(name.clone());
        }
        ScalarExpr::Neg(inner) | ScalarExpr::Not(inner) => push_expr_fields(inner, fields),
        ScalarExpr::Calc(_, left, right) => {
            push_expr_fields(left, fields);
            push_expr_fields(right, fields);
        }
        ScalarExpr::Int(_)
        | ScalarExpr::StrLit(_)
        | ScalarExpr::StrParam(_)
        | ScalarExpr::Bool(_)
        | ScalarExpr::Char(_) => {}
    }
}

/// Substitutes scalar updates so a later read sees the written expression.
fn extend_env(env: &BTreeMap<String, ScalarExpr>, ops: &[MapOp]) -> BTreeMap<String, ScalarExpr> {
    let mut env = env.clone();
    for op in ops {
        let MapOp::SetField { name, value } = op else {
            continue;
        };
        let written = subst_scalar(value, &env);
        env.insert(name.clone(), written);
    }
    env
}

fn subst_scalar(expr: &ScalarExpr, env: &BTreeMap<String, ScalarExpr>) -> ScalarExpr {
    match expr {
        ScalarExpr::Field(name) => env
            .get(name)
            .cloned()
            .unwrap_or_else(|| ScalarExpr::Field(name.clone())),
        ScalarExpr::Neg(inner) => ScalarExpr::Neg(Box::new(subst_scalar(inner, env))),
        ScalarExpr::Not(inner) => ScalarExpr::Not(Box::new(subst_scalar(inner, env))),
        ScalarExpr::Calc(op, left, right) => ScalarExpr::Calc(
            *op,
            Box::new(subst_scalar(left, env)),
            Box::new(subst_scalar(right, env)),
        ),
        ScalarExpr::Int(_)
        | ScalarExpr::StrLit(_)
        | ScalarExpr::StrParam(_)
        | ScalarExpr::Bool(_)
        | ScalarExpr::Char(_) => expr.clone(),
    }
}

/// Rewrites a condition through the scalar updates that precede it.
///
/// The condition in the body is about the state after those updates.
/// Feature cells are about the pre-state, so `count += 1; count >= 10`
/// becomes `count >= 9`. An update that is not `field ± literal` is
/// left as written.
fn shift_cond(cond: &StateCond, env: &BTreeMap<String, ScalarExpr>) -> StateCond {
    match cond {
        StateCond::Field { name, op, literal } => {
            shift_field_cond(name, *op, literal, env).unwrap_or_else(|| cond.clone())
        }
        StateCond::Not(inner) => StateCond::Not(Box::new(shift_cond(inner, env))),
        StateCond::And(left, right) => StateCond::And(
            Box::new(shift_cond(left, env)),
            Box::new(shift_cond(right, env)),
        ),
        StateCond::Or(left, right) => StateCond::Or(
            Box::new(shift_cond(left, env)),
            Box::new(shift_cond(right, env)),
        ),
        StateCond::Contains { .. }
        | StateCond::ObsEq(..)
        | StateCond::LenCmp { .. }
        | StateCond::FieldParam { .. }
        | StateCond::Param(_)
        | StateCond::Lit(_) => cond.clone(),
    }
}

fn shift_field_cond(
    name: &str,
    op: FieldOp,
    literal: &Value,
    env: &BTreeMap<String, ScalarExpr>,
) -> Option<StateCond> {
    let expr = env
        .get(name)
        .cloned()
        .unwrap_or_else(|| ScalarExpr::Field(name.to_string()));
    let Value::Int(bound) = literal else {
        let ScalarExpr::Field(field) = expr else {
            return None;
        };
        return Some(StateCond::Field {
            name: field,
            op,
            literal: literal.clone(),
        });
    };
    let (field, offset) = field_offset(&expr)?;
    let shifted = bound.checked_sub(offset)?;
    Some(StateCond::Field {
        name: field,
        op,
        literal: Value::Int(shifted),
    })
}

/// `field + offset`, where `offset` is a sum of integer literals.
///
/// Addition and subtraction of a literal are strictly monotone, so a
/// comparison against a literal slides by the same offset.
fn field_offset(expr: &ScalarExpr) -> Option<(String, i128)> {
    match expr {
        ScalarExpr::Field(name) => Some((name.clone(), 0)),
        ScalarExpr::Calc(ArithOp::Add, left, right) => {
            let (field, offset, other) = match (field_offset(left), field_offset(right)) {
                (Some((field, offset)), None) => (field, offset, right.as_ref()),
                (None, Some((field, offset))) => (field, offset, left.as_ref()),
                _ => return None,
            };
            let ScalarExpr::Int(Arith::Lit(literal)) = other else {
                return None;
            };
            Some((field, offset.checked_add(*literal)?))
        }
        ScalarExpr::Calc(ArithOp::Sub, left, right) => {
            let (field, offset) = field_offset(left)?;
            let ScalarExpr::Int(Arith::Lit(literal)) = right.as_ref() else {
                return None;
            };
            Some((field, offset.checked_sub(*literal)?))
        }
        ScalarExpr::Int(_)
        | ScalarExpr::StrLit(_)
        | ScalarExpr::StrParam(_)
        | ScalarExpr::Bool(_)
        | ScalarExpr::Char(_)
        | ScalarExpr::Calc(_, _, _)
        | ScalarExpr::Neg(_)
        | ScalarExpr::Not(_) => None,
    }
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
    let notes = component_notes(imp);
    if let Some(reason) = abstraction_gap(imp, &method.body) {
        return undecided(imp, method, set, &reason, notes);
    }
    let cells = match cell_set(imp, &method.body) {
        Ok(cells) => cells,
        Err(reason) => return undecided(imp, method, set, &reason, notes),
    };
    let sample_features: Vec<Features> = set
        .samples
        .iter()
        .map(|sample| features_of(imp, &method.body, sample))
        .collect();

    let consistency = consistency_check(imp, method, set, &sample_features);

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
        notes,
    }
}

fn component_notes(imp: &StateImpl) -> Vec<String> {
    imp.maps
        .iter()
        .filter_map(|component| component.len_note.clone())
        .collect()
}

/// A distinction the component product cannot draw.
///
/// A key that is another field, or a length that is not the abstract
/// map's key count, is not given a cell. The diagnosis says so instead
/// of claiming the coarser cells are exhaustive.
fn abstraction_gap(imp: &StateImpl, body: &StateBody) -> Option<String> {
    if let Some(reason) = field_key_gap(body) {
        return Some(reason);
    }
    for component in &imp.maps {
        if body_reads_len(body, &component.name) && !component.len_is_feature() {
            return Some(component.len_note.clone().unwrap_or_else(|| {
                format!(
                    "`{}` length is not the number of distinct keys, so length is not a feature",
                    component.name
                )
            }));
        }
    }
    None
}

fn field_key_gap(body: &StateBody) -> Option<String> {
    fn key_gap(field: &str, key: &ScalarExpr) -> Option<String> {
        mentions_field(key).map(|scalar| {
            format!(
                "the key of `{field}` depends on field `{scalar}`, which the component features do not distinguish"
            )
        })
    }
    fn obs_gap(obs: &MapObs) -> Option<String> {
        match obs {
            MapObs::Get { field, key } | MapObs::Contains { field, key } => key_gap(field, key),
            MapObs::Len { .. } | MapObs::IsEmpty { .. } => None,
        }
    }
    fn cond_gap(cond: &StateCond) -> Option<String> {
        match cond {
            StateCond::Contains { field, key } => key_gap(field, key),
            StateCond::ObsEq(obs, _) => obs_gap(obs),
            StateCond::Not(inner) => cond_gap(inner),
            StateCond::And(left, right) | StateCond::Or(left, right) => {
                cond_gap(left).or_else(|| cond_gap(right))
            }
            StateCond::LenCmp { .. }
            | StateCond::Field { .. }
            | StateCond::FieldParam { .. }
            | StateCond::Param(_)
            | StateCond::Lit(_) => None,
        }
    }
    fn op_gap(op: &MapOp) -> Option<String> {
        match op {
            MapOp::Insert { field, key, .. } | MapOp::Remove { field, key } => key_gap(field, key),
            MapOp::Clear { .. } | MapOp::SetField { .. } => None,
        }
    }
    fn walk(body: &StateBody) -> Option<String> {
        match body {
            StateBody::Block { ops, result } => {
                for op in ops {
                    if let Some(reason) = op_gap(op) {
                        return Some(reason);
                    }
                }
                match result {
                    StateResult::Observation(obs) => obs_gap(obs),
                    StateResult::OpResult
                    | StateResult::Const(_)
                    | StateResult::Param(_)
                    | StateResult::Arith(_)
                    | StateResult::SomeArith(_)
                    | StateResult::Field(_) => None,
                }
            }
            StateBody::Seq { ops, rest } => {
                for op in ops {
                    if let Some(reason) = op_gap(op) {
                        return Some(reason);
                    }
                }
                walk(rest)
            }
            StateBody::If {
                cond,
                then_body,
                else_body,
            } => cond_gap(cond)
                .or_else(|| walk(then_body))
                .or_else(|| walk(else_body)),
        }
    }
    walk(body)
}

fn mentions_field(expr: &ScalarExpr) -> Option<&str> {
    match expr {
        ScalarExpr::Field(name) => Some(name.as_str()),
        ScalarExpr::Neg(inner) | ScalarExpr::Not(inner) => mentions_field(inner),
        ScalarExpr::Calc(_, left, right) => mentions_field(left).or_else(|| mentions_field(right)),
        ScalarExpr::Int(_)
        | ScalarExpr::StrLit(_)
        | ScalarExpr::StrParam(_)
        | ScalarExpr::Bool(_)
        | ScalarExpr::Char(_) => None,
    }
}

fn undecided(
    imp: &StateImpl,
    method: &StateMethod,
    set: &TraceSet,
    reason: &str,
    notes: Vec<String>,
) -> StateAnalysis {
    StateAnalysis {
        target: format!("{}::{}", imp.type_name, method.name),
        cells: 0,
        samples: set.samples.len(),
        traces: set.traces,
        skipped_traces: set.skipped.len(),
        consistency: StateCheck::unknown(reason),
        anchored_feasibility: StateCheck::unknown(reason),
        partition_determination: StateCheck::unknown(reason),
        implementation_conformance: StateCheck::unknown(reason),
        truncated_loops: set.truncated_loops.clone(),
        notes,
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
    let qualify = cell.maps.len() > 1;
    let mut parts = Vec::new();
    for feat in &cell.maps {
        let Some(sentence) = one_key_setup(feat, set) else {
            continue;
        };
        if qualify {
            parts.push(format!("for `{}`, {sentence}", feat.field));
        } else {
            parts.push(sentence);
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("; "))
    }
}

fn one_key_setup(feat: &MapFeat, set: &TraceSet) -> Option<String> {
    let value_rep = set
        .samples
        .iter()
        .find_map(|sample| sample.args.get(1).cloned())
        .unwrap_or(Value::Int(10));
    match feat.presence {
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
        Some(Presence::Absent) if feat.len_zero == Some(false) => {
            Some("use a store with at least one other entry, without the key".to_string())
        }
        Some(Presence::Absent) => {
            Some("use a store without the key (for example a fresh store)".to_string())
        }
        None if feat.len_zero == Some(false) => Some("use a non-empty store".to_string()),
        None if feat.len_zero == Some(true) => Some("use an empty store".to_string()),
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
    let scalar_only = cell.maps.is_empty();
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
///
/// Another method is preferred, so an existing `incr` × 10 proposal
/// stays. The target itself is the repeater only when nothing else
/// reaches the cell.
fn repeated_setup(imp: &StateImpl, target: &StateMethod, atoms: &[FieldAtom]) -> Option<String> {
    if atoms.is_empty() || atoms.iter().any(|atom| atom.param.is_some()) {
        return None;
    }
    let (spec, candidate, times) = search_repeater(imp, target, atoms, false)
        .or_else(|| search_repeater(imp, target, atoms, true))?;
    Some(format!(
        "construct `{}::{}()`, then call `{}()` × {times} so that {}",
        imp.type_name,
        spec.name,
        candidate.name,
        describe_atoms(atoms)
    ))
}

/// Shortest repetition that lands in `atoms`.
///
/// `include_target` selects only the method under diagnosis. Otherwise
/// that method is skipped.
fn search_repeater<'a>(
    imp: &'a StateImpl,
    target: &StateMethod,
    atoms: &[FieldAtom],
    include_target: bool,
) -> Option<(&'a CtorSpec, &'a StateMethod, usize)> {
    let mut best: Option<(&CtorSpec, &StateMethod, usize)> = None;
    for spec in &imp.ctor_specs {
        if !spec.params.is_empty() {
            continue;
        }
        let Some(start) = store_from_spec(imp, spec) else {
            continue;
        };
        for candidate in &imp.methods {
            if (candidate.name == target.name) != include_target {
                continue;
            }
            if !candidate.params.is_empty()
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
    best
}

fn store_from_spec(imp: &StateImpl, spec: &CtorSpec) -> Option<Store> {
    let mut state = Store::from_components(&imp.maps);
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
    for note in &analysis.notes {
        let _ = writeln!(out, "Note: {note}");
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
