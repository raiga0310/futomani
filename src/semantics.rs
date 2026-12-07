//! Evaluates the IR and enumerates input domains in a fixed order.

use crate::ir::{
    Arith, ArithOp, Expr, PayloadSide, RemKind, TagKind, Ty, Value, ValueExpr, enum_field_value,
};
use crate::slice::{self, is_sorted};

/// Evaluate an expression whose variable indices are valid for the supplied inputs.
///
/// # Panics
///
/// Panics if an evaluated variable index is outside the supplied inputs,
/// if a variable used as a Boolean holds a non-Boolean value, or if a
/// slice projection is evaluated on a value that is not a slice.
#[must_use]
pub fn eval(expr: &Expr, inputs: &[Value]) -> bool {
    match expr {
        Expr::Lit(value) => *value,
        Expr::Var(index) => {
            let Some(value) = inputs.get(*index) else {
                panic!(
                    "variable index {index} must be below input count {}",
                    inputs.len()
                );
            };
            let Value::Bool(value) = value else {
                panic!("variable index {index} must hold a Boolean value");
            };
            *value
        }
        Expr::Is(index, expected) => {
            let Some(value) = inputs.get(*index) else {
                panic!(
                    "variable index {index} must be below input count {}",
                    inputs.len()
                );
            };
            expected.covers(value)
        }
        Expr::Cmp(index, op, expected) => {
            let Some(value) = inputs.get(*index) else {
                panic!(
                    "variable index {index} must be below input count {}",
                    inputs.len()
                );
            };
            let Some(value) = integer_or_char(value) else {
                panic!("variable index {index} must hold an integer or char value");
            };
            op.apply(value, *expected)
        }
        Expr::Rel(left, op, right) => {
            let left_value = integer_input(inputs, *left);
            let right_value = integer_input(inputs, *right);
            op.apply(left_value, right_value)
        }
        Expr::Rem {
            param,
            modulus,
            residue,
            kind,
        } => {
            let Some(value) = inputs.get(*param) else {
                panic!(
                    "variable index {param} must be below input count {}",
                    inputs.len()
                );
            };
            let Value::Int(value) = value else {
                panic!("variable index {param} must hold an integer value");
            };
            remainder(*value, *modulus, *kind) == i128::from(*residue)
        }
        Expr::LenCmp { param, op, value } => {
            let len = slice_len(inputs, *param);
            op.apply(len, *value)
        }
        Expr::LenEq { param, value } => slice_len(inputs, *param) == *value,
        Expr::Sorted(param) => is_sorted(slice_elements(inputs, *param)),
        Expr::Contains { param, key } => slice_elements(inputs, *param).contains(key),
        Expr::ContainsParam { slice, key } => {
            let Some(key) = inputs.get(*key) else {
                panic!(
                    "variable index {key} must be below input count {}",
                    inputs.len()
                );
            };
            slice_elements(inputs, *slice).contains(key)
        }
        Expr::Quant { param, kind, pred } => {
            let elements = slice_elements(inputs, *param);
            match kind {
                crate::ir::QuantKind::All => elements
                    .iter()
                    .all(|element| slice::pred_holds(pred, element)),
                crate::ir::QuantKind::Any => elements
                    .iter()
                    .any(|element| slice::pred_holds(pred, element)),
            }
        }
        Expr::Tag { .. }
        | Expr::PayloadCmp { .. }
        | Expr::PayloadEq { .. }
        | Expr::PayloadIs { .. }
        | Expr::PayloadSame { .. }
        | Expr::IndexCmp { .. }
        | Expr::IndexEq { .. } => eval_observed(expr, inputs),
        Expr::Not(child) => !eval(child, inputs),
        Expr::And(left, right) => eval(left, inputs) && eval(right, inputs),
        Expr::Or(left, right) => eval(left, inputs) || eval(right, inputs),
    }
}

/// The integer or char code at `index`.
///
/// # Panics
///
/// Panics if `index` is outside `inputs` or does not hold an integer or char.
fn integer_input(inputs: &[Value], index: usize) -> i128 {
    let Some(value) = inputs.get(index) else {
        panic!(
            "variable index {index} must be below input count {}",
            inputs.len()
        );
    };
    let Some(value) = integer_or_char(value) else {
        panic!("variable index {index} must hold an integer or char value");
    };
    value
}

/// The code point of a `char`, or the integer itself.
fn integer_or_char(value: &Value) -> Option<i128> {
    match value {
        Value::Int(value) => Some(*value),
        Value::Char(ch) => Some(crate::ir::code_point(*ch)),
        Value::Bool(_)
        | Value::Option(_)
        | Value::OptionInt(_)
        | Value::Ok(_)
        | Value::Err(_)
        | Value::Unit
        | Value::Variant(_)
        | Value::WithPayload { .. }
        | Value::Str(_)
        | Value::Slice(_)
        | Value::Fin(_)
        | Value::NestInt(_)
        | Value::Float(_)
        | Value::Record { .. }
        | Value::Panic => None,
    }
}

fn eval_observed(expr: &Expr, inputs: &[Value]) -> bool {
    match expr {
        Expr::Tag { param, kind } => tag_holds(inputs, *param, *kind),
        Expr::PayloadCmp {
            param,
            side,
            op,
            value,
        } => payload_int(inputs, *param, *side).is_some_and(|payload| op.apply(payload, *value)),
        Expr::PayloadEq { param, side, value } => {
            payload_int(inputs, *param, *side) == Some(*value)
        }
        Expr::PayloadIs { param, side, value } => {
            payload_value(inputs, *param, *side).is_some_and(|payload| value.covers(payload))
        }
        Expr::PayloadSame {
            param,
            left,
            right,
            negate,
        } => {
            // Both missing is not equality: a different tag carries neither field.
            let equal = payload_value(inputs, *param, *left)
                .zip(payload_value(inputs, *param, *right))
                .is_some_and(|(left_value, right_value)| left_value == right_value);
            if *negate { !equal } else { equal }
        }
        Expr::IndexCmp {
            param,
            index,
            op,
            value,
        } => {
            let element = index_int(inputs, *param, *index);
            op.apply(element, *value)
        }
        Expr::IndexEq {
            param,
            index,
            value,
        } => index_element(inputs, *param, *index) == value,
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
        | Expr::ContainsParam { .. }
        | Expr::Quant { .. }
        | Expr::Not(_)
        | Expr::And(_, _)
        | Expr::Or(_, _) => false,
    }
}

/// The length of the slice at `index`.
///
/// # Panics
///
/// Panics if `index` is outside `inputs` or does not hold a slice.
fn slice_len(inputs: &[Value], index: usize) -> i128 {
    let len = slice_elements(inputs, index).len();
    i128::try_from(len)
        .unwrap_or_else(|_| panic!("slice length {len} at variable index {index} must fit in i128"))
}

/// The elements of the slice at `index`.
///
/// # Panics
///
/// Panics if `index` is outside `inputs` or does not hold a slice.
fn slice_elements(inputs: &[Value], index: usize) -> &[Value] {
    let Some(value) = inputs.get(index) else {
        panic!(
            "variable index {index} must be below input count {}",
            inputs.len()
        );
    };
    let Value::Slice(elements) = value else {
        panic!("variable index {index} must hold a slice value");
    };
    elements
}

/// Whether the value at `param` has `kind`.
///
/// # Panics
///
/// Panics if `param` is outside `inputs`.
fn tag_holds(inputs: &[Value], param: usize, kind: TagKind) -> bool {
    let Some(value) = inputs.get(param) else {
        panic!(
            "variable index {param} must be below input count {}",
            inputs.len()
        );
    };
    matches!(
        (value, kind),
        (
            Value::Option(None) | Value::OptionInt(None) | Value::NestInt(None) | Value::Fin(None),
            TagKind::None
        ) | (
            Value::Option(Some(_))
                | Value::OptionInt(Some(_))
                | Value::NestInt(Some(_))
                | Value::Fin(Some(_)),
            TagKind::Some
        ) | (Value::Ok(_), TagKind::Ok)
            | (Value::Err(_), TagKind::Err)
    )
}

/// The integer payload on `side`, or `None` when the tag differs.
///
/// # Panics
///
/// Panics if `param` is outside `inputs`.
fn payload_int(inputs: &[Value], param: usize, side: PayloadSide) -> Option<i128> {
    let Some(value) = inputs.get(param) else {
        panic!(
            "variable index {param} must be below input count {}",
            inputs.len()
        );
    };
    match (side, value) {
        (
            PayloadSide::Some,
            Value::OptionInt(Some(payload)) | Value::NestInt(Some(Some(payload))),
        ) => Some(*payload),
        (PayloadSide::Ok, Value::Ok(payload)) | (PayloadSide::Err, Value::Err(payload)) => {
            match payload.as_ref() {
                Value::Int(payload) => Some(*payload),
                Value::Char(ch) => Some(crate::ir::code_point(*ch)),
                _ => None,
            }
        }
        (PayloadSide::Enum { field, nest, .. }, value @ Value::WithPayload { .. }) => {
            match enum_field_value(value, field, nest)? {
                Value::Int(payload) => Some(*payload),
                Value::Char(ch) => Some(crate::ir::code_point(*ch)),
                _ => None,
            }
        }
        (PayloadSide::Enum { .. } | PayloadSide::Some | PayloadSide::Ok | PayloadSide::Err, _) => {
            None
        }
    }
}

/// The payload on `side`, or `None` when the tag differs.
///
/// # Panics
///
/// Panics if `param` is outside `inputs`.
fn payload_value(inputs: &[Value], param: usize, side: PayloadSide) -> Option<&Value> {
    let Some(value) = inputs.get(param) else {
        panic!(
            "variable index {param} must be below input count {}",
            inputs.len()
        );
    };
    match (side, value) {
        (PayloadSide::Ok, Value::Ok(payload)) | (PayloadSide::Err, Value::Err(payload)) => {
            Some(payload)
        }
        (PayloadSide::Enum { field, nest, .. }, value @ Value::WithPayload { .. }) => {
            enum_field_value(value, field, nest)
        }
        (PayloadSide::Enum { .. } | PayloadSide::Some | PayloadSide::Ok | PayloadSide::Err, _) => {
            None
        }
    }
}

/// The integer at a literal slice index.
///
/// # Panics
///
/// Panics if the argument is not a slice, or the slice is shorter
/// than the index. A short slice is outside the function's domain
/// and is removed before evaluation.
fn index_int(inputs: &[Value], param: usize, index: u32) -> i128 {
    let Value::Int(value) = index_element(inputs, param, index) else {
        panic!("slice index {index} of parameter {param} must hold an integer");
    };
    *value
}

/// The element at a literal slice index.
///
/// # Panics
///
/// Panics under the same conditions as [`index_int`].
fn index_element(inputs: &[Value], param: usize, index: u32) -> &Value {
    let elements = slice_elements(inputs, param);
    let Some(position) = usize::try_from(index).ok() else {
        panic!("slice index {index} of parameter {param} must fit in usize");
    };
    let Some(element) = elements.get(position) else {
        panic!(
            "slice parameter {param} has length {}, which is shorter than index {index}",
            elements.len()
        );
    };
    element
}

/// The remainder `value` leaves with `modulus`.
///
/// # Panics
///
/// Panics if `modulus` is not positive. The frontend only builds
/// remainder predicates with a positive modulus.
fn remainder(value: i128, modulus: i64, kind: RemKind) -> i128 {
    assert!(
        modulus > 0,
        "remainder modulus must be positive, got {modulus}"
    );
    let modulus = i128::from(modulus);
    match kind {
        RemKind::Trunc => value.checked_rem(modulus).unwrap_or_else(|| {
            panic!("remainder {value} % {modulus} must be defined for a positive modulus")
        }),
        RemKind::Euclid => value.rem_euclid(modulus),
    }
}

/// Enumerate Boolean assignments in binary counting order, with the first parameter as the most significant bit and false before true.
///
/// # Panics
///
/// Panics if arity is outside 1 through 4.
pub fn inputs(arity: usize) -> impl Iterator<Item = Vec<bool>> {
    assert!(
        (1..=4).contains(&arity),
        "arity must be 1 through 4, got {arity}"
    );
    let parameter_masks = (0..arity).rev().map(|bit| 1_u16 << bit);
    (0..(1_u16 << arity)).map(move |row| {
        parameter_masks
            .clone()
            .map(|mask| row & mask != 0)
            .collect()
    })
}

/// Enumerate the input domain for the given parameter types, as the cartesian product of each type's values in [`Ty::values`] order.
#[must_use]
pub fn assignments(types: &[Ty]) -> Vec<Vec<Value>> {
    let mut rows = vec![Vec::new()];
    for ty in types {
        let values = ty.values();
        rows = rows
            .iter()
            .flat_map(|row| {
                values.iter().map(|value| {
                    let mut row = row.clone();
                    row.push(value.clone());
                    row
                })
            })
            .collect();
    }
    rows
}

/// Evaluate an expression on every domain row, in row order.
///
/// # Panics
///
/// Panics under the same conditions as [`eval`].
#[must_use]
pub fn behavior(expr: &Expr, rows: &[Vec<Value>]) -> Vec<bool> {
    rows.iter().map(|row| eval(expr, row)).collect()
}

/// Evaluate a value expression whose variable indices are valid for the supplied inputs.
///
/// # Panics
///
/// Panics if an evaluated variable index is outside the supplied
/// inputs, or if a Boolean condition uses a variable holding a
/// non-Boolean value.
#[must_use]
pub fn eval_value(expr: &ValueExpr, inputs: &[Value]) -> Value {
    try_eval_value(expr, inputs).unwrap_or_else(|error| panic!("{error}"))
}

/// Evaluate a value expression, returning an error when arithmetic overflows or divides by zero.
///
/// # Errors
///
/// Returns an error when an arithmetic operation overflows or
/// divides by zero. The message names the operation.
///
/// # Panics
///
/// Panics if an evaluated variable index is outside the supplied
/// inputs, or if a Boolean condition uses a variable holding a
/// non-Boolean value. Arithmetic failure is an error, not a panic.
pub fn try_eval_value(expr: &ValueExpr, inputs: &[Value]) -> Result<Value, String> {
    match expr {
        ValueExpr::Const(value) => Ok(value.clone()),
        ValueExpr::Param(index) => {
            let Some(value) = inputs.get(*index) else {
                panic!(
                    "variable index {index} must be below input count {}",
                    inputs.len()
                );
            };
            Ok(value.clone())
        }
        ValueExpr::If(condition, then_branch, else_branch) => {
            if eval(condition, inputs) {
                try_eval_value(then_branch, inputs)
            } else {
                try_eval_value(else_branch, inputs)
            }
        }
        ValueExpr::Arith(arith) => eval_arith(arith, inputs).map(Value::Int),
        ValueExpr::Seq(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                values.push(try_eval_value(element, inputs)?);
            }
            Ok(Value::Slice(values))
        }
        ValueExpr::Record { name, fields, form } => {
            let mut values = Vec::with_capacity(fields.len());
            for (field, expr) in fields {
                values.push((field.clone(), try_eval_value(expr, inputs)?));
            }
            Ok(Value::Record {
                name: name.clone(),
                fields: values,
                form: *form,
            })
        }
        ValueExpr::Ctor {
            ctor,
            payload_ty,
            payload,
        } => Ok(ctor.apply(payload_ty, try_eval_value(payload, inputs)?)),
        ValueExpr::EnumCtor { path, payloads } => {
            let mut values = Vec::with_capacity(payloads.len());
            for payload in payloads {
                values.push(try_eval_value(payload, inputs)?);
            }
            Ok(Value::WithPayload {
                path: path.clone(),
                payloads: values,
            })
        }
        ValueExpr::Panic => Ok(Value::Panic),
        ValueExpr::Payload { param, side, .. } => project_payload(inputs, *param, *side),
        ValueExpr::Unread(reason) => Err(reason.clone()),
    }
}

/// The payload named by `side` at `param`.
///
/// # Errors
///
/// Returns an error when the value at `param` does not carry that payload.
///
/// # Panics
///
/// Panics if `param` is outside `inputs`.
fn project_payload(inputs: &[Value], param: usize, side: PayloadSide) -> Result<Value, String> {
    let Some(value) = inputs.get(param) else {
        panic!(
            "variable index {param} must be below input count {}",
            inputs.len()
        );
    };
    match (side, value) {
        (
            PayloadSide::Some,
            Value::OptionInt(Some(number)) | Value::NestInt(Some(Some(number))),
        ) => Ok(Value::Int(*number)),
        (PayloadSide::Some, Value::Option(Some(bit))) => Ok(Value::Bool(*bit)),
        (PayloadSide::Some, Value::Fin(Some(payload))) => Ok(payload.as_ref().clone()),
        (PayloadSide::Ok, Value::Ok(payload)) | (PayloadSide::Err, Value::Err(payload)) => {
            Ok(payload.as_ref().clone())
        }
        (PayloadSide::Enum { field, nest, .. }, value @ Value::WithPayload { .. }) => {
            crate::ir::enum_field_value(value, field, nest)
                .cloned()
                .ok_or_else(|| format!("enum payload of parameter {param} is absent at this input"))
        }
        _ => Err(format!(
            "parameter {param} does not carry the payload at this input"
        )),
    }
}

/// Evaluate integer arithmetic with checked operations.
///
/// # Errors
///
/// Returns an error when an operation overflows or divides by zero,
/// or when a parameter index does not hold an integer.
pub fn eval_arith(arith: &Arith, inputs: &[Value]) -> Result<i128, String> {
    match arith {
        Arith::Lit(value) => Ok(*value),
        Arith::Param(index) => {
            let Some(value) = inputs.get(*index) else {
                return Err(format!(
                    "variable index {index} must be below input count {}",
                    inputs.len()
                ));
            };
            let Value::Int(value) = value else {
                return Err(format!("variable index {index} must hold an integer value"));
            };
            Ok(*value)
        }
        Arith::Neg(inner) => {
            let value = eval_arith(inner, inputs)?;
            value
                .checked_neg()
                .ok_or_else(|| format!("arithmetic overflow evaluating the negation of {value}"))
        }
        Arith::Wide(inner) => eval_arith(inner, inputs),
        Arith::Bin(op, left, right) => {
            let left = eval_arith(left, inputs)?;
            let right = eval_arith(right, inputs)?;
            let result = match op {
                ArithOp::Add => left.checked_add(right),
                ArithOp::Sub => left.checked_sub(right),
                ArithOp::Mul => left.checked_mul(right),
                ArithOp::Div => left.checked_div(right),
                ArithOp::Rem => left.checked_rem(right),
            };
            result.ok_or_else(|| {
                format!(
                    "arithmetic overflow or division by zero evaluating {left} {} {right}",
                    op.rust_source()
                )
            })
        }
    }
}

/// The outputs of a value expression over a whole domain, in the domain's row order.
#[must_use]
pub fn value_behavior(expr: &ValueExpr, domain: &[Vec<Value>]) -> Vec<Value> {
    domain.iter().map(|row| eval_value(expr, row)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::node_count;

    fn nested_expression() -> Expr {
        let disjunction = Expr::Or(Box::new(Expr::Var(0)), Box::new(Expr::Lit(false)));
        Expr::And(
            Box::new(Expr::Not(Box::new(disjunction))),
            Box::new(Expr::Var(1)),
        )
    }

    fn bools(values: &[bool]) -> Vec<Value> {
        values.iter().map(|value| Value::Bool(*value)).collect()
    }

    #[test]
    fn evaluates_nested_expressions() {
        let expr = nested_expression();
        assert!(eval(&expr, &bools(&[false, true])));
        assert!(!eval(&expr, &bools(&[true, true])));
        assert!(!eval(&expr, &bools(&[false, false])));
    }

    #[test]
    fn evaluates_point_predicates() {
        let expr = Expr::Is(0, Value::Option(Some(true)));
        assert!(eval(&expr, &[Value::Option(Some(true))]));
        assert!(!eval(&expr, &[Value::Option(None)]));
        assert_eq!(node_count(&expr), 3);
    }

    #[test]
    fn counts_expression_nodes() {
        let expr = nested_expression();
        assert_eq!(node_count(&Expr::Var(0)), 1);
        assert_eq!(node_count(&Expr::Lit(false)), 1);
        assert_eq!(node_count(&Expr::Not(Box::new(Expr::Var(0)))), 2);
        assert_eq!(node_count(&expr), 6);
    }

    #[test]
    fn enumerates_inputs_in_signature_order() {
        assert_eq!(
            inputs(2).collect::<Vec<_>>(),
            [
                vec![false, false],
                vec![false, true],
                vec![true, false],
                vec![true, true],
            ]
        );
        for arity in 1..=4 {
            assert_eq!(inputs(arity).count(), 1 << arity);
        }
    }

    #[test]
    fn enumerates_assignments_in_domain_order() {
        assert_eq!(
            assignments(&[Ty::Bool, Ty::Bool]),
            inputs(2).map(|row| bools(&row)).collect::<Vec<_>>()
        );
        assert_eq!(
            assignments(&[Ty::Option(Box::new(Ty::Bool))]),
            [
                vec![Value::Option(None)],
                vec![Value::Option(Some(false))],
                vec![Value::Option(Some(true))],
            ]
        );
        // The first parameter varies slowest.
        let rows = assignments(&[Ty::Option(Box::new(Ty::Bool)), Ty::Bool]);
        assert_eq!(rows.len(), 6);
        assert_eq!(rows[0], [Value::Option(None), Value::Bool(false)]);
        assert_eq!(rows[5], [Value::Option(Some(true)), Value::Bool(true)]);
    }

    #[test]
    fn computes_behavior_over_rows() {
        let a = || Box::new(Expr::Var(0));
        let b = || Box::new(Expr::Var(1));
        let rows = assignments(&[Ty::Bool, Ty::Bool]);
        assert_eq!(
            behavior(&Expr::And(a(), b()), &rows),
            [false, false, false, true]
        );
        assert_eq!(
            behavior(
                &Expr::Is(0, Value::Option(Some(true))),
                &assignments(&[Ty::Option(Box::new(Ty::Bool))])
            ),
            [false, false, true]
        );
    }
}
