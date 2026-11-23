//! Evaluates the Boolean IR and orders assignments for comparable truth tables.

use crate::ir::Expr;

/// Evaluate an expression whose variable indices are valid for the supplied inputs.
///
/// # Panics
///
/// Panics if an evaluated variable index is outside the supplied inputs.
#[must_use]
pub fn eval(expr: &Expr, inputs: &[bool]) -> bool {
    match expr {
        Expr::Lit(value) => *value,
        Expr::Var(index) => {
            let Some(value) = inputs.get(*index) else {
                panic!(
                    "variable index {index} must be below input count {}",
                    inputs.len()
                );
            };
            *value
        }
        Expr::Not(child) => !eval(child, inputs),
        Expr::And(left, right) => eval(left, inputs) && eval(right, inputs),
        Expr::Or(left, right) => eval(left, inputs) || eval(right, inputs),
    }
}

/// Enumerate assignments in binary counting order, with the first parameter
/// as the most significant bit and false before true. Arity must be 1 through 4.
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

/// Store one result per assignment in the order returned by [`inputs`].
///
/// # Panics
///
/// Panics if arity is outside 1 through 4 or an evaluated variable index
/// is outside the assignment.
#[must_use]
pub fn truth_table(expr: &Expr, arity: usize) -> Vec<bool> {
    inputs(arity).map(|row| eval(expr, &row)).collect()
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

    #[test]
    fn evaluates_nested_expressions() {
        let expr = nested_expression();
        assert!(eval(&expr, &[false, true]));
        assert!(!eval(&expr, &[true, true]));
        assert!(!eval(&expr, &[false, false]));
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
    fn computes_truth_tables() {
        let a = || Box::new(Expr::Var(0));
        let b = || Box::new(Expr::Var(1));
        assert_eq!(
            truth_table(&Expr::And(a(), b()), 2),
            [false, false, false, true],
        );
        assert_eq!(truth_table(&Expr::Not(a()), 1), [true, false]);
        assert_eq!(
            truth_table(&Expr::Or(a(), b()), 2),
            [false, true, true, true],
        );
    }
}
