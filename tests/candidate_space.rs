//! Regression pins for the default candidate exploration.
//!
//! At the defaults (`--max-nodes 7`, `--max-candidates 100_000`) every
//! signature the frontend accepts must finish exploration: `truncated`
//! stays false and the visited counts below are exact. These numbers
//! are the load-bearing evidence for the design discussions about the
//! candidate class, so a grammar, leaf-set, or enumeration-order change
//! has to update them deliberately rather than drift past unnoticed.

use futomani::{
    candidate::{generate, generate_typed, generate_valued},
    ir::{EnumVariant, Expr, IntDomain, Ty, Value},
    semantics::{assignments, behavior},
};

/// (arity, expressions visited, distinct truth tables retained)
const DEFAULT_SPACE: &[(usize, usize, usize)] = &[
    (1, 8_427, 4),
    (2, 22_140, 14),
    (3, 47_785, 96),
    (4, 90_690, 366),
];

#[test]
fn default_exploration_completes_with_pinned_counts() {
    for &(arity, visited, tables) in DEFAULT_SPACE {
        let space = generate(arity, 7, 100_000);
        assert!(!space.truncated(), "arity {arity} must not truncate");
        assert_eq!(space.generated_count(), visited, "arity {arity} visited");
        assert_eq!(space.candidates().len(), tables, "arity {arity} tables");
        assert_eq!(space.completed_size(), 7, "arity {arity} completed size");
        assert_eq!(space.truncated_size(), None, "arity {arity} open size");
        assert_eq!(
            space.stable_candidate_count(),
            tables,
            "arity {arity} stable candidates"
        );
    }
}

#[test]
fn two_argument_space_has_no_xor_or_xnor_table() {
    // 14 of the 16 possible tables: XOR and XNOR need nine nodes, so
    // they stay outside C_7. This is why the xor example is Violated.
    let space = generate(2, 7, 100_000);
    let rows = assignments(&[Ty::Bool, Ty::Bool]);
    for table in [[false, true, true, false], [true, false, false, true]] {
        assert!(
            space
                .candidates()
                .iter()
                .all(|candidate| behavior(candidate, &rows) != table),
            "table {table:?} must stay outside the default space"
        );
    }
}

#[test]
fn option_parameter_space_covers_all_eight_behaviors() {
    // One Option<bool> parameter has three domain rows and therefore
    // eight possible behaviors; point predicates reach all of them
    // within seven nodes (a two-row behavior is an Or of two
    // predicates, exactly seven nodes).
    let space = generate_typed(&[Ty::Option(Box::new(Ty::Bool))], 7, 100_000);
    assert!(!space.truncated());
    assert_eq!(space.generated_count(), 2_839);
    assert_eq!(space.candidates().len(), 8);
    assert_eq!(space.domain_size(), 3);
}

#[test]
fn enum_parameter_space_matches_the_option_shape() {
    // A three-variant enum has the same domain shape as Option<bool>:
    // three rows, no Boolean leaf, three point predicates at size 3.
    let space = generate_typed(
        &[Ty::Enum {
            name: "Color".to_owned(),
            variants: vec![
                EnumVariant::unit("Red"),
                EnumVariant::unit("Green"),
                EnumVariant::unit("Blue"),
            ],
        }],
        7,
        100_000,
    );
    assert!(!space.truncated());
    assert_eq!(space.generated_count(), 2_839);
    assert_eq!(space.candidates().len(), 8);
    assert_eq!(space.domain_size(), 3);
}

#[test]
fn bounded_integer_space_covers_all_sixteen_behaviors() {
    // A four-row domain has sixteen possible behaviors; point
    // predicates reach all of them within seven nodes (a three-row
    // behavior is the negation of a one-row predicate). The span
    // 0..=3 is cut at every value, so the rows are the span itself.
    let space = generate_typed(
        &[Ty::Int {
            name: "i32".to_owned(),
            domain: IntDomain::stated(0, 3, &[0, 1, 2, 3]),
        }],
        7,
        100_000,
    );
    assert!(!space.truncated());
    // Five atoms per cut point (==, <, <=, >, >=) over four cut
    // points: twenty atoms, against four before interval
    // semantics.
    assert_eq!(space.generated_count(), 6_698);
    assert_eq!(space.candidates().len(), 16);
    assert_eq!(space.domain_size(), 4);
}

/// Valued exploration at the defaults: an integer parameter with a
/// stated domain and an integer return over two constants, and two
/// Option parameters returning an Option. Neither truncates, and
/// the visited counts pin the valued enumeration order.
#[test]
fn valued_exploration_completes_with_pinned_counts() {
    let int_param = Ty::Int {
        name: "i32".to_string(),
        domain: IntDomain::stated(0, 3, &[0, 1, 2, 3]),
    };
    let int_return = Ty::Int {
        name: "i32".to_string(),
        domain: IntDomain::inferred(i128::from(i32::MIN), i128::from(i32::MAX), &[]),
    };
    let space = generate_valued(
        &[int_param],
        &int_return,
        &[Value::Int(0), Value::Int(1)],
        7,
        100_000,
    );
    assert!(!space.truncated());
    assert_eq!(space.generated_count(), 327);
    assert_eq!(space.candidates().len(), 23);
    assert_eq!(space.domain_size(), 4);

    let option = Ty::Option(Box::new(Ty::Bool));
    let constants = option.values();
    let space = generate_valued(
        &[option.clone(), option.clone()],
        &option,
        &constants,
        7,
        100_000,
    );
    assert!(!space.truncated());
    assert_eq!(space.generated_count(), 1_355);
    assert_eq!(space.candidates().len(), 83);
    assert_eq!(space.domain_size(), 9);
}

/// The `is_teen` partition: cut points 10, 13, 19, 20 over the
/// u32 range give eight rows. With ordering predicates among the
/// atoms, the closed-range behavior `13 <= age <= 19` is a
/// candidate of `C_7` — it needed point predicates alone before,
/// which cannot express it at any size that stays readable.
#[test]
fn interval_space_reaches_the_closed_range() {
    let age = Ty::Int {
        name: "u32".to_owned(),
        domain: IntDomain::inferred(0, 4_294_967_295, &[10, 13, 19, 20]),
    };
    let space = generate_typed(std::slice::from_ref(&age), 7, 100_000);
    assert!(!space.truncated());
    assert!(!space.over_cap());
    assert_eq!(space.domain_size(), 8);
    assert_eq!(space.generated_count(), 6_698);
    assert_eq!(space.candidates().len(), 83);
    let rows = assignments(&[age]);
    let closed_range = [false, false, false, true, true, true, false, false];
    assert!(
        space
            .candidates()
            .iter()
            .any(|candidate| behavior(candidate, &rows) == closed_range),
        "the closed range must be realisable in C_7"
    );
}

/// Predicate constants are cut points only: no candidate may
/// compare a parameter against a value that merely represents an
/// interval, because such a predicate is not constant on the
/// interval it would claim to speak for.
#[test]
fn representatives_never_become_predicate_constants() {
    fn constants(expr: &Expr, found: &mut Vec<i128>) {
        match expr {
            Expr::Rem { residue, .. } => found.push(i128::from(*residue)),
            Expr::Is(_, Value::Int(value))
            | Expr::Cmp(_, _, value)
            | Expr::LenCmp { value, .. }
            | Expr::LenEq { value, .. }
            | Expr::PayloadCmp { value, .. }
            | Expr::PayloadEq { value, .. }
            | Expr::IndexCmp { value, .. }
            | Expr::PayloadIs {
                value: Value::Int(value),
                ..
            }
            | Expr::IndexEq {
                value: Value::Int(value),
                ..
            } => found.push(*value),
            Expr::Is(_, _)
            | Expr::Lit(_)
            | Expr::Var(_)
            | Expr::Sorted(_)
            | Expr::Contains { .. }
            | Expr::ContainsParam { .. }
            | Expr::Quant { .. }
            | Expr::Tag { .. }
            | Expr::PayloadIs { .. }
            | Expr::PayloadSame { .. }
            | Expr::IndexEq { .. }
            | Expr::Rel(..) => {}
            Expr::Not(child) => constants(child, found),
            Expr::And(left, right) | Expr::Or(left, right) => {
                constants(left, found);
                constants(right, found);
            }
        }
    }

    let age = Ty::Int {
        name: "u32".to_owned(),
        domain: IntDomain::inferred(0, 4_294_967_295, &[10, 13, 19, 20]),
    };
    let space = generate_typed(&[age], 7, 100_000);
    for candidate in space.candidates() {
        let mut found = Vec::new();
        constants(candidate, &mut found);
        assert!(
            found.iter().all(|value| [10, 13, 19, 20].contains(value)),
            "candidate {candidate:?} compares against a non-cut value"
        );
    }
}

/// Two integer parameters with eight cut points each have
/// 17 rows apiece — 289 assignments, past the 64-row cap. The
/// space is not enumerated at all: it reports over-cap with no
/// candidates, so the row-independent checks can still run.
#[test]
fn interval_rows_above_the_cap_are_not_enumerated() {
    let cuts: Vec<i128> = (1..=8).map(|step| step * 10).collect();
    let param = |name: &str| Ty::Int {
        name: name.to_owned(),
        domain: IntDomain::inferred(0, 100, &cuts),
    };
    let space = generate_typed(&[param("i32"), param("i32")], 7, 100_000);
    assert!(space.over_cap());
    assert!(!space.truncated());
    assert_eq!(space.generated_count(), 0);
    assert!(space.candidates().is_empty(), "{:?}", space.candidates());
    assert_eq!(space.domain_size(), 289);
    assert_eq!(space.completed_size(), 0);
    assert_eq!(space.truncated_size(), None);
    assert_eq!(space.stable_candidate_count(), 0);
}

/// Four Booleans at eight nodes hit the `100_000` cap inside size 8.
/// Sizes 1 through 7 are exactly the default space. Size 8 adds no
/// new truth table before the cap, so it is the only demoted layer.
#[test]
fn four_bools_at_eight_nodes_demote_only_the_open_size() {
    let space = generate(4, 8, 100_000);
    assert!(space.truncated());
    assert!(!space.over_cap());
    assert_eq!(space.generated_count(), 100_000);
    assert_eq!(space.completed_size(), 7);
    assert_eq!(space.truncated_size(), Some(8));
    assert_eq!(space.stable_candidate_count(), 366);
    assert_eq!(space.candidates().len(), 366);
}
