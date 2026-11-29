//! Regression pins for the default candidate exploration.
//!
//! At the defaults (`--max-nodes 7`, `--max-candidates 100_000`) every
//! signature the frontend accepts must finish exploration: `truncated`
//! stays false and the visited counts below are exact. These numbers
//! are the load-bearing evidence for the design discussions about the
//! candidate class, so a grammar, leaf-set, or enumeration-order change
//! has to update them deliberately rather than drift past unnoticed.

use contract_lens::{
    candidate::{generate, generate_typed, generate_valued},
    ir::{IntDomain, Ty, Value},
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
            variants: vec!["Red".to_owned(), "Green".to_owned(), "Blue".to_owned()],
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
    // A four-value domain has sixteen possible behaviors; point
    // predicates reach all of them within seven nodes (a three-row
    // behavior is the negation of a one-row predicate).
    let space = generate_typed(
        &[Ty::Int {
            name: "i32".to_owned(),
            domain: IntDomain::Stated { min: 0, max: 3 },
        }],
        7,
        100_000,
    );
    assert!(!space.truncated());
    assert_eq!(space.generated_count(), 3_034);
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
        domain: IntDomain::Stated { min: 0, max: 3 },
    };
    let int_return = Ty::Int {
        name: "i32".to_string(),
        domain: IntDomain::Inferred {
            points: Vec::new(),
            representative: None,
        },
    };
    let space = generate_valued(
        &[int_param],
        &int_return,
        &[Value::Int(0), Value::Int(1)],
        7,
        100_000,
    );
    assert!(!space.truncated());
    assert_eq!(space.generated_count(), 309);
    assert_eq!(space.candidates().len(), 21);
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
