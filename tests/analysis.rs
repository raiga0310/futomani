//! Integration tests for the three diagnostics and their evidence.

use contract_lens::{
    analyzer::{Analysis, SufficiencyEvidence, analyze},
    candidate::{generate, generate_typed},
    contract::DiagnosticStatus::{Inconsistent, Satisfied, Unknown, Unsupported, Violated},
    frontend::{FrontendError, parse_implementation, parse_tests},
    ir::Value,
};

const ELIGIBLE: &str = include_str!("../examples/eligible/implementation.rs");
const ELIGIBLE_TESTS: &str = include_str!("../examples/eligible/tests.rs");

fn inspect(source: &str, target: &str, tests: &str, nodes: usize, cap: usize) -> Analysis {
    let implementation = parse_implementation(source, target).unwrap();
    let signature = &implementation.signature;
    let tests = parse_tests(tests, signature).unwrap();
    let space = generate(signature.arity(), nodes, cap);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &space,
    )
}

#[test]
fn contradictory_tests_take_precedence_over_truncation() {
    let result = inspect(
        "fn f(a: bool) -> bool { a }",
        "f",
        "#[test] fn cases() {
            assert_eq!(f(true), true);
            assert_eq!(f(true), false);
            assert_eq!(f(true), false);
        }",
        1,
        0,
    );
    assert!(result.metadata.truncated);
    assert_eq!(result.soundness.status, Inconsistent);
    assert_eq!(result.soundness.evidence.duplicate_count, 1);
    let [conflict] = result.soundness.evidence.contradictions.as_slice() else {
        panic!("expected exactly one contradiction");
    };
    assert_eq!(conflict.inputs, [Value::Bool(true)]);
    assert_eq!(conflict.expected_values, [false, true]);
    assert_eq!(result.sufficiency.status, Unknown);
    assert_eq!(result.implementation_conformance.status, Violated);
}

#[test]
fn xor_is_unrealisable_at_five_nodes() {
    let result = inspect(
        include_str!("../examples/xor/implementation.rs"),
        "xor",
        include_str!("../examples/xor/tests.rs"),
        5,
        100_000,
    );
    assert!(!result.metadata.truncated);
    assert_eq!(result.soundness.status, Violated);
    assert!(result.soundness.reason.unwrap().contains("outside C_k"));
    assert_eq!(result.sufficiency.status, Unknown);
    assert!(
        result
            .sufficiency
            .reason
            .unwrap()
            .contains("No candidate passes")
    );
    assert!(result.sufficiency.evidence.is_none());
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn exhaustive_tests_determine_one_table_and_duplicates_are_ignored() {
    let result = inspect(
        "fn f(a: bool) -> bool { a || false }",
        "f",
        "#[test] fn cases() {
            assert_eq!(f(false), false);
            assert_eq!(f(true), true);
            assert_eq!(f(false), false);
        }",
        3,
        100,
    );
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.soundness.evidence.duplicate_count, 1);
    assert_eq!(result.soundness.evidence.contradictions, []);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::Unique(example)) = result.sufficiency.evidence else {
        panic!("expected a representative truth table");
    };
    assert_eq!(example.body, "a");
    assert_eq!(example.truth_table, [false, true]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn insufficient_tests_have_two_witnesses_and_a_distinguishing_input() {
    let result = inspect(ELIGIBLE, "eligible", ELIGIBLE_TESTS, 7, 100_000);
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(example)) = result.sufficiency.evidence else {
        panic!("expected two distinguishing witnesses");
    };
    assert_eq!(example.witnesses, ["is_adult", "(is_adult && has_consent)"]);
    assert_eq!(example.inputs, [Value::Bool(true), Value::Bool(false)]);
    assert_eq!(example.outputs, [true, false]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn conformance_reports_the_first_failure_in_file_order() {
    let result = inspect(
        "fn f(a: bool) -> bool { !a }",
        "f",
        "#[test] fn first() { assert_eq!(f(true), true); }
         #[test] fn second() { assert_eq!(f(false), false); }",
        2,
        100,
    );
    assert_eq!(result.implementation_conformance.status, Violated);
    let failure = result.implementation_conformance.evidence.unwrap();
    assert_eq!(failure.inputs, [Value::Bool(true)]);
    assert!(!failure.implementation_output);
    assert!(failure.expected);
    assert_eq!(result.sufficiency.status, Satisfied);
}

#[test]
fn unsupported_body_leaves_candidate_checks_available() {
    let result = inspect(
        "fn f(a: bool) -> bool { let b = a; b }",
        "f",
        "#[test] fn cases() { assert_eq!(f(true), true); }",
        1,
        100,
    );
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Violated);
    assert_eq!(result.implementation_conformance.status, Unsupported);
    assert!(
        result
            .implementation_conformance
            .reason
            .unwrap()
            .contains("tail expression")
    );
}

#[test]
fn truncated_search_retains_witnesses_but_cannot_prove_uniqueness() {
    for (cap, soundness, sufficiency) in [
        (0, Unknown, Unknown),
        (2, Satisfied, Unknown),
        (3, Satisfied, Violated),
    ] {
        let result = inspect(
            "fn f(a: bool) -> bool { a }",
            "f",
            "#[test] fn cases() { assert_eq!(f(true), true); }",
            2,
            cap,
        );
        assert!(result.metadata.truncated);
        assert_eq!(result.soundness.status, soundness);
        assert_eq!(result.sufficiency.status, sufficiency);
        assert_eq!(result.implementation_conformance.status, Satisfied);
    }
}

fn inspect_typed(source: &str, target: &str, tests: &str, nodes: usize, cap: usize) -> Analysis {
    let implementation = parse_implementation(source, target).unwrap();
    let signature = &implementation.signature;
    let tests = parse_tests(tests, signature).unwrap();
    let space = generate_typed(signature.param_types(), nodes, cap);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &space,
    )
}

const OPTION_IMPL: &str = "fn is_ready(x: Option<bool>) -> bool { x == Some(true) }";

#[test]
fn option_exhaustive_tests_determine_a_unique_behavior() {
    let result = inspect_typed(
        OPTION_IMPL,
        "is_ready",
        "#[test] fn cases() {
            assert_eq!(is_ready(None), false);
            assert_eq!(is_ready(Some(false)), false);
            assert_eq!(is_ready(Some(true)), true);
        }",
        7,
        100_000,
    );
    assert_eq!(result.metadata.input_domain_size, 3);
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::Unique(example)) = result.sufficiency.evidence else {
        panic!("expected a unique representative");
    };
    assert_eq!(example.body, "(x == Some(true))");
    assert_eq!(example.truth_table, [false, false, true]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn option_insufficient_tests_have_a_distinguishing_input() {
    let result = inspect_typed(
        OPTION_IMPL,
        "is_ready",
        "#[test] fn cases() { assert_eq!(is_ready(Some(true)), true); }",
        7,
        100_000,
    );
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(example)) = result.sufficiency.evidence else {
        panic!("expected two distinguishing witnesses");
    };
    assert_eq!(example.witnesses, ["true", "(x == Some(true))"]);
    assert_eq!(example.inputs, [Value::Option(None)]);
    assert_eq!(example.outputs, [true, false]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn option_match_body_leaves_candidate_checks_available() {
    let result = inspect_typed(
        "fn is_ready(x: Option<bool>) -> bool {
            match x { Some(true) => true, _ => false }
        }",
        "is_ready",
        "#[test] fn cases() {
            assert_eq!(is_ready(None), false);
            assert_eq!(is_ready(Some(false)), false);
            assert_eq!(is_ready(Some(true)), true);
        }",
        7,
        100_000,
    );
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Unsupported);
}

#[test]
fn option_domain_above_the_cap_is_unsupported() {
    // Four Option<bool> parameters have 3^4 = 81 assignments.
    let result = parse_implementation(
        "fn f(a: Option<bool>, b: Option<bool>, c: Option<bool>, d: Option<bool>) -> bool {
            true
        }",
        "f",
    );
    assert!(matches!(result, Err(FrontendError::Unsupported(_))));
}

const ENUM_IMPL: &str = "enum Color { Red, Green, Blue }

fn is_red(c: Color) -> bool { c == Color::Red }";

#[test]
fn enum_exhaustive_tests_determine_a_unique_behavior() {
    let result = inspect_typed(
        ENUM_IMPL,
        "is_red",
        "#[test] fn cases() {
            assert_eq!(is_red(Color::Red), true);
            assert_eq!(is_red(Color::Green), false);
            assert_eq!(is_red(Color::Blue), false);
        }",
        7,
        100_000,
    );
    assert_eq!(result.metadata.signature, "fn is_red(c: Color) -> bool");
    assert_eq!(result.metadata.input_domain_size, 3);
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::Unique(example)) = result.sufficiency.evidence else {
        panic!("expected a unique representative");
    };
    assert_eq!(example.body, "(c == Color::Red)");
    assert_eq!(example.truth_table, [true, false, false]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn enum_match_body_leaves_candidate_checks_available() {
    let result = inspect_typed(
        "enum Color { Red, Green, Blue }

         fn is_red(c: Color) -> bool {
             match c { Color::Red => true, _ => false }
         }",
        "is_red",
        "#[test] fn cases() {
            assert_eq!(is_red(Color::Red), true);
            assert_eq!(is_red(Color::Green), false);
            assert_eq!(is_red(Color::Blue), false);
        }",
        7,
        100_000,
    );
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Unsupported);
}

#[test]
fn enum_declaration_restrictions_are_enforced() {
    for source in [
        // A variant with a payload.
        "enum E { A(u8) } fn f(e: E) -> bool { true }",
        // Nine variants, above the cap of eight.
        "enum E { A, B, C, D, F, G, H, I, J } fn f(e: E) -> bool { true }",
        // An explicit discriminant.
        "enum E { A = 1, B } fn f(e: E) -> bool { true }",
        // A derived attribute.
        "#[derive(Debug)] enum E { A, B } fn f(e: E) -> bool { true }",
        // No variants at all.
        "enum E {} fn f(e: E) -> bool { true }",
    ] {
        assert!(
            matches!(
                parse_implementation(source, "f"),
                Err(FrontendError::Unsupported(_))
            ),
            "source must be unsupported: {source}"
        );
    }
}

#[test]
fn enum_tests_must_name_a_declared_variant() {
    let implementation = parse_implementation(ENUM_IMPL, "is_red").unwrap();
    let result = parse_tests(
        "#[test] fn cases() { assert_eq!(is_red(Color::Purple), true); }",
        &implementation.signature,
    );
    assert!(matches!(result, Err(FrontendError::Unsupported(_))));
}

fn inspect_bounded(source: &str, target: &str, tests: &str) -> Analysis {
    let implementation = parse_implementation(source, target).unwrap();
    let signature = &implementation.signature;
    let tests = parse_tests(tests, signature).unwrap();
    let space = generate_typed(signature.param_types(), 7, 100_000);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &space,
    )
}

#[test]
fn bounded_exhaustive_tests_determine_a_unique_behavior() {
    let result = inspect_bounded(
        "fn is_zero(n: i32) -> bool {
            assert!((0..=3).contains(&n));
            n == 0
        }",
        "is_zero",
        "#[test] fn cases() {
            assert_eq!(is_zero(0), true);
            assert_eq!(is_zero(1), false);
            assert_eq!(is_zero(2), false);
            assert_eq!(is_zero(3), false);
        }",
    );
    assert_eq!(result.metadata.input_domain_size, 4);
    assert_eq!(result.metadata.domains.len(), 1);
    assert_eq!(result.metadata.domains[0].parameter, "n");
    assert_eq!(result.metadata.domains[0].min, 0);
    assert_eq!(result.metadata.domains[0].max, 3);
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::Unique(example)) = result.sufficiency.evidence else {
        panic!("expected a unique representative");
    };
    assert_eq!(example.body, "(n == 0)");
    assert_eq!(example.truth_table, [true, false, false, false]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn bounded_negative_domain_and_body_literal() {
    let result = inspect_bounded(
        "fn is_minus_one(n: i32) -> bool {
            assert!((-2..=1).contains(&n));
            n == -1
        }",
        "is_minus_one",
        "#[test] fn cases() {
            assert_eq!(is_minus_one(-2), false);
            assert_eq!(is_minus_one(-1), true);
            assert_eq!(is_minus_one(0), false);
            assert_eq!(is_minus_one(1), false);
        }",
    );
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn integer_parameter_without_a_domain_is_unsupported() {
    let result = parse_implementation("fn f(n: i32) -> bool { true }", "f");
    assert!(matches!(result, Err(FrontendError::Unsupported(_))));
}

#[test]
fn guard_bounds_are_intersected_with_the_integer_type() {
    // The guard states 100..=200, but i8 ends at 127: the domain is
    // the satisfying set within the type, so the range clamps to
    // 100..=127.
    let implementation = parse_implementation(
        "fn f(n: i8) -> bool {
            assert!((100..=200).contains(&n));
            true
        }",
        "f",
    )
    .unwrap();
    assert!(matches!(
        implementation.signature.param_types()[0],
        contract_lens::ir::Ty::Int {
            min: 100,
            max: 127,
            ..
        }
    ));
}

#[test]
fn guard_referencing_an_unknown_name_is_unsupported() {
    let result = parse_implementation(
        "fn f(n: i32) -> bool {
            assert!((0..=3).contains(&m));
            true
        }",
        "f",
    );
    assert!(matches!(result, Err(FrontendError::Unsupported(_))));
}

#[test]
fn test_outside_the_domain_is_a_soundness_violation_not_a_rejection() {
    // Revised D8: the run proceeds; soundness reports the test as
    // asserting behavior outside the domain, and the other checks run
    // on the in-domain tests.
    let result = inspect_bounded(
        "fn is_zero(n: i32) -> bool {
            assert!((0..=3).contains(&n));
            n == 0
        }",
        "is_zero",
        "#[test] fn cases() {
            assert_eq!(is_zero(0), true);
            assert_eq!(is_zero(1), false);
            assert_eq!(is_zero(2), false);
            assert_eq!(is_zero(3), false);
            assert_eq!(is_zero(4), false);
        }",
    );
    assert_eq!(result.soundness.status, Violated);
    assert_eq!(
        result.soundness.evidence.outside_domain,
        vec![vec![Value::Int(4)]]
    );
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn guard_alone_determines_the_integer_domain() {
    // The precondition assert in the body is the only source of
    // the domain; nothing is declared anywhere else.
    let implementation = parse_implementation(
        "fn is_zero(n: i32) -> bool {
            assert!((0..=3).contains(&n));
            n == 0
        }",
        "is_zero",
    )
    .unwrap();
    assert!(matches!(
        implementation.signature.param_types()[0],
        contract_lens::ir::Ty::Int { min: 0, max: 3, .. }
    ));
    let signature = &implementation.signature;
    let tests = parse_tests(
        "#[test] fn cases() {
            assert_eq!(is_zero(0), true);
            assert_eq!(is_zero(1), false);
            assert_eq!(is_zero(2), false);
            assert_eq!(is_zero(3), false);
        }",
        signature,
    )
    .unwrap();
    let space = generate_typed(signature.param_types(), 7, 100_000);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let result = analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &space,
    );
    assert_eq!(result.metadata.input_domain_size, 4);
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn comparison_guards_determine_the_integer_domain() {
    let implementation = parse_implementation(
        "fn is_zero(n: i32) -> bool {
            assert!(n >= 0 && n <= 3, \"n out of range\");
            n == 0
        }",
        "is_zero",
    )
    .unwrap();
    assert!(matches!(
        implementation.signature.param_types()[0],
        contract_lens::ir::Ty::Int { min: 0, max: 3, .. }
    ));
}

#[test]
fn half_bounded_guard_is_unsupported() {
    let result = parse_implementation(
        "fn f(n: i32) -> bool {
            assert!(n >= 0);
            true
        }",
        "f",
    );
    assert!(matches!(result, Err(FrontendError::Unsupported(_))));
}

#[test]
fn bool_precondition_filters_the_domain() {
    // D17: (false, false) is outside the contract, so three tests
    // determine the behavior on the remaining domain.
    let result = inspect(
        "fn either(a: bool, b: bool) -> bool {
            assert!(a || b);
            a || b
        }",
        "either",
        "#[test] fn cases() {
            assert_eq!(either(false, true), true);
            assert_eq!(either(true, false), true);
            assert_eq!(either(true, true), true);
        }",
        7,
        100_000,
    );
    assert_eq!(result.metadata.input_domain_size, 3);
    assert_eq!(result.soundness.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::Unique(example)) = result.sufficiency.evidence else {
        panic!("expected a unique representative");
    };
    assert_eq!(example.truth_table, [true, true, true]);
}
