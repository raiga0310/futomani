//! Integration tests for the three diagnostics and their evidence.

use futomani::{
    analyzer::{Analysis, SufficiencyEvidence, analyze, analyze_valued},
    candidate::{generate, generate_typed, generate_valued},
    contract::{
        DiagnosticStatus::{Inconsistent, Satisfied, Unknown, Unsupported, Violated},
        SkippedReason,
    },
    frontend::{FrontendError, parse_implementation, parse_tests, return_constants},
    ir::{IntDomain, Ty, Value},
};

const ELIGIBLE: &str = include_str!("../examples/eligible/implementation.rs");
const ELIGIBLE_TESTS: &str = include_str!("../examples/eligible/tests.rs");

fn inspect(source: &str, target: &str, tests: &str, nodes: usize, cap: usize) -> Analysis {
    let mut implementation = parse_implementation(source, target).unwrap();
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    let tests = parsed.cases;
    implementation.finalize_domains(&tests).unwrap();
    let signature = &implementation.signature;
    let space = generate(signature.arity(), nodes, cap);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &parsed.skipped,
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
    assert_eq!(result.consistency.status, Inconsistent);
    assert_eq!(result.consistency.evidence.duplicate_count, 1);
    let [conflict] = result.consistency.evidence.contradictions.as_slice() else {
        panic!("expected exactly one contradiction");
    };
    assert_eq!(conflict.inputs, [Value::Bool(true)]);
    assert_eq!(
        conflict.expected_values,
        [Value::Bool(false), Value::Bool(true)]
    );
    // Realisability is not run on an inconsistent suite: it stays
    // Unknown and says so, instead of reporting the tests as
    // unrealisable.
    assert_eq!(result.realisability.status, Unknown);
    assert!(
        result
            .realisability
            .reason
            .as_deref()
            .is_some_and(|reason| reason.contains("Not checked")),
        "{:?}",
        result.realisability.reason
    );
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
    // The tests are consistent; what fails is realisability, which
    // is a statement about the candidate class, not the suite.
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.realisability.status, Violated);
    assert!(result.realisability.reason.unwrap().contains("outside C_k"));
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
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.consistency.evidence.duplicate_count, 1);
    assert_eq!(result.consistency.evidence.contradictions, []);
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
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(example)) = result.sufficiency.evidence else {
        panic!("expected two distinguishing witnesses");
    };
    assert_eq!(example.witnesses, ["is_adult", "(is_adult && has_consent)"]);
    assert_eq!(example.inputs, [Value::Bool(true), Value::Bool(false)]);
    assert_eq!(example.outputs, [Value::Bool(true), Value::Bool(false)]);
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
    assert_eq!(failure.implementation_output, Value::Bool(false));
    assert_eq!(failure.expected, Value::Bool(true));
    assert_eq!(result.sufficiency.status, Satisfied);
}

#[test]
fn let_body_leaves_candidate_checks_available() {
    let result = inspect(
        "fn f(a: bool) -> bool { let b = a; b }",
        "f",
        "#[test] fn cases() { assert_eq!(f(true), true); }",
        1,
        100,
    );
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Violated);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn truncated_search_retains_witnesses_but_cannot_prove_uniqueness() {
    // Consistency never depends on the exploration: the suite is
    // consistent at every cap. What truncation limits is
    // realisability — at cap 0 nothing was visited, so it stays
    // Unknown rather than claiming the tests are unrealisable.
    for (cap, realisability, sufficiency) in [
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
        assert_eq!(result.consistency.status, Satisfied);
        assert_eq!(result.realisability.status, realisability);
        assert_eq!(result.sufficiency.status, sufficiency);
        assert_eq!(result.implementation_conformance.status, Satisfied);
    }
}

fn inspect_typed(source: &str, target: &str, tests: &str, nodes: usize, cap: usize) -> Analysis {
    let implementation = parse_implementation(source, target).unwrap();
    let signature = &implementation.signature;
    let parsed = parse_tests(tests, signature).unwrap();
    let tests = parsed.cases;
    let space = generate_typed(signature.param_types(), nodes, cap);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &parsed.skipped,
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
    assert_eq!(result.consistency.status, Satisfied);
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
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(example)) = result.sufficiency.evidence else {
        panic!("expected two distinguishing witnesses");
    };
    assert_eq!(example.witnesses, ["true", "(x == Some(true))"]);
    assert_eq!(example.inputs, [Value::Option(None)]);
    assert_eq!(example.outputs, [Value::Bool(true), Value::Bool(false)]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn option_match_body_conforms_and_keeps_candidate_checks() {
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
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn domain_above_the_row_cap_skips_only_the_candidate_checks() {
    // Four Option<bool> parameters have 3^4 = 81 assignments, past
    // the 64-row candidate cap. The signature still parses, the
    // space reports over-cap instead of enumerating, consistency
    // is still judged, and conformance still runs; only
    // realisability and sufficiency are Unsupported.
    let mut implementation = parse_implementation(
        "fn f(a: Option<bool>, b: Option<bool>, c: Option<bool>, d: Option<bool>) -> bool {
            true
        }",
        "f",
    )
    .unwrap();
    let parsed = parse_tests(
        "#[test] fn cases() {
            assert_eq!(f(None, None, None, None), true);
            assert_eq!(f(Some(true), None, None, None), true);
        }",
        &implementation.signature,
    )
    .unwrap();
    let tests = parsed.cases;
    implementation.finalize_domains(&tests).unwrap();
    let signature = &implementation.signature;
    let space = generate_typed(signature.param_types(), 7, 100_000);
    assert!(space.over_cap());
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let result = analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &parsed.skipped,
        &space,
    );
    assert_eq!(result.metadata.input_domain_size, 81);
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.realisability.status, Unsupported);
    assert_eq!(result.sufficiency.status, Unsupported);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn contradictions_are_reported_above_the_row_cap() {
    // Consistency is computed from the tests alone, without the
    // candidate rows, so a contradiction is found even when the
    // domain is far past the cap (the gcd field-test case lost
    // even this when the whole run was rejected).
    let mut implementation = parse_implementation(
        "fn f(a: Option<bool>, b: Option<bool>, c: Option<bool>, d: Option<bool>) -> bool {
            true
        }",
        "f",
    )
    .unwrap();
    let parsed = parse_tests(
        "#[test] fn cases() {
            assert_eq!(f(None, None, None, None), true);
            assert_eq!(f(None, None, None, None), false);
        }",
        &implementation.signature,
    )
    .unwrap();
    let tests = parsed.cases;
    implementation.finalize_domains(&tests).unwrap();
    let signature = &implementation.signature;
    let space = generate_typed(signature.param_types(), 7, 100_000);
    assert!(space.over_cap());
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let result = analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &parsed.skipped,
        &space,
    );
    assert_eq!(result.consistency.status, Inconsistent);
    assert_eq!(result.realisability.status, Unknown);
    assert_eq!(result.sufficiency.status, Unknown);
}

#[test]
fn valued_domain_above_the_row_cap_reports_consistency() {
    // Ten consecutive literals per parameter give each an inferred
    // partition of twelve rows (the literals, and one
    // representative outside each end); the product is 144.
    use std::fmt::Write as _;
    let mut tests = String::from("#[test] fn cases() {\n");
    for value in 0..10 {
        writeln!(tests, "    assert_eq!(pick({value}, {value}), {value});").unwrap();
    }
    tests.push('}');
    let result = inspect_valued("fn pick(a: i32, b: i32) -> i32 { a }", "pick", &tests);
    assert_eq!(result.metadata.input_domain_size, 144);
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.realisability.status, Unsupported);
    assert_eq!(result.sufficiency.status, Unsupported);
    assert_eq!(result.implementation_conformance.status, Satisfied);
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
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::Unique(example)) = result.sufficiency.evidence else {
        panic!("expected a unique representative");
    };
    assert_eq!(example.body, "(c == Color::Red)");
    assert_eq!(example.truth_table, [true, false, false]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn enum_match_body_conforms_and_keeps_candidate_checks() {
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
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn enum_declaration_restrictions_are_enforced() {
    let variants = (0..65)
        .map(|index| format!("V{index}"))
        .collect::<Vec<_>>()
        .join(", ");
    let wide = format!("enum E {{ {variants} }} fn f(e: E) -> bool {{ true }}");
    for source in [
        // No variants at all.
        "enum E {} fn f(e: E) -> bool { true }",
        // Generics stay rejected.
        "enum E<T> { A } fn f(e: E<bool>) -> bool { true }",
        // A struct variant stays out.
        "enum E { A { x: i32 } } fn f(e: E) -> bool { true }",
        // A non-literal discriminant stays out.
        "enum E { A = 1 + 2, B } fn f(e: E) -> bool { true }",
        // Nested payloads, floats, and five or more fields stay out.
        "enum E { A(Vec<i32>) } fn f(e: E) -> bool { true }",
        "enum E { A(f64) } fn f(e: E) -> bool { true }",
        "enum E { A(i32, i32, i32, i32, i32) } fn f(e: E) -> bool { true }",
        // Sixty-five variants is past the cap of 64.
        wide.as_str(),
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
fn widened_enum_shapes_and_zero_arity_are_accepted() {
    for source in [
        "enum E { A(u8) } fn f(e: E) -> bool { true }",
        "enum E { A(&str) } fn f(e: E) -> bool { true }",
        "enum E { A(String) } fn f(e: E) -> bool { true }",
        "enum E { A(i32, bool) } fn f(e: E) -> bool { true }",
        "enum E { A, B, C, D, F, G, H, I, J } fn f(e: E) -> bool { true }",
        "enum E { A = 1, B = -2 } fn f(e: E) -> bool { true }",
        "fn f() -> bool { true }",
    ] {
        let implementation = parse_implementation(source, "f")
            .unwrap_or_else(|error| panic!("source must be accepted: {source}\n{error}"));
        assert!(
            implementation.body.is_ok(),
            "{source}: {:?}",
            implementation.body
        );
    }
}

#[test]
fn derived_enum_declarations_are_accepted() {
    let implementation = parse_implementation(
        "#[derive(Clone, Copy, PartialEq, Eq)]
         enum Tier { Free, Pro, Premium }
         fn discount_rate(age: i64, tier: Tier) -> i64 {
             if tier == Tier::Premium { 20 } else { 0 }
         }",
        "discount_rate",
    )
    .expect("a derive on the enum must parse");
    assert!(implementation.body.is_ok(), "{:?}", implementation.body);

    parse_implementation("pub enum E { A } fn f(e: E) -> bool { true }", "f")
        .expect("visibility on an enum is ignored");
}

#[test]
fn enum_tests_must_name_a_declared_variant() {
    let implementation = parse_implementation(ENUM_IMPL, "is_red").unwrap();
    let parsed = parse_tests(
        "#[test] fn cases() { assert_eq!(is_red(Color::Purple), true); }",
        &implementation.signature,
    )
    .unwrap();
    assert!(parsed.cases.is_empty(), "{:?}", parsed.cases);
    assert_eq!(parsed.skipped.len(), 1);
    assert_eq!(parsed.skipped[0].reason, SkippedReason::NonLiteralArguments);
}

fn inspect_bounded(source: &str, target: &str, tests: &str) -> Analysis {
    let mut implementation = parse_implementation(source, target).unwrap();
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    let tests = parsed.cases;
    implementation.finalize_domains(&tests).unwrap();
    let signature = &implementation.signature;
    let space = generate_typed(signature.param_types(), 7, 100_000);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &parsed.skipped,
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
    assert_eq!(result.consistency.status, Satisfied);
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
fn integer_parameter_without_a_guard_gets_an_inferred_domain() {
    // No guard and no literals anywhere: the partition has no cut
    // points, and its rows are the type's two extremes.
    let implementation = parse_implementation("fn f(n: i32) -> bool { true }", "f").unwrap();
    assert!(matches!(
        &implementation.signature.param_types()[0],
        Ty::Int {
            domain: IntDomain::Inferred { cuts, rows },
            ..
        } if cuts.is_empty() && *rows == [i128::from(i32::MIN), i128::from(i32::MAX)]
    ));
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
        Ty::Int {
            domain: IntDomain::Stated {
                min: 100,
                max: 127,
                ..
            },
            ..
        }
    ));
    // The stated span is partitioned, not enumerated: the cut
    // points are the clamped bounds, and one representative
    // samples the interior interval between them.
    assert_eq!(
        implementation.signature.param_types()[0].values(),
        [Value::Int(100), Value::Int(101), Value::Int(127)]
    );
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
fn test_outside_the_domain_is_a_consistency_violation_not_a_rejection() {
    // Revised D8: the run proceeds; consistency reports the test as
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
    assert_eq!(result.consistency.status, Violated);
    assert_eq!(
        result.consistency.evidence.outside_domain,
        vec![vec![Value::Int(4)]]
    );
    // The in-domain tests are still realisable and sufficient.
    assert_eq!(result.realisability.status, Satisfied);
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
        Ty::Int {
            domain: IntDomain::Stated { min: 0, max: 3, .. },
            ..
        }
    ));
    let signature = &implementation.signature;
    let parsed = parse_tests(
        "#[test] fn cases() {
            assert_eq!(is_zero(0), true);
            assert_eq!(is_zero(1), false);
            assert_eq!(is_zero(2), false);
            assert_eq!(is_zero(3), false);
        }",
        signature,
    )
    .unwrap();
    let tests = parsed.cases;
    let space = generate_typed(signature.param_types(), 7, 100_000);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let result = analyze(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &parsed.skipped,
        &space,
    );
    // Without finalization the cut points are the guard's bounds
    // and the body's 0: the rows are 0, the representative 1 of
    // the interior interval (0, 3), and 3. The test at 2 is inside
    // the stated span, so consistency accepts it; it becomes a
    // row only when finalization adds the test literals as cuts.
    assert_eq!(result.metadata.input_domain_size, 3);
    assert_eq!(result.consistency.status, Satisfied);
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
        Ty::Int {
            domain: IntDomain::Stated { min: 0, max: 3, .. },
            ..
        }
    ));
}

#[test]
fn half_bounded_guard_composes_with_inference() {
    // A one-sided guard no longer rejects the run: the guard stays
    // as a precondition condition and the parameter takes an
    // inferred partition from the literals in play. The literal 0
    // is the only cut point; -1 and 1 represent the intervals on
    // either side of it. The precondition filters -1 out of the
    // checked domain, but 1 stays — and the single test at 0 does
    // not pin the behavior there, so sufficiency fails on it.
    let result = inspect_bounded(
        "fn f(n: i32) -> bool {
            assert!(n >= 0);
            true
        }",
        "f",
        "\
#[test]
fn cases() {
    assert_eq!(f(0), true);
}
",
    );
    assert_eq!(result.metadata.inferred_domains.len(), 1);
    assert_eq!(result.metadata.inferred_domains[0].points, [-1, 0, 1]);
    assert_eq!(result.metadata.inferred_domains[0].cut_points, [0]);
    assert_eq!(result.metadata.input_domain_size, 2);
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(ambiguity)) = result.sufficiency.evidence else {
        panic!("expected two witnesses");
    };
    assert_eq!(ambiguity.inputs, [Value::Int(1)]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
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
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::Unique(example)) = result.sufficiency.evidence else {
        panic!("expected a unique representative");
    };
    assert_eq!(example.truth_table, [true, true, true]);
}

#[test]
fn inferred_domain_before_finalize_uses_body_literals_only() {
    // The body's comparisons contribute the cut points 13 and 20;
    // the rows add a representative for each non-empty interval
    // they split the u32 range into. Test literals join only when
    // finalize_domains runs.
    let implementation = parse_implementation(
        "fn is_teen(age: u32) -> bool { age > 13 && age < 20 }",
        "is_teen",
    )
    .unwrap();
    assert!(matches!(
        &implementation.signature.param_types()[0],
        Ty::Int {
            domain: IntDomain::Inferred { cuts, rows },
            ..
        } if *cuts == [13, 20] && *rows == [12, 13, 14, 20, 21]
    ));
}

#[test]
fn inferred_domain_merges_body_and_test_literals() {
    let result = inspect_bounded(
        "fn is_teen(age: u32) -> bool { age > 13 && age < 20 }",
        "is_teen",
        "#[test] fn cases() {
            assert_eq!(is_teen(10), false);
            assert_eq!(is_teen(13), true);
            assert_eq!(is_teen(19), true);
            assert_eq!(is_teen(20), false);
        }",
    );
    assert_eq!(result.metadata.domains.len(), 0);
    assert_eq!(result.metadata.inferred_domains.len(), 1);
    let inferred = &result.metadata.inferred_domains[0];
    assert_eq!(inferred.parameter, "age");
    // The cut points are the literals from the body and the tests;
    // the rows add one representative per non-empty interval.
    assert_eq!(inferred.cut_points, [10, 13, 19, 20]);
    assert_eq!(inferred.points, [9, 10, 11, 13, 14, 19, 20, 21]);
    assert_eq!(result.metadata.input_domain_size, 8);
    assert_eq!(result.consistency.status, Satisfied);
    // With ordering predicates in the grammar, range behaviors
    // are realisable in C_7 — and the first passing one disagrees
    // with the two-point behavior on the interval representative
    // 11, so the tests no longer determine one behavior.
    assert_eq!(result.realisability.status, Satisfied);
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(ambiguity)) = result.sufficiency.evidence else {
        panic!("expected two witnesses");
    };
    assert_eq!(
        ambiguity.witnesses,
        [
            "((age > 10) && (age <= 19))",
            "((age == 13) || (age == 19))",
        ]
    );
    assert_eq!(ambiguity.inputs, [Value::Int(11)]);
    assert_eq!(ambiguity.outputs, [Value::Bool(true), Value::Bool(false)]);
    // Ordering comparisons now lower, so conformance evaluates the
    // body. `age > 13` is false at 13, and that test expects true.
    assert_eq!(result.implementation_conformance.status, Violated);
    let failure = result
        .implementation_conformance
        .evidence
        .as_ref()
        .expect("the test at 13 disagrees with the body");
    assert_eq!(failure.inputs, [Value::Int(13)]);
}

#[test]
fn interval_representative_distinguishes_behaviors_at_seven_nodes() {
    // The representative 11 samples the interval (10, 13). The
    // range behavior (age > 10) && (age <= 19) and the two-point
    // behavior agree on every tested value but disagree at 11,
    // and both are in C_7 now that ordering predicates are atoms —
    // under point predicates alone, no distinguishing behavior
    // existed at seven nodes.
    let result = inspect_bounded(
        "fn is_teen(age: u32) -> bool { age > 13 && age < 20 }",
        "is_teen",
        "#[test] fn cases() {
            assert_eq!(is_teen(10), false);
            assert_eq!(is_teen(13), true);
            assert_eq!(is_teen(19), true);
            assert_eq!(is_teen(20), false);
        }",
    );
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(ambiguity)) = result.sufficiency.evidence else {
        panic!("expected two witnesses");
    };
    assert_eq!(ambiguity.inputs, [Value::Int(11)]);
    assert_eq!(ambiguity.outputs, [Value::Bool(true), Value::Bool(false)]);
}

#[test]
fn inferred_domain_from_test_literals_only() {
    // The body compares nothing; the tests' 5 and 9 are the whole
    // cut-point set. The rows add the representatives of the
    // intervals below, between, and above them.
    let result = inspect_bounded(
        "fn f(n: i32) -> bool { true }",
        "f",
        "#[test] fn cases() {
            assert_eq!(f(5), true);
            assert_eq!(f(9), true);
        }",
    );
    let inferred = &result.metadata.inferred_domains[0];
    assert_eq!(inferred.cut_points, [5, 9]);
    assert_eq!(inferred.points, [4, 5, 6, 9, 10]);
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(ambiguity)) = result.sufficiency.evidence else {
        panic!("expected two witnesses");
    };
    // The constant-true behavior and (n >= 5) agree on both tests
    // and first disagree at the representative below the span.
    assert_eq!(ambiguity.inputs, [Value::Int(4)]);
}

#[test]
fn consecutive_literals_sample_both_outer_intervals() {
    // Consecutive cut points have no interval between them, but
    // the intervals outside the span still get representatives.
    let result = inspect_bounded(
        "fn f(n: i32) -> bool { n == 5 || n == 6 }",
        "f",
        "#[test] fn cases() {
            assert_eq!(f(5), true);
            assert_eq!(f(6), true);
        }",
    );
    let inferred = &result.metadata.inferred_domains[0];
    assert_eq!(inferred.cut_points, [5, 6]);
    assert_eq!(inferred.points, [4, 5, 6, 7]);
}

#[test]
fn stated_and_inferred_domains_coexist() {
    let result = inspect_bounded(
        "fn f(a: i32, b: i32) -> bool {
            assert!((0..=3).contains(&a));
            b == 7
        }",
        "f",
        "#[test] fn cases() {
            assert_eq!(f(0, 7), true);
            assert_eq!(f(1, 8), false);
        }",
    );
    assert_eq!(result.metadata.domains.len(), 1);
    assert_eq!(result.metadata.domains[0].parameter, "a");
    assert_eq!(result.metadata.inferred_domains.len(), 1);
    let inferred = &result.metadata.inferred_domains[0];
    assert_eq!(inferred.parameter, "b");
    assert_eq!(inferred.cut_points, [7, 8]);
    assert_eq!(inferred.points, [6, 7, 8, 9]);
    // a's stated span is cut at every tested value (rows 0..=3);
    // b's partition has four rows.
    assert_eq!(result.metadata.input_domain_size, 16);
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

fn inspect_valued(source: &str, target: &str, tests: &str) -> Analysis {
    let mut implementation = parse_implementation(source, target).unwrap();
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    let tests = parsed.cases;
    implementation.finalize_domains(&tests).unwrap();
    let signature = &implementation.signature;
    let constants = return_constants(signature, &tests, &implementation.body);
    let space = generate_valued(
        signature.param_types(),
        signature.return_ty(),
        &constants,
        7,
        100_000,
    );
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze_valued(
        signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &parsed.skipped,
        &space,
    )
}

#[test]
fn valued_int_return_is_determined_by_its_tests() {
    let result = inspect_valued(
        "fn classify(n: i32) -> i32 {
            assert!((0..=2).contains(&n));
            if n == 0 { 10 } else { 20 }
        }",
        "classify",
        "\
#[test]
fn cases() {
    assert_eq!(classify(0), 10);
    assert_eq!(classify(1), 20);
    assert_eq!(classify(2), 20);
}
",
    );
    assert_eq!(result.metadata.signature, "fn classify(n: i32) -> i32");
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::UniqueValued(example)) = &result.sufficiency.evidence else {
        panic!(
            "expected a valued representative, got {:?}",
            result.sufficiency.evidence
        );
    };
    assert_eq!(example.body, "if (n == 0) { 10 } else { 20 }");
    assert_eq!(
        example.outputs,
        [Value::Int(10), Value::Int(20), Value::Int(20)]
    );
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn valued_enum_return_swaps_variants() {
    let result = inspect_valued(
        "enum Light {
            Red,
            Green,
        }

        fn next(l: Light) -> Light {
            if l == Light::Red { Light::Green } else { Light::Red }
        }",
        "next",
        "\
#[test]
fn cases() {
    assert_eq!(next(Light::Red), Light::Green);
    assert_eq!(next(Light::Green), Light::Red);
}
",
    );
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::UniqueValued(example)) = &result.sufficiency.evidence else {
        panic!(
            "expected a valued representative, got {:?}",
            result.sufficiency.evidence
        );
    };
    assert_eq!(
        example.body,
        "if (l == Light::Red) { Light::Green } else { Light::Red }"
    );
    assert_eq!(
        example.outputs,
        [
            Value::Variant("Light::Green".to_string()),
            Value::Variant("Light::Red".to_string())
        ]
    );
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn valued_option_return_from_a_bool_parameter() {
    let result = inspect_valued(
        "fn wrap(a: bool) -> Option<bool> {
            if a { Some(true) } else { None }
        }",
        "wrap",
        "\
#[test]
fn cases() {
    assert_eq!(wrap(false), None);
    assert_eq!(wrap(true), Some(true));
}
",
    );
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::UniqueValued(example)) = &result.sufficiency.evidence else {
        panic!(
            "expected a valued representative, got {:?}",
            result.sufficiency.evidence
        );
    };
    assert_eq!(example.body, "if a { Some(true) } else { None }");
    assert_eq!(
        example.outputs,
        [Value::Option(None), Value::Option(Some(true))]
    );
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn valued_passthrough_is_a_candidate_leaf() {
    let result = inspect_valued(
        "fn identity(x: Option<bool>) -> Option<bool> {
            x
        }",
        "identity",
        "\
#[test]
fn cases() {
    assert_eq!(identity(None), None);
    assert_eq!(identity(Some(true)), Some(true));
}
",
    );
    assert_eq!(result.consistency.status, Satisfied);
    // The passthrough and an if that agrees on both tested rows
    // differ at Some(false), which no test pins down.
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(example)) = &result.sufficiency.evidence else {
        panic!(
            "expected a distinguishing test, got {:?}",
            result.sufficiency.evidence
        );
    };
    assert_eq!(example.inputs, [Value::Option(Some(false))]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn valued_behavior_beyond_seven_nodes_is_not_realised() {
    // The body chains two conditionals (twelve nodes), so it passes
    // its own tests while no candidate in C_7 realises them.
    let result = inspect_valued(
        "fn step(n: i32) -> i32 {
            assert!((0..=2).contains(&n));
            if n == 0 { 1 } else if n == 1 { 2 } else { 3 }
        }",
        "step",
        "\
#[test]
fn cases() {
    assert_eq!(step(0), 1);
    assert_eq!(step(1), 2);
    assert_eq!(step(2), 3);
}
",
    );
    // Consistent tests, but no candidate in C_7 realises them:
    // that is realisability's verdict, not consistency's.
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.realisability.status, Violated);
    assert_eq!(result.sufficiency.status, Unknown);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn valued_conformance_reports_the_first_failing_value() {
    let result = inspect_valued(
        "fn classify(n: i32) -> i32 {
            assert!((0..=2).contains(&n));
            if n == 0 { 10 } else { 99 }
        }",
        "classify",
        "\
#[test]
fn cases() {
    assert_eq!(classify(0), 10);
    assert_eq!(classify(1), 20);
    assert_eq!(classify(2), 20);
}
",
    );
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Violated);
    let failure = result
        .implementation_conformance
        .evidence
        .as_ref()
        .expect("a failing test");
    assert_eq!(failure.inputs, [Value::Int(1)]);
    assert_eq!(failure.implementation_output, Value::Int(99));
    assert_eq!(failure.expected, Value::Int(20));
}

#[test]
fn valued_match_body_conforms_to_its_tests() {
    let result = inspect_valued(
        "fn classify(n: i32) -> i32 {
            assert!((0..=2).contains(&n));
            match n {
                0 => 10,
                _ => 20,
            }
        }",
        "classify",
        "\
#[test]
fn cases() {
    assert_eq!(classify(0), 10);
    assert_eq!(classify(1), 20);
    assert_eq!(classify(2), 20);
}
",
    );
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn negative_cases_eliminate_candidates() {
    // assert_ne!(f(true), false) rules out every candidate that
    // answers false at true, but leaves constant-true and identity
    // standing: they disagree at false, so sufficiency fails with
    // that input as the distinguishing one.
    let result = inspect(
        "fn f(a: bool) -> bool { a }",
        "f",
        "#[test] fn cases() { assert_ne!(f(true), false); }",
        7,
        100_000,
    );
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Violated);
    let Some(SufficiencyEvidence::Ambiguous(example)) = result.sufficiency.evidence else {
        panic!("expected distinguishing witnesses");
    };
    assert_eq!(example.inputs, [Value::Bool(false)]);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn positive_and_negative_cases_together_can_pin_a_behavior() {
    let result = inspect(
        "fn f(a: bool) -> bool { a }",
        "f",
        "#[test] fn cases() {
            assert_eq!(f(true), true);
            assert_ne!(f(false), true);
        }",
        7,
        100_000,
    );
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.sufficiency.status, Satisfied);
    let Some(SufficiencyEvidence::Unique(example)) = result.sufficiency.evidence else {
        panic!("expected a unique representative");
    };
    assert_eq!(example.body, "a");
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn requiring_and_excluding_one_value_is_inconsistent() {
    let result = inspect(
        "fn f(a: bool) -> bool { a }",
        "f",
        "#[test] fn cases() {
            assert_eq!(f(true), true);
            assert_ne!(f(true), true);
        }",
        7,
        100_000,
    );
    assert_eq!(result.consistency.status, Inconsistent);
    let [conflict] = result.consistency.evidence.contradictions.as_slice() else {
        panic!("expected exactly one contradiction");
    };
    assert_eq!(conflict.inputs, [Value::Bool(true)]);
    assert_eq!(conflict.expected_values, [Value::Bool(true)]);
    assert_eq!(conflict.excluded_values, [Value::Bool(true)]);
    assert_eq!(result.sufficiency.status, Unknown);
}

#[test]
fn a_negative_case_fails_conformance_on_the_excluded_value() {
    let result = inspect(
        "fn f(a: bool) -> bool { a }",
        "f",
        "#[test] fn cases() { assert_ne!(f(true), true); }",
        7,
        100_000,
    );
    assert_eq!(result.implementation_conformance.status, Violated);
    let failure = result
        .implementation_conformance
        .evidence
        .expect("a failing test");
    assert!(failure.negative);
    assert_eq!(failure.inputs, [Value::Bool(true)]);
    assert_eq!(failure.implementation_output, Value::Bool(true));
    assert_eq!(failure.expected, Value::Bool(true));
}

#[test]
fn an_unreadable_suite_does_not_earn_empty_suite_verdicts() {
    // Redesign D28: the tests mention f, but none can be read — a
    // macro generates one, the other asserts through a loop
    // variable. Soundness and sufficiency stay Unknown and say why,
    // instead of the Satisfied / Violated pair an empty suite gets.
    let result = inspect(
        "fn f(a: bool) -> bool { a }",
        "f",
        "macro_rules! gen {
            () => { #[test] fn generated() { assert_eq!(f(true), true); } }
        }
        #[test] fn table() { while false { assert!(f(true)); } }",
        7,
        100_000,
    );
    assert_eq!(result.consistency.status, Unknown);
    assert!(
        result
            .consistency
            .reason
            .as_deref()
            .is_some_and(|reason| reason.contains("No readable tests")),
        "{:?}",
        result.consistency.reason
    );
    assert_eq!(result.realisability.status, Unknown);
    assert_eq!(result.sufficiency.status, Unknown);
    assert_eq!(result.metadata.skipped_tests.len(), 2);
    assert_eq!(
        result.metadata.skipped_tests[0].reason,
        SkippedReason::MacroGenerated
    );
    assert_eq!(
        result.metadata.skipped_tests[1].reason,
        SkippedReason::NonLiteralArguments
    );
    // Conformance still runs: it evaluates the body against the
    // readable cases, of which there are none.
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn a_partially_readable_suite_reports_its_skips_and_proceeds() {
    let result = inspect(
        "fn f(a: bool) -> bool { a }",
        "f",
        "#[test] fn cases() {
            assert_eq!(f(true), true);
            assert_eq!(f(a), false);
        }",
        7,
        100_000,
    );
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.metadata.skipped_tests.len(), 1);
    assert_eq!(
        result.metadata.skipped_tests[0].reason,
        SkippedReason::NonLiteralArguments
    );
    assert_eq!(
        result.metadata.skipped_tests[0].test.as_deref(),
        Some("cases")
    );
}
