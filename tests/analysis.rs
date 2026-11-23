//! Integration tests for candidate generation and the four analyzer checks,
//! including the eligible example's sufficiency counterexample.

use std::collections::HashSet;

use contract_lens::analyzer::analyze;
use contract_lens::candidate::generate;
use contract_lens::contract::{DiagnosticStatus, TestCase};
use contract_lens::frontend::{parse_function, parse_tests};
use contract_lens::ir::{Expr, Function, node_count, render_expr};
use contract_lens::semantics::{eval, inputs, truth_table};

use DiagnosticStatus::{Inconsistent, Satisfied, Unknown, Unsupported, Violated};

fn eligible() -> (Function, Function, Vec<TestCase>) {
    let implementation =
        parse_function(include_str!("../examples/eligible/implementation.rs")).unwrap();
    let specification =
        parse_function(include_str!("../examples/eligible/specification.rs")).unwrap();
    let tests = parse_tests(
        include_str!("../examples/eligible/tests.rs"),
        &implementation.signature,
    )
    .unwrap();
    (implementation, specification, tests)
}

#[test]
fn generation_is_deterministic_and_deduplicates_by_truth_table() {
    // At size two, the three leaves and their negations yield all four unary functions.
    let space = generate(1, 2, 6);
    assert_eq!(space, generate(1, 2, 6));
    assert!(!space.truncated());
    assert_eq!(space.generated_count(), 6);
    let tables: Vec<_> = space
        .candidates()
        .iter()
        .map(|expr| truth_table(expr, 1))
        .collect();
    assert_eq!(
        tables,
        [[false, false], [true, true], [false, true], [true, false]]
    );
    assert_eq!(tables.iter().collect::<HashSet<_>>().len(), 4);
    assert!(space.candidates().iter().all(|expr| node_count(expr) <= 2));
}

#[test]
fn cap_counts_duplicate_syntax_and_only_truncates_when_more_remains() {
    // Three leaves, three negations, then three double negations and 18 binary forms.
    assert!(!generate(1, 3, 27).truncated());
    let capped = generate(1, 3, 26);
    assert!(capped.truncated());
    assert_eq!(capped.generated_count(), 26);
    assert_eq!(capped.candidates().len(), 4);
    assert!(!generate(1, 0, 0).truncated());
    assert!(generate(1, 1, 0).truncated());
}

#[test]
fn eligible_has_a_deterministic_witness_and_conformance_counterexample() {
    let (implementation, specification, tests) = eligible();
    let space = generate(2, 7, 100_000);
    let result = analyze(&implementation, &specification, &tests, &space);
    assert_eq!(
        result,
        analyze(&implementation, &specification, &tests, &space)
    );
    assert_eq!(result.signature_compatibility.status, Satisfied);
    assert_eq!(result.test_consistency.status, Satisfied);
    assert_eq!(result.conformance.status, Violated);
    let mismatch = result.conformance.evidence.unwrap();
    assert_eq!(mismatch.inputs, [true, false]);
    assert!(mismatch.impl_output);
    assert!(!mismatch.spec_output);
    assert_eq!(result.sufficiency.status, Violated);
    let witness = result.sufficiency.evidence.unwrap();
    assert_eq!(witness.candidate, Expr::Var(0));
    assert_eq!(witness.body, "is_adult");
    assert!(witness.passes_all_tests);
    assert!(
        tests
            .iter()
            .all(|test| eval(&witness.candidate, &test.inputs) == test.expected)
    );
    assert_eq!(
        truth_table(&witness.candidate, 2),
        [false, false, true, true]
    );
    assert_eq!(
        truth_table(&specification.body, 2),
        [false, false, false, true]
    );
    assert!(witness.candidate_output);
    assert_eq!(
        witness.suggested_test,
        TestCase {
            inputs: vec![true, false],
            expected: false
        }
    );
}

#[test]
fn full_suite_is_sufficient_and_spec_conforms_to_itself() {
    let (implementation, specification, _) = eligible();
    let space = generate(2, 5, 100_000);
    let tests: Vec<_> = inputs(2)
        .map(|inputs| TestCase {
            expected: eval(&specification.body, &inputs),
            inputs,
        })
        .collect();
    let result = analyze(&implementation, &specification, &tests, &space);
    assert_eq!(result.sufficiency.status, Satisfied);
    assert_eq!(result.sufficiency.evidence, None);
    let result = analyze(&specification, &specification, &tests, &space);
    assert_eq!(result.conformance.status, Satisfied);
    assert_eq!(result.conformance.evidence, None);
}

#[test]
fn reports_test_inconsistency() {
    let (implementation, specification, mut tests) = eligible();
    tests.push(TestCase {
        inputs: vec![true, false],
        expected: true,
    });
    let result = analyze(
        &implementation,
        &specification,
        &tests,
        &generate(2, 3, 100),
    );
    assert_eq!(result.test_consistency.status, Inconsistent);
    assert_eq!(result.test_consistency.evidence.len(), 3);
    let contradiction = &result.test_consistency.evidence[2];
    assert_eq!(contradiction.inputs, [true, false]);
    assert!(contradiction.expected);
    assert!(!contradiction.spec_output);
}

#[test]
fn compatibility_search_is_scoped_and_accepts_different_parameter_names() {
    let (implementation, _, tests) = eligible();
    let specification = parse_function("fn spec(a: bool, b: bool) -> bool { a && b }").unwrap();
    let compatible = analyze(
        &implementation,
        &specification,
        &tests,
        &generate(2, 3, 100),
    );
    assert_eq!(compatible.signature_compatibility.status, Satisfied);
    assert_eq!(
        compatible.metadata.signature,
        "fn eligible(is_adult: bool, has_consent: bool) -> bool"
    );
    let bounded = analyze(
        &implementation,
        &specification,
        &tests,
        &generate(2, 1, 100),
    );
    assert_eq!(bounded.signature_compatibility.status, Violated);
    assert!(
        bounded
            .signature_compatibility
            .reason
            .unwrap()
            .contains("No candidate in C_k")
    );
}

#[test]
fn incompatible_arity_skips_relational_checks() {
    let (implementation, _, tests) = eligible();
    let specification = parse_function("fn spec(a: bool) -> bool { a }").unwrap();
    let result = analyze(
        &implementation,
        &specification,
        &tests,
        &generate(2, 3, 100),
    );
    assert_eq!(result.signature_compatibility.status, Violated);
    assert_eq!(result.test_consistency.status, Unsupported);
    assert_eq!(result.conformance.status, Unsupported);
    assert_eq!(result.sufficiency.status, Unsupported);
    assert_eq!(result.metadata.verified.len(), 1);
    assert_eq!(result.metadata.not_verified.len(), 3);
}

#[test]
fn truncation_leaves_unresolved_candidate_checks_unknown() {
    let (implementation, specification, tests) = eligible();
    let result = analyze(&implementation, &specification, &tests, &generate(2, 7, 1));
    assert!(result.metadata.truncated);
    assert_eq!(result.metadata.generated_count, 1);
    assert_eq!(result.signature_compatibility.status, Unknown);
    assert_eq!(result.sufficiency.status, Unknown);
    assert_eq!(result.conformance.status, Violated);

    let result = analyze(&implementation, &specification, &tests, &generate(2, 7, 3));
    assert!(result.metadata.truncated);
    assert_eq!(result.sufficiency.status, Violated);
    assert!(result.sufficiency.evidence.is_some());
}

#[test]
fn renders_a_candidate_body_with_rust_grouping() {
    let function = parse_function("fn f(a: bool, b: bool) -> bool { !(a || b) && !!a }").unwrap();
    let rendered = render_expr(&function.body, function.signature.params());
    assert_eq!(rendered, "(!(a || b) && !!a)");
    let round_trip =
        parse_function(&format!("fn f(a: bool, b: bool) -> bool {{ {rendered} }}")).unwrap();
    assert_eq!(function, round_trip);
}
