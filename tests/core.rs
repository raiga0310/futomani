//! Integration tests for the frontend, IR, and semantics: parsing the supported
//! subset, rejecting unsupported syntax, and evaluating truth tables.

use contract_lens::frontend::{FrontendError, parse_function, parse_tests};
use contract_lens::ir::Expr;

const IMPLEMENTATION: &str = include_str!("../examples/eligible/implementation.rs");
const SPECIFICATION: &str = include_str!("../examples/eligible/specification.rs");
const TESTS: &str = include_str!("../examples/eligible/tests.rs");

#[test]
fn parses_eligible_functions() {
    let implementation = parse_function(IMPLEMENTATION).unwrap();
    let spec = parse_function(SPECIFICATION).unwrap();
    assert_eq!(implementation.signature.name(), "eligible");
    assert_eq!(spec.signature.name(), "eligible_spec");
    assert_eq!(
        implementation.signature.params(),
        ["is_adult", "has_consent"]
    );
    assert_eq!(spec.signature.params(), implementation.signature.params());
    assert_eq!(implementation.body, Expr::Var(0));
    assert_eq!(
        spec.body,
        Expr::And(Box::new(Expr::Var(0)), Box::new(Expr::Var(1))),
    );
}

#[test]
fn rejects_unsupported_functions() {
    for source in [
        "fn f(a: bool) -> bool { a + a }",
        "fn f(a: bool) -> bool { let b = a; b }",
        "fn f(a: u32) -> bool { true }",
        "fn f(a: bool) -> bool { g(a) }",
        "fn f(a: bool) -> bool { a.clone() }",
        "fn f(a: bool) -> bool { loop {} }",
        "fn f<T>(a: bool) -> bool { a }",
        "fn f(a: bool) -> bool { unknown }",
        "fn f(a: bool) -> bool { a } fn g(a: bool) -> bool { a }",
    ] {
        assert!(
            matches!(parse_function(source), Err(FrontendError::Unsupported(reason)) if !reason.is_empty()),
            "{source}"
        );
    }
}

#[test]
fn distinguishes_parse_errors() {
    assert!(matches!(
        parse_function("fn f("),
        Err(FrontendError::Parse(_))
    ));
}

#[test]
fn extracts_eligible_test_cases() {
    let implementation = parse_function(IMPLEMENTATION).unwrap();
    let cases = parse_tests(TESTS, &implementation.signature).unwrap();
    assert_eq!(cases.len(), 2);
    assert_eq!(cases[0].inputs, [true, true]);
    assert!(cases[0].expected);
    assert_eq!(cases[1].inputs, [false, true]);
    assert!(!cases[1].expected);
}

#[test]
fn rejects_unsupported_test_forms() {
    let implementation = parse_function(IMPLEMENTATION).unwrap();
    for source in [
        "#[test] fn check() { assert_eq!(eligible(a, true), true); }",
        "#[test] fn check() { assert_eq!(eligible(true, true), !false); }",
        "#[test] fn check() { assert_eq!(other(true, true), true); }",
        "#[test] fn check() { assert_eq!(eligible(true), true); }",
        "#[test] fn check() { assert_eq!(eligible(true, true), true, \"message\"); }",
        "#[test] fn check() { assert!(eligible(true, true)); }",
        "#[test] fn check() { let a = true; assert_eq!(eligible(a, true), true); }",
        "#[test()] fn check() { assert_eq!(eligible(true, true), true); }",
        "fn check() { assert_eq!(eligible(true, true), true); }",
    ] {
        assert!(
            matches!(parse_tests(source, &implementation.signature), Err(FrontendError::Unsupported(reason)) if !reason.is_empty()),
            "{source}"
        );
    }
}
