//! Integration tests for the frontend, IR, and semantics: parsing the supported
//! subset, rejecting unsupported syntax, and evaluating truth tables.

use contract_lens::frontend::{FrontendError, parse_function, parse_implementation, parse_tests};
use contract_lens::ir::{Body, Expr, Value};

const IMPLEMENTATION: &str = include_str!("../examples/eligible/implementation.rs");
const TESTS: &str = include_str!("../examples/eligible/tests.rs");

#[test]
fn limits_implementation_nesting_before_parsing() {
    let nested = |depth| {
        format!(
            "fn f(_a: bool) -> bool {{ {}true{} }}",
            "(".repeat(depth),
            ")".repeat(depth)
        )
    };

    assert!(matches!(
        parse_implementation(&nested(300), "f"),
        Err(FrontendError::Unsupported(reason)) if reason == "nesting depth exceeds the maximum of 256"
    ));
    let implementation = parse_implementation(&nested(32), "f").unwrap();
    assert_eq!(implementation.body.unwrap(), Body::Bool(Expr::Lit(true)));
}

#[test]
fn ignores_delimiters_in_comments_and_literals() {
    let brackets = "([{".repeat(300);
    let source = format!(
        r###"
        // {brackets}
        /* /* nested comment */ {brackets} */
        fn helper() -> bool {{
            let _ = "\"{brackets}";
            let _ = r##"quote "# {brackets}"##;
            let _ = ['(', '[', '{{', '\'', '\u{{28}}'];
            true
        }}
        fn f(_a: bool) -> bool {{ true }}
        "###
    );
    let implementation = parse_implementation(&source, "f").unwrap();
    assert_eq!(implementation.body.unwrap(), Body::Bool(Expr::Lit(true)));
}

#[test]
fn parses_eligible_signature_and_boolean_bodies() {
    let implementation = parse_function(IMPLEMENTATION).unwrap();
    let conjunction = parse_function("fn f(a: bool, b: bool) -> bool { a && b }").unwrap();
    assert_eq!(implementation.signature.name(), "eligible");
    assert_eq!(
        implementation.signature.params(),
        ["is_adult", "has_consent"]
    );
    assert_eq!(implementation.body, Expr::Var(0));
    assert_eq!(
        conjunction.body,
        Expr::And(Box::new(Expr::Var(0)), Box::new(Expr::Var(1))),
    );
}

#[test]
fn rejects_unsupported_functions() {
    for source in [
        "fn f(a: bool) -> bool { a + a }",
        "fn f(a: bool) -> bool { let b = a; b }",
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
    assert_eq!(cases[0].inputs, [Value::Bool(true), Value::Bool(true)]);
    assert_eq!(cases[0].expected, Value::Bool(true));
    assert_eq!(cases[1].inputs, [Value::Bool(false), Value::Bool(true)]);
    assert_eq!(cases[1].expected, Value::Bool(false));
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
