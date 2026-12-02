//! Integration tests for the frontend, IR, and semantics: parsing the supported
//! subset, rejecting unsupported syntax, and evaluating truth tables.

use contract_lens::contract::{ParsedTests, SkippedReason};
use contract_lens::frontend::{
    FrontendError, parse_embedded_tests, parse_function, parse_implementation, parse_tests,
};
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
    let parsed = parse_tests(TESTS, &implementation.signature).unwrap();
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    let cases = parsed.cases;
    assert_eq!(cases.len(), 2);
    assert_eq!(cases[0].inputs, [Value::Bool(true), Value::Bool(true)]);
    assert_eq!(cases[0].expected, Value::Bool(true));
    assert!(!cases[0].negative);
    assert_eq!(cases[1].inputs, [Value::Bool(false), Value::Bool(true)]);
    assert_eq!(cases[1].expected, Value::Bool(false));
}

fn read(source: &str) -> ParsedTests {
    let implementation = parse_function(IMPLEMENTATION).unwrap();
    parse_tests(source, &implementation.signature).unwrap()
}

#[test]
fn reads_the_assertion_forms_of_real_test_code() {
    let parsed = read(
        "#[test] fn check() {
            assert_eq!(eligible(true, true), true);
            assert_eq!(false, eligible(false, true));
            assert_eq!(eligible(true, false), false, \"adults need consent\");
            assert_ne!(eligible(true, true), false);
            assert_ne!(true, eligible(false, false));
            assert!(eligible(true, true));
            assert!(!eligible(false, false));
        }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    let summary: Vec<(&[Value], &Value, bool)> = parsed
        .cases
        .iter()
        .map(|case| (case.inputs.as_slice(), &case.expected, case.negative))
        .collect();
    assert_eq!(
        summary,
        [
            (
                [Value::Bool(true), Value::Bool(true)].as_slice(),
                &Value::Bool(true),
                false
            ),
            (
                [Value::Bool(false), Value::Bool(true)].as_slice(),
                &Value::Bool(false),
                false
            ),
            (
                [Value::Bool(true), Value::Bool(false)].as_slice(),
                &Value::Bool(false),
                false
            ),
            (
                [Value::Bool(true), Value::Bool(true)].as_slice(),
                &Value::Bool(false),
                true
            ),
            (
                [Value::Bool(false), Value::Bool(false)].as_slice(),
                &Value::Bool(true),
                true
            ),
            (
                [Value::Bool(true), Value::Bool(true)].as_slice(),
                &Value::Bool(true),
                false
            ),
            (
                [Value::Bool(false), Value::Bool(false)].as_slice(),
                &Value::Bool(false),
                false
            ),
        ]
    );
}

#[test]
fn resolves_use_aliases_including_nested_modules() {
    let parsed = read(
        "use crate::eligible as elig;
         #[test] fn check() { assert_eq!(elig(true, true), true); }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(parsed.cases.len(), 1);
    assert_eq!(
        parsed.cases[0].inputs,
        [Value::Bool(true), Value::Bool(true)]
    );

    let parsed = read(
        "mod outer {
            pub mod inner {
                use super::super::eligible as elig;
                #[test] fn check() { assert_eq!(elig(true, false), false); }
            }
        }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(parsed.cases.len(), 1);
    assert_eq!(
        parsed.cases[0].inputs,
        [Value::Bool(true), Value::Bool(false)]
    );
}

#[test]
fn inlines_single_assertion_helpers() {
    let parsed = read(
        "fn check(adult: bool, consent: bool, expected: bool) {
            assert_eq!(eligible(adult, consent), expected);
        }
        #[test] fn cases() {
            check(true, true, true);
            check(false, true, false);
        }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(parsed.cases.len(), 2);
    assert_eq!(
        parsed.cases[0].inputs,
        [Value::Bool(true), Value::Bool(true)]
    );
    assert_eq!(parsed.cases[0].expected, Value::Bool(true));
    assert_eq!(
        parsed.cases[1].inputs,
        [Value::Bool(false), Value::Bool(true)]
    );
    assert_eq!(parsed.cases[1].expected, Value::Bool(false));
}

#[test]
fn skips_tests_that_mention_the_target_without_failing_the_file() {
    for (source, reason) in [
        (
            "#[test] fn check() { assert_eq!(eligible(a, true), true); }",
            SkippedReason::NonLiteralArguments,
        ),
        (
            "#[test] fn check() { assert_eq!(eligible(true, true), !false); }",
            SkippedReason::NonLiteralArguments,
        ),
        (
            "#[test] fn check() { let a = other(); assert_eq!(eligible(a, true), true); }",
            SkippedReason::NonLiteralArguments,
        ),
        (
            "#[test] fn check() { assert_eq!(eligible(true), true); }",
            SkippedReason::UnsupportedAssertion,
        ),
        (
            "#[test] fn check() { assert_eq!(eligible(true, true) == true, true); }",
            SkippedReason::UnsupportedAssertion,
        ),
        (
            "#[test] fn check() { assert!(eligible(true, true) && true); }",
            SkippedReason::UnsupportedAssertion,
        ),
        (
            "#[test] #[should_panic] fn check() { assert!(eligible(true, true)); }",
            SkippedReason::ShouldPanic,
        ),
        (
            "#[quickcheck] fn check(a: bool) { assert!(eligible(a, true)); }",
            SkippedReason::PropertyTest,
        ),
        (
            "#[test] fn check(a: bool) { assert!(eligible(a, true)); }",
            SkippedReason::PropertyTest,
        ),
        (
            "fn check_both() {
                assert_eq!(eligible(true, true), true);
                assert_eq!(eligible(false, true), false);
            }
            #[test] fn cases() { check_both(); }",
            SkippedReason::UnsupportedAssertion,
        ),
        (
            "macro_rules! gen {
                () => { #[test] fn generated() { assert_eq!(eligible(true, true), true); } }
            }",
            SkippedReason::MacroGenerated,
        ),
    ] {
        let parsed = read(source);
        assert!(parsed.cases.is_empty(), "{source}");
        assert_eq!(parsed.skipped.len(), 1, "{source}: {:?}", parsed.skipped);
        assert_eq!(parsed.skipped[0].reason, reason, "{source}");
    }
}

#[test]
fn ignores_tests_and_helpers_for_other_functions() {
    let parsed = read(
        "fn other(a: bool) -> bool { a }
         #[test] fn check() { assert_eq!(other(true), true); }
         #[test] fn empty() {}",
    );
    assert!(parsed.cases.is_empty(), "{:?}", parsed.cases);
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
}

#[test]
fn malformed_test_sources_stay_fatal() {
    let implementation = parse_function(IMPLEMENTATION).unwrap();
    assert!(matches!(
        parse_tests("#[test] fn check() {", &implementation.signature),
        Err(FrontendError::Parse(_))
    ));
}

#[test]
fn resolves_literal_lets_tuple_destructure_and_bound_calls() {
    let parsed = read(
        "#[test] fn literals() {
            let adult = true;
            let consent = false;
            assert_eq!(eligible(adult, consent), false);
        }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(
        parsed.cases[0].inputs,
        [Value::Bool(true), Value::Bool(false)]
    );
    assert_eq!(parsed.cases[0].expected, Value::Bool(false));

    let parsed = read(
        "#[test] fn destructure() {
            let (adult, consent, expected) = (true, true, true);
            assert_eq!(expected, eligible(adult, consent));
        }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(
        parsed.cases[0].inputs,
        [Value::Bool(true), Value::Bool(true)]
    );
    assert_eq!(parsed.cases[0].expected, Value::Bool(true));

    let parsed = read(
        "#[test] fn bound_call() {
            let output = eligible(false, true);
            let expected = false;
            assert_eq!(expected, output);
            assert!(!output);
        }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(parsed.cases.len(), 2);
    assert!(parsed.cases.iter().all(|case| {
        case.inputs == [Value::Bool(false), Value::Bool(true)]
            && case.expected == Value::Bool(false)
    }));
}

#[test]
fn expands_literal_for_tables_including_helpers_and_partial_rows() {
    let parsed = read(
        "fn check(adult: bool, expected: bool) {
            assert_eq!(eligible(adult, true), expected);
        }
        #[test] fn via_helper() {
            let expected = true;
            check(expected, expected);
            let cases = [(true, true), (false, false)];
            for (adult, expected) in cases.iter() {
                check(adult, expected);
            }
        }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(parsed.cases.len(), 3);
    assert_eq!(
        parsed.cases[0].inputs,
        [Value::Bool(true), Value::Bool(true)]
    );
    assert_eq!(parsed.cases[1].expected, Value::Bool(true));
    assert_eq!(
        parsed.cases[2].inputs,
        [Value::Bool(false), Value::Bool(true)]
    );
    assert_eq!(parsed.cases[2].expected, Value::Bool(false));

    let parsed = read(
        "#[test] fn reference_rows() {
            for &(adult, consent) in [(true, false)].iter() {
                assert_eq!(eligible(adult, consent), false);
            }
        }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(
        parsed.cases[0].inputs,
        [Value::Bool(true), Value::Bool(false)]
    );

    let parsed = read(
        "#[test] fn partial_row() {
            assert_eq!(eligible(true, true), true);
            for adult in [true, unknown, false] {
                assert!(eligible(adult, true));
            }
        }",
    );
    assert_eq!(parsed.cases.len(), 3);
    assert_eq!(parsed.skipped.len(), 1);
    assert_eq!(parsed.skipped[0].reason, SkippedReason::NonLiteralArguments);
}

#[test]
fn skips_iterator_adapters_while_loops_and_unexpanded_macros() {
    let parsed = read(
        "#[test] fn adapters() {
            for adult in [true].into_iter().map(|adult| adult) {
                assert!(eligible(adult, true));
            }
        }",
    );
    assert!(parsed.cases.is_empty(), "{:?}", parsed.cases);
    assert_eq!(parsed.skipped.len(), 1);
    assert_eq!(parsed.skipped[0].reason, SkippedReason::NonLiteralArguments);

    let parsed = read(
        "#[test] fn closed_loop() {
            while false { assert!(eligible(true, true)); }
        }",
    );
    assert!(parsed.cases.is_empty(), "{:?}", parsed.cases);
    assert_eq!(parsed.skipped[0].reason, SkippedReason::NonLiteralArguments);

    let parsed = read(
        "macro_rules! gen {
            ($($name:ident: $inputs:expr,)*) => {
                $(
                    #[test]
                    fn $name() {
                        let (adult, expected) = $inputs;
                        assert_eq!(eligible(adult, true), expected);
                    }
                )*
            };
        }
        gen! { one: (true, true), }",
    );
    assert!(parsed.cases.is_empty(), "{:?}", parsed.cases);
    assert_eq!(parsed.skipped.len(), 1);
    assert_eq!(parsed.skipped[0].reason, SkippedReason::MacroGenerated);
}

#[test]
fn loop_bindings_do_not_leak_past_the_loop() {
    let parsed = read(
        "#[test] fn shadow() {
            let adult = false;
            for adult in [true] {
                assert!(eligible(adult, true));
            }
            assert!(!eligible(adult, true));
        }",
    );
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(
        parsed.cases[0].inputs,
        [Value::Bool(true), Value::Bool(true)]
    );
    assert_eq!(parsed.cases[0].expected, Value::Bool(true));
    assert_eq!(
        parsed.cases[1].inputs,
        [Value::Bool(false), Value::Bool(true)]
    );
    assert_eq!(parsed.cases[1].expected, Value::Bool(false));
}

#[test]
fn resolves_integer_let_bindings_unary_minus_and_tuple_tables() {
    let nth = parse_function("fn nth(n: i64) -> i64 { n }").unwrap();
    let parsed = parse_tests(
        "#[test] fn primes() {
            let output = nth(0);
            let expected = 2;
            assert_eq!(output, expected);
            let n = 5;
            assert_eq!(nth(-n), -5);
            let (index, expected) = (1, 3);
            assert_eq!(nth(index), expected);
        }",
        &nth.signature,
    )
    .unwrap();
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(parsed.cases.len(), 3);
    assert_eq!(parsed.cases[0].inputs, [Value::Int(0)]);
    assert_eq!(parsed.cases[0].expected, Value::Int(2));
    assert_eq!(parsed.cases[1].inputs, [Value::Int(-5)]);
    assert_eq!(parsed.cases[1].expected, Value::Int(-5));
    assert_eq!(parsed.cases[2].inputs, [Value::Int(1)]);
    assert_eq!(parsed.cases[2].expected, Value::Int(3));

    let parsed = parse_tests(
        "#[test] fn table() {
            let cases = vec![(0, 2), (1, 3)];
            for (n, expected) in cases.into_iter() {
                assert_eq!(nth(n), expected);
            }
            for (n, expected) in [(5, 13), (other(), 0)] {
                assert_eq!(nth(n), expected);
            }
        }",
        &nth.signature,
    )
    .unwrap();
    assert_eq!(parsed.cases.len(), 3, "{:?}", parsed.cases);
    assert_eq!(parsed.cases[2].inputs, [Value::Int(5)]);
    assert_eq!(parsed.cases[2].expected, Value::Int(13));
    assert_eq!(parsed.skipped.len(), 1);
    assert_eq!(parsed.skipped[0].reason, SkippedReason::NonLiteralArguments);

    let leap = parse_function("fn is_leap_year(year: i64) -> bool { true }").unwrap();
    let parsed = parse_tests(
        "#[test] fn leap_table() {
            for (year, expected) in [(1996, true), (1997, false), (1900, false), (2000, true)] {
                assert_eq!(is_leap_year(year), expected);
            }
        }",
        &leap.signature,
    )
    .unwrap();
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(parsed.cases.len(), 4);
    assert_eq!(parsed.cases[0].inputs, [Value::Int(1996)]);
    assert_eq!(parsed.cases[0].expected, Value::Bool(true));
    assert_eq!(parsed.cases[1].expected, Value::Bool(false));
    assert_eq!(parsed.cases[3].inputs, [Value::Int(2000)]);
    assert_eq!(parsed.cases[3].expected, Value::Bool(true));
}

#[test]
fn reads_tests_embedded_in_the_implementation_file() {
    let source = "
        fn f(a: bool) -> bool { a }
        #[cfg(test)]
        mod tests {
            use super::*;
            #[test]
            fn cases() {
                assert_eq!(f(true), true);
                assert!(!f(false));
            }
        }
    ";
    let implementation = parse_implementation(source, "f").unwrap();
    let parsed = parse_embedded_tests(source, &implementation.signature).unwrap();
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    assert_eq!(parsed.cases.len(), 2);
    assert_eq!(parsed.cases[0].inputs, [Value::Bool(true)]);
    assert_eq!(parsed.cases[0].expected, Value::Bool(true));
    assert_eq!(parsed.cases[1].inputs, [Value::Bool(false)]);
    assert_eq!(parsed.cases[1].expected, Value::Bool(false));
}
