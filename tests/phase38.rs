//! Phase 38: `Option<T>` and `Result<T, E>` returns (D53).
//!
//! Payloads are the types already stored as values: `bool`, an integer,
//! `char`, a declared enum, `String` / `&str`, a `Vec` of an integer or
//! `bool`, and a nested `Option` or `Result` of those. The partition check
//! is the existing valued check. A cut the tests do not pin stays violated
//! for the same reason the equivalent integer return stays violated.
//! Struct fields and tuple elements keep the old scalar allowlist.

use std::fs;

use futomani::{
    analyzer::{Analysis, analyze_primary},
    contract::DiagnosticStatus::{Satisfied, Violated},
    frontend::{FrontendError, parse_embedded_tests, parse_implementation, parse_tests},
};

struct Run {
    analysis: Analysis,
    skipped: usize,
}

fn wishlist(case: &str, file: &str) -> String {
    let path = format!("tests/fixtures/phase38-wishlist/{case}/{file}");
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {path}: {error}"))
}

fn diagnose(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    let mut implementation = parse_implementation(&source, function)
        .unwrap_or_else(|error| panic!("parse {case}: {error}"));
    let mut parsed = parse_tests(&tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("tests {case}: {error}"));
    if let Ok(embedded) = parse_embedded_tests(&source, &implementation.signature) {
        parsed.cases.extend(embedded.cases);
        parsed.skipped.extend(embedded.skipped);
    }
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains {case}: {error}"));
    let skipped = parsed.skipped.len();
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    );
    Run { analysis, skipped }
}

fn lines(run: &Run) -> String {
    run.analysis
        .partition_determination
        .as_ref()
        .map(|check| check.evidence.lines.join("\n"))
        .unwrap_or_default()
}

fn assert_satisfied(case: &str, function: &str) {
    let run = diagnose(case, function);
    let text = lines(&run);
    assert_eq!(run.skipped, 0, "{case} skipped tests\n{text}");
    assert!(
        run.analysis.decomposition.complete,
        "{case} extraction\n{text}"
    );
    assert_eq!(
        run.analysis.consistency.status, Satisfied,
        "{case} A1\n{text}"
    );
    assert_eq!(
        run.analysis.anchored_feasibility.status, Satisfied,
        "{case} A2\n{text}"
    );
    assert_eq!(
        run.analysis
            .partition_determination
            .as_ref()
            .map(|check| check.status),
        Some(Satisfied),
        "{case} partition\n{text}"
    );
    assert_eq!(
        run.analysis.implementation_conformance.status, Satisfied,
        "{case} C\n{text}"
    );
}

fn assert_partition_violated(case: &str, function: &str, expected: &[&str]) {
    let run = diagnose(case, function);
    let text = lines(&run);
    assert_eq!(run.skipped, 0, "{case} skipped tests\n{text}");
    assert!(
        run.analysis.decomposition.complete,
        "{case} extraction\n{text}"
    );
    assert_eq!(
        run.analysis.consistency.status, Satisfied,
        "{case} A1\n{text}"
    );
    assert_eq!(
        run.analysis.anchored_feasibility.status, Satisfied,
        "{case} A2\n{text}"
    );
    assert_eq!(
        run.analysis
            .partition_determination
            .as_ref()
            .map(|check| check.status),
        Some(Violated),
        "{case} partition\n{text}"
    );
    assert_eq!(
        run.analysis.implementation_conformance.status, Satisfied,
        "{case} C\n{text}"
    );
    for line in expected {
        assert!(text.contains(line), "{case} missing {line:?}\n{text}");
    }
}

#[test]
fn option_and_result_payloads_that_pin_their_cut_are_satisfied() {
    for (case, function) in [
        ("option-int", "checked"),
        ("option-string", "label"),
        ("option-nested", "deep"),
        ("result-int", "abs_or_err"),
    ] {
        assert_satisfied(case, function);
    }
}

#[test]
fn an_unpinned_boundary_stays_violated_like_the_integer_return() {
    assert_partition_violated(
        "option-vec",
        "wrap",
        &[
            "Boundary at 1 on x: 1 undetermined point {1}.",
            "Suggested input: wrap(1)",
        ],
    );
    assert_partition_violated(
        "result-string",
        "name_or_code",
        &[
            "Boundary at 0 on x: 1 undetermined point {-1}.",
            "Suggested input: name_or_code(-1)",
        ],
    );
}

#[test]
fn a_cell_with_no_test_is_unwitnessed() {
    assert_partition_violated(
        "option-unwitnessed",
        "positive",
        &["Unwitnessed cell: x < 1", "Suggested input: positive(0)"],
    );
    assert_partition_violated(
        "result-unwitnessed",
        "parse_sign",
        &["Unwitnessed cell: x < 0", "Suggested input: parse_sign(-1)"],
    );
}

#[test]
fn passthrough_of_option_and_result_matches_the_tests() {
    let option = "\
fn identity(x: Option<i32>) -> Option<i32> { x }
";
    let option_tests = "\
#[test]
fn cases() {
    assert_eq!(identity(None), None);
    assert_eq!(identity(Some(1)), Some(1));
    assert_eq!(identity(Some(0)), Some(0));
}
";
    assert_inline_satisfied(option, option_tests, "identity");

    let result = "\
fn identity(x: Result<i32, i32>) -> Result<i32, i32> { x }
";
    let result_tests = "\
#[test]
fn cases() {
    assert_eq!(identity(Ok(1)), Ok(1));
    assert_eq!(identity(Err(-1)), Err(-1));
}
";
    assert_inline_satisfied(result, result_tests, "identity");
}

#[test]
fn a_match_can_return_option() {
    // The `0` arm is its own cell. The wildcard still splits on the
    // integer, and tests at 1 and 2 leave `n < 0` unwitnessed.
    let source = "\
fn bucket(n: i32) -> Option<i32> {
    match n {
        0 => None,
        _ => Some(n),
    }
}
";
    let tests = "\
#[test]
fn cases() {
    assert_eq!(bucket(0), None);
    assert_eq!(bucket(1), Some(1));
    assert_eq!(bucket(2), Some(2));
}
";
    let mut implementation = parse_implementation(source, "bucket")
        .unwrap_or_else(|error| panic!("parse bucket: {error}"));
    let parsed = parse_tests(tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("tests bucket: {error}"));
    assert!(parsed.skipped.is_empty(), "{:?}", parsed.skipped);
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains bucket: {error}"));
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    );
    let text = analysis
        .partition_determination
        .as_ref()
        .map(|check| check.evidence.lines.join("\n"))
        .unwrap_or_default();
    assert!(analysis.decomposition.complete, "{text}");
    assert_eq!(analysis.consistency.status, Satisfied, "{text}");
    assert_eq!(analysis.anchored_feasibility.status, Satisfied, "{text}");
    assert_eq!(
        analysis
            .partition_determination
            .as_ref()
            .map(|check| check.status),
        Some(Violated),
        "{text}"
    );
    assert_eq!(
        analysis.implementation_conformance.status, Satisfied,
        "{text}"
    );
    assert!(text.contains("Unwitnessed cell: n < 0"), "{text}");
    assert!(text.contains("Suggested input: bucket(-1)"), "{text}");
}

#[test]
fn an_enum_payload_is_demanded_and_read() {
    let source = "\
enum Color { Red, Blue }
fn paint(x: i32) -> Option<Color> {
    if x > 0 { Some(Color::Red) } else { None }
}
";
    let tests = "\
#[test]
fn cases() {
    assert_eq!(paint(1), Some(Color::Red));
    assert_eq!(paint(0), None);
    assert_eq!(paint(-2), None);
}
";
    assert_inline_satisfied(source, tests, "paint");
}

#[test]
fn a_struct_field_stays_option_bool() {
    let source = "\
struct Pair { value: Option<i32> }
fn make(x: i32) -> Pair { Pair { value: Some(x) } }
";
    let error = match parse_implementation(source, "make") {
        Ok(_) => panic!("Option<i32> struct field must stay unsupported"),
        Err(error) => error.to_string(),
    };
    assert!(error.contains("expected Option<bool>"), "{error}");
    assert!(
        !error.contains("an Option or Result payload must"),
        "{error}"
    );
}

#[test]
fn a_payload_outside_the_modeled_set_is_rejected() {
    for source in [
        "fn f(x: i32) -> Option<f64> { None }",
        "fn f(x: i32) -> Option<()> { None }",
        "fn f(x: i32) -> Result<(i32, bool), i32> { Ok((x, true)) }",
        "struct Pair { value: i32 } fn f(x: i32) -> Option<Pair> { None }",
    ] {
        let error = match parse_implementation(source, "f") {
            Ok(_) => panic!("payload must stay unsupported: {source}"),
            Err(error) => error.to_string(),
        };
        assert!(
            error.contains("an Option or Result payload must"),
            "{source}\n{error}"
        );
    }
}

#[test]
fn a_vec_of_strings_inside_option_keeps_the_element_reason() {
    let source = "fn names(x: i32) -> Option<Vec<String>> { None }";
    let FrontendError::Unsupported(reason) = parse_implementation(source, "names")
        .expect_err("Vec<String> payload must stay unsupported")
    else {
        panic!("expected an unsupported payload");
    };
    assert!(
        reason.contains("Vec element of `payload` must be an integer or bool"),
        "{reason}"
    );
}

fn assert_inline_satisfied(source: &str, tests: &str, function: &str) {
    let mut implementation = parse_implementation(source, function)
        .unwrap_or_else(|error| panic!("parse {function}: {error}"));
    let parsed = parse_tests(tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("tests {function}: {error}"));
    assert!(
        parsed.skipped.is_empty(),
        "{function} skipped: {:?}",
        parsed.skipped
    );
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains {function}: {error}"));
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    );
    let text = analysis
        .partition_determination
        .as_ref()
        .map(|check| check.evidence.lines.join("\n"))
        .unwrap_or_default();
    assert!(
        analysis.decomposition.complete,
        "{function} extraction\n{text}"
    );
    assert_eq!(
        analysis.consistency.status, Satisfied,
        "{function} A1\n{text}"
    );
    assert_eq!(
        analysis.anchored_feasibility.status, Satisfied,
        "{function} A2\n{text}"
    );
    assert_eq!(
        analysis
            .partition_determination
            .as_ref()
            .map(|check| check.status),
        Some(Satisfied),
        "{function} partition\n{text}"
    );
    assert_eq!(
        analysis.implementation_conformance.status, Satisfied,
        "{function} C\n{text}"
    );
}
