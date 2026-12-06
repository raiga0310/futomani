//! Phase 39: enum shapes and zero-arity targets (D54).
//!
//! Integer-literal discriminants are ignored. Up to 64 variants stay one
//! finite axis. A scalar tuple payload is a dependent axis inside its
//! variant. A function with no parameters is a one-point domain.

use std::fs;

use futomani::{
    analyzer::{Analysis, Check, analyze_primary},
    anchored::AnchoredEvidence,
    contract::DiagnosticStatus::{Satisfied, Violated},
    frontend::{
        FrontendError, parse_embedded_tests, parse_implementation, parse_instantiated_assoc,
        parse_tests,
    },
};

struct Run {
    analysis: Analysis,
    skipped: usize,
}

fn wishlist(case: &str, file: &str) -> String {
    let path = format!("tests/fixtures/phase39-wishlist/{case}/{file}");
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {path}: {error}"))
}

fn finish(
    case: &str,
    mut implementation: futomani::frontend::ParsedImplementation,
    tests: &str,
) -> Run {
    let mut parsed = parse_tests(tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("tests {case}: {error}"));
    if let Ok(embedded) =
        parse_embedded_tests(&wishlist(case, "impl.rs"), &implementation.signature)
    {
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

fn diagnose(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    let implementation = parse_implementation(&source, function)
        .unwrap_or_else(|error| panic!("parse {case}: {error}"));
    finish(case, implementation, &tests)
}

fn diagnose_assoc(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    let instantiated = parse_instantiated_assoc(&source, &tests, function, None)
        .unwrap_or_else(|error| panic!("parse {case}: {error}"));
    finish(case, instantiated.implementation, &tests)
}

fn lines_of(check: Option<&Check<AnchoredEvidence>>) -> String {
    check
        .map(|check| check.evidence.lines.join("\n"))
        .unwrap_or_default()
}

fn text_of(run: &Run) -> String {
    [
        lines_of(run.analysis.type_determination.as_ref()),
        lines_of(run.analysis.coordinate_determination.as_ref()),
        lines_of(run.analysis.partition_determination.as_ref()),
    ]
    .join("\n")
}

fn assert_ready(run: &Run, case: &str) {
    let text = text_of(run);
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
        run.analysis.implementation_conformance.status, Satisfied,
        "{case} C\n{text}"
    );
}

fn assert_all_satisfied(run: &Run, case: &str) {
    assert_ready(run, case);
    let text = text_of(run);
    for (name, status) in [
        (
            "B1",
            run.analysis
                .type_determination
                .as_ref()
                .map(|check| check.status),
        ),
        (
            "B2",
            run.analysis
                .coordinate_determination
                .as_ref()
                .map(|check| check.status),
        ),
        (
            "partition",
            run.analysis
                .partition_determination
                .as_ref()
                .map(|check| check.status),
        ),
    ] {
        if status.is_some() {
            assert_eq!(status, Some(Satisfied), "{case} {name}\n{text}");
        }
    }
}

fn assert_b2(run: &Run, status: futomani::contract::DiagnosticStatus, case: &str) {
    let text = text_of(run);
    assert_eq!(
        run.analysis
            .coordinate_determination
            .as_ref()
            .map(|check| check.status),
        Some(status),
        "{case} B2\n{text}"
    );
}

fn assert_lines(run: &Run, lines: &[&str]) {
    let text = text_of(run);
    for line in lines {
        assert!(text.contains(line), "missing {line:?}\n{text}");
    }
}

#[test]
fn discriminants_leave_server_error_unwitnessed() {
    let run = diagnose("discriminants", "is_ok");
    assert_ready(&run, "discriminants");
    let text = text_of(&run);
    assert_eq!(
        run.analysis
            .type_determination
            .as_ref()
            .map(|check| check.status),
        Some(Violated),
        "{text}"
    );
    assert_b2(&run, Satisfied, "discriminants");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: c = Code::ServerError",
            "Suggested input: is_ok(Code::ServerError)",
        ],
    );
}

#[test]
fn twelve_variants_decompose_and_leave_some_unwitnessed() {
    let run = diagnose("many-variants", "is_operator");
    assert_ready(&run, "many-variants");
    let text = text_of(&run);
    assert_eq!(
        run.analysis
            .type_determination
            .as_ref()
            .map(|check| check.status),
        Some(Violated),
        "{text}"
    );
    assert_b2(&run, Satisfied, "many-variants");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: t = Token::LeftParen",
            "Suggested input: is_operator(Token::LeftParen)",
            "Unwitnessed cell: t = Token::Plus",
            "Suggested input: is_operator(Token::Plus)",
        ],
    );
}

#[test]
fn a_scalar_payload_variant_is_readable() {
    let run = diagnose("payload-scalar", "is_num");
    assert_ready(&run, "payload-scalar");
    let text = text_of(&run);
    assert_eq!(
        run.analysis
            .type_determination
            .as_ref()
            .map(|check| check.status),
        Some(Violated),
        "{text}"
    );
    assert_b2(&run, Satisfied, "payload-scalar");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: t = Tok::Eof",
            "Suggested input: is_num(Tok::Eof)",
        ],
    );
}

#[test]
fn a_payload_binding_splits_num_and_leaves_eof_unwitnessed() {
    let run = diagnose("payload-split", "is_positive_num");
    assert_ready(&run, "payload-split");
    let text = text_of(&run);
    assert_eq!(
        run.analysis
            .type_determination
            .as_ref()
            .map(|check| check.status),
        Some(Violated),
        "{text}"
    );
    assert_b2(&run, Violated, "payload-split");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: t = Tok::Eof",
            "Suggested input: is_positive_num(Tok::Eof)",
            "Boundary at 1 on t.Num: 1 undetermined point {0}.",
            "Suggested input: is_positive_num(Tok::Num(0))",
        ],
    );
}

#[test]
fn a_payload_return_is_fully_determined() {
    let run = diagnose("payload-return", "make");
    assert_all_satisfied(&run, "payload-return");
}

#[test]
fn a_zero_arg_bool_is_satisfied() {
    let run = diagnose("zero-arg-bool", "enabled");
    assert_all_satisfied(&run, "zero-arg-bool");
}

#[test]
fn a_zero_arg_int_is_satisfied() {
    let run = diagnose("zero-arg-int", "answer");
    assert_all_satisfied(&run, "zero-arg-int");
}

#[test]
fn a_zero_arg_function_with_no_witness_is_violated() {
    let run = diagnose("zero-arg-unwitnessed", "enabled");
    assert_ready(&run, "zero-arg-unwitnessed");
    let text = text_of(&run);
    assert_eq!(
        run.analysis
            .type_determination
            .as_ref()
            .map(|check| check.status),
        Some(Violated),
        "{text}"
    );
    assert_b2(&run, Satisfied, "zero-arg-unwitnessed");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: the only point",
            "Suggested input: enabled()",
        ],
    );
}

#[test]
fn an_associated_zero_arg_function_is_satisfied() {
    let run = diagnose_assoc("zero-arg-assoc", "enabled");
    assert_all_satisfied(&run, "zero-arg-assoc");
}

#[test]
fn string_and_struct_payloads_name_their_reasons() {
    let string_payload =
        parse_implementation("enum E { A(&str) } fn f(e: E) -> bool { true }", "f");
    let FrontendError::Unsupported(reason) =
        string_payload.expect_err("a &str payload must be rejected")
    else {
        panic!("&str payload must be unsupported");
    };
    assert!(reason.contains("&str or String"), "{reason}");
    let struct_variant =
        parse_implementation("enum E { A { x: i32 } } fn f(e: E) -> bool { true }", "f");
    let FrontendError::Unsupported(reason) =
        struct_variant.expect_err("a struct variant must be rejected")
    else {
        panic!("struct variant must be unsupported");
    };
    assert!(
        reason.contains("struct variants are unsupported"),
        "{reason}"
    );
}
