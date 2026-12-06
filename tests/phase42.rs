//! Phase 42: string payloads and multi-field tuple payloads (D58).
//!
//! A string payload uses the existing string lattice: one cell per literal
//! the body compares against, plus one other cell. Each bound field of a
//! tuple variant is a dependent axis under that variant. Equality of two
//! fields is its own axis. `is_home` does not meet the brief's "all
//! Satisfied": `n == 0` is three integer intervals and `s == "home"` is
//! two string cells, and the tests leave three of those combinations
//! unwitnessed. The same three cells are unwitnessed for the equivalent
//! `(i32, String)` function.

use std::fs;

use futomani::{
    analyzer::{Analysis, Check, analyze_primary},
    anchored::AnchoredEvidence,
    contract::DiagnosticStatus::{self, Satisfied, Violated},
    frontend::{FrontendError, parse_embedded_tests, parse_implementation, parse_tests},
};

struct Run {
    analysis: Analysis,
}

fn wishlist(case: &str, file: &str) -> String {
    let path = format!("tests/fixtures/phase42-wishlist/{case}/{file}");
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {path}: {error}"))
}

fn diagnose(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    diagnose_source(&source, &tests, function)
}

fn diagnose_source(source: &str, tests: &str, function: &str) -> Run {
    let mut implementation = parse_implementation(source, function)
        .unwrap_or_else(|error| panic!("parse {function}: {error}"));
    let mut parsed = parse_tests(tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("tests {function}: {error}"));
    if let Ok(embedded) = parse_embedded_tests(source, &implementation.signature) {
        parsed.cases.extend(embedded.cases);
        parsed.skipped.extend(embedded.skipped);
    }
    assert!(parsed.skipped.is_empty(), "{function} skipped a test");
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
    Run { analysis }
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

fn axis_text(run: &Run) -> String {
    run.analysis
        .decomposition
        .axes
        .as_ref()
        .map(|axes| {
            axes.iter()
                .flat_map(|axis| axis.segments.iter().map(|segment| segment.label.clone()))
                .collect::<Vec<_>>()
                .join("\n")
        })
        .unwrap_or_default()
}

fn cell_labels(run: &Run) -> String {
    run.analysis
        .decomposition
        .cells
        .as_ref()
        .map(|cells| {
            cells
                .iter()
                .filter_map(|cell| cell.label.clone())
                .collect::<Vec<_>>()
                .join("\n")
        })
        .unwrap_or_default()
}

fn assert_ready(run: &Run, case: &str) {
    let text = text_of(run);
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
        ("B1", status_of(run.analysis.type_determination.as_ref())),
        (
            "B2",
            status_of(run.analysis.coordinate_determination.as_ref()),
        ),
        (
            "partition",
            status_of(run.analysis.partition_determination.as_ref()),
        ),
    ] {
        if status.is_some() {
            assert_eq!(status, Some(Satisfied), "{case} {name}\n{text}");
        }
    }
}

fn status_of(check: Option<&Check<AnchoredEvidence>>) -> Option<DiagnosticStatus> {
    check.map(|check| check.status)
}

fn assert_b1(run: &Run, status: DiagnosticStatus, case: &str) {
    let text = text_of(run);
    assert_eq!(
        status_of(run.analysis.type_determination.as_ref()),
        Some(status),
        "{case} B1\n{text}"
    );
}

fn assert_b2(run: &Run, status: DiagnosticStatus, case: &str) {
    let text = text_of(run);
    assert_eq!(
        status_of(run.analysis.coordinate_determination.as_ref()),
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

fn assert_cells(run: &Run, count: usize, case: &str) {
    assert_eq!(
        run.analysis.decomposition.cell_count,
        Some(count),
        "{case} cell count\n{}",
        axis_text(run)
    );
}

#[test]
fn an_unbound_string_payload_leaves_eof_unwitnessed() {
    let run = diagnose("string-payload", "is_word");
    assert_ready(&run, "string-payload");
    assert_cells(&run, 3, "string-payload");
    assert_b1(&run, Violated, "string-payload");
    assert_b2(&run, Satisfied, "string-payload");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: t = Tok::Eof",
            "Suggested input: is_word(Tok::Eof)",
        ],
    );
    assert!(
        !axis_text(&run).contains("t.Word"),
        "an unread payload adds no axis\n{}",
        axis_text(&run)
    );
}

#[test]
fn a_bound_string_payload_uses_the_string_lattice() {
    let run = diagnose("str-payload-bound", "is_fast");
    assert_all_satisfied(&run, "str-payload-bound");
    assert_cells(&run, 3, "str-payload-bound");
    let axes = axis_text(&run);
    assert!(
        axes.contains("c.Run == \"fast\""),
        "body literal splits Run\n{axes}"
    );
    assert!(
        axes.contains("c.Run is neither \"fast\""),
        "the other string cell is the existing lattice\n{axes}"
    );
    assert!(
        !text_of(&run).contains("Unwitnessed"),
        "fast, slow, and Stop witness every cell\n{}",
        text_of(&run)
    );
}

#[test]
fn two_integer_fields_compared_leave_empty_unwitnessed() {
    let run = diagnose("multi-payload", "is_balanced");
    assert_ready(&run, "multi-payload");
    assert_cells(&run, 4, "multi-payload");
    assert_b1(&run, Violated, "multi-payload");
    assert_b2(&run, Satisfied, "multi-payload");
    let axes = axis_text(&run);
    assert!(axes.contains("e.Pair.0 (any)"), "{axes}");
    assert!(axes.contains("e.Pair.1 (any)"), "{axes}");
    assert!(axes.contains("e.Pair.0 != e.Pair.1"), "{axes}");
    assert!(axes.contains("e.Pair.0 == e.Pair.1"), "{axes}");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: e = Ev::Empty",
            "Suggested input: is_balanced(Ev::Empty)",
        ],
    );
}

#[test]
fn mixed_integer_and_string_fields_leave_the_equality_lattice_unwitnessed() {
    let run = diagnose("multi-payload-mixed", "is_home");
    assert_ready(&run, "multi-payload-mixed");
    assert_cells(&run, 7, "multi-payload-mixed");
    assert_b1(&run, Violated, "multi-payload-mixed");
    assert_b2(&run, Satisfied, "multi-payload-mixed");
    let axes = axis_text(&run);
    assert!(axes.contains("e.At.0 < 0"), "{axes}");
    assert!(axes.contains("e.At.0 == 0"), "{axes}");
    assert!(axes.contains("e.At.0 >= 1"), "{axes}");
    assert!(axes.contains("e.At.1 == \"home\""), "{axes}");
    assert!(axes.contains("e.At.1 is neither \"home\""), "{axes}");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: e = Ev2::At, e.At.0 < 0, e.At.1 == \"home\"",
            "Suggested input: is_home(Ev2::At(-1, \"home\"))",
            "Unwitnessed cell: e = Ev2::At, e.At.0 < 0, e.At.1 is neither \"home\"",
            "Suggested input: is_home(Ev2::At(-1, \"other\"))",
            "Unwitnessed cell: e = Ev2::At, e.At.0 >= 1, e.At.1 is neither \"home\"",
            "Suggested input: is_home(Ev2::At(1, \"other\"))",
        ],
    );
    assert!(
        !text_of(&run).contains("Ev2::Empty"),
        "Empty is witnessed\n{}",
        text_of(&run)
    );
}

#[test]
fn the_same_lattice_on_an_integer_and_a_string_is_also_unwitnessed() {
    let run = diagnose_source(
        r#"
        fn is_home(n: i32, s: String) -> bool {
            n == 0 && s == "home"
        }
        "#,
        r#"
        #[test]
        fn home() {
            assert!(is_home(0, "home".to_string()));
            assert!(!is_home(0, "away".to_string()));
            assert!(!is_home(1, "home".to_string()));
        }
        "#,
        "is_home",
    );
    assert_ready(&run, "equivalent");
    assert_cells(&run, 6, "equivalent");
    assert_b1(&run, Violated, "equivalent");
    assert_b2(&run, Satisfied, "equivalent");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: n < 0, s == \"home\"",
            "Suggested input: is_home(-1, String::from(\"home\"))",
            "Unwitnessed cell: n < 0, s is neither \"home\"",
            "Suggested input: is_home(-1, String::from(\"other\"))",
            "Unwitnessed cell: n >= 1, s is neither \"home\"",
            "Suggested input: is_home(1, String::from(\"other\"))",
        ],
    );
}

#[test]
fn a_multi_field_payload_return_is_fully_determined() {
    let run = diagnose("payload-return-multi", "make");
    assert_all_satisfied(&run, "payload-return-multi");
    assert_cells(&run, 2, "payload-return-multi");
    let labels = cell_labels(&run);
    assert!(labels.contains("Ev::Empty"), "{labels}");
    assert!(labels.contains("Ev::Pair(x, x)"), "{labels}");
}

#[test]
fn a_string_payload_return_is_fully_determined() {
    let run = diagnose("string-payload-return", "label");
    assert_all_satisfied(&run, "string-payload-return");
    assert_cells(&run, 2, "string-payload-return");
    let labels = cell_labels(&run);
    assert!(labels.contains("Cmd::Stop"), "{labels}");
    assert!(labels.contains("Cmd::Run(\"fast\")"), "{labels}");
}

#[test]
fn payloads_outside_this_phase_name_their_reasons() {
    let five = parse_implementation(
        "enum E { A(i32, i32, i32, i32, i32) } fn f(e: E) -> bool { true }",
        "f",
    );
    let FrontendError::Unsupported(reason) = five.expect_err("five fields must be rejected") else {
        panic!("five fields must be unsupported");
    };
    assert!(reason.contains("one to four fields"), "{reason}");
    let float = parse_implementation("enum E { A(f64) } fn f(e: E) -> bool { true }", "f");
    let FrontendError::Unsupported(reason) = float.expect_err("f64 must be rejected") else {
        panic!("f64 payload must be unsupported");
    };
    assert!(
        reason.contains("integer, bool, char, &str, or String"),
        "{reason}"
    );
    let nested = parse_implementation(
        "enum Inner { A } enum Outer { B(Inner) } fn f(e: Outer) -> bool { true }",
        "f",
    );
    nested.expect("a one-level unit enum payload is readable");
    let deep = parse_implementation(
        "enum Kind { A } enum Mid { Wrap(Kind) } enum Outer { One(Mid) } fn f(e: Outer) -> bool { true }",
        "f",
    );
    let FrontendError::Unsupported(reason) =
        deep.expect_err("a payload nested two levels must be rejected")
    else {
        panic!("a payload nested two levels must be unsupported");
    };
    assert!(
        reason.contains("declared payload type `Mid` is nested more than one level"),
        "{reason}"
    );
    assert!(
        !reason.contains("integer, bool, char, &str, or String"),
        "{reason}"
    );
}
