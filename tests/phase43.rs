//! Phase 43: declared-type payloads and transparent `Box` (D59).
//!
//! A declared enum payload is that enum's variant axis under the outer
//! variant. A declared struct payload expands to the fields the body
//! reads. `Box<T>` is erased, so a suggestion names the inner value.
//! `== 0` on `i32` is still three intervals, so the struct and `Box<i32>`
//! cases keep the negative cells an equivalent function would keep.
//! A payload that names a type already being lowered is unavailable, and
//! the reason names that type.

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
    let path = format!("tests/fixtures/phase43-wishlist/{case}/{file}");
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
    assert!(
        parsed.skipped.is_empty(),
        "{function} skipped a test: {:?}",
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
        "{case} extraction\n{text}\n{}",
        axis_text(run)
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
        "{case} cell count\n{}\n{}",
        axis_text(run),
        cell_labels(run)
    );
}

#[test]
fn a_unit_enum_payload_is_readable() {
    let run = diagnose("enum-payload", "is_a");
    assert_ready(&run, "enum-payload");
    assert_cells(&run, 3, "enum-payload");
    assert_b1(&run, Violated, "enum-payload");
    assert_b2(&run, Satisfied, "enum-payload");
    let axes = axis_text(&run);
    assert!(axes.contains("e = Ev::Wrap"), "{axes}");
    assert!(axes.contains("e.Wrap = Kind::A"), "{axes}");
    assert!(axes.contains("e.Wrap = Kind::B"), "{axes}");
    assert!(axes.contains("e = Ev::Empty"), "{axes}");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: e = Ev::Empty",
            "Suggested input: is_a(Ev::Empty)",
        ],
    );
}

#[test]
fn a_payload_carrying_enum_payload_reads_the_nested_pattern() {
    let run = diagnose("enum-payload-nested", "is_positive");
    assert_ready(&run, "enum-payload-nested");
    assert_cells(&run, 4, "enum-payload-nested");
    assert_b1(&run, Violated, "enum-payload-nested");
    // `n > 0` cuts at 1. The tests witness -1 and 1, so 0 stays an
    // undetermined boundary point. The same point is undetermined for
    // `fn is_positive(n: i32) -> bool { n > 0 }`.
    assert_b2(&run, Violated, "enum-payload-nested");
    let axes = axis_text(&run);
    assert!(axes.contains("e.One = Tok::Num"), "{axes}");
    assert!(axes.contains("e.One = Tok::Word"), "{axes}");
    assert!(axes.contains("e.One.Num < 1"), "{axes}");
    assert!(axes.contains("e.One.Num >= 1"), "{axes}");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: e = Ev::Empty",
            "Suggested input: is_positive(Ev::Empty)",
            "Boundary at 1 on e.One.Num: 1 undetermined point {0}.",
            "Suggested input: is_positive(Ev::One(Tok::Num(0)))",
        ],
    );
}

#[test]
fn the_same_greater_than_boundary_on_a_bare_integer() {
    let run = diagnose_source(
        r"
        fn is_positive(n: i32) -> bool {
            n > 0
        }
        ",
        r"
        #[test]
        fn positive() {
            assert!(is_positive(1));
            assert!(!is_positive(-1));
        }
        ",
        "is_positive",
    );
    assert_ready(&run, "equivalent-positive");
    assert_b1(&run, Satisfied, "equivalent-positive");
    assert_b2(&run, Violated, "equivalent-positive");
    assert_lines(
        &run,
        &[
            "Boundary at 1 on n: 1 undetermined point {0}.",
            "Suggested input: is_positive(0)",
        ],
    );
}

#[test]
fn a_struct_payload_keeps_the_integer_lattice() {
    let run = diagnose("struct-payload", "is_origin");
    assert_ready(&run, "struct-payload");
    // `== 0` is `< 0`, `== 0`, `>= 1` on each field: 9 products, plus Empty.
    assert_cells(&run, 10, "struct-payload");
    assert_b1(&run, Violated, "struct-payload");
    assert_b2(&run, Satisfied, "struct-payload");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: e = Ev::At, e.At.x < 0, e.At.y < 0",
            "Suggested input: is_origin(Ev::At(Point { x: -1, y: -1 }))",
            "Unwitnessed cell: e = Ev::At, e.At.x < 0, e.At.y == 0",
            "Suggested input: is_origin(Ev::At(Point { x: -1, y: 0 }))",
            "Unwitnessed cell: e = Ev::At, e.At.x < 0, e.At.y >= 1",
            "Suggested input: is_origin(Ev::At(Point { x: -1, y: 1 }))",
            "Unwitnessed cell: e = Ev::At, e.At.x == 0, e.At.y < 0",
            "Suggested input: is_origin(Ev::At(Point { x: 0, y: -1 }))",
            "Unwitnessed cell: e = Ev::At, e.At.x >= 1, e.At.y < 0",
            "Suggested input: is_origin(Ev::At(Point { x: 1, y: -1 }))",
            "Unwitnessed cell: e = Ev::At, e.At.x >= 1, e.At.y >= 1",
            "Suggested input: is_origin(Ev::At(Point { x: 1, y: 1 }))",
            "Unwitnessed cell: e = Ev::Empty",
            "Suggested input: is_origin(Ev::Empty)",
        ],
    );
}

#[test]
fn the_same_integer_lattice_without_the_enum_is_unwitnessed() {
    let run = diagnose_source(
        r"
        fn is_origin(x: i32, y: i32) -> bool {
            x == 0 && y == 0
        }
        ",
        r"
        #[test]
        fn origin() {
            assert!(is_origin(0, 0));
            assert!(!is_origin(1, 0));
            assert!(!is_origin(0, 1));
        }
        ",
        "is_origin",
    );
    assert_ready(&run, "equivalent-origin");
    assert_cells(&run, 9, "equivalent-origin");
    assert_b1(&run, Violated, "equivalent-origin");
    assert_b2(&run, Satisfied, "equivalent-origin");
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: x < 0, y < 0",
            "Suggested input: is_origin(-1, -1)",
            "Unwitnessed cell: x >= 1, y >= 1",
            "Suggested input: is_origin(1, 1)",
        ],
    );
}

#[test]
fn a_boxed_integer_payload_is_transparent() {
    let run = diagnose("box-payload", "is_zero");
    assert_ready(&run, "box-payload");
    assert_cells(&run, 4, "box-payload");
    assert_b1(&run, Violated, "box-payload");
    assert_b2(&run, Satisfied, "box-payload");
    let text = text_of(&run);
    assert!(
        !text.contains("Box::new"),
        "Box is erased from the suggestion\n{text}"
    );
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: e = Ev::Num, e.Num < 0",
            "Suggested input: is_zero(Ev::Num(-1))",
            "Unwitnessed cell: e = Ev::Empty",
            "Suggested input: is_zero(Ev::Empty)",
        ],
    );
}

#[test]
fn the_same_integer_without_box_leaves_the_negative_cell() {
    let run = diagnose_source(
        r"
        fn is_zero(n: i32) -> bool {
            n == 0
        }
        ",
        r"
        #[test]
        fn zero() {
            assert!(is_zero(0));
            assert!(!is_zero(1));
        }
        ",
        "is_zero",
    );
    assert_ready(&run, "equivalent-zero");
    assert_cells(&run, 3, "equivalent-zero");
    assert_b1(&run, Violated, "equivalent-zero");
    assert_lines(
        &run,
        &["Unwitnessed cell: n < 0", "Suggested input: is_zero(-1)"],
    );
}

#[test]
fn a_boxed_enum_payload_is_transparent() {
    let run = diagnose("box-enum-payload", "is_a");
    assert_ready(&run, "box-enum-payload");
    assert_cells(&run, 3, "box-enum-payload");
    assert_b1(&run, Violated, "box-enum-payload");
    assert_b2(&run, Satisfied, "box-enum-payload");
    let text = text_of(&run);
    assert!(
        !text.contains("Box::new"),
        "Box is erased from the suggestion\n{text}"
    );
    assert_lines(
        &run,
        &[
            "Unwitnessed cell: e = Ev::Empty",
            "Suggested input: is_a(Ev::Empty)",
        ],
    );
}

#[test]
fn a_recursive_payload_names_the_type() {
    let source = wishlist("recursive-payload", "impl.rs");
    let parsed = parse_implementation(&source, "is_num");
    let FrontendError::Unsupported(reason) =
        parsed.expect_err("a recursive payload must be rejected")
    else {
        panic!("a recursive payload must be unsupported");
    };
    assert!(reason.contains("recursive payload type `Expr`"), "{reason}");
    assert!(
        !reason.contains("integer, bool, char, &str, or String"),
        "{reason}"
    );
}
