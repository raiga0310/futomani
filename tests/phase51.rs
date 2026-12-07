//! Phase 51: relational predicates via difference-bound matrices (D68).
//!
//! Integer axes compared with each other form one cluster. Each pair is
//! split three ways (`<`, `==`, `>`), including the boundary, whatever
//! operator the source wrote. A literal cut on a clustered axis stays
//! inside that cluster.
//!
//! `range-contains` does not meet the hoped three regions with every
//! check Satisfied. `lo` and `hi` are independent, so nine cells are
//! feasible and the unwitnessed diagonal leaves B1 Violated. The same
//! body as a free function agrees on the cell count and the statuses.

use std::path::PathBuf;
use std::process::Command;

use futomani::{
    analyzer::{Analysis, analyze_primary},
    contract::{
        DiagnosticStatus::{Satisfied, Violated},
        TestCase,
    },
    frontend::{ParsedImplementation, parse_implementation, parse_tests},
};
use serde_json::Value as Json;

fn wishlist(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase51-wishlist")
        .join(case)
        .join(file)
}

fn run(case: &str, function: &str, extra: &[&str]) -> (bool, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(wishlist(case, "impl.rs"))
        .arg("--tests")
        .arg(wishlist(case, "tests.rs"))
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .args(extra)
        .output()
        .unwrap_or_else(|error| panic!("run {case}: {error}"));
    (
        output.status.success(),
        String::from_utf8(output.stdout).unwrap_or_default(),
        String::from_utf8(output.stderr).unwrap_or_default(),
    )
}

fn assert_success(case: &str, function: &str) -> String {
    let (ok, stdout, stderr) = run(case, function, &[]);
    assert!(ok, "{case}: {stderr}\n{stdout}");
    stdout
}

fn decomposition(case: &str, function: &str) -> Json {
    let (ok, stdout, stderr) = run(case, function, &["--format", "json"]);
    assert!(ok, "{case} json: {stderr}\n{stdout}");
    serde_json::from_str(&stdout).unwrap_or_else(|error| panic!("{case} json: {error}\n{stdout}"))
}

fn segment_labels(json: &Json) -> Vec<String> {
    json["decomposition"]["axes"][0]["segments"]
        .as_array()
        .unwrap_or_else(|| panic!("segments missing: {json}"))
        .iter()
        .map(|segment| {
            segment["label"]
                .as_str()
                .unwrap_or_else(|| panic!("segment label missing: {segment}"))
                .to_owned()
        })
        .collect()
}

fn diagnose(source: &str, tests: &str, function: &str) -> Analysis {
    let mut implementation = parse_implementation(source, function)
        .unwrap_or_else(|error| panic!("parse {function}: {error}"));
    let parsed = parse_tests(tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("parse tests for {function}: {error}"));
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains for {function}: {error}"));
    analyze_of(&implementation, &parsed.cases, &parsed.skipped)
}

fn analyze_of(
    implementation: &ParsedImplementation,
    cases: &[TestCase],
    skipped: &[futomani::contract::SkippedTest],
) -> Analysis {
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        cases,
        skipped,
        7,
        100_000,
    )
}

const CONTAINS_LABELS: [&str; 9] = [
    "v < self.lo, v < self.hi",
    "v < self.lo, v == self.hi",
    "v < self.lo, v > self.hi",
    "v == self.lo, v < self.hi",
    "v == self.lo, v == self.hi",
    "v == self.lo, v > self.hi",
    "v > self.lo, v < self.hi",
    "v > self.lo, v == self.hi",
    "v > self.lo, v > self.hi",
];

#[test]
fn range_contains_is_nine_cells_and_b1_is_violated() {
    let text = assert_success("range-contains", "contains");
    assert!(
        text.contains("Signature: fn contains(self: Range, v: i32) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 9 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("self.lo in {-1, 0, 1} (cut points 0 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(
        text.contains("self.hi in {9, 10, 11} (cut points 10 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(
        text.contains("v in {-2, -1, 0, 1, 5, 6, 10, 11, 12} (cut points -1, 0, 5, 10, 11 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Violated"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    let unwitnessed = [
        (
            "v < self.lo, v == self.hi",
            "contains(self.lo: 0, self.hi: -1, v: -1)",
        ),
        (
            "v < self.lo, v > self.hi",
            "contains(self.lo: 0, self.hi: -2, v: -1)",
        ),
        (
            "v == self.lo, v == self.hi",
            "contains(self.lo: 0, self.hi: 0, v: 0)",
        ),
        (
            "v == self.lo, v > self.hi",
            "contains(self.lo: 0, self.hi: -1, v: 0)",
        ),
    ];
    for (cell, suggestion) in unwitnessed {
        assert!(
            text.contains(&format!("Unwitnessed cell: {cell}")),
            "{cell}\n{text}"
        );
        assert!(
            text.contains(&format!("Suggested input: {suggestion}")),
            "{suggestion}\n{text}"
        );
    }
    let json = decomposition("range-contains", "contains");
    assert_eq!(json["decomposition"]["cell_count"], 9);
    assert_eq!(json["decomposition"]["complete"], true);
    assert_eq!(
        json["decomposition"]["axes"][0]["parameter"],
        "self.lo, self.hi, v"
    );
    assert_eq!(
        segment_labels(&json),
        CONTAINS_LABELS.map(str::to_owned).to_vec()
    );
}

#[test]
fn the_same_contains_body_as_a_free_function_matches() {
    let analysis = diagnose(
        "fn contains(lo: i32, hi: i32, v: i32) -> bool { v >= lo && v <= hi }\n",
        "#[test]\nfn t() {\n    assert!(contains(0, 10, 0));\n    assert!(contains(0, 10, 10));\n    assert!(contains(0, 10, 5));\n    assert!(!contains(0, 10, -1));\n    assert!(!contains(0, 10, 11));\n}\n",
        "contains",
    );
    assert!(analysis.decomposition.complete);
    assert_eq!(analysis.decomposition.cell_count, Some(9));
    assert_eq!(analysis.consistency.status, Satisfied);
    assert_eq!(analysis.anchored_feasibility.status, Satisfied);
    assert_eq!(
        analysis.type_determination.as_ref().expect("B1").status,
        Violated
    );
    assert_eq!(
        analysis
            .coordinate_determination
            .as_ref()
            .expect("B2")
            .status,
        Satisfied
    );
    assert_eq!(analysis.implementation_conformance.status, Satisfied);
    let axes = analysis.decomposition.axes.as_ref().expect("axes");
    assert_eq!(axes.len(), 1);
    assert_eq!(axes[0].parameter, "lo, hi, v");
    let labels: Vec<&str> = axes[0]
        .segments
        .iter()
        .map(|segment| segment.label.as_str())
        .collect();
    assert_eq!(
        labels,
        [
            "v < lo, v < hi",
            "v < lo, v == hi",
            "v < lo, v > hi",
            "v == lo, v < hi",
            "v == lo, v == hi",
            "v == lo, v > hi",
            "v > lo, v < hi",
            "v > lo, v == hi",
            "v > lo, v > hi",
        ]
    );
    let suggestions: Vec<&str> = analysis
        .decomposition
        .cells
        .as_ref()
        .expect("cells")
        .iter()
        .filter_map(|cell| cell.suggestion.as_deref())
        .collect();
    assert_eq!(
        suggestions,
        [
            "contains(0, -1, -1)",
            "contains(0, -2, -1)",
            "contains(0, 0, 0)",
            "contains(0, -1, 0)",
        ]
    );
    let domains: Vec<(&str, &[i128], &[i128])> = analysis
        .metadata
        .inferred_domains
        .iter()
        .map(|domain| {
            (
                domain.parameter.as_str(),
                domain.points.as_slice(),
                domain.cut_points.as_slice(),
            )
        })
        .collect();
    assert_eq!(
        domains,
        vec![
            ("lo", [-1, 0, 1].as_slice(), [0].as_slice()),
            ("hi", [9, 10, 11].as_slice(), [10].as_slice()),
            (
                "v",
                [-2, -1, 0, 1, 5, 6, 10, 11, 12].as_slice(),
                [-1, 0, 5, 10, 11].as_slice()
            ),
        ]
    );
}

#[test]
fn two_params_witnesses_every_relation() {
    let text = assert_success("two-params", "between");
    assert!(
        text.contains("Signature: fn between(a: i32, b: i32) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 3 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Satisfied"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert!(!text.contains("Unwitnessed cell"), "{text}");
    let json = decomposition("two-params", "between");
    assert_eq!(
        segment_labels(&json),
        ["a < b".to_owned(), "a == b".to_owned(), "a > b".to_owned()]
    );
    let witnessed: Vec<bool> = json["decomposition"]["cells"]
        .as_array()
        .expect("cells")
        .iter()
        .map(|cell| cell["witnessed"].as_bool().expect("witnessed"))
        .collect();
    assert_eq!(witnessed, [true, true, true]);
    let behaviors: Vec<&str> = json["decomposition"]["cells"]
        .as_array()
        .expect("cells")
        .iter()
        .map(|cell| cell["label"].as_str().expect("behavior"))
        .collect();
    assert_eq!(behaviors, ["true", "false", "false"]);
}

#[test]
fn an_unwitnessed_equality_suggests_between_zero_zero() {
    let text = assert_success("two-params-unwitnessed", "between");
    assert!(
        text.contains("Decomposition: 3 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Violated"), "{text}");
    assert!(text.contains("Unwitnessed cell: a == b"), "{text}");
    assert!(text.contains("Suggested input: between(0, 0)"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
}

#[test]
fn a_sum_of_parameters_is_outside_difference_constraints() {
    let text = assert_success("sum-atom-out", "over");
    assert!(
        text.contains("Signature: fn over(a: i32, b: i32) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: extraction incomplete"),
        "{text}"
    );
    assert!(
        text.contains("a in {0, 1, 2, 6, 7} (cut points 1, 6 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(
        text.contains("b in {1, 2, 3, 5, 6} (cut points 2, 5 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    for check in [
        "A2. Anchored feasibility: Unknown",
        "B1. Type determination: Unknown",
        "B2. Coordinate determination: Unknown",
    ] {
        assert!(text.contains(check), "{check}\n{text}");
    }
    assert!(
        text.contains(
            "抽出の限界: Unsupported: a sum of integer parameters is outside difference constraints"
        ),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Unsupported"),
        "{text}"
    );
    assert!(
        text.contains("Unsupported: a sum of integer parameters is outside difference constraints"),
        "{text}"
    );
    assert!(
        !text.contains("expected an integer parameter compared against an integer literal"),
        "{text}"
    );
    assert!(!text.contains("Violated"), "{text}");
}

#[test]
fn a_literal_cut_stays_inside_the_relation() {
    let text = assert_success("relational-with-literal", "g");
    assert!(
        text.contains("Signature: fn g(a: i32, b: i32) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 6 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("a in {-1, 0, 1, 2, 3} (cut points 0, 1, 2 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(
        text.contains("b in {0, 1, 2, 3} (cut points 1, 2 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Violated"), "{text}");
    assert!(text.contains("Unwitnessed cell: a == b, a < 1"), "{text}");
    assert!(text.contains("Suggested input: g(0, 0)"), "{text}");
    assert!(text.contains("Unwitnessed cell: a > b, a < 1"), "{text}");
    assert!(text.contains("Suggested input: g(0, -1)"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert!(!text.contains("a <= 0"), "{text}");
    let json = decomposition("relational-with-literal", "g");
    assert_eq!(
        segment_labels(&json),
        [
            "a < b, a < 1",
            "a < b, a >= 1",
            "a == b, a < 1",
            "a == b, a >= 1",
            "a > b, a < 1",
            "a > b, a >= 1",
        ]
        .map(str::to_owned)
        .to_vec()
    );
}
