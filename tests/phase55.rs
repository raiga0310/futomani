//! Phase 55: panic cells in the outcome model (D72).
//!
//! A panic condition that is a vocabulary atom splits a cell, and that
//! cell's result is `panics`. `#[should_panic]` is a witness of that
//! result. Overflow is not a panic source. A closed `contains` range
//! stays a stated domain. `debug_assert!` and every assert on a Boolean
//! return stay preconditions.
//!
//! `div-zero` and `assert-branch` are not every-check Satisfied. The
//! measured partitions are the same cuts an equality or a `>` comparison
//! already draws. The fixture tests were not extended to force Satisfied.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value as Json;

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

struct Scratch {
    root: PathBuf,
}

impl Scratch {
    fn new(name: &str) -> Self {
        let root =
            std::env::temp_dir().join(format!("futomani-phase55-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap_or_else(|error| panic!("create {name}: {error}"));
        Self { root }
    }

    fn write(&self, relative: &str, text: &str) {
        let path = self.root.join(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap_or_else(|error| panic!("dir {relative}: {error}"));
        }
        fs::write(&path, text).unwrap_or_else(|error| panic!("write {relative}: {error}"));
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn wishlist(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase55-wishlist")
        .join(case)
        .join(file)
}

fn command_output(mut command: Command, label: &str) -> Run {
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("run {label}: {error}"));
    Run {
        code: output.status.code().unwrap_or(-1),
        stdout: String::from_utf8(output.stdout).unwrap_or_else(|error| panic!("{label}: {error}")),
        stderr: String::from_utf8(output.stderr).unwrap_or_else(|error| panic!("{label}: {error}")),
    }
}

fn run(case: &str, function: &str, extra: &[&str]) -> Run {
    let mut command = Command::new(env!("CARGO_BIN_EXE_futomani"));
    command
        .arg("analyze")
        .arg("--implementation")
        .arg(wishlist(case, "impl.rs"))
        .arg("--tests")
        .arg(wishlist(case, "tests.rs"))
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .args(extra);
    command_output(command, case)
}

fn analyze_files(implementation: &Path, tests: &Path, function: &str, extra: &[&str]) -> Run {
    let implementation = implementation.display().to_string();
    let tests = tests.display().to_string();
    let mut command = Command::new(env!("CARGO_BIN_EXE_futomani"));
    command.args([
        "analyze",
        "--implementation",
        &implementation,
        "--tests",
        &tests,
        "--function",
        function,
        "--color",
        "never",
    ]);
    command.args(extra);
    command_output(command, function)
}

fn text_of(case: &str, function: &str) -> String {
    let run = run(case, function, &[]);
    assert_eq!(run.code, 0, "{case}: {}\n{}", run.stderr, run.stdout);
    run.stdout
}

fn decomposition(case: &str, function: &str) -> Json {
    let run = run(case, function, &["--format", "json"]);
    assert_eq!(run.code, 0, "{case} json: {}\n{}", run.stderr, run.stdout);
    serde_json::from_str(&run.stdout)
        .unwrap_or_else(|error| panic!("{case} json: {error}\n{}", run.stdout))
}

fn scratch_text(scratch: &Scratch, function: &str) -> String {
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        function,
        &[],
    );
    assert_eq!(run.code, 0, "{function}: {}\n{}", run.stderr, run.stdout);
    run.stdout
}

fn scratch_json(scratch: &Scratch, function: &str) -> Json {
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        function,
        &["--format", "json"],
    );
    assert_eq!(run.code, 0, "{function}: {}\n{}", run.stderr, run.stdout);
    serde_json::from_str(&run.stdout)
        .unwrap_or_else(|error| panic!("{function} json: {error}\n{}", run.stdout))
}

fn axes(json: &Json) -> Vec<(String, Vec<String>)> {
    json["decomposition"]["axes"]
        .as_array()
        .unwrap_or_else(|| panic!("axes missing: {json}"))
        .iter()
        .map(|axis| {
            let name = axis["parameter"]
                .as_str()
                .unwrap_or_else(|| panic!("axis name missing: {axis}"))
                .to_owned();
            let labels = axis["segments"]
                .as_array()
                .unwrap_or_else(|| panic!("segments missing: {axis}"))
                .iter()
                .map(|segment| {
                    segment["label"]
                        .as_str()
                        .unwrap_or_else(|| panic!("segment label missing: {segment}"))
                        .to_owned()
                })
                .collect();
            (name, labels)
        })
        .collect()
}

fn cell_labels(json: &Json) -> Vec<String> {
    json["decomposition"]["cells"]
        .as_array()
        .unwrap_or_else(|| panic!("cells missing: {json}"))
        .iter()
        .map(|cell| {
            cell["label"]
                .as_str()
                .unwrap_or_else(|| panic!("cell label missing: {cell}"))
                .to_owned()
        })
        .collect()
}

fn witnessed(json: &Json) -> Vec<bool> {
    json["decomposition"]["cells"]
        .as_array()
        .unwrap_or_else(|| panic!("cells missing: {json}"))
        .iter()
        .map(|cell| {
            cell["witnessed"]
                .as_bool()
                .unwrap_or_else(|| panic!("witnessed missing: {cell}"))
        })
        .collect()
}

fn suggestions(json: &Json) -> Vec<Option<String>> {
    json["decomposition"]["cells"]
        .as_array()
        .unwrap_or_else(|| panic!("cells missing: {json}"))
        .iter()
        .map(|cell| cell["suggestion"].as_str().map(str::to_owned))
        .collect()
}

fn notes(json: &Json) -> Vec<String> {
    json["decomposition"]["notes"]
        .as_array()
        .map(|items| {
            items
                .iter()
                .map(|note| {
                    note.as_str()
                        .unwrap_or_else(|| panic!("note missing: {note}"))
                        .to_owned()
                })
                .collect()
        })
        .unwrap_or_default()
}

fn assert_valued_satisfied(text: &str, label: &str) {
    for line in [
        "A1. Test Consistency: Satisfied",
        "A2. Anchored feasibility: Satisfied",
        "Partition determination: Satisfied",
        "C. Implementation–Test Conformance: Satisfied",
    ] {
        assert!(text.contains(line), "{label} missing {line}\n{text}");
    }
    assert!(
        !text.contains("Type determination") && !text.contains("Coordinate determination"),
        "{label} is valued:\n{text}"
    );
    assert!(
        !text.contains("Violated") && !text.contains("Unknown") && !text.contains("Unsupported"),
        "{label} should satisfy every check:\n{text}"
    );
}

#[test]
fn unwrap_splits_none_into_a_witnessed_panic_cell() {
    let text = text_of("unwrap-panic", "expect_some");
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(!text.contains("Note:"), "{text}");
    assert_valued_satisfied(&text, "expect_some");
    let json = decomposition("unwrap-panic", "expect_some");
    assert_eq!(json["decomposition"]["cell_count"], 2);
    assert_eq!(json["decomposition"]["complete"], true);
    assert_eq!(
        axes(&json),
        [(
            "x".to_owned(),
            vec!["x = None".to_owned(), "x = Some(_)".to_owned()]
        )]
    );
    assert_eq!(
        cell_labels(&json),
        ["panics".to_owned(), "x.unwrap()".to_owned()]
    );
    assert_eq!(witnessed(&json), [true, true]);
    assert!(suggestions(&json).iter().all(Option::is_none), "{json}");
    assert!(notes(&json).is_empty(), "{json}");
    assert!(json["metadata"]["skipped_tests"].is_null(), "{json}");
}

#[test]
fn division_by_zero_is_a_panic_cell_and_the_negative_divisor_is_unwitnessed() {
    let text = text_of("div-zero", "idiv");
    assert!(
        text.contains("Decomposition: 3 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("Partition determination: Violated"), "{text}");
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert!(text.contains("Unwitnessed cell: a (any), b < 0"), "{text}");
    assert!(text.contains("Suggested input: idiv(0, -1)"), "{text}");
    assert!(!text.contains("#[should_panic]"), "{text}");
    assert!(!text.contains("Boundary"), "{text}");
    assert!(!text.contains("Note:"), "{text}");
    let json = decomposition("div-zero", "idiv");
    assert_eq!(json["decomposition"]["complete"], true);
    assert_eq!(
        axes(&json),
        [
            ("a".to_owned(), vec!["a (any)".to_owned()]),
            (
                "b".to_owned(),
                vec!["b < 0".to_owned(), "b == 0".to_owned(), "b >= 1".to_owned()]
            ),
        ]
    );
    assert_eq!(
        cell_labels(&json),
        [
            "(a / b)".to_owned(),
            "panics".to_owned(),
            "(a / b)".to_owned()
        ]
    );
    assert_eq!(witnessed(&json), [false, true, true]);
    assert_eq!(
        suggestions(&json),
        [Some("idiv(0, -1)".to_owned()), None, None]
    );
    assert!(notes(&json).is_empty(), "{json}");
}

#[test]
fn an_array_index_past_the_static_length_is_a_witnessed_panic_cell() {
    let text = text_of("index-oob", "second");
    assert!(
        text.contains("Decomposition: 3 cells (extraction complete)"),
        "{text}"
    );
    assert!(!text.contains("Note:"), "{text}");
    assert_valued_satisfied(&text, "second");
    let json = decomposition("index-oob", "second");
    assert_eq!(json["decomposition"]["cell_count"], 3);
    assert_eq!(json["decomposition"]["complete"], true);
    assert_eq!(
        axes(&json),
        [
            ("a[0]".to_owned(), vec!["a[0] (any)".to_owned()]),
            ("a[1]".to_owned(), vec!["a[1] (any)".to_owned()]),
            (
                "i".to_owned(),
                vec![
                    "i == 0".to_owned(),
                    "i == 1".to_owned(),
                    "i >= 2".to_owned()
                ]
            ),
        ]
    );
    assert_eq!(
        cell_labels(&json),
        ["a[0]".to_owned(), "a[1]".to_owned(), "panics".to_owned()]
    );
    assert_eq!(witnessed(&json), [true, true, true]);
    assert!(notes(&json).is_empty(), "{json}");
}

#[test]
fn a_partial_assert_panics_and_leaves_the_cut_unpinned() {
    let text = text_of("assert-branch", "guarded");
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("Partition determination: Violated"), "{text}");
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("Boundary at 1 on x: 2 undetermined points {1, 2}."),
        "{text}"
    );
    assert!(
        text.contains("Suggested inputs: guarded(1), guarded(2)"),
        "{text}"
    );
    assert!(!text.contains("#[should_panic]"), "{text}");
    assert!(!text.contains("Unwitnessed"), "{text}");
    assert!(!text.contains("Note:"), "{text}");
    let json = decomposition("assert-branch", "guarded");
    assert_eq!(json["decomposition"]["complete"], true);
    assert_eq!(
        axes(&json),
        [(
            "x".to_owned(),
            vec!["x < 1".to_owned(), "x >= 1".to_owned()]
        )]
    );
    assert_eq!(cell_labels(&json), ["panics".to_owned(), "x".to_owned()]);
    assert_eq!(witnessed(&json), [true, true]);
    assert!(notes(&json).is_empty(), "{json}");
}

#[test]
fn a_match_that_returns_the_payload_has_no_panic_cell() {
    let text = text_of("no-panic", "f");
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(!text.contains("panics"), "{text}");
    assert!(!text.contains("Note:"), "{text}");
    assert_valued_satisfied(&text, "f");
    let json = decomposition("no-panic", "f");
    assert_eq!(json["decomposition"]["cell_count"], 2);
    assert_eq!(json["decomposition"]["complete"], true);
    assert_eq!(
        axes(&json),
        [(
            "x".to_owned(),
            vec!["x = None".to_owned(), "x = Some(_)".to_owned()]
        )]
    );
    assert_eq!(cell_labels(&json), ["0".to_owned(), "v".to_owned()]);
    assert_eq!(witnessed(&json), [true, true]);
    assert!(notes(&json).is_empty(), "{json}");
}

#[test]
fn a_value_test_in_a_panic_cell_violates_consistency() {
    let scratch = Scratch::new("a1-value");
    scratch.write(
        "impl.rs",
        "pub fn expect_some(x: Option<i32>) -> i32 { x.unwrap() }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() {\n    assert_eq!(expect_some(None), 0);\n    assert_eq!(expect_some(Some(3)), 3);\n}\n",
    );
    let text = scratch_text(&scratch, "expect_some");
    assert!(text.contains("A1. Test Consistency: Violated"), "{text}");
    assert!(
        text.contains("expect_some(None) asserts a value in a cell whose result is panics"),
        "{text}"
    );
    assert!(text.contains("Partition determination: Violated"), "{text}");
    assert!(
        text.contains("Suggested input: #[should_panic] expect_some(None);"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Violated"),
        "{text}"
    );
    let json = scratch_json(&scratch, "expect_some");
    assert_eq!(witnessed(&json), [false, true]);
    assert_eq!(
        suggestions(&json),
        [Some("#[should_panic] expect_some(None);".to_owned()), None]
    );
}

#[test]
fn a_should_panic_test_in_a_value_cell_violates_consistency() {
    let scratch = Scratch::new("a1-panic");
    scratch.write(
        "impl.rs",
        "pub fn expect_some(x: Option<i32>) -> i32 { x.unwrap() }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn some_case() { assert_eq!(expect_some(Some(3)), 3); }\n#[test]\n#[should_panic]\nfn some_panics() { expect_some(Some(1)); }\n",
    );
    let text = scratch_text(&scratch, "expect_some");
    assert!(
        text.contains("expect_some(Some(1)) expects a panic in a cell that returns a value"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Violated"), "{text}");
}

#[test]
fn an_unwitnessed_panic_cell_is_suggested_as_should_panic() {
    let scratch = Scratch::new("unwitnessed-panic");
    scratch.write("impl.rs", "pub fn idiv(a: i32, b: i32) -> i32 { a / b }\n");
    scratch.write(
        "tests.rs",
        "#[test]\nfn once() { assert_eq!(idiv(6, 2), 3); }\n",
    );
    let text = scratch_text(&scratch, "idiv");
    assert!(text.contains("Unwitnessed cell: a (any), b == 0"), "{text}");
    assert!(
        text.contains("Suggested input: #[should_panic] idiv(0, 0);"),
        "{text}"
    );
    let json = scratch_json(&scratch, "idiv");
    assert_eq!(cell_labels(&json)[1], "panics");
    assert_eq!(
        suggestions(&json)[1].as_deref(),
        Some("#[should_panic] idiv(0, 0);")
    );
}

#[test]
fn an_unread_sibling_keeps_the_panic_cell() {
    let scratch = Scratch::new("salvage");
    scratch.write(
        "impl.rs",
        "pub fn f(x: Option<i32>) -> i32 { x.unwrap() + missing }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn some_case() { assert_eq!(f(Some(3)), 4); }\n#[test]\n#[should_panic]\nfn none_case() { f(None); }\n",
    );
    let text = scratch_text(&scratch, "f");
    assert!(
        text.contains("Decomposition: 2 cells (extraction incomplete)"),
        "{text}"
    );
    assert!(
        text.contains("Note: a panic cell was kept, but the value shape was not read:"),
        "{text}"
    );
    assert!(
        text.contains("Partition determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Unsupported"),
        "{text}"
    );
    let json = scratch_json(&scratch, "f");
    assert_eq!(json["decomposition"]["complete"], false);
    assert_eq!(
        cell_labels(&json),
        [
            "panics".to_owned(),
            "Unsupported: expected a literal, a parameter of the return type, arithmetic, an if expression, or a match expression in the function body".to_owned(),
        ]
    );
    assert_eq!(witnessed(&json), [true, true]);
}

#[test]
fn a_slice_index_names_the_unsplit_panic() {
    let scratch = Scratch::new("slice-index");
    scratch.write(
        "impl.rs",
        "pub fn at(xs: &[i32], i: usize) -> i32 { xs[i] }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn once() { assert_eq!(at(&[1, 2], 0), 1); }\n",
    );
    let text = scratch_text(&scratch, "at");
    assert!(
        text.contains("Decomposition: extraction incomplete"),
        "{text}"
    );
    assert!(
        text.contains(
            "index of `xs` has no static length; the out-of-bounds panic was not split into a cell"
        ),
        "{text}"
    );
}

#[test]
fn a_literal_divisor_does_not_add_a_panic_cell() {
    let scratch = Scratch::new("literal-div");
    scratch.write("impl.rs", "pub fn half(n: i32) -> i32 { n / 2 }\n");
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() { assert_eq!(half(4), 2); assert_eq!(half(5), 2); }\n",
    );
    let text = scratch_text(&scratch, "half");
    assert_valued_satisfied(&text, "half");
    let json = scratch_json(&scratch, "half");
    assert_eq!(cell_labels(&json), ["(n / 2)".to_owned()]);
    assert!(!cell_labels(&json).iter().any(|label| label == "panics"));
}

#[test]
fn a_closed_contains_assert_stays_a_stated_domain() {
    let scratch = Scratch::new("closed-domain");
    scratch.write(
        "impl.rs",
        "pub fn clip(n: i32) -> i32 { assert!((0..=2).contains(&n)); n }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() { assert_eq!(clip(0), 0); assert_eq!(clip(2), 2); }\n",
    );
    let text = scratch_text(&scratch, "clip");
    assert_valued_satisfied(&text, "clip");
    let json = scratch_json(&scratch, "clip");
    assert_eq!(
        axes(&json),
        [("n".to_owned(), vec!["0 <= n <= 2".to_owned()])]
    );
    assert_eq!(cell_labels(&json), ["n".to_owned()]);
    assert_eq!(json["metadata"]["domains"][0]["min"], 0);
    assert_eq!(json["metadata"]["domains"][0]["max"], 2);
}

#[test]
fn a_boolean_panic_macro_is_named_and_not_split() {
    let scratch = Scratch::new("bool-panic");
    scratch.write("impl.rs", "pub fn f(x: bool) -> bool { panic!() }\n");
    scratch.write("tests.rs", "#[test]\nfn once() { assert!(f(true)); }\n");
    let text = scratch_text(&scratch, "f");
    assert!(
        text.contains("Decomposition: extraction incomplete"),
        "{text}"
    );
    assert!(
        text.contains(
            "a Boolean body has no panics result, so this panic was not split into a cell"
        ),
        "{text}"
    );
}
