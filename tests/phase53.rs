//! Phase 53: integer axes closed to the type, and overflow notes (D70).
//!
//! An inferred integer domain is `[MIN, MAX]` of the parameter type.
//! `usize` is `0..=u64::MAX` and `isize` is `i64::MIN..=i64::MAX`. That
//! 64-bit width is a model choice. A comparison that stops short of the
//! end still prints an open label. Source `+`, `-`, `*`, and unary `-`
//! that can leave the operand type are a note on the cell that contains
//! them. The cell is not split, and its mathematical result is unchanged.
//!
//! `wrapping_`, `checked_`, and `saturating_` `add`, `sub`, and `mul`
//! with one literal argument are lowered. `checked_add` on the wishlist
//! fixture is not every-check Satisfied: the tests sit at `0` and
//! `i32::MAX`, so the points between them stay unwitnessed.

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
            std::env::temp_dir().join(format!("futomani-phase53-{name}-{}", std::process::id()));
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
        .join("tests/fixtures/phase53-wishlist")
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

fn assert_success(case: &str, function: &str) -> String {
    let run = run(case, function, &[]);
    assert_eq!(run.code, 0, "{case}: {}\n{}", run.stderr, run.stdout);
    run.stdout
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

fn decomposition(case: &str, function: &str) -> Json {
    let run = run(case, function, &["--format", "json"]);
    assert_eq!(run.code, 0, "{case} json: {}\n{}", run.stderr, run.stdout);
    serde_json::from_str(&run.stdout)
        .unwrap_or_else(|error| panic!("{case} json: {error}\n{}", run.stdout))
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

fn assert_bool_satisfied(text: &str, label: &str) {
    for line in [
        "A1. Test Consistency: Satisfied",
        "A2. Anchored feasibility: Satisfied",
        "B1. Type determination: Satisfied",
        "B2. Coordinate determination: Satisfied",
        "C. Implementation–Test Conformance: Satisfied",
    ] {
        assert!(text.contains(line), "{label} missing {line}\n{text}");
    }
    assert!(
        !text.contains("Violated") && !text.contains("Unknown") && !text.contains("Unsupported"),
        "{label} should satisfy every check:\n{text}"
    );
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

fn assert_quiet(code: i32, text: &str, label: &str) {
    assert_eq!(code, 0, "{label} should pass:\n{text}");
}

#[test]
fn at_max_counts_the_type_end_as_a_boundary() {
    let text = assert_success("at-max", "is_max");
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("x in {-1, 0, 1, 2147483646, 2147483647} (cut points 0, 2147483646, 2147483647 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert_bool_satisfied(&text, "is_max");
    assert!(!text.contains("Note:"), "{text}");
    let json = decomposition("at-max", "is_max");
    assert_eq!(json["decomposition"]["cell_count"], 2);
    assert_eq!(json["decomposition"]["complete"], true);
    assert_eq!(
        segment_labels(&json),
        ["x < 2147483647".to_owned(), "x == 2147483647".to_owned()]
    );
    assert_eq!(cell_labels(&json), ["false".to_owned(), "true".to_owned()]);
    assert_eq!(witnessed(&json), [true, true]);
    assert!(notes(&json).is_empty(), "{json}");
    assert_quiet(
        run("at-max", "is_max", &["--fail-on", "unknown"]).code,
        &text,
        "at-max unknown",
    );
}

#[test]
fn overflow_add_notes_the_cell_that_contains_the_maximum() {
    let text = assert_success("overflow-add", "inc");
    assert!(
        text.contains("Decomposition: 1 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("x in {-1, 0, 1, 41, 42} (cut points 0, 41 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(
        text.contains("Note: x (any): `(x + 1)` can overflow in this range"),
        "{text}"
    );
    assert_valued_satisfied(&text, "inc");
    let json = decomposition("overflow-add", "inc");
    assert_eq!(json["decomposition"]["cell_count"], 1);
    assert_eq!(segment_labels(&json), ["x (any)".to_owned()]);
    assert_eq!(cell_labels(&json), ["(x + 1)".to_owned()]);
    assert_eq!(witnessed(&json), [true]);
    assert_eq!(
        notes(&json),
        ["x (any): `(x + 1)` can overflow in this range".to_owned()]
    );
}

#[test]
fn usize_bound_closes_the_lower_end_at_zero() {
    let text = assert_success("usize-bound", "is_zero");
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("x in {0, 1, 2} (cut points 0, 1 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(!text.contains("18446744073709551615"), "{text}");
    assert!(!text.contains("whose upper bound"), "{text}");
    assert_bool_satisfied(&text, "is_zero");
    assert!(!text.contains("Note:"), "{text}");
    let json = decomposition("usize-bound", "is_zero");
    assert_eq!(
        segment_labels(&json),
        ["x == 0".to_owned(), "x >= 1".to_owned()]
    );
    assert_eq!(cell_labels(&json), ["true".to_owned(), "false".to_owned()]);
    assert_eq!(witnessed(&json), [true, true]);
    assert!(notes(&json).is_empty(), "{json}");
}

#[test]
fn wrapping_add_splits_at_the_type_end_and_satisfies_every_check() {
    let text = assert_success("wrapping", "bump");
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("x in {0, 1, 254, 255} (cut points 0, 254, 255 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(!text.contains("Note:"), "{text}");
    assert_valued_satisfied(&text, "bump");
    let json = decomposition("wrapping", "bump");
    assert_eq!(
        segment_labels(&json),
        ["x < 255".to_owned(), "x >= 255".to_owned()]
    );
    assert_eq!(
        cell_labels(&json),
        ["(x + 1)".to_owned(), "(x + -255)".to_owned()]
    );
    assert_eq!(witnessed(&json), [true, true]);
    assert!(notes(&json).is_empty(), "{json}");
    assert_quiet(
        run("wrapping", "bump", &["--fail-on", "violated"]).code,
        &text,
        "wrapping violated",
    );
}

#[test]
fn checked_add_separates_none_and_leaves_the_interior_unwitnessed() {
    let text = assert_success("checked", "inc_checked");
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("x in {-1, 0, 1, 2147483647} (cut points 0, 2147483647 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("Partition determination: Violated"), "{text}");
    assert!(
        text.contains("Boundary at 2147483647 on x: 2147483646 undetermined points."),
        "{text}"
    );
    assert!(
        text.contains("Suggested inputs: inc_checked(2147483646), inc_checked(2147483645), inc_checked(2147483644), inc_checked(2147483643), inc_checked(2147483642)"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert!(!text.contains("Note:"), "{text}");
    assert!(
        !text.contains("Unknown") && !text.contains("Unsupported"),
        "{text}"
    );
    let json = decomposition("checked", "inc_checked");
    assert_eq!(
        segment_labels(&json),
        ["x < 2147483647".to_owned(), "x >= 2147483647".to_owned()]
    );
    assert_eq!(
        cell_labels(&json),
        ["Some((x + 1))".to_owned(), "None".to_owned()]
    );
    assert_eq!(witnessed(&json), [true, true]);
    assert!(notes(&json).is_empty(), "{json}");
    let violated = run("checked", "inc_checked", &["--fail-on", "violated"]);
    assert_eq!(violated.code, 1, "{}", violated.stdout);
    // `unknown` also matches Violated, so the unwitnessed gap fails this flag too.
    let unknown = run("checked", "inc_checked", &["--fail-on", "unknown"]);
    assert_eq!(unknown.code, 1, "{}", unknown.stdout);
}

#[test]
fn checked_add_is_satisfied_when_the_neighbor_of_the_end_is_tested() {
    let scratch = Scratch::new("checked-adjacent");
    scratch.write(
        "impl.rs",
        "pub fn inc_checked(x: i32) -> Option<i32> { x.checked_add(1) }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() {\n    assert_eq!(inc_checked(0), Some(1));\n    assert_eq!(inc_checked(i32::MAX - 1), Some(i32::MAX));\n    assert_eq!(inc_checked(i32::MAX), None);\n}\n",
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "inc_checked",
        &[],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stderr, run.stdout);
    assert!(
        run.stdout
            .contains("Decomposition: 2 cells (extraction complete)"),
        "{}",
        run.stdout
    );
    assert!(run.stdout.contains("2147483646"), "{}", run.stdout);
    assert!(!run.stdout.contains("Note:"), "{}", run.stdout);
    assert_valued_satisfied(&run.stdout, "inc_checked adjacent");
    let json = scratch_json(&scratch, "inc_checked");
    assert_eq!(
        segment_labels(&json),
        ["x < 2147483647".to_owned(), "x >= 2147483647".to_owned()]
    );
    assert_eq!(
        cell_labels(&json),
        ["Some((x + 1))".to_owned(), "None".to_owned()]
    );
    assert_eq!(witnessed(&json), [true, true]);
    assert!(notes(&json).is_empty(), "{json}");
}

#[test]
fn saturating_add_clamps_at_the_end() {
    let scratch = Scratch::new("saturating-add");
    scratch.write(
        "impl.rs",
        "pub fn sat(x: u8) -> u8 { x.saturating_add(1) }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() {\n    assert_eq!(sat(0), 1);\n    assert_eq!(sat(254), 255);\n    assert_eq!(sat(255), 255);\n}\n",
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "sat",
        &[],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stderr, run.stdout);
    assert!(
        run.stdout
            .contains("x in {0, 1, 254, 255} (cut points 0, 254, 255 split the domain; the remaining values each sample one interval)"),
        "{}",
        run.stdout
    );
    assert!(!run.stdout.contains("Note:"), "{}", run.stdout);
    assert_valued_satisfied(&run.stdout, "sat");
    let json = scratch_json(&scratch, "sat");
    assert_eq!(
        segment_labels(&json),
        ["x < 255".to_owned(), "x >= 255".to_owned()]
    );
    assert_eq!(cell_labels(&json), ["(x + 1)".to_owned(), "255".to_owned()]);
    assert_eq!(witnessed(&json), [true, true]);
}

#[test]
fn wrapping_sub_uses_the_modulus_on_the_low_side() {
    let scratch = Scratch::new("wrapping-sub");
    scratch.write(
        "impl.rs",
        "pub fn down(x: u8) -> u8 { x.wrapping_sub(1) }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() {\n    assert_eq!(down(0), 255);\n    assert_eq!(down(1), 0);\n}\n",
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "down",
        &[],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stderr, run.stdout);
    assert!(!run.stdout.contains("Note:"), "{}", run.stdout);
    assert_valued_satisfied(&run.stdout, "down");
    let json = scratch_json(&scratch, "down");
    assert_eq!(
        segment_labels(&json),
        ["x < 1".to_owned(), "x >= 1".to_owned()]
    );
    assert_eq!(
        cell_labels(&json),
        ["(x + 255)".to_owned(), "(x - 1)".to_owned()]
    );
    assert_eq!(witnessed(&json), [true, true]);
}

#[test]
fn wrapping_mul_by_two_on_i8_is_four_affine_pieces() {
    let scratch = Scratch::new("wrapping-mul");
    scratch.write(
        "impl.rs",
        "pub fn twice(x: i8) -> i8 { x.wrapping_mul(2) }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() {\n    assert_eq!(twice(-128), 0);\n    assert_eq!(twice(-65), 126);\n    assert_eq!(twice(-64), -128);\n    assert_eq!(twice(-1), -2);\n    assert_eq!(twice(0), 0);\n    assert_eq!(twice(63), 126);\n    assert_eq!(twice(64), -128);\n    assert_eq!(twice(127), -2);\n}\n",
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "twice",
        &[],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stderr, run.stdout);
    assert!(
        run.stdout
            .contains("Decomposition: 4 cells (extraction complete)"),
        "{}",
        run.stdout
    );
    assert!(!run.stdout.contains("Note:"), "{}", run.stdout);
    assert_valued_satisfied(&run.stdout, "twice");
    let json = scratch_json(&scratch, "twice");
    assert_eq!(
        segment_labels(&json),
        [
            "x < -64".to_owned(),
            "-64 <= x <= -1".to_owned(),
            "0 <= x <= 63".to_owned(),
            "x >= 64".to_owned(),
        ]
    );
    assert_eq!(
        cell_labels(&json),
        [
            "((x - -128) * 2)".to_owned(),
            "(-128 + ((x - -64) * 2))".to_owned(),
            "(x * 2)".to_owned(),
            "(-128 + ((x - 64) * 2))".to_owned(),
        ]
    );
    assert_eq!(witnessed(&json), [true, true, true, true]);
}

#[test]
fn wrapping_mul_above_the_piece_limit_is_an_extraction_limit() {
    let scratch = Scratch::new("piece-cap");
    scratch.write(
        "impl.rs",
        "pub fn wide(x: u8) -> u8 { x.wrapping_mul(80) }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() {\n    assert_eq!(wide(0), 0);\n}\n",
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "wide",
        &[],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stderr, run.stdout);
    let text = &run.stdout;
    assert!(
        text.contains("Decomposition: extraction incomplete"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(text.contains("A2. Anchored feasibility: Unknown"), "{text}");
    assert!(text.contains("Partition determination: Unknown"), "{text}");
    assert!(
        !text.contains("Type determination") && !text.contains("Coordinate determination"),
        "{text}"
    );
    let reason = "`wrapping_mul` by 80 splits into 80 affine pieces, above the limit of 64";
    assert!(
        text.contains(&format!("抽出の限界: Unsupported: {reason}")),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Unsupported"),
        "{text}"
    );
    assert!(text.contains(&format!("Unsupported: {reason}")), "{text}");
    assert!(!text.contains("Violated"), "{text}");
    assert!(!text.contains("Note:"), "{text}");
    let violated = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "wide",
        &["--fail-on", "violated"],
    );
    assert_eq!(violated.code, 0, "{}", violated.stdout);
    let unknown = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "wide",
        &["--fail-on", "unknown"],
    );
    assert_eq!(unknown.code, 1, "{}", unknown.stdout);
}

#[test]
fn a_branch_that_stays_inside_the_type_has_no_overflow_note() {
    let scratch = Scratch::new("safe-split");
    scratch.write(
        "impl.rs",
        "pub fn safe(x: i32) -> i32 {\n    if x <= 2147483646 { x + 1 } else { x }\n}\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() {\n    assert_eq!(safe(0), 1);\n    assert_eq!(safe(i32::MAX - 1), i32::MAX);\n    assert_eq!(safe(i32::MAX), i32::MAX);\n}\n",
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "safe",
        &[],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stderr, run.stdout);
    assert!(
        run.stdout
            .contains("Decomposition: 2 cells (extraction complete)"),
        "{}",
        run.stdout
    );
    assert!(!run.stdout.contains("Note:"), "{}", run.stdout);
    assert_valued_satisfied(&run.stdout, "safe");
    let json = scratch_json(&scratch, "safe");
    assert_eq!(cell_labels(&json), ["(x + 1)".to_owned(), "x".to_owned()]);
    assert!(notes(&json).is_empty(), "{json}");
}

#[test]
fn unary_minus_notes_the_cell_that_contains_the_minimum() {
    let scratch = Scratch::new("unary-minus");
    scratch.write("impl.rs", "pub fn neg(x: i32) -> i32 { -x }\n");
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() {\n    assert_eq!(neg(1), -1);\n    assert_eq!(neg(0), 0);\n}\n",
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "neg",
        &[],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stderr, run.stdout);
    assert!(
        run.stdout
            .contains("Decomposition: 1 cells (extraction complete)"),
        "{}",
        run.stdout
    );
    assert!(
        run.stdout
            .contains("Note: x (any): `(-x)` can overflow in this range"),
        "{}",
        run.stdout
    );
    assert_valued_satisfied(&run.stdout, "neg");
}
