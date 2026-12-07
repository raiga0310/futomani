//! u64 and usize on the integer axis.
//!
//! The four acceptance cases live under `tests/fixtures/phase13-wishlist`.
//! JSON keeps an `i64` as a number and writes a wider integer as a
//! decimal string. A comparison that does not reach the end of `usize`
//! does not print the type maximum. A `usize` domain with no cut names
//! both ends of the 64-bit model, including `u64::MAX`.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use serde_json::{Value, json};

const USIZE_MAX_TEXT: &str = "18446744073709551615";

fn wishlist(name: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase13-wishlist")
        .join(name)
        .join(file)
}

fn run(implementation: &Path, tests: &Path, function: &str, format: &str, execute: bool) -> String {
    let mut command = Command::new(env!("CARGO_BIN_EXE_futomani"));
    command
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--tests")
        .arg(tests)
        .arg("--function")
        .arg(function)
        .args(["--format", format, "--color", "never"]);
    if execute {
        command.arg("--execute");
    }
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("run {function}: {error}"));
    assert!(
        output.status.success(),
        "{function} {format}: {:?}\nstderr: {}\nstdout: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8(output.stdout).unwrap_or_else(|error| panic!("utf-8 {function}: {error}"))
}

fn reports(name: &str, function: &str) -> (Value, String) {
    let implementation = wishlist(name, "impl.rs");
    let tests = wishlist(name, "tests.rs");
    let json = run(&implementation, &tests, function, "json", false);
    let text = run(&implementation, &tests, function, "text", false);
    let report: Value = serde_json::from_str(&json)
        .unwrap_or_else(|error| panic!("json for {function}: {error}\n{json}"));
    (report, text)
}

fn status(report: &Value, check: &str) -> String {
    report[check]["status"]
        .as_str()
        .unwrap_or_else(|| panic!("{check} status"))
        .to_owned()
}

fn lines(report: &Value, check: &str) -> Vec<String> {
    report[check]["evidence"]["lines"]
        .as_array()
        .unwrap_or_else(|| panic!("{check} lines"))
        .iter()
        .map(|line| {
            line.as_str()
                .unwrap_or_else(|| panic!("{check} line"))
                .to_owned()
        })
        .collect()
}

#[test]
fn high_counts_the_gap_around_two_to_the_63_without_listing_it() {
    let (report, text) = reports("high", "is_high");
    assert_eq!(status(&report, "type_determination"), "Satisfied");
    assert_eq!(status(&report, "coordinate_determination"), "Violated");
    assert!(
        text.contains("18446744073709551614 undetermined points"),
        "{text}"
    );
    assert!(!text.contains("undetermined points {"), "{text}");
    let range = &report["coordinate_determination"]["evidence"]["undetermined"][0]["ranges"][0];
    assert_eq!(range["from"], json!(1));
    assert_eq!(range["to"], json!("18446744073709551614"));
    let points = &report["metadata"]["inferred_domains"][0]["points"];
    assert_eq!(points[0], json!(0));
    assert_eq!(points[2], json!("9223372036854775808"));
    assert_eq!(points[4], json!(USIZE_MAX_TEXT));
}

#[test]
fn high_pinned_adjacent_tests_satisfy_both_checks() {
    let (report, text) = reports("high-pinned", "is_high");
    assert_eq!(status(&report, "type_determination"), "Satisfied");
    assert_eq!(status(&report, "coordinate_determination"), "Satisfied");
    assert!(
        lines(&report, "coordinate_determination").is_empty(),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Satisfied"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
}

#[test]
fn usize_count_does_not_name_a_type_maximum() {
    let (report, text) = reports("count", "big");
    assert_eq!(status(&report, "type_determination"), "Satisfied");
    assert_eq!(status(&report, "coordinate_determination"), "Violated");
    assert!(text.contains("9999 undetermined points"), "{text}");
    assert!(!text.contains(USIZE_MAX_TEXT), "{text}");
    let json = serde_json::to_string(&report).expect("report json");
    assert!(!json.contains(USIZE_MAX_TEXT), "{json}");
    let range = &report["coordinate_determination"]["evidence"]["undetermined"][0]["ranges"][0];
    assert_eq!(range["from"], json!(1));
    assert_eq!(range["to"], json!(9999));
    let segments = &report["decomposition"]["axes"][0]["segments"];
    assert_eq!(segments[0]["label"], json!("n < 100"));
    assert_eq!(segments[1]["label"], json!("n >= 100"));
}

#[test]
fn mix_leaves_the_unwitnessed_cell_in_the_existing_label_style() {
    let (report, text) = reports("mix", "gate");
    assert_eq!(status(&report, "type_determination"), "Violated");
    let evidence = lines(&report, "type_determination");
    assert!(
        evidence
            .iter()
            .any(|line| line == "Unwitnessed cell: n < 5, ok = false"),
        "{evidence:?}\n{text}"
    );
}

#[test]
fn execute_traces_u64_and_usize_arguments() {
    let high = execute_report("high", "is_high");
    let tested = &high["execution"]["ran"]["tested"];
    assert_eq!(tested[0]["inputs"][0], json!(0));
    assert_eq!(tested[0]["outcome"]["output"], json!(false));
    assert_eq!(tested[1]["inputs"][0], json!(USIZE_MAX_TEXT));
    assert_eq!(tested[1]["outcome"]["output"], json!(true));

    let count = execute_report("count", "big");
    let tested = &count["execution"]["ran"]["tested"];
    assert_eq!(tested[0]["inputs"][0], json!(0));
    assert_eq!(tested[0]["outcome"]["output"], json!(false));
    assert_eq!(tested[1]["inputs"][0], json!(10_000));
    assert_eq!(tested[1]["outcome"]["output"], json!(true));
    let rendered = serde_json::to_string(&count).expect("count json");
    assert!(!rendered.contains(USIZE_MAX_TEXT), "{rendered}");
}

fn execute_report(name: &str, function: &str) -> Value {
    let json = run(
        &wishlist(name, "impl.rs"),
        &wishlist(name, "tests.rs"),
        function,
        "json",
        true,
    );
    serde_json::from_str(&json)
        .unwrap_or_else(|error| panic!("json for {function}: {error}\n{json}"))
}

#[test]
fn a_usize_with_no_cuts_names_both_ends_of_the_64_bit_model() {
    let dir = std::env::temp_dir().join("futomani-phase13-unclaimed");
    fs::create_dir_all(&dir).expect("temp dir");
    let implementation = dir.join("impl.rs");
    let tests = dir.join("tests.rs");
    fs::write(&implementation, "fn bare(n: usize) -> bool { true }\n").expect("impl");
    fs::write(&tests, "#[test]\nfn t() { let _ = 1; }\n").expect("tests");
    let text = run(&implementation, &tests, "bare", "text", false);
    assert!(
        text.contains("Decomposition: 1 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains(&format!("n in {{0, {USIZE_MAX_TEXT}}}")),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Violated"), "{text}");
    assert!(text.contains("Unwitnessed cell: n (any)"), "{text}");
    assert!(text.contains("Suggested input: bare(0)"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        !text.contains("whose upper bound this tool does not claim"),
        "{text}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn u128_and_i128_are_rejected_because_the_cut_successor_overflows() {
    let dir = std::env::temp_dir().join("futomani-phase13-carrier");
    fs::create_dir_all(&dir).expect("temp dir");
    let tests = dir.join("tests.rs");
    fs::write(&tests, "#[test]\nfn t() { let _ = 1; }\n").expect("tests");
    for name in ["u128", "i128"] {
        let implementation = dir.join(format!("{name}.rs"));
        fs::write(
            &implementation,
            format!("fn wide(n: {name}) -> bool {{ true }}\n"),
        )
        .expect("impl");
        let text = run(&implementation, &tests, "wide", "text", false);
        assert!(
            text.contains(&format!(
                "integer type `{name}` is unsupported: the successor of a cut at its maximum does not fit in i128"
            )),
            "{text}"
        );
    }
    let _ = fs::remove_dir_all(&dir);
}
