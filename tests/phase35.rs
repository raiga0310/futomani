//! Zero-anchored remainder-class representatives, stated families,
//! and empty remainder cells.
//!
//! A class representative is the verified member closest to zero,
//! verified because one residue names two sign classes for
//! truncating remainders. The `Suggested input:` line states the
//! class's arithmetic progression next to the member, with the
//! range of `k` when the class holds on one sign only. A remainder
//! class with no member inside a cut interval builds no cell.

use std::{path::PathBuf, process::Command};

fn wishlist(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase35-wishlist")
        .join(case)
        .join(file)
}

fn run(case: &str, function: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(wishlist(case, "impl.rs"))
        .arg("--tests")
        .arg(wishlist(case, "tests.rs"))
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .output()
        .unwrap_or_else(|error| panic!("run {case}: {error}"));
    assert!(
        output.status.success(),
        "{case}: {:?}\nstderr: {}\nstdout: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8(output.stdout).unwrap()
}

/// The `Suggested input:` line paired with one unwitnessed cell.
fn suggestion_for(text: &str, cell: &str) -> String {
    let mut lines = text.lines().map(str::trim);
    while let Some(line) = lines.next() {
        if line == format!("Unwitnessed cell: {cell}") {
            let next = lines.next().unwrap_or_default();
            return next
                .strip_prefix("Suggested input: ")
                .unwrap_or_else(|| panic!("no suggestion after {cell}:\n{text}"))
                .to_owned();
        }
    }
    panic!("no unwitnessed cell {cell}:\n{text}");
}

#[test]
fn leap_year_suggests_zero_with_the_progression() {
    let text = run("leap", "is_leap_year");
    let suggestion = suggestion_for(&text, "year % 4 == 0, year % 100 == 0, year % 400 == 0");
    assert_eq!(
        suggestion,
        "is_leap_year(0) (year = 400k for any integer k)"
    );
}

#[test]
fn truncating_class_suggests_the_positive_side() {
    let text = run("mod4-sign", "is_one_mod4");
    let suggestion = suggestion_for(&text, "x % 4 == 1");
    assert_eq!(suggestion, "is_one_mod4(1) (x = 4k + 1 (k >= 0))");
}

#[test]
fn truncating_class_suggests_the_negative_side() {
    let text = run("mod4-negative", "is_minus_one_mod4");
    let suggestion = suggestion_for(&text, "x % 4 == -1");
    assert_eq!(suggestion, "is_minus_one_mod4(-1) (x = 4k + 3 (k <= -1))");
}

#[test]
fn a_class_with_no_member_in_an_interval_builds_no_cell() {
    let text = run("empty-cell", "f");
    assert!(
        text.contains("Decomposition: 5 cells"),
        "the empty (x == 5, x % 4 != 1) cell is gone:\n{text}"
    );
    assert!(
        !text.contains("x == 5, x % 4 != 1"),
        "no cell claims x == 5 without x % 4 == 1:\n{text}"
    );
    // The surviving cut cell's suggestion is a verified member:
    // -9223372036854775807 was suggested before verification and
    // satisfies x % 4 == -3, not == 1.
    let suggestion = suggestion_for(&text, "x < 5, x % 4 == 1");
    assert_eq!(suggestion, "f(1)");
}

#[test]
fn json_carries_the_same_suggestion() {
    let implementation = wishlist("leap", "impl.rs");
    let tests = wishlist("leap", "tests.rs");
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--tests")
        .arg(tests)
        .arg("--function")
        .arg("is_leap_year")
        .args(["--format", "json", "--color", "never"])
        .output()
        .expect("run leap json");
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("leap json parses");
    let suggestions: Vec<&str> = report["decomposition"]["cells"]
        .as_array()
        .expect("cells")
        .iter()
        .filter_map(|cell| cell["suggestion"].as_str())
        .collect();
    assert_eq!(
        suggestions,
        ["is_leap_year(0) (year = 400k for any integer k)"]
    );
}
