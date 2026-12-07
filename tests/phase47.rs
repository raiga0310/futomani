//! Phase 47: `--fail-on` is an opt-in exit code for CI (D64).
//!
//! The report bytes stay the same. Only the process status changes, and
//! only when the flag is set. The default remains 0 for any diagnosis
//! and 2 when the run fails before a report.

use std::path::PathBuf;
use std::process::Command;

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

fn fixture(phase: &str, case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join(format!("tests/fixtures/phase{phase}-wishlist"))
        .join(case)
        .join(file)
}

fn analyze(phase: &str, case: &str, function: &str, extra: &[&str]) -> Run {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(fixture(phase, case, "impl.rs"))
        .arg("--tests")
        .arg(fixture(phase, case, "tests.rs"))
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .args(extra)
        .output()
        .unwrap_or_else(|error| panic!("run {case}: {error}"));
    Run {
        code: output
            .status
            .code()
            .unwrap_or_else(|| panic!("{case}: no status")),
        stdout: String::from_utf8(output.stdout).unwrap_or_else(|error| panic!("{case}: {error}")),
        stderr: String::from_utf8(output.stderr).unwrap_or_else(|error| panic!("{case}: {error}")),
    }
}

/// The three flag settings must print the same report and the expected statuses.
fn assert_gate(phase: &str, case: &str, function: &str, codes: [i32; 3]) {
    let plain = analyze(phase, case, function, &[]);
    let violated = analyze(phase, case, function, &["--fail-on", "violated"]);
    let unknown = analyze(phase, case, function, &["--fail-on", "unknown"]);
    assert_eq!(
        [plain.code, violated.code, unknown.code],
        codes,
        "{case} exit codes\nplain stderr: {}\nviolated stderr: {}\nunknown stderr: {}",
        plain.stderr,
        violated.stderr,
        unknown.stderr
    );
    assert_eq!(
        violated.stdout, plain.stdout,
        "{case} text changed under violated"
    );
    assert_eq!(
        unknown.stdout, plain.stdout,
        "{case} text changed under unknown"
    );
    assert_eq!(
        violated.stderr, plain.stderr,
        "{case} stderr changed under violated"
    );
    assert_eq!(
        unknown.stderr, plain.stderr,
        "{case} stderr changed under unknown"
    );
}

#[test]
fn a_satisfied_report_exits_zero_at_every_level() {
    assert_gate("46", "lifetime-str", "shout", [0, 0, 0]);
    let text = analyze("46", "lifetime-str", "shout", &[]).stdout;
    assert!(
        !text.contains("Violated") && !text.contains("Unknown") && !text.contains("Unsupported"),
        "shout should satisfy every check:\n{text}"
    );
}

#[test]
fn a_violated_check_fails_either_level_and_passes_by_default() {
    assert_gate("42", "string-payload", "is_word", [0, 1, 1]);
    let text = analyze("42", "string-payload", "is_word", &[]).stdout;
    assert!(text.contains("B1. Type determination: Violated"), "{text}");

    let json = analyze("42", "string-payload", "is_word", &["--format", "json"]);
    let json_violated = analyze(
        "42",
        "string-payload",
        "is_word",
        &["--format", "json", "--fail-on", "violated"],
    );
    assert_eq!(json.code, 0, "{}", json.stderr);
    assert_eq!(json_violated.code, 1, "{}", json_violated.stderr);
    assert_eq!(
        json_violated.stdout, json.stdout,
        "json changed under fail-on"
    );
    assert_eq!(json_violated.stderr, json.stderr);
}

#[test]
fn an_unknown_check_fails_only_the_stricter_level() {
    // Phase 51 reads `Range::contains`, so the Unknown-only gate moved
    // to the sum atom. `over` has Unknown checks and no Violated check.
    assert_gate("51", "sum-atom-out", "over", [0, 0, 1]);
    let text = analyze("51", "sum-atom-out", "over", &[]).stdout;
    assert!(text.contains("A2. Anchored feasibility: Unknown"), "{text}");
    assert!(
        text.contains("a sum of integer parameters is outside difference constraints"),
        "{text}"
    );
    assert!(
        !text.contains("Violated"),
        "over should have no Violated check, or --fail-on violated would be 1:\n{text}"
    );
}

#[test]
fn a_violated_state_check_fails_violated() {
    assert_gate("45", "counter-unwitnessed", "reset_if_high", [0, 1, 1]);
    let text = analyze("45", "counter-unwitnessed", "reset_if_high", &[]).stdout;
    assert!(text.contains("Partition determination: Violated"), "{text}");
    assert!(
        text.contains("Target: Counter::reset_if_high (method)"),
        "{text}"
    );
}

#[test]
fn help_tells_ci_to_pass_fail_on_violated() {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .args(["analyze", "--help"])
        .output()
        .expect("help");
    assert!(output.status.success(), "{output:?}");
    let help = String::from_utf8(output.stdout).expect("help utf-8");
    assert!(
        help.contains("--fail-on") && help.contains("violated") && help.contains("For CI"),
        "{help}"
    );
}

#[test]
fn an_unknown_fail_on_level_is_a_usage_error() {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .args([
            "analyze",
            "--function",
            "shout",
            "--fail-on",
            "satisfied",
            "--color",
            "never",
        ])
        .output()
        .expect("bad level");
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
}
