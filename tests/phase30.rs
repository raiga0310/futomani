//! Phase 30 acceptance: project mode — no file options, the target
//! and its tests resolved across a whole Cargo project.

use std::path::PathBuf;
use std::process::Command;

fn project_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/phase30-project")
}

fn run_project(function: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .args(["analyze", "--function", function])
        .current_dir(project_dir())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "project run failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn a_state_method_is_found_across_the_project() {
    // insert lives in src/db.rs; its traces are split between the
    // embedded tests there and the integration tests in tests/api.rs.
    // The present-with-same-value cell stays unwitnessed.
    let report = run_project("insert");
    assert!(report.contains("Target: Db::insert (method)"), "{report}");
    assert!(report.contains("samples from 2 traces"), "{report}");
    assert!(
        report.contains("Partition determination: Violated"),
        "{report}"
    );
}

#[test]
fn a_free_function_is_found_across_the_project() {
    let report = run_project("classify");
    assert!(report.contains("Target: classify"), "{report}");
    assert!(
        report.contains("B1. Type determination: Satisfied"),
        "{report}"
    );
}

#[test]
fn an_unknown_target_reports_against_the_project() {
    let report = run_project("nonexistent");
    assert!(
        report.contains("no function or state method named `nonexistent` in the project"),
        "{report}"
    );
}
