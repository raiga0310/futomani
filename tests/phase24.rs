//! Skipped analyses whose domain product overflows `usize`.
//!
//! `Ty::domain_len` is `u64::MAX` for a float. A tests file the
//! frontend still rejects leaves the parsed signature on the
//! unsupported-report path, which used to multiply those factors
//! with `Iterator::product` and panic. The wishlist pairs are the
//! three inputs from the support-matrix panics.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use serde_json::Value as Json;

const FILE_ATTRIBUTE: &str = "file attributes and shebangs are unsupported";

/// Still rejected after module docs and lint attributes were accepted.
const REJECTED_TESTS: &str = "#![feature(never_type)]\nfn unused() {}\n";

fn write_pair(name: &str, implementation: &str) -> (PathBuf, PathBuf) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    fs::create_dir_all(&dir).unwrap();
    let implementation_path = dir.join("impl.rs");
    let tests_path = dir.join("tests.rs");
    fs::write(&implementation_path, implementation).unwrap();
    fs::write(&tests_path, REJECTED_TESTS).unwrap();
    (implementation_path, tests_path)
}

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase24-wishlist")
        .join(case)
        .join(file)
}

fn analyze(implementation: &Path, tests: &Path, function: &str) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_contract-lens"))
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--tests")
        .arg(tests)
        .arg("--function")
        .arg(function)
        .args(["--format", "json", "--color", "never"])
        .output()
        .unwrap();
    let code = output.status.code().unwrap_or(101);
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    (code, stdout, stderr)
}

fn skipped_report(name: &str, implementation: &str, function: &str) -> Json {
    let (implementation, tests) = write_pair(name, implementation);
    let (code, stdout, stderr) = analyze(&implementation, &tests, function);
    assert_eq!(code, 0, "stderr: {stderr}\nstdout: {stdout}");
    assert!(stderr.is_empty(), "{stderr}");
    let report: Json = serde_json::from_str(&stdout).unwrap_or_else(|error| {
        panic!("json for {function}: {error}\n{stdout}");
    });
    assert_eq!(report["status"], "Unsupported", "{report}");
    assert!(
        report["reason"].as_str().unwrap().contains(FILE_ATTRIBUTE),
        "{report}"
    );
    report
}

#[test]
fn a_skipped_float_and_enum_caps_the_domain_product() {
    let report = skipped_report(
        "phase24-overflow",
        "enum Scale { C, F }\nfn convert(value: f64, from: Scale, to: Scale) -> f64 { value }\n",
        "convert",
    );
    let signature = report["metadata"]["signature"].as_str().unwrap();
    assert!(signature.contains("f64"), "{signature}");
    assert!(signature.contains("Scale"), "{signature}");
    assert_eq!(
        report["metadata"]["input_domain_size"],
        serde_json::to_value(usize::MAX).unwrap()
    );
}

#[test]
fn a_skipped_bool_pair_keeps_the_exact_product() {
    let report = skipped_report(
        "phase24-exact",
        "fn both(a: bool, b: bool) -> bool { a && b }\n",
        "both",
    );
    assert_eq!(report["metadata"]["input_domain_size"], 4);
}

#[test]
fn wishlist_cases_finish_with_an_analysis_report() {
    let cases = [
        ("temp", "convert_temperature"),
        ("subset", "has_subset_with_sum"),
        ("hamming", "hamming_distance_str"),
    ];
    for (case, function) in cases {
        let (code, stdout, stderr) = analyze(
            &wishlist_path(case, "impl.rs"),
            &wishlist_path(case, "tests.rs"),
            function,
        );
        assert_eq!(code, 0, "{case}: stderr: {stderr}\nstdout: {stdout}");
        assert!(stderr.is_empty(), "{case}: {stderr}");
        let report: Json = serde_json::from_str(&stdout).unwrap_or_else(|error| {
            panic!("{case} json: {error}\n{stdout}");
        });
        assert!(
            report.get("consistency").is_some(),
            "{case} should be an analysis report, got {report}"
        );
        assert!(
            report.get("status").is_none(),
            "{case} should not be the skipped-run report"
        );
    }
}
