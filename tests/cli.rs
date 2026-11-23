//! End-to-end tests for the `analyze` CLI: text and JSON reports, the
//! unsupported-input report, determinism, and exit codes.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::{Value, json};

fn example(file: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/eligible")
        .join(file)
}

fn analyze(implementation: &Path, specification: &Path, format: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_contract-lens"))
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--specification")
        .arg(specification)
        .arg("--tests")
        .arg(example("tests.rs"))
        .args([
            "--function",
            "eligible",
            "--max-nodes",
            "7",
            "--format",
            format,
        ])
        .output()
        .unwrap()
}

fn eligible(format: &str) -> Output {
    analyze(
        &example("implementation.rs"),
        &example("specification.rs"),
        format,
    )
}

fn success(output: Output) -> Vec<u8> {
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stderr, b"");
    output.stdout
}

#[test]
fn eligible_text_is_deterministic_and_contains_a_rust_witness() {
    let first = success(eligible("text"));
    assert_eq!(first, success(eligible("text")));
    let text = String::from_utf8(first).unwrap();
    assert!(text.contains("D. Test Sufficiency: Violated"));
    assert!(
        text.contains("fn eligible(is_adult: bool, has_consent: bool) -> bool {\n    is_adult\n}")
    );
    assert!(text.contains("assert_eq!(eligible(true, false), false);"));
    assert!(text.contains("Candidate guarantees are relative to C_k"));
}

#[test]
fn eligible_json_reports_check_statuses_scope_and_counterexample() {
    let report: Value = serde_json::from_slice(&success(eligible("json"))).unwrap();
    assert_eq!(report["signature_compatibility"]["status"], "Satisfied");
    assert_eq!(report["test_consistency"]["status"], "Satisfied");
    assert_eq!(report["conformance"]["status"], "Violated");
    assert_eq!(report["sufficiency"]["status"], "Violated");
    assert_eq!(
        report["sufficiency"]["evidence"]["suggested_test"],
        json!({"inputs": [true, false], "expected": false}),
    );
    let metadata = &report["metadata"];
    assert_eq!(metadata["input_domain_size"], 4);
    assert_eq!(metadata["max_candidates"], 100_000);
    assert_eq!(metadata["truncated"], false);
    assert!(
        metadata["guarantee_scope"]
            .as_str()
            .unwrap()
            .contains("relative to C_k")
    );
}

#[test]
fn unsupported_and_invalid_inputs_use_distinct_exit_codes() {
    let temp = std::env::temp_dir().join(format!("contract-lens-cli-{}", std::process::id()));
    fs::create_dir(&temp).unwrap();
    let implementation = temp.join("implementation.rs");
    let specification = example("specification.rs");

    fs::write(
        &implementation,
        "fn eligible(a: bool, b: bool) -> bool { loop {} }",
    )
    .unwrap();
    let report: Value =
        serde_json::from_slice(&success(analyze(&implementation, &specification, "json"))).unwrap();
    assert_eq!(report["status"], "Unsupported");
    assert!(
        report["reason"]
            .as_str()
            .unwrap()
            .contains("expected a parameter")
    );
    assert_eq!(
        report["metadata"]["not_verified"].as_array().unwrap().len(),
        4
    );
    assert!(report["metadata"]["truncated"].is_null());
    let text =
        String::from_utf8(success(analyze(&implementation, &specification, "text"))).unwrap();
    assert!(text.contains("Unsupported"));
    assert!(text.contains("Exploration: skipped"));

    fs::write(&implementation, "fn eligible(").unwrap();
    let malformed = analyze(&implementation, &specification, "json");
    fs::remove_file(&implementation).unwrap();
    let missing = analyze(&implementation, &specification, "json");
    fs::remove_dir(&temp).unwrap();

    for error in [malformed, missing] {
        assert_eq!(error.status.code(), Some(2));
        assert_eq!(error.stdout, b"");
        assert!(
            String::from_utf8(error.stderr)
                .unwrap()
                .contains("implementation.rs")
        );
    }
}

#[test]
fn selects_named_implementation_and_prefers_specific_specification() {
    let implementation = contract_lens::frontend::parse_implementation(
        "fn other() {} fn eligible(a: bool) -> bool { a }",
        "eligible",
    )
    .unwrap();
    assert_eq!(implementation.signature.name(), "eligible");

    let pair = "fn eligible(a: bool) -> bool { false } fn eligible_spec(a: bool) -> bool { a }";
    let spec = contract_lens::frontend::parse_specification(pair, "eligible").unwrap();
    assert_eq!(spec.signature.name(), "eligible_spec");
    let ambiguous = format!("{pair} fn other() {{}}");
    assert!(matches!(
        contract_lens::frontend::parse_specification(&ambiguous, "eligible"),
        Err(contract_lens::frontend::FrontendError::Unsupported(_))
    ));
}
