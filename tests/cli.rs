//! End-to-end tests for the `analyze` CLI: text and JSON reports, the
//! unsupported-input report, determinism, and exit codes.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use contract_lens::report::{TextStyle, UnsupportedReport};
use serde_json::{Value, json};

fn example(file: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/eligible")
        .join(file)
}

fn analyze_command(implementation: &Path, tests: &Path, format: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_contract-lens"));
    command
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--tests")
        .arg(tests)
        .args([
            "--function",
            "eligible",
            "--max-nodes",
            "7",
            "--format",
            format,
        ]);
    command
}

fn eligible(format: &str) -> Output {
    analyze_command(&example("implementation.rs"), &example("tests.rs"), format)
        .output()
        .unwrap()
}

fn success(output: Output) -> Vec<u8> {
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stderr, b"");
    output.stdout
}

#[test]
fn eligible_text_is_deterministic_and_proposes_only_an_input() {
    let first = success(eligible("text"));
    assert_eq!(first, success(eligible("text")));
    let text = String::from_utf8(first).unwrap();
    assert!(text.contains("A1. Test Consistency: Satisfied"));
    assert!(text.contains("A2. Anchored feasibility: Satisfied"));
    assert!(text.contains("B1. Type determination: Violated"));
    assert!(text.contains("B2. Coordinate determination: Satisfied"));
    assert!(text.contains("C. Implementation–Test Conformance: Satisfied"));
    assert!(text.contains("Suggested input: eligible(false, false)"));
    assert!(text.contains("Suggested input: eligible(true, false)"));
    assert!(!text.contains("You decide the expected value"));
    assert!(!text.contains("Witness:"));
    assert!(!text.contains("クラス十分性"));
}

#[test]
fn eligible_json_reports_check_statuses_scope_and_witnesses() {
    let report: Value = serde_json::from_slice(&success(eligible("json"))).unwrap();
    assert_eq!(report["consistency"]["status"], "Satisfied");
    assert_eq!(report["anchored_feasibility"]["status"], "Satisfied");
    assert_eq!(report["type_determination"]["status"], "Violated");
    assert_eq!(report["coordinate_determination"]["status"], "Satisfied");
    assert_eq!(report["implementation_conformance"]["status"], "Satisfied");
    assert!(report.get("realisability").is_none());
    assert!(report.get("sufficiency").is_none());
    assert!(report.get("class_sufficiency").is_none());
    assert!(report.get("partition_determination").is_none());
    let lines = report["type_determination"]["evidence"]["lines"]
        .as_array()
        .unwrap();
    let rendered = lines
        .iter()
        .filter_map(Value::as_str)
        .collect::<Vec<_>>()
        .join("\n");
    assert!(rendered.contains("eligible(false, false)"), "{rendered}");
    assert!(rendered.contains("eligible(true, false)"), "{rendered}");

    let metadata = &report["metadata"];
    assert_eq!(metadata["parameters"], json!(["is_adult", "has_consent"]));
    assert_eq!(metadata["input_domain_size"], 4);
    assert_eq!(metadata["max_candidates"], 100_000);
    assert_eq!(metadata["truncated"], false);
    assert_eq!(metadata["generated_count"], 0);
    assert!(
        metadata["guarantee_scope"]
            .as_str()
            .unwrap()
            .contains("cell decomposition")
    );
}

#[test]
fn unsupported_body_and_unparseable_inputs_have_different_reports() {
    let temp = std::env::temp_dir().join(format!("contract-lens-cli-{}", std::process::id()));
    fs::create_dir_all(&temp).unwrap();
    let implementation = temp.join("implementation.rs");
    let tests = temp.join("tests.rs");
    let render = |implementation: &Path, tests: &Path| -> Value {
        let output = analyze_command(implementation, tests, "json")
            .output()
            .unwrap();
        serde_json::from_slice(&success(output)).unwrap()
    };

    fs::write(
        &implementation,
        "fn other() {} fn eligible(a: bool, b: bool) -> bool { loop {} }",
    )
    .unwrap();
    let partial = render(&implementation, &example("tests.rs"));

    fs::write(&tests, "#[test] fn broken(").unwrap();
    let malformed_tests = render(&implementation, &tests);
    fs::write(&implementation, "fn eligible(").unwrap();
    let malformed_signature = render(&implementation, &example("tests.rs"));
    fs::remove_file(&implementation).unwrap();
    fs::remove_file(&tests).unwrap();
    let missing = analyze_command(&implementation, &example("tests.rs"), "json")
        .output()
        .unwrap();
    fs::remove_dir(&temp).unwrap();

    assert_eq!(partial["consistency"]["status"], "Satisfied");
    assert_eq!(partial["anchored_feasibility"]["status"], "Unknown");
    assert_eq!(
        partial["anchored_feasibility"]["reason_tag"],
        "extraction_limit"
    );
    assert!(
        partial["anchored_feasibility"]["reason"]
            .as_str()
            .unwrap()
            .contains("抽出の限界")
    );
    assert_eq!(partial["type_determination"]["status"], "Unknown");
    assert_eq!(partial["coordinate_determination"]["status"], "Unknown");
    assert_eq!(
        partial["implementation_conformance"]["status"],
        "Unsupported"
    );
    assert!(
        partial["implementation_conformance"]["reason"]
            .as_str()
            .unwrap()
            .contains("expected a parameter")
    );
    assert_eq!(partial["metadata"]["truncated"], false);

    assert_eq!(malformed_tests["status"], "Unsupported");
    assert!(
        malformed_tests["reason"]
            .as_str()
            .unwrap()
            .contains("tests.rs")
    );
    assert!(malformed_tests["metadata"]["signature"].is_string());
    assert_eq!(malformed_signature["status"], "Unsupported");
    assert!(malformed_signature["metadata"]["signature"].is_null());
    assert!(malformed_signature["metadata"]["truncated"].is_null());

    assert_eq!(missing.status.code(), Some(2));
    assert_eq!(missing.stdout, b"");
    assert!(
        String::from_utf8(missing.stderr)
            .unwrap()
            .contains("implementation.rs")
    );
}

fn strip_ansi(text: &str) -> String {
    let mut segments = text.split("\x1b[");
    let mut plain = segments.next().unwrap().to_owned();
    for segment in segments {
        let (parameters, tail) = segment.split_once('m').expect("ANSI SGR terminator");
        assert!(
            parameters
                .bytes()
                .all(|byte| byte.is_ascii_digit() || byte == b';')
        );
        plain.push_str(tail);
    }
    plain
}

#[test]
fn eligible_color_preserves_text_bytes_and_json() {
    let implementation = example("implementation.rs");
    let tests = example("tests.rs");
    let render = |format, color| {
        success(
            analyze_command(&implementation, &tests, format)
                .env("NO_COLOR", "1")
                .arg(color)
                .output()
                .unwrap(),
        )
    };

    let plain = render("text", "--color=never");
    assert!(!plain.contains(&0x1b));
    assert_eq!(plain, render("text", "--color=auto"));
    let styled = render("text", "--color=always");
    let styled = String::from_utf8(styled).unwrap();
    assert!(styled.contains("\x1b[31mViolated"));
    assert_eq!(strip_ansi(&styled).as_bytes(), plain);
    assert_eq!(render("json", "--color=always"), success(eligible("json")));
}

#[test]
fn unsupported_color_preserves_text_bytes() {
    let report =
        UnsupportedReport::new("eligible", None, 7, 100_000, "unsupported operator".into());
    let mut plain = Vec::new();
    report.write_text(&mut plain).unwrap();
    assert!(!plain.contains(&0x1b));

    let mut styled = Vec::new();
    report
        .write_styled_text(&mut styled, TextStyle::Ansi)
        .unwrap();
    let styled = String::from_utf8(styled).unwrap();
    assert!(styled.contains("\x1b[35mUnsupported"));
    assert_eq!(strip_ansi(&styled).as_bytes(), plain);
}
