//! Tuple returns and `String` returns.
//!
//! The five acceptance pairs live under `../.scratch/phase20-wishlist`.
//! A tuple of two to four scalars is a [`contract_lens::ir::Ty::Record`]
//! with [`contract_lens::ir::RecordForm::Tuple`]. `String` is a valued
//! return on the `&str` point lattice. Neither adds an input axis.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use contract_lens::{
    analyzer::{Analysis, analyze_primary},
    anchored::ReasonTag,
    contract::{
        DiagnosticStatus::{Satisfied, Unknown},
        SkippedReason,
    },
    frontend::{FrontendError, parse_implementation, parse_tests},
    ir::Value,
};
use serde_json::{Value as Json, json};

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase20-wishlist")
        .join(case)
        .join(file)
}

fn wishlist(case: &str, file: &str) -> String {
    let path = wishlist_path(case, file);
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {}: {error}", path.display()))
}

struct Run {
    analysis: Analysis,
    params: Vec<String>,
    source: String,
    text: String,
    json: Json,
}

fn acceptance(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    let mut implementation = parse_implementation(&source, function)
        .unwrap_or_else(|error| panic!("parse {function}: {error}"));
    let parsed = parse_tests(&tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("parse tests for {function}: {error}"));
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains for {function}: {error}"));
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    );
    let text = cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--color", "never"],
    );
    let json = serde_json::from_str(&cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--format", "json", "--color", "never"],
    ))
    .unwrap_or_else(|error| panic!("json for {function}: {error}"));
    Run {
        analysis,
        params: implementation.signature.params().to_vec(),
        source: implementation.signature.rust_source(),
        text,
        json,
    }
}

fn cli(implementation: &Path, tests: &Path, function: &str, extra: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_contract-lens"))
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--tests")
        .arg(tests)
        .arg("--function")
        .arg(function)
        .args(extra)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "status: {:?}\nstderr: {}\nstdout: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn labels(run: &Run) -> Vec<String> {
    run.json["decomposition"]["cells"]
        .as_array()
        .unwrap_or_else(|| panic!("cells missing: {}", run.json))
        .iter()
        .map(|cell| {
            cell["label"]
                .as_str()
                .unwrap_or_else(|| panic!("label missing: {cell}"))
                .to_owned()
        })
        .collect()
}

fn segments(run: &Run) -> Vec<String> {
    run.json["decomposition"]["axes"]
        .as_array()
        .unwrap_or_else(|| panic!("axes missing: {}", run.json))
        .iter()
        .flat_map(|axis| {
            axis["segments"]
                .as_array()
                .unwrap_or_else(|| panic!("segments missing: {axis}"))
                .iter()
                .map(|segment| {
                    segment["label"]
                        .as_str()
                        .unwrap_or_else(|| panic!("segment label missing: {segment}"))
                        .to_owned()
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

fn witnessed(run: &Run) -> Vec<bool> {
    run.json["decomposition"]["cells"]
        .as_array()
        .unwrap_or_else(|| panic!("cells missing"))
        .iter()
        .map(|cell| cell["witnessed"].as_bool().expect("witnessed"))
        .collect()
}

fn partition_lines(run: &Run) -> String {
    run.analysis
        .partition_determination
        .as_ref()
        .expect("partition determination")
        .evidence
        .lines
        .join("\n")
}

const VALUE_SCOPE: &str = "This check decides which shape sits on which cell and whether boundary positions are pinned. The value a non-constant shape takes at an untested point is outside this check.";

const TUPLE_SCOPE: &str = "This check decides which tuple sits on which cell and whether boundary positions are pinned. The value a non-constant element takes at an untested point is outside this check.";

fn assert_satisfied(run: &Run) {
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Satisfied);
    assert!(run.analysis.type_determination.is_none());
    assert!(run.analysis.coordinate_determination.is_none());
    let lines = partition_lines(run);
    assert_eq!(
        run.analysis
            .partition_determination
            .as_ref()
            .expect("partition")
            .status,
        Satisfied,
        "{lines}"
    );
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
}

fn unsupported(source: &str) -> String {
    match parse_implementation(source, "f") {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(parsed) => panic!(
            "expected a rejection, got {}",
            parsed.signature.rust_source()
        ),
        Err(error) => panic!("{error}"),
    }
}

#[test]
fn tswap_is_satisfied_on_one_varying_tuple() {
    let run = acceptance("tswap", "swap");
    assert_eq!(run.params, ["p.0".to_owned(), "p.1".to_owned()]);
    assert_eq!(run.source, "fn swap(p: (i32, i32)) -> (i32, i32)");
    assert_satisfied(&run);
    assert_eq!(labels(&run), ["(p.1, p.0)".to_owned()]);
    assert_eq!(witnessed(&run), [true]);
    let lines = partition_lines(&run);
    assert!(lines.contains(TUPLE_SCOPE), "{lines}");
    assert!(run.text.contains(TUPLE_SCOPE), "{}", run.text);
    assert!(
        run.text
            .contains("Signature: fn swap(p: (i32, i32)) -> (i32, i32)"),
    );
    assert!(!run.text.contains("Type determination"), "{}", run.text);
}

#[test]
fn tclassify_pins_the_existing_non_negative_cut() {
    // `n >= 0` is the existing greater-or-equal lattice: `n < 0` and
    // `n >= 0`. The two tests sit on those cells and on adjacent
    // integers, so the cut is pinned. There is no separate `n > 0` cell.
    let run = acceptance("tclassify", "classify");
    assert_eq!(run.params, ["n".to_owned()]);
    assert_eq!(run.source, "fn classify(n: i32) -> (bool, i32)");
    assert_satisfied(&run);
    assert_eq!(segments(&run), ["n < 0".to_owned(), "n >= 0".to_owned()]);
    assert_eq!(
        labels(&run),
        ["(false, (-n))".to_owned(), "(true, n)".to_owned()]
    );
    assert_eq!(witnessed(&run), [true, true]);
    let lines = partition_lines(&run);
    assert!(lines.contains(TUPLE_SCOPE), "{lines}");
    assert!(!lines.contains("Unwitnessed"), "{lines}");
    assert!(
        run.text.contains("Partition determination: Satisfied"),
        "{}",
        run.text
    );
    assert!(!run.text.contains("Type determination"), "{}", run.text);
}

#[test]
fn slabel_is_satisfied_with_the_valued_return_sentence() {
    let run = acceptance("slabel", "label");
    assert_eq!(run.params, ["adult".to_owned()]);
    assert_eq!(run.source, "fn label(adult: bool) -> String");
    assert_satisfied(&run);
    assert_eq!(
        labels(&run),
        ["\"minor\"".to_owned(), "\"adult\"".to_owned()]
    );
    assert_eq!(witnessed(&run), [true, true]);
    let lines = partition_lines(&run);
    assert!(lines.contains(VALUE_SCOPE), "{lines}");
    assert!(!lines.contains("which tuple"), "{lines}");
    assert!(!lines.contains("which record"), "{lines}");
    assert!(run.text.contains(VALUE_SCOPE), "{}", run.text);
}

#[test]
fn sgreet_reduces_the_other_cell_to_the_argument() {
    let run = acceptance("sgreet", "greet");
    assert_eq!(run.params, ["s".to_owned()]);
    assert_eq!(run.source, "fn greet(s: &str) -> String");
    assert_satisfied(&run);
    assert_eq!(
        segments(&run),
        [
            "s == \"admin\"".to_owned(),
            "s is neither \"admin\"".to_owned()
        ]
    );
    assert_eq!(labels(&run), ["\"root\"".to_owned(), "s".to_owned()]);
    assert_eq!(witnessed(&run), [true, true]);
    let lines = partition_lines(&run);
    assert!(lines.contains(VALUE_SCOPE), "{lines}");
    assert!(!lines.contains("Unwitnessed"), "{lines}");
}

#[test]
fn sbad_keeps_the_signature_and_stops_at_extraction() {
    let run = acceptance("sbad", "shout");
    assert_eq!(run.source, "fn shout(s: &str) -> String");
    assert!(run.analysis.type_determination.is_none());
    let partition = run
        .analysis
        .partition_determination
        .as_ref()
        .expect("partition");
    assert_eq!(partition.status, Unknown);
    assert_eq!(partition.reason_tag, Some(ReasonTag::ExtractionLimit));
    let reason = partition.reason.as_deref().unwrap_or("");
    assert!(reason.contains("抽出の限界"), "{reason}");
    assert!(
        reason.contains("expected a literal, a parameter of the return type"),
        "{reason}"
    );
    let lines = partition_lines(&run);
    assert!(lines.contains(VALUE_SCOPE), "{lines}");
    assert!(run.text.contains("抽出の限界"), "{}", run.text);
    assert!(
        run.text.contains("Signature: fn shout(s: &str) -> String"),
        "{}",
        run.text
    );
    assert!(!run.analysis.decomposition.complete);
}

#[test]
fn tuple_arity_and_element_position_reject_the_whole_return() {
    let five = unsupported("fn f(n: i32) -> (i32, i32, i32, i32, i32) { (n, n, n, n, n) }");
    assert!(
        five.contains("a tuple return must have 2 to 4 elements, not 5"),
        "{five}"
    );
    let one = unsupported("fn f(n: i32) -> (i32,) { (n,) }");
    assert!(
        one.contains("a tuple return must have 2 to 4 elements, not 1"),
        "{one}"
    );
    let unit = unsupported("fn f(n: i32) -> () { () }");
    assert!(
        unit.contains("a tuple return must have 2 to 4 elements, not 0"),
        "{unit}"
    );
    let nested = unsupported("fn f(n: i32) -> (i32, (i32, i32)) { (n, (n, n)) }");
    assert!(
        nested.contains("element `1`") && nested.contains("tuple return types are unsupported"),
        "{nested}"
    );
    let string_element = unsupported("fn f(s: &str) -> (i32, String) { (1, s.to_string()) }");
    assert!(
        string_element.contains("element `1`")
            && string_element.contains("String return types are unsupported"),
        "{string_element}"
    );
    let option = unsupported("fn f(n: i32) -> (bool, Option<bool>) { (true, Some(true)) }");
    assert!(
        option.contains("element `1`")
            && option.contains("expected an integer, bool, char, or &str tuple element"),
        "{option}"
    );
}

#[test]
fn an_unreadable_tuple_element_rejects_the_whole_body() {
    let parsed = parse_implementation("fn f(n: i32) -> (i32, i32) { (n, unknown(n)) }", "f")
        .unwrap_or_else(|error| panic!("signature stands: {error}"));
    assert_eq!(parsed.signature.rust_source(), "fn f(n: i32) -> (i32, i32)");
    let reason = parsed
        .body
        .as_ref()
        .expect_err("body is unreadable")
        .to_string();
    assert!(
        reason.contains("expected a literal") || reason.contains("unknown"),
        "{reason}"
    );
}

#[test]
fn an_element_access_expectation_is_skipped() {
    let source = "fn swap(p: (i32, i32)) -> (i32, i32) { (p.1, p.0) }";
    let tests = "#[test] fn t() { assert_eq!(swap((1, 2)).0, 2); }";
    let implementation = parse_implementation(source, "swap").unwrap();
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    assert!(parsed.cases.is_empty(), "{:?}", parsed.cases);
    assert_eq!(parsed.skipped.len(), 1);
    let skipped = parsed.skipped.first().expect("skip");
    assert_eq!(skipped.reason, SkippedReason::UnsupportedAssertion);
    assert_eq!(skipped.reason.label(), "unsupported assertion form");
}

#[test]
fn string_expectations_and_passthrough_shapes_lower() {
    let source = r#"
        fn label(adult: bool) -> String {
            if adult { "adult".to_string() } else { "minor".to_owned() }
        }
        fn greet(s: &str) -> String {
            if s == "admin" { std::string::String::from("root") } else { s.to_owned() }
        }
        fn echo(s: String) -> String { s }
        fn bare(n: i32) -> String { if n > 0 { "yes" } else { String::from("no") } }
        fn letters(c: char, s: &str) -> (char, &str, bool, i32) {
            (c, s, c == 'a', 1)
        }
    "#;
    let label = parse_implementation(source, "label").unwrap();
    assert!(label.body.is_ok(), "{:?}", label.body);
    let tests = r#"
        #[test]
        fn t() {
            assert_eq!(label(true), "adult");
            assert_eq!(label(false), String::from("minor"));
            assert_eq!(label(false), "minor".to_string());
            assert_eq!(label(true), "adult".to_owned());
        }
    "#;
    let parsed = parse_tests(tests, &label.signature).unwrap();
    assert_eq!(parsed.cases.len(), 4, "{:?}", parsed.skipped);
    assert!(
        parsed
            .cases
            .iter()
            .all(|case| matches!(case.expected, Value::Str(_))),
        "{:?}",
        parsed.cases
    );

    let greet = parse_implementation(source, "greet").unwrap();
    assert!(greet.body.is_ok(), "{:?}", greet.body);
    let echo = parse_implementation(source, "echo").unwrap();
    assert!(echo.body.is_ok(), "{:?}", echo.body);
    assert_eq!(echo.signature.rust_source(), "fn echo(s: String) -> String");
    let bare = parse_implementation(source, "bare").unwrap();
    assert!(bare.body.is_ok(), "{:?}", bare.body);
    let letters = parse_implementation(source, "letters").unwrap();
    assert_eq!(
        letters.signature.rust_source(),
        "fn letters(c: char, s: &str) -> (char, &str, bool, i32)"
    );
    assert!(letters.body.is_ok(), "{:?}", letters.body);

    let compared = r"
        struct Pair { neg: bool, n: i32 }
        fn sign(n: i32) -> Pair { Pair { neg: n < 0, n } }
    ";
    let sign = parse_implementation(compared, "sign").unwrap();
    assert!(sign.body.is_ok(), "{:?}", sign.body);
}

#[test]
fn class_sufficiency_does_not_panic_on_tuple_or_string_returns() {
    for (case, function, verdict) in [
        ("tswap", "swap", "Partition determination: Satisfied"),
        ("slabel", "label", "Partition determination: Satisfied"),
        ("sgreet", "greet", "Partition determination: Satisfied"),
        (
            "tclassify",
            "classify",
            "Partition determination: Satisfied",
        ),
    ] {
        let text = cli(
            &wishlist_path(case, "impl.rs"),
            &wishlist_path(case, "tests.rs"),
            function,
            &["--color", "never", "--class-sufficiency"],
        );
        assert!(text.contains("クラス十分性"), "{case}\n{text}");
        assert!(text.contains(verdict), "{case}\n{text}");
    }
}

#[test]
fn execute_compares_tuple_and_string_returns() {
    let swap = execute_json("tswap", "swap");
    let tested = ran(&swap, "tswap");
    assert_eq!(tested.len(), 2, "{swap}");
    assert_eq!(tested[0]["inputs"], json!([1, 2]));
    assert_eq!(tested[0]["outcome"]["kind"], "returned");
    assert_eq!(tested[0]["outcome"]["output"], "(2, 1)");
    assert_eq!(tested[1]["outcome"]["output"], "(3, 3)");

    let classify = execute_json("tclassify", "classify");
    let tested = ran(&classify, "tclassify");
    assert_eq!(tested[0]["inputs"], json!([-1]));
    assert_eq!(tested[0]["outcome"]["output"], "(false, 1)");
    assert_eq!(tested[1]["inputs"], json!([0]));
    assert_eq!(tested[1]["outcome"]["output"], "(true, 0)");

    let label = execute_json("slabel", "label");
    let tested = ran(&label, "slabel");
    assert_eq!(tested[0]["inputs"], json!([true]));
    assert_eq!(tested[0]["outcome"]["output"], "adult");
    assert_eq!(tested[1]["inputs"], json!([false]));
    assert_eq!(tested[1]["outcome"]["output"], "minor");

    let greet = execute_json("sgreet", "greet");
    let tested = ran(&greet, "sgreet");
    assert_eq!(tested[0]["inputs"], json!(["admin"]));
    assert_eq!(tested[0]["outcome"]["output"], "root");
    assert_eq!(tested[1]["inputs"], json!(["bob"]));
    assert_eq!(tested[1]["outcome"]["output"], "bob");

    let shout = execute_json("sbad", "shout");
    let tested = ran(&shout, "sbad");
    assert_eq!(tested.len(), 1, "{shout}");
    assert_eq!(tested[0]["inputs"], json!(["hey"]));
    assert_eq!(tested[0]["outcome"]["kind"], "returned");
    assert_eq!(tested[0]["outcome"]["output"], "hey!");
}

fn ran<'a>(report: &'a Json, case: &str) -> &'a Vec<Json> {
    report["execution"]["ran"]["tested"]
        .as_array()
        .unwrap_or_else(|| panic!("{case}: {report}"))
}

fn execute_json(case: &str, function: &str) -> Json {
    let json = cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--format", "json", "--color", "never", "--execute"],
    );
    serde_json::from_str(&json)
        .unwrap_or_else(|error| panic!("json for {function}: {error}\n{json}"))
}
