//! `Vec<T>` and `&Vec<T>` arguments, read through the slice projections.
//!
//! The five acceptance pairs live under `tests/fixtures/phase19-wishlist`.
//! Ownership is the only difference from a shared slice: length,
//! `is_sorted`, `contains`, `iter().all`, and a literal index are the
//! same axes. A suggestion is spelled `vec!` or `&vec!`. Anything else
//! the body does with the vector is an extraction limit, and the
//! signature is still read.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use futomani::{
    analyzer::{Analysis, Check, analyze_primary},
    anchored::{AnchoredEvidence, ReasonTag},
    contract::{
        DiagnosticStatus::{Satisfied, Unknown, Unsupported, Violated},
        SkippedTest, TestCase,
    },
    frontend::{FrontendError, ParsedImplementation, parse_implementation, parse_tests},
    ir::Value,
};
use serde_json::Value as Json;

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase19-wishlist")
        .join(case)
        .join(file)
}

fn wishlist(case: &str, file: &str) -> String {
    let path = wishlist_path(case, file);
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {}: {error}", path.display()))
}

struct Run {
    analysis: Analysis,
    cases: Vec<TestCase>,
    skipped: Vec<SkippedTest>,
    params: Vec<String>,
    source: String,
    text: String,
}

fn acceptance(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    let mut run = diagnose(&source, &tests, function);
    run.text = cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--color", "never"],
    );
    run
}

fn diagnose_parsed(
    implementation: &ParsedImplementation,
    cases: &[TestCase],
    skipped: &[SkippedTest],
) -> Analysis {
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        cases,
        skipped,
        7,
        100_000,
    )
}

fn diagnose(source: &str, tests: &str, function: &str) -> Run {
    let mut implementation = parse_implementation(source, function)
        .unwrap_or_else(|error| panic!("parse {function}: {error}"));
    let parsed = parse_tests(tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("parse tests for {function}: {error}"));
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains for {function}: {error}"));
    let analysis = diagnose_parsed(&implementation, &parsed.cases, &parsed.skipped);
    Run {
        analysis,
        cases: parsed.cases,
        skipped: parsed.skipped,
        params: implementation.signature.params().to_vec(),
        source: implementation.signature.rust_source(),
        text: String::new(),
    }
}

fn cli(implementation: &Path, tests: &Path, function: &str, extra: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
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

fn require<'a>(
    check: Option<&'a Check<AnchoredEvidence>>,
    name: &str,
) -> &'a Check<AnchoredEvidence> {
    check.unwrap_or_else(|| panic!("{name} must be present"))
}

fn bool_checks(run: &Run, name: &str) {
    assert!(run.analysis.decomposition.complete, "{name}");
    assert!(run.analysis.partition_determination.is_none(), "{name}");
    assert_eq!(run.analysis.consistency.status, Satisfied, "{name}");
    assert_eq!(
        run.analysis.anchored_feasibility.status, Satisfied,
        "{name}"
    );
    assert_eq!(
        run.analysis.implementation_conformance.status, Satisfied,
        "{name}"
    );
}

fn evidence(run: &Run, name: &str) -> String {
    require(check_of(run, name), name).evidence.lines.join("\n")
}

fn check_of<'a>(run: &'a Run, name: &str) -> Option<&'a Check<AnchoredEvidence>> {
    match name {
        "B1" => run.analysis.type_determination.as_ref(),
        "B2" => run.analysis.coordinate_determination.as_ref(),
        other => panic!("unknown check {other}"),
    }
}

fn axis_names(run: &Run) -> Vec<String> {
    run.analysis
        .decomposition
        .axes
        .as_ref()
        .unwrap_or_else(|| panic!("axes missing"))
        .iter()
        .map(|axis| axis.parameter.clone())
        .collect()
}

fn cell_text(run: &Run) -> Vec<(String, bool, Option<String>)> {
    let axes = run
        .analysis
        .decomposition
        .axes
        .as_ref()
        .unwrap_or_else(|| panic!("axes missing"));
    let cells = run
        .analysis
        .decomposition
        .cells
        .as_ref()
        .unwrap_or_else(|| panic!("cells missing"));
    cells
        .iter()
        .map(|cell| {
            let label = cell
                .segments
                .iter()
                .enumerate()
                .map(|(position, index)| {
                    let Some(segment) = axes
                        .get(position)
                        .and_then(|axis| axis.segments.get(*index))
                    else {
                        panic!("segment {position}/{index}");
                    };
                    segment.label.clone()
                })
                .collect::<Vec<_>>()
                .join(", ");
            (label, cell.witnessed, cell.suggestion.clone())
        })
        .collect()
}

fn inputs_of(cases: &[TestCase]) -> Vec<(Vec<Value>, bool)> {
    cases
        .iter()
        .map(|case| (case.inputs.clone(), case.expected == Value::Bool(true)))
        .collect()
}

fn unsupported(source: &str, target: &str) -> String {
    match parse_implementation(source, target) {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(_) => panic!("{target} should be unsupported"),
        Err(error) => panic!("{target}: {error}"),
    }
}

fn extraction_reason(run: &Run) -> String {
    let check = run
        .analysis
        .type_determination
        .as_ref()
        .or(run.analysis.partition_determination.as_ref())
        .unwrap_or_else(|| panic!("an anchored check must carry the extraction limit"));
    assert_eq!(check.status, Unknown);
    assert_eq!(check.reason_tag, Some(ReasonTag::ExtractionLimit));
    assert!(!run.analysis.decomposition.complete);
    let reason = check.reason.clone().unwrap_or_default();
    assert!(reason.contains("抽出の限界"), "{reason}");
    assert_eq!(
        run.analysis.implementation_conformance.status, Unsupported,
        "{reason}"
    );
    reason
}

#[test]
fn short_reports_the_open_gap_around_ten() {
    let run = acceptance("vshort", "short");
    assert!(run.skipped.is_empty(), "{:?}", run.skipped);
    assert_eq!(run.params, ["xs".to_owned()]);
    assert!(
        run.source.contains("fn short(xs: Vec<i32>) -> bool"),
        "{}",
        run.source
    );
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Slice(vec![])], true),
            (vec![Value::Slice(vec![Value::Int(0); 100])], false),
        ]
    );
    assert_eq!(axis_names(&run), ["xs.len()".to_owned()]);
    assert_eq!(run.analysis.decomposition.cell_count, Some(2));
    bool_checks(&run, "vshort");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Violated
    );
    let lines = evidence(&run, "B2");
    assert!(
        lines.contains("Boundary at 10 on xs.len(): 99 undetermined points"),
        "{lines}"
    );
    assert!(
        lines.contains(
            "Suggested inputs: short(vec![0; 10]), short(vec![0; 9]), short(vec![0; 11]), short(vec![0; 8]), short(vec![0; 12])"
        ),
        "{lines}"
    );
    assert!(
        run.text
            .contains("Boundary at 10 on xs.len(): 99 undetermined points"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains(
            "Suggested inputs: short(vec![0; 10]), short(vec![0; 9]), short(vec![0; 11]), short(vec![0; 8]), short(vec![0; 12])"
        ),
        "{}",
        run.text
    );
}

#[test]
fn accepts_leaves_unsorted_and_contains_unwitnessed() {
    let run = acceptance("vaccepts", "accepts");
    assert!(run.skipped.is_empty(), "{:?}", run.skipped);
    assert!(
        run.source.contains("fn accepts(xs: &Vec<i32>) -> bool"),
        "{}",
        run.source
    );
    assert_eq!(
        axis_names(&run),
        ["xs.is_sorted()".to_owned(), "xs.contains(&0)".to_owned()]
    );
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    bool_checks(&run, "vaccepts");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert_eq!(
        cell_text(&run),
        vec![
            ("!xs.is_sorted(), !xs.contains(&0)".to_owned(), true, None),
            (
                "!xs.is_sorted(), xs.contains(&0)".to_owned(),
                false,
                Some("accepts(&vec![1, 0])".to_owned())
            ),
            ("xs.is_sorted(), !xs.contains(&0)".to_owned(), true, None),
            ("xs.is_sorted(), xs.contains(&0)".to_owned(), true, None),
        ]
    );
    assert!(
        run.text
            .contains("Unwitnessed cell: !xs.is_sorted(), xs.contains(&0)"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("Suggested input: accepts(&vec![1, 0])"),
        "{}",
        run.text
    );
}

#[test]
fn all_positive_is_settled() {
    let run = acceptance("vallpos", "all_positive");
    assert!(run.skipped.is_empty(), "{:?}", run.skipped);
    assert!(
        run.source.contains("fn all_positive(xs: Vec<i32>) -> bool"),
        "{}",
        run.source
    );
    assert_eq!(axis_names(&run), ["xs.iter().all(|x| x > 0)".to_owned()]);
    assert_eq!(run.analysis.decomposition.cell_count, Some(3));
    bool_checks(&run, "vallpos");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(
        cell_text(&run).iter().all(|(_, seen, _)| *seen),
        "{:?}",
        cell_text(&run)
    );
}

#[test]
fn first_positive_is_settled() {
    let run = acceptance("vfirst", "first_positive");
    assert!(run.skipped.is_empty(), "{:?}", run.skipped);
    assert!(
        run.source
            .contains("fn first_positive(xs: Vec<i32>) -> bool"),
        "{}",
        run.source
    );
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Slice(vec![])], false),
            (vec![Value::Slice(vec![Value::Int(0)])], false),
            (vec![Value::Slice(vec![Value::Int(1)])], true),
        ]
    );
    assert_eq!(
        axis_names(&run),
        ["xs.len()".to_owned(), "xs[0]".to_owned()]
    );
    assert_eq!(run.analysis.decomposition.cell_count, Some(3));
    bool_checks(&run, "vfirst");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    let cells = run
        .analysis
        .decomposition
        .cells
        .as_ref()
        .unwrap_or_else(|| panic!("cells missing"));
    assert!(
        cells.iter().all(|cell| cell.witnessed),
        "every length and index cell is witnessed: {cells:?}"
    );
}

#[test]
fn sum_is_an_extraction_limit_and_the_signature_stands() {
    let run = acceptance("vimpure", "total");
    assert!(run.skipped.is_empty(), "{:?}", run.skipped);
    assert!(
        run.source.contains("fn total(xs: Vec<i32>) -> bool"),
        "{}",
        run.source
    );
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Slice(vec![Value::Int(20)])], true),
            (vec![Value::Slice(vec![Value::Int(1)])], false),
        ]
    );
    let reason = extraction_reason(&run);
    assert!(
        reason.contains("method `sum` on a slice is not a supported observation"),
        "{reason}"
    );
    assert!(run.text.contains("抽出の限界"), "{}", run.text);
}

#[test]
fn vec_literals_and_let_bindings_are_read() {
    let owned = diagnose(
        "fn f(xs: Vec<i32>) -> bool { xs.len() == 2 }",
        "#[test] fn t() {
            assert!(f(vec![1, 2]));
            assert!(!f(vec![0; 3]));
            assert!(!f(vec![]));
            assert!(!f(Vec::new()));
            assert!(!f(Vec::<i32>::new()));
            assert!(!f(std::vec::Vec::new()));
            let xs = vec![1, 2];
            assert!(f(xs));
            let empty = vec![];
            assert!(!f(empty));
            let zeros = vec![0; 3];
            assert!(!f(zeros));
            let fresh = Vec::new();
            assert!(!f(fresh));
        }",
        "f",
    );
    assert!(owned.skipped.is_empty(), "{:?}", owned.skipped);
    assert_eq!(
        inputs_of(&owned.cases),
        vec![
            (vec![Value::Slice(vec![Value::Int(1), Value::Int(2)])], true),
            (vec![Value::Slice(vec![Value::Int(0); 3])], false),
            (vec![Value::Slice(vec![])], false),
            (vec![Value::Slice(vec![])], false),
            (vec![Value::Slice(vec![])], false),
            (vec![Value::Slice(vec![])], false),
            (vec![Value::Slice(vec![Value::Int(1), Value::Int(2)])], true),
            (vec![Value::Slice(vec![])], false),
            (vec![Value::Slice(vec![Value::Int(0); 3])], false),
            (vec![Value::Slice(vec![])], false),
        ]
    );

    let shared = diagnose(
        "fn g(xs: &Vec<i32>) -> bool { xs.is_empty() }",
        "#[test] fn t() {
            assert!(g(&vec![]));
            assert!(g(&Vec::new()));
            assert!(!g(&vec![1, 2]));
            assert!(!g(&vec![0; 3]));
            let xs = &vec![1, 2];
            assert!(!g(xs));
            let empty = &Vec::<i32>::new();
            assert!(g(empty));
        }",
        "g",
    );
    assert!(shared.skipped.is_empty(), "{:?}", shared.skipped);
    assert!(
        shared.source.contains("fn g(xs: &Vec<i32>) -> bool"),
        "{}",
        shared.source
    );
    assert_eq!(
        inputs_of(&shared.cases),
        vec![
            (vec![Value::Slice(vec![])], true),
            (vec![Value::Slice(vec![])], true),
            (
                vec![Value::Slice(vec![Value::Int(1), Value::Int(2)])],
                false
            ),
            (vec![Value::Slice(vec![Value::Int(0); 3])], false),
            (
                vec![Value::Slice(vec![Value::Int(1), Value::Int(2)])],
                false
            ),
            (vec![Value::Slice(vec![])], true),
        ]
    );

    let flags = diagnose(
        "fn b(xs: Vec<bool>) -> bool { xs.contains(&true) }",
        "#[test] fn t() {
            assert!(b(vec![false, true]));
            assert!(!b(vec![false; 2]));
            assert!(!b(vec![]));
        }",
        "b",
    );
    assert!(flags.skipped.is_empty(), "{:?}", flags.skipped);
    assert_eq!(
        inputs_of(&flags.cases),
        vec![
            (
                vec![Value::Slice(vec![Value::Bool(false), Value::Bool(true)])],
                true
            ),
            (vec![Value::Slice(vec![Value::Bool(false); 2])], false),
            (vec![Value::Slice(vec![])], false),
        ]
    );
}

#[test]
fn a_slice_suggestion_stays_a_slice_literal() {
    let run = diagnose(
        "fn accepts(xs: &[i32]) -> bool { xs.is_sorted() && xs.contains(&0) }",
        "#[test] fn t() {
            assert!(accepts(&[0, 1]));
            assert!(!accepts(&[1, 2]));
            assert!(!accepts(&[2, 1]));
        }",
        "accepts",
    );
    assert_eq!(
        cell_text(&run),
        vec![
            ("!xs.is_sorted(), !xs.contains(&0)".to_owned(), true, None),
            (
                "!xs.is_sorted(), xs.contains(&0)".to_owned(),
                false,
                Some("accepts(&[1, 0])".to_owned())
            ),
            ("xs.is_sorted(), !xs.contains(&0)".to_owned(), true, None),
            ("xs.is_sorted(), xs.contains(&0)".to_owned(), true, None),
        ]
    );
}

#[test]
fn out_of_scope_vec_forms_are_rejected_with_a_reason() {
    let cases = [
        (
            "fn f(x: bool) -> Vec<String> { let _ = x; Vec::new() }",
            "Vec element of `return` must be an integer or bool",
        ),
        (
            "fn f(x: bool) -> &Vec<i32> { let _ = x; unimplemented!() }",
            "reference return types are unsupported",
        ),
        (
            "fn f(x: bool) -> &mut Vec<i32> { let _ = x; unimplemented!() }",
            "mutable reference return types are unsupported",
        ),
        (
            "fn f(xs: &mut Vec<i32>) -> bool { xs.is_empty() }",
            "mutable references are unsupported",
        ),
        (
            "fn f(xs: Vec<i32, u8>) -> bool { xs.is_empty() }",
            "expected Vec<T> with one type argument",
        ),
        (
            "fn f(xs: Vec<'static, i32>) -> bool { xs.is_empty() }",
            "lifetime arguments on Vec are unsupported",
        ),
        (
            "fn f(xs: Vec<u128>) -> bool { xs.is_empty() }",
            "does not fit in i128",
        ),
        (
            "enum Color { Red }\nfn f(xs: Vec<Color>) -> bool { xs.is_empty() }",
            "Vec element of `Color` must be an integer or bool, not an enum",
        ),
        (
            "fn f(xs: Vec<&str>) -> bool { xs.is_empty() }",
            "Vec element of `&str` must be an integer or bool",
        ),
        (
            "fn f(xs: Vec<Option<i32>>) -> bool { xs.is_empty() }",
            "Vec element of `Option` must be an integer or bool",
        ),
        (
            "fn f(xs: &&Vec<i32>) -> bool { xs.is_empty() }",
            "nested references are unsupported",
        ),
        (
            "fn f(p: (Vec<i32>, i32)) -> bool { p.1 > 0 }",
            "tuple element `p.0`: expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter",
        ),
        (
            "struct S { xs: Vec<i32> }\nfn f(s: S) -> bool { true }",
            "field `s.xs`: expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter",
        ),
        (
            "fn f(xs: [Vec<i32>; 1]) -> bool { true }",
            "array element `xs[0]` must be bool, an integer, or a declared enum",
        ),
        (
            "fn f(xs: std::vec::Vec<i32>) -> bool { xs.is_empty() }",
            "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter",
        ),
    ];
    for (source, needle) in cases {
        let reason = unsupported(source, "f");
        assert!(reason.contains(needle), "{source}\n{reason}");
    }
}

#[test]
fn execute_runs_vec_arguments() {
    let expected = [
        (
            "vshort",
            "short",
            vec![true, false],
            vec!["&[]", "&[0; 100]"],
        ),
        (
            "vaccepts",
            "accepts",
            vec![true, false, false],
            vec!["&[0, 1]", "&[1, 2]", "&[2, 1]"],
        ),
        (
            "vallpos",
            "all_positive",
            vec![true, true, false],
            vec!["&[]", "&[1, 2]", "&[0, 5]"],
        ),
        (
            "vfirst",
            "first_positive",
            vec![false, false, true],
            vec!["&[]", "&[0]", "&[1]"],
        ),
        ("vimpure", "total", vec![true, false], vec!["&[20]", "&[1]"]),
    ];
    for (case, function, outputs, inputs) in expected {
        let report = execute_report(case, function);
        assert!(report["execution"].get("ran").is_some(), "{case}: {report}");
        assert_eq!(returned(&report), outputs, "{case}");
        assert_eq!(rendered_inputs(&report), inputs, "{case}");
    }
}

fn execute_report(case: &str, function: &str) -> Json {
    let json = cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--format", "json", "--color", "never", "--execute"],
    );
    serde_json::from_str(&json)
        .unwrap_or_else(|error| panic!("json for {function}: {error}\n{json}"))
}

fn rendered_inputs(report: &Json) -> Vec<String> {
    report["execution"]["ran"]["tested"]
        .as_array()
        .unwrap_or_else(|| panic!("tested points missing: {report}"))
        .iter()
        .map(|point| {
            point["inputs"]
                .as_array()
                .unwrap_or_else(|| panic!("inputs missing: {point}"))
                .iter()
                .map(|input| match input {
                    Json::String(text) => text.clone(),
                    Json::Bool(value) => value.to_string(),
                    other => panic!("input was not a rendered value: {other}"),
                })
                .collect::<Vec<_>>()
                .join(", ")
        })
        .collect()
}

fn returned(report: &Json) -> Vec<bool> {
    report["execution"]["ran"]["tested"]
        .as_array()
        .unwrap_or_else(|| panic!("tested points missing: {report}"))
        .iter()
        .map(|point| {
            assert_eq!(point["outcome"]["kind"], "returned", "{point}");
            point["outcome"]["output"]
                .as_bool()
                .unwrap_or_else(|| panic!("output was not a bool: {point}"))
        })
        .collect()
}
