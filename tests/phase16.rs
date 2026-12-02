//! Dependent sums and literal slice indices.
//!
//! The nine acceptance pairs live under `../.scratch/phase16-wishlist`.
//! `Option` of an integer, `Result`, and a literal slice index share one
//! dependent product: an axis is live only inside the tag or length cell
//! that guards it. Inactive combinations are not cells.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use contract_lens::{
    analyzer::{Analysis, Check, analyze_primary},
    anchored::{AnchoredEvidence, ReasonTag},
    contract::{
        DiagnosticStatus::{Satisfied, Unknown, Unsupported, Violated},
        SkippedReason,
    },
    frontend::{FrontendError, ParsedImplementation, parse_implementation, parse_tests},
};
use serde_json::Value as Json;

const INACTIVE: usize = usize::MAX;

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase16-wishlist")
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
    let analysis = diagnose_parsed(&implementation, &parsed.cases, &parsed.skipped);
    let text = cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--color", "never"],
    );
    Run {
        analysis,
        params: implementation.signature.params().to_vec(),
        source: implementation.signature.rust_source(),
        text,
    }
}

fn diagnose_parsed(
    implementation: &ParsedImplementation,
    cases: &[contract_lens::contract::TestCase],
    skipped: &[contract_lens::contract::SkippedTest],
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
        params: implementation.signature.params().to_vec(),
        source: implementation.signature.rust_source(),
        text: String::new(),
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
                .filter(|(_, index)| **index != INACTIVE)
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

fn unsupported(source: &str, target: &str) -> String {
    match parse_implementation(source, target) {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(_) => panic!("{target} should be unsupported"),
        Err(error) => panic!("{target}: {error}"),
    }
}

#[test]
fn adult_pins_the_some_boundary_and_keeps_none() {
    let run = acceptance("adult", "is_adult");
    assert_eq!(run.params, ["age".to_owned()]);
    assert!(run.source.contains("fn is_adult(age: Option<i32>) -> bool"));
    bool_checks(&run, "adult");
    assert_eq!(axis_names(&run), ["age".to_owned(), "age".to_owned()]);
    assert_eq!(
        cell_text(&run),
        vec![
            ("age = None".to_owned(), true, None),
            ("age = Some(_), age < 18".to_owned(), true, None),
            ("age = Some(_), age >= 18".to_owned(), true, None),
        ]
    );
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(!evidence(&run, "B2").contains("Boundary at"),);
    assert!(
        run.text.contains("B1. Type determination: Satisfied"),
        "{}",
        run.text
    );
}

#[test]
fn adult_gap_leaves_none_unwitnessed_and_the_some_gap_open() {
    let run = acceptance("adult-gap", "is_adult");
    bool_checks(&run, "adult-gap");
    assert_eq!(run.analysis.decomposition.cell_count, Some(3));
    let cells = cell_text(&run);
    assert_eq!(cells[0].0, "age = None");
    assert!(!cells[0].1);
    assert_eq!(cells[0].2.as_deref(), Some("is_adult(None)"));
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Violated
    );
    let b2 = evidence(&run, "B2");
    assert!(b2.contains("Boundary at 18 on age"), "{b2}");
    assert!(b2.contains("is_adult(Some(18))"), "{b2}");
    assert!(!b2.contains("age = None"), "{b2}");
}

#[test]
fn result_ok_splits_only_the_ok_payload() {
    let run = acceptance("result-ok", "ok_positive");
    assert!(
        run.source
            .contains("fn ok_positive(r: Result<i32, ()>) -> bool")
    );
    bool_checks(&run, "result-ok");
    assert_eq!(axis_names(&run), ["r".to_owned(), "r".to_owned()]);
    assert_eq!(
        cell_text(&run),
        vec![
            ("r = Ok(_), r < 1".to_owned(), true, None),
            ("r = Ok(_), r >= 1".to_owned(), true, None),
            ("r = Err(())".to_owned(), true, None),
        ]
    );
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    let b2 = evidence(&run, "B2");
    assert!(!b2.contains("Boundary at"), "{b2}");
}

#[test]
fn result_tag_is_two_cells_without_a_payload_axis() {
    let run = acceptance("result-tag", "is_ok");
    bool_checks(&run, "result-tag");
    assert_eq!(axis_names(&run), ["r".to_owned()]);
    assert_eq!(
        cell_text(&run),
        vec![
            ("r = Ok(_)".to_owned(), true, None),
            ("r = Err(_)".to_owned(), true, None),
        ]
    );
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
}

#[test]
fn option_tag_is_two_cells_without_a_payload_axis() {
    let run = acceptance("opt-tag", "present");
    bool_checks(&run, "opt-tag");
    assert_eq!(axis_names(&run), ["x".to_owned()]);
    assert_eq!(
        cell_text(&run),
        vec![
            ("x = None".to_owned(), true, None),
            ("x = Some(_)".to_owned(), true, None),
        ]
    );
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
}

#[test]
fn first_positive_lives_only_on_nonempty_slices() {
    let run = acceptance("first", "first_positive");
    bool_checks(&run, "first");
    assert_eq!(
        axis_names(&run),
        ["xs.len()".to_owned(), "xs[0]".to_owned()]
    );
    assert_eq!(
        cell_text(&run),
        vec![
            ("xs.len() < 1".to_owned(), true, None),
            ("xs.len() >= 1, xs[0] < 1".to_owned(), true, None),
            ("xs.len() >= 1, xs[0] >= 1".to_owned(), true, None),
        ]
    );
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(!evidence(&run, "B2").contains("Boundary at"),);
}

#[test]
fn first_gap_pins_length_and_leaves_the_index_open() {
    let run = acceptance("first-gap", "first_positive");
    bool_checks(&run, "first-gap");
    assert_eq!(run.analysis.decomposition.cell_count, Some(3));
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Violated
    );
    let b2 = evidence(&run, "B2");
    assert!(b2.contains("Boundary at 1 on xs[0]"), "{b2}");
    assert!(b2.contains("first_positive(&[1])"), "{b2}");
    assert!(!b2.contains("xs.len()"), "{b2}");
}

#[test]
fn first_two_leaves_the_joint_negative_cell_unwitnessed() {
    let run = acceptance("first-two", "both_positive");
    bool_checks(&run, "first-two");
    assert_eq!(
        axis_names(&run),
        [
            "xs.len()".to_owned(),
            "xs[0]".to_owned(),
            "xs[1]".to_owned()
        ]
    );
    assert_eq!(
        cell_text(&run),
        vec![
            ("xs.len() < 2".to_owned(), true, None),
            (
                "xs.len() >= 2, xs[0] < 1, xs[1] < 1".to_owned(),
                false,
                Some("both_positive(&[0; 2])".to_owned())
            ),
            (
                "xs.len() >= 2, xs[0] < 1, xs[1] >= 1".to_owned(),
                true,
                None
            ),
            (
                "xs.len() >= 2, xs[0] >= 1, xs[1] < 1".to_owned(),
                true,
                None
            ),
            (
                "xs.len() >= 2, xs[0] >= 1, xs[1] >= 1".to_owned(),
                true,
                None
            ),
        ]
    );
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    let b1 = evidence(&run, "B1");
    assert!(
        b1.contains("Unwitnessed cell: xs.len() >= 2, xs[0] < 1, xs[1] < 1"),
        "{b1}"
    );
    assert!(b1.contains("both_positive(&[0; 2])"), "{b1}");
}

#[test]
fn comparing_two_slice_elements_is_an_extraction_limit() {
    let run = acceptance("index-index", "increasing");
    assert!(run.source.contains("fn increasing(xs: &[i32]) -> bool"));
    let reason = extraction_reason(&run);
    assert!(
        reason.contains("comparing two slice elements is not a rectangular cell"),
        "{reason}"
    );
    assert!(
        run.text
            .contains("comparing two slice elements is not a rectangular cell"),
        "{}",
        run.text
    );
}

#[test]
fn option_bool_stays_a_flat_three_cell_axis() {
    let run = diagnose(
        "fn f(x: Option<bool>) -> bool { x.is_some() }",
        "#[test] fn t() { assert!(!f(None)); assert!(f(Some(true))); assert!(f(Some(false))); }",
        "f",
    );
    bool_checks(&run, "option-bool");
    assert_eq!(run.analysis.decomposition.cell_count, Some(3));
    assert_eq!(axis_names(&run), ["x".to_owned()]);
}

#[test]
fn an_unused_option_int_is_one_cell() {
    let run = diagnose(
        "fn f(x: Option<i32>) -> bool { true }",
        "#[test] fn t() { assert!(f(None)); }",
        "f",
    );
    bool_checks(&run, "unused option");
    assert_eq!(cell_text(&run), vec![("x (any)".to_owned(), true, None)]);
}

#[test]
fn result_bool_observed_on_both_sides_is_four_cells() {
    let run = diagnose(
        "fn f(r: Result<bool, bool>) -> bool { matches!(r, Ok(v) if v) || matches!(r, Err(v) if v) }",
        "#[test] fn t() { assert!(f(Ok(true))); assert!(!f(Ok(false))); assert!(f(Err(true))); assert!(!f(Err(false))); }",
        "f",
    );
    bool_checks(&run, "result-bool");
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    assert_eq!(
        cell_text(&run)
            .into_iter()
            .map(|(label, _, _)| label)
            .collect::<Vec<_>>(),
        vec![
            "r = Ok(_), r = false".to_owned(),
            "r = Ok(_), r = true".to_owned(),
            "r = Err(_), r = false".to_owned(),
            "r = Err(_), r = true".to_owned(),
        ]
    );
}

#[test]
fn an_unguarded_index_excludes_short_slices_from_the_domain() {
    let run = diagnose(
        "fn f(xs: &[i32]) -> bool { xs[0] > 0 }",
        "#[test] fn t() { assert!(f(&[])); assert!(f(&[1])); }",
        "f",
    );
    assert!(
        run.analysis
            .metadata
            .skipped_tests
            .iter()
            .any(|skip| skip.reason == SkippedReason::SliceTooShort)
    );
    assert!(
        run.analysis
            .metadata
            .guarantee_scope
            .contains("Lengths shorter than an unguarded slice index")
    );
    assert!(
        run.analysis
            .decomposition
            .notes
            .iter()
            .any(|note| note.contains("Lengths shorter than an unguarded slice index"))
    );
    assert_eq!(
        cell_text(&run)
            .into_iter()
            .map(|(label, witnessed, _)| (label, witnessed))
            .collect::<Vec<_>>(),
        vec![
            ("xs.len() >= 1, xs[0] < 1".to_owned(), false),
            ("xs.len() >= 1, xs[0] >= 1".to_owned(), true),
        ]
    );
    let reason = run
        .analysis
        .type_determination
        .as_ref()
        .and_then(|check| check.reason.clone())
        .unwrap_or_default();
    assert!(!reason.contains("did not fall in any cell"), "{reason}");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
}

#[test]
fn other_index_forms_stay_extraction_limits() {
    let cases = [
        (
            "fn f(xs: &[i32], i: usize) -> bool { xs[i] > 0 }",
            "indexing a slice observes a position this tool does not decompose",
        ),
        (
            "fn f(xs: &[i32], n: i32) -> bool { xs.len() > 0 && xs[0] > n }",
            "a slice index is only compared with a literal",
        ),
    ];
    for (source, needle) in cases {
        let run = diagnose(source, "#[test] fn t() { let _ = 1; }", "f");
        let reason = extraction_reason(&run);
        assert!(reason.contains(needle), "{source}\n{reason}");
    }

    // Five literal indices lower, then the index walk stops. The body
    // is still a predicate, so conformance is not the extraction.
    let run = diagnose(
        "fn f(xs: &[i32]) -> bool { xs[0] > 0 && xs[1] > 0 && xs[2] > 0 && xs[3] > 0 && xs[4] > 0 }",
        "#[test] fn t() { let _ = 1; }",
        "f",
    );
    let check = require(run.analysis.type_determination.as_ref(), "B1");
    assert_eq!(check.status, Unknown);
    assert_eq!(check.reason_tag, Some(ReasonTag::ExtractionLimit));
    let reason = check.reason.clone().unwrap_or_default();
    assert!(
        reason.contains("the body reads more than 4 literal slice indices"),
        "{reason}"
    );
    assert!(!run.analysis.decomposition.complete);
}

#[test]
fn string_parameters_keep_the_fallthrough_message() {
    let reason = unsupported("fn f(a: HashMap) -> bool { true }", "f");
    assert!(
        reason.contains(
            "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter"
        ),
        "{reason}"
    );
}

#[test]
fn execute_runs_the_wishlist() {
    let expected = [
        (
            "adult",
            "is_adult",
            vec!["None", "Some(17)", "Some(18)"],
            vec![false, false, true],
        ),
        (
            "adult-gap",
            "is_adult",
            vec!["Some(0)", "Some(100)"],
            vec![false, true],
        ),
        (
            "result-ok",
            "ok_positive",
            vec!["Err(())", "Ok(0)", "Ok(1)"],
            vec![false, false, true],
        ),
        (
            "result-tag",
            "is_ok",
            vec!["Ok(999)", "Err(false)"],
            vec![true, false],
        ),
        (
            "opt-tag",
            "present",
            vec!["None", "Some(5)"],
            vec![false, true],
        ),
        (
            "first",
            "first_positive",
            vec!["&[]", "&[0]", "&[1]"],
            vec![false, false, true],
        ),
        (
            "first-gap",
            "first_positive",
            vec!["&[]", "&[-5]", "&[8]"],
            vec![false, false, true],
        ),
        (
            "first-two",
            "both_positive",
            vec!["&[]", "&[1; 2]", "&[0, 1]", "&[1, 0]"],
            vec![false, true, false, false],
        ),
        (
            "index-index",
            "increasing",
            vec!["&[1, 2]", "&[2, 1]"],
            vec![true, false],
        ),
    ];
    for (case, function, inputs, outputs) in expected {
        let report = execute_report(
            &wishlist_path(case, "impl.rs"),
            &wishlist_path(case, "tests.rs"),
            function,
        );
        assert!(report["execution"].get("ran").is_some(), "{case}: {report}");
        assert_eq!(rendered_inputs(&report), inputs, "{case}");
        assert_eq!(returned(&report), outputs, "{case}");
    }
}

#[test]
fn execute_drops_a_slice_that_is_too_short_for_an_unguarded_index() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("phase16-unguarded");
    fs::create_dir_all(&dir).unwrap();
    let implementation = dir.join("impl.rs");
    let tests = dir.join("tests.rs");
    fs::write(&implementation, "fn f(xs: &[i32]) -> bool { xs[0] > 0 }\n").unwrap();
    fs::write(
        &tests,
        "#[test] fn t() { assert!(f(&[])); assert!(f(&[1])); assert!(!f(&[0])); }\n",
    )
    .unwrap();
    let report = execute_report(&implementation, &tests, "f");
    assert_eq!(rendered_inputs(&report), ["&[1]", "&[0]"]);
    assert_eq!(returned(&report), [true, false]);
}

fn execute_report(implementation: &Path, tests: &Path, function: &str) -> Json {
    let json = cli(
        implementation,
        tests,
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
