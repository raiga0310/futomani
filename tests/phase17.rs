//! `char`, owned `String` equality, and nested `Option`.
//!
//! The nine acceptance pairs live under `../.scratch/phase17-wishlist`.
//! `char` reuses the integer axis. `String` reuses the `&str` equality
//! axis. A finite `Option` nest is one discrete axis. `Option<Option<integer>>`
//! composes the Phase 16 dependent sum a second time.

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
        .join("../.scratch/phase17-wishlist")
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

fn satisfied(run: &Run, name: &str) {
    bool_checks(run, name);
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied,
        "{name}"
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied,
        "{name}"
    );
    assert!(
        run.text.contains("B1. Type determination: Satisfied"),
        "{name}\n{}",
        run.text
    );
}

#[test]
fn digit_splits_char_into_three_integer_cells() {
    let run = acceptance("digit", "is_digit");
    assert_eq!(run.params, ["c".to_owned()]);
    assert!(run.source.contains("fn is_digit(c: char) -> bool"));
    assert_eq!(axis_names(&run), ["c".to_owned()]);
    assert_eq!(
        cell_text(&run),
        vec![
            ("c < '0'".to_owned(), true, None),
            ("'0' <= c <= '9'".to_owned(), true, None),
            ("c >= ':'".to_owned(), true, None),
        ]
    );
    satisfied(&run, "digit");
}

#[test]
fn digit_gap_leaves_the_lower_cell_and_the_upper_cut_open() {
    let run = acceptance("digit-gap", "is_digit");
    bool_checks(&run, "digit-gap");
    assert_eq!(
        cell_text(&run),
        vec![
            (
                "c < '0'".to_owned(),
                false,
                Some("is_digit('/')".to_owned())
            ),
            ("'0' <= c <= '9'".to_owned(), true, None),
            ("c >= ':'".to_owned(), true, None),
        ]
    );
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Violated
    );
    let b2 = evidence(&run, "B2");
    assert!(b2.contains("Boundary at ':' on c"), "{b2}");
}

#[test]
fn yes_witnesses_the_literal_and_the_other_cell() {
    let run = acceptance("yes", "is_yes");
    assert!(run.source.contains("fn is_yes(s: String) -> bool"));
    assert_eq!(axis_names(&run), ["s".to_owned()]);
    assert_eq!(
        cell_text(&run),
        vec![
            ("s == \"yes\"".to_owned(), true, None),
            ("s is neither \"yes\"".to_owned(), true, None),
        ]
    );
    satisfied(&run, "yes");
}

#[test]
fn yes_one_leaves_the_other_cell_unwitnessed() {
    let run = acceptance("yes-one", "is_yes");
    bool_checks(&run, "yes-one");
    assert_eq!(
        cell_text(&run),
        vec![
            ("s == \"yes\"".to_owned(), true, None),
            (
                "s is neither \"yes\"".to_owned(),
                false,
                Some("is_yes(String::from(\"other\"))".to_owned())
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
}

#[test]
fn ready_leaves_three_finite_points_unwitnessed() {
    let run = acceptance("ready", "ready");
    bool_checks(&run, "ready");
    assert_eq!(axis_names(&run), ["x".to_owned()]);
    assert_eq!(
        cell_text(&run),
        vec![
            ("x = None".to_owned(), false, Some("ready(None)".to_owned())),
            (
                "x = Some(None)".to_owned(),
                false,
                Some("ready(Some(None))".to_owned())
            ),
            (
                "x = Some(Some(false))".to_owned(),
                false,
                Some("ready(Some(Some(false)))".to_owned())
            ),
            ("x = Some(Some(true))".to_owned(), true, None),
        ]
    );
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    let b1 = evidence(&run, "B1");
    assert_eq!(b1.matches("Unwitnessed cell").count(), 3, "{b1}");
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
}

#[test]
fn ready_full_witnesses_every_nested_bool() {
    let run = acceptance("ready-full", "ready");
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    assert!(cell_text(&run).iter().all(|(_, witnessed, _)| *witnessed));
    satisfied(&run, "ready-full");
}

#[test]
fn opt_enum_is_three_discrete_points() {
    let run = acceptance("opt-enum", "is_pro");
    assert!(run.source.contains("fn is_pro(t: Option<Tier>) -> bool"));
    assert_eq!(
        cell_text(&run),
        vec![
            ("t = None".to_owned(), true, None),
            ("t = Some(Tier::Free)".to_owned(), true, None),
            ("t = Some(Tier::Pro)".to_owned(), true, None),
        ]
    );
    satisfied(&run, "opt-enum");
}

#[test]
fn nested_int_composes_the_inner_tag_with_the_payload() {
    let run = acceptance("nested-int", "deep_positive");
    assert!(
        run.source
            .contains("fn deep_positive(x: Option<Option<i32>>) -> bool")
    );
    assert_eq!(
        axis_names(&run),
        ["x".to_owned(), "x".to_owned(), "x".to_owned()]
    );
    assert_eq!(
        cell_text(&run),
        vec![
            ("x = None".to_owned(), true, None),
            ("x = Some(_), x = Some(None)".to_owned(), true, None),
            (
                "x = Some(_), x = Some(Some(_)), x < 1".to_owned(),
                true,
                None
            ),
            (
                "x = Some(_), x = Some(Some(_)), x >= 1".to_owned(),
                true,
                None
            ),
        ]
    );
    satisfied(&run, "nested-int");
    assert!(!evidence(&run, "B2").contains("Boundary at"),);
}

#[test]
fn string_impure_is_an_extraction_limit() {
    let run = acceptance("string-impure", "starts_a");
    let reason = extraction_reason(&run);
    assert!(reason.contains("starts_with"), "{reason}");
    assert!(run.text.contains("抽出の限界"), "{}", run.text);
}

#[test]
fn char_equality_is_one_integer_axis() {
    let run = diagnose(
        "fn eq_a(c: char) -> bool { c == 'a' }",
        "#[test] fn t() { assert!(!eq_a('`')); assert!(eq_a('a')); assert!(!eq_a('b')); }",
        "eq_a",
    );
    assert_eq!(axis_names(&run), ["c".to_owned()]);
    assert_eq!(
        cell_text(&run)
            .into_iter()
            .map(|(label, witnessed, _)| (label, witnessed))
            .collect::<Vec<_>>(),
        vec![
            ("c < 'a'".to_owned(), true),
            ("c == 'a'".to_owned(), true),
            ("c >= 'b'".to_owned(), true),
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
fn a_surrogate_only_interval_is_not_a_cell() {
    let run = diagnose(
        "fn hole(c: char) -> bool { c >= '\\u{E000}' && c <= '\\u{D7FF}' }",
        "#[test] fn t() { assert!(!hole('\\u{D7FF}')); assert!(!hole('\\u{E000}')); }",
        "hole",
    );
    assert_eq!(
        cell_text(&run)
            .into_iter()
            .map(|(label, _, _)| label)
            .collect::<Vec<_>>(),
        vec!["c < '\\u{e000}'".to_owned(), "c >= '\\u{e000}'".to_owned()]
    );
}

#[test]
fn a_char_return_is_accepted() {
    let parsed = parse_implementation("fn id(c: char) -> char { 'a' }", "id")
        .unwrap_or_else(|error| panic!("char return: {error}"));
    assert!(
        parsed.signature.rust_source().contains("-> char"),
        "{}",
        parsed.signature.rust_source()
    );
    assert!(parsed.body.is_ok(), "{:?}", parsed.body);
}

#[test]
fn deeper_nests_and_string_returns_stay_unsupported() {
    let cases = [
        (
            "fn f(x: Option<Option<Option<Option<bool>>>>) -> bool { true }",
            "Option nesting deeper than 3 is unsupported",
        ),
        (
            "fn f(x: Option<Option<Option<i32>>>) -> bool { true }",
            "Option of an integer is supported through two Option layers",
        ),
        (
            "fn f(c: Option<char>) -> bool { true }",
            "Option<char> is unsupported",
        ),
        (
            "fn f(s: Option<String>) -> bool { true }",
            "Option<String> is unsupported",
        ),
        (
            "fn f(s: String) -> String { s }",
            "String return types are unsupported",
        ),
    ];
    for (source, needle) in cases {
        let reason = unsupported(source, "f");
        assert!(reason.contains(needle), "{source}\n{reason}");
    }
}

#[test]
fn a_bare_string_literal_is_not_a_string_argument() {
    let implementation =
        parse_implementation("fn is_yes(s: String) -> bool { s == \"yes\" }", "is_yes")
            .unwrap_or_else(|error| panic!("{error}"));
    let parsed = parse_tests(
        "#[test] fn t() { assert!(is_yes(\"yes\")); }",
        &implementation.signature,
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(parsed.cases.len(), 0);
    assert_eq!(parsed.skipped.len(), 1);
    assert_eq!(
        parsed.skipped.first().map(|skipped| skipped.reason),
        Some(SkippedReason::NonLiteralArguments)
    );
}

#[test]
fn three_bool_layers_stay_one_discrete_axis() {
    let run = diagnose(
        "fn deep(x: Option<Option<Option<bool>>>) -> bool { matches!(x, Some(Some(Some(true)))) }",
        "#[test] fn t() { assert!(deep(Some(Some(Some(true))))); assert!(!deep(None)); }",
        "deep",
    );
    assert_eq!(axis_names(&run), ["x".to_owned()]);
    assert_eq!(
        cell_text(&run)
            .into_iter()
            .map(|(label, _, _)| label)
            .collect::<Vec<_>>(),
        vec![
            "x = None".to_owned(),
            "x = Some(None)".to_owned(),
            "x = Some(Some(None))".to_owned(),
            "x = Some(Some(Some(false)))".to_owned(),
            "x = Some(Some(Some(true)))".to_owned(),
        ]
    );
}

#[test]
fn execute_runs_the_wishlist() {
    let expected = [
        (
            "digit",
            "is_digit",
            vec!["'0'", "'9'", "'/'", "':'"],
            vec![true, true, false, false],
        ),
        (
            "digit-gap",
            "is_digit",
            vec!["'5'", "'a'"],
            vec![true, false],
        ),
        ("yes", "is_yes", vec!["yes", "no"], vec![true, false]),
        ("yes-one", "is_yes", vec!["yes"], vec![true]),
        ("ready", "ready", vec!["Some(Some(true))"], vec![true]),
        (
            "ready-full",
            "ready",
            vec![
                "Some(Some(true))",
                "Some(Some(false))",
                "Some(None)",
                "None",
            ],
            vec![true, false, false, false],
        ),
        (
            "opt-enum",
            "is_pro",
            vec!["None", "Some(Tier::Free)", "Some(Tier::Pro)"],
            vec![false, false, true],
        ),
        (
            "nested-int",
            "deep_positive",
            vec!["None", "Some(None)", "Some(Some(0))", "Some(Some(1))"],
            vec![false, false, false, true],
        ),
        (
            "string-impure",
            "starts_a",
            vec!["abc", "xyz"],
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
