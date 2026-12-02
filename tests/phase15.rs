//! Shared slice arguments, read only through the projections the body observes.
//!
//! The ten acceptance pairs live under `../.scratch/phase15-wishlist`.
//! Length, `is_sorted`, literal `contains`, and `iter().all` lower onto
//! axes the checks already had. A `contains(&key)` atom that is the whole
//! body is one relation axis. A literal index compared with a literal is
//! a guarded index axis. Any other indexing, and a mixed relation, stay
//! readable as a signature and are an extraction limit in the body.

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
        TestCase,
    },
    frontend::{FrontendError, ParsedImplementation, parse_implementation, parse_tests},
    ir::Value,
};
use serde_json::Value as Json;

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase15-wishlist")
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
        cases: parsed.cases,
        params: implementation.signature.params().to_vec(),
        source: implementation.signature.rust_source(),
        text,
    }
}

fn diagnose_parsed(
    implementation: &ParsedImplementation,
    cases: &[TestCase],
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
        cases: parsed.cases,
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
    let run = acceptance("short", "short");
    assert_eq!(run.params, ["xs".to_owned()]);
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Slice(vec![])], true),
            (vec![Value::Slice(vec![Value::Int(0); 100])], false),
        ]
    );
    assert_eq!(axis_names(&run), ["xs.len()".to_owned()]);
    assert_eq!(run.analysis.decomposition.cell_count, Some(2));
    bool_checks(&run, "short");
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
            "Suggested inputs: short(&[0; 10]), short(&[0; 9]), short(&[0; 11]), short(&[0; 8]), short(&[0; 12])"
        ),
        "{lines}"
    );
    assert!(
        run.source.contains("fn short(xs: &[i32]) -> bool"),
        "{}",
        run.source
    );
    assert!(
        run.text.contains("B1. Type determination: Satisfied"),
        "{}",
        run.text
    );
    assert!(
        run.text
            .contains("Boundary at 10 on xs.len(): 99 undetermined points"),
        "{}",
        run.text
    );
}

#[test]
fn short_pinned_has_no_gap() {
    let run = acceptance("short-pinned", "short");
    assert_eq!(run.analysis.decomposition.cell_count, Some(2));
    bool_checks(&run, "short-pinned");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(!run.text.contains("Boundary at"), "{}", run.text);
    assert!(
        run.text.contains("B2. Coordinate determination: Satisfied"),
        "{}",
        run.text
    );
}

#[test]
fn accepts_leaves_unsorted_and_contains_unwitnessed() {
    let run = acceptance("accepts", "accepts");
    assert_eq!(
        axis_names(&run),
        ["xs.is_sorted()".to_owned(), "xs.contains(&0)".to_owned()]
    );
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    bool_checks(&run, "accepts");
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
                Some("accepts(&[1, 0])".to_owned())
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
        run.text.contains("Suggested input: accepts(&[1, 0])"),
        "{}",
        run.text
    );
}

#[test]
fn accepts_full_satisfies_every_observation() {
    let run = acceptance("accepts-full", "accepts");
    assert_eq!(run.cases.len(), 4);
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    bool_checks(&run, "accepts-full");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(cell_text(&run).iter().all(|(_, seen, _)| *seen));
}

#[test]
fn all_positive_is_settled_by_empty_zero_and_one() {
    let run = acceptance("allpos", "all_positive");
    assert_eq!(axis_names(&run), ["xs.iter().all(|x| x > 0)".to_owned()]);
    assert_eq!(run.analysis.decomposition.cell_count, Some(3));
    bool_checks(&run, "allpos");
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
fn all_positive_gap_misses_the_empty_cell_and_the_element_cut() {
    let run = acceptance("allpos-gap", "all_positive");
    assert_eq!(run.analysis.decomposition.cell_count, Some(3));
    bool_checks(&run, "allpos-gap");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Violated
    );
    let unwitnessed = evidence(&run, "B1");
    assert!(
        unwitnessed.contains("Unwitnessed cell: xs.iter().all(|x| x > 0) is empty"),
        "{unwitnessed}"
    );
    assert!(
        unwitnessed.contains("Suggested input: all_positive(&[])"),
        "{unwitnessed}"
    );
    let boundary = evidence(&run, "B2");
    assert!(
        boundary.contains(
            "Boundary at 1 on x in xs.iter().all(|x| x > 0): 7 undetermined points {-2, -1, 0, 1, 2, 3, 4}"
        ),
        "{boundary}"
    );
    assert!(
        boundary.contains(
            "Suggested inputs: all_positive(&[1]), all_positive(&[0]), all_positive(&[2]), all_positive(&[-1]), all_positive(&[3])"
        ),
        "{boundary}"
    );
}

#[test]
fn all_positive_without_empty_still_pins_the_element_cut() {
    let run = acceptance("allpos-noempty", "all_positive");
    bool_checks(&run, "allpos-noempty");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    let lines = evidence(&run, "B1");
    assert!(
        lines.contains("Unwitnessed cell: xs.iter().all(|x| x > 0) is empty"),
        "{lines}"
    );
    assert!(
        lines.contains("Suggested input: all_positive(&[])"),
        "{lines}"
    );
    assert!(!evidence(&run, "B2").contains("Boundary at"),);
}

#[test]
fn a_guarded_literal_index_is_diagnosed_and_the_signature_stands() {
    let run = acceptance("impure", "first_positive");
    assert_eq!(run.params, ["xs".to_owned()]);
    assert!(
        run.source.contains("fn first_positive(xs: &[i32]) -> bool"),
        "{}",
        run.source
    );
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Slice(vec![Value::Int(1)])], true),
            (vec![Value::Slice(vec![])], false),
        ]
    );
    assert!(run.analysis.decomposition.complete);
    assert_eq!(run.analysis.decomposition.cell_count, Some(3));
    assert_eq!(
        axis_names(&run),
        ["xs.len()".to_owned(), "xs[0]".to_owned()]
    );
    bool_checks(&run, "impure");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(
        evidence(&run, "B1").contains("Unwitnessed cell: xs.len() >= 1, xs[0] < 1"),
        "{}",
        evidence(&run, "B1")
    );
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
}

#[test]
fn contains_of_a_parameter_is_one_relation_axis() {
    let run = acceptance("has", "has");
    assert_eq!(run.params, ["xs".to_owned(), "key".to_owned()]);
    assert_eq!(axis_names(&run), ["xs.contains(&key)".to_owned()]);
    assert_eq!(run.analysis.decomposition.cell_count, Some(2));
    bool_checks(&run, "has");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Slice(vec![Value::Int(1)]), Value::Int(1)], true),
            (
                vec![Value::Slice(vec![Value::Int(1)]), Value::Int(2)],
                false
            ),
        ]
    );

    let miss = diagnose(
        "fn has(xs: &[i32], key: i32) -> bool { xs.contains(&key) }",
        "#[test] fn hit() { assert!(has(&[1], 1)); }",
        "has",
    );
    assert_eq!(
        cell_text(&miss),
        vec![
            (
                "!xs.contains(&key)".to_owned(),
                false,
                Some("has(&[1], 2)".to_owned())
            ),
            ("xs.contains(&key)".to_owned(), true, None),
        ]
    );

    let flags = diagnose(
        "fn has(xs: &[bool], key: bool) -> bool { xs.contains(&key) }",
        "#[test] fn hit() { assert!(has(&[true], true)); }",
        "has",
    );
    assert_eq!(
        cell_text(&flags),
        vec![
            (
                "!xs.contains(&key)".to_owned(),
                false,
                Some("has(&[false], true)".to_owned())
            ),
            ("xs.contains(&key)".to_owned(), true, None),
        ]
    );
}

#[test]
fn a_relation_mixed_with_another_observation_is_an_extraction_limit() {
    let run = acceptance("has-mixed", "has_positive");
    assert_eq!(run.params, ["xs".to_owned(), "key".to_owned()]);
    assert!(
        run.source
            .contains("fn has_positive(xs: &[i32], key: i32) -> bool"),
        "{}",
        run.source
    );
    let reason = extraction_reason(&run);
    assert!(
        reason.contains("xs.contains(&key) is read only when the body is that comparison alone"),
        "{reason}"
    );
    assert!(reason.contains("key is not observed elsewhere"), "{reason}");
}

#[test]
fn is_empty_cuts_length_at_zero_and_a_let_binding_is_read() {
    let empty = diagnose(
        "fn empty(xs: &[i32]) -> bool { xs.is_empty() }",
        "#[test] fn t() { assert!(empty(&[])); assert!(!empty(&[1])); }",
        "empty",
    );
    assert_eq!(axis_names(&empty), ["xs.len()".to_owned()]);
    assert_eq!(
        cell_text(&empty)
            .into_iter()
            .map(|(label, seen, _)| (label, seen))
            .collect::<Vec<_>>(),
        vec![
            ("xs.len() == 0".to_owned(), true),
            ("xs.len() >= 1".to_owned(), true),
        ]
    );
    bool_checks(&empty, "empty");
    assert_eq!(
        require(empty.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );

    let pinned = diagnose(
        "fn short(xs: &[i32]) -> bool { xs.len() < 10 }",
        "#[test] fn t() { let xs = &[0; 9]; assert!(short(xs)); let long = &[0; 10]; assert!(!short(long)); }",
        "short",
    );
    assert_eq!(pinned.cases.len(), 2);
    assert_eq!(
        require(pinned.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(pinned.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
}

#[test]
fn empty_combinations_are_dropped_and_a_partial_overlap_is_kept() {
    let dropped = diagnose(
        "fn never(xs: &[i32]) -> bool { xs.len() == 0 && !xs.is_sorted() }",
        "#[test] fn t() { assert!(!never(&[])); }",
        "never",
    );
    assert_eq!(dropped.analysis.decomposition.cell_count, Some(3));
    let labels: Vec<String> = cell_text(&dropped)
        .into_iter()
        .map(|(label, _, _)| label)
        .collect();
    assert!(
        !labels
            .iter()
            .any(|label| label.contains("xs.len() == 0") && label.contains("!xs.is_sorted()")),
        "{labels:?}"
    );
    assert!(
        labels
            .iter()
            .any(|label| label.contains("xs.len() == 0") && label.contains("xs.is_sorted()")),
        "{labels:?}"
    );

    let overlap = diagnose(
        "fn gap(xs: &[i32]) -> bool { xs.len() < 10 && !xs.is_sorted() }",
        "#[test] fn t() { assert!(!gap(&[])); }",
        "gap",
    );
    let cells = cell_text(&overlap);
    let witness = cells
        .iter()
        .find(|(label, _, _)| label.contains("xs.len() < 10") && label.contains("!xs.is_sorted()"))
        .unwrap_or_else(|| panic!("partial overlap must stay: {cells:?}"));
    assert!(!witness.1, "{cells:?}");
    assert_eq!(witness.2.as_deref(), Some("gap(&[1, 0])"));
}

#[test]
fn out_of_scope_slice_forms_are_rejected_with_a_reason() {
    let cases = [
        (
            "fn f(xs: Vec<i32>) -> bool { xs.is_empty() }",
            "Vec arguments are unsupported; only a shared slice &[T] is read",
        ),
        (
            "fn f(xs: Box<[i32]>) -> bool { xs.is_empty() }",
            "boxed slices are unsupported",
        ),
        (
            "fn f(xs: &mut [i32]) -> bool { xs.is_empty() }",
            "mutable slices are unsupported",
        ),
        (
            "fn f(xs: &mut i32) -> bool { *xs > 0 }",
            "mutable references are unsupported",
        ),
        (
            "fn f(xs: [i32]) -> bool { true }",
            "bare slice parameters are unsupported; write a shared slice &[T]",
        ),
        (
            "fn f(xs: &[i32]) -> &[i32] { xs }",
            "slice return types are unsupported",
        ),
        (
            "fn f(xs: &[i32]) -> [i32] { *xs }",
            "slice return types are unsupported",
        ),
        (
            "fn f(xs: &&[i32]) -> bool { xs.is_empty() }",
            "nested references are unsupported",
        ),
        (
            "fn f(xs: &[u128]) -> bool { xs.is_empty() }",
            "does not fit in i128",
        ),
        (
            "fn f(xs: &[i128]) -> bool { xs.is_empty() }",
            "does not fit in i128",
        ),
        (
            "enum Color { Red }\nfn f(xs: &[Color]) -> bool { xs.is_empty() }",
            "slice element of `Color` must be an integer or bool, not an enum",
        ),
        (
            "fn f(xs: &[&str]) -> bool { xs.is_empty() }",
            "slice element of `&str` must be an integer or bool",
        ),
        (
            "fn f(xs: &[Option<i32>]) -> bool { xs.is_empty() }",
            "slice element of `Option` must be an integer or bool",
        ),
    ];
    for (source, needle) in cases {
        let reason = unsupported(source, "f");
        assert!(reason.contains(needle), "{source}\n{reason}");
    }
}

#[test]
fn other_slice_observations_are_extraction_limits() {
    let cases = [
        (
            "fn f(xs: &[i32]) -> bool { xs.windows(2).len() > 0 }",
            "位置と順列の分解は作らない",
        ),
        (
            "fn f(xs: &[i32]) -> bool { xs.first().is_some() }",
            "位置と順列の分解は作らない",
        ),
        (
            "fn f(xs: &[i32]) -> bool { xs.is_sorted_by(|a, b| a < b) }",
            "is_sorted_by closure is not the element type's standard non-decreasing order",
        ),
        (
            "fn f(xs: &[i32]) -> bool { xs.len() }",
            "slice length is read as a value, not as a comparison",
        ),
        (
            "fn f(xs: &[i32]) -> bool { xs.len() < -1 }",
            "slice length is only compared with a non-negative integer literal",
        ),
        (
            "fn f(xs: &[i32], n: i32) -> bool { xs.len() < n }",
            "slice length is only compared with an integer literal",
        ),
        (
            "fn f(xs: &[i32]) -> bool { xs }",
            "parameter `xs` is a slice and is not a Boolean value",
        ),
        (
            "fn f(xs: &[i32]) -> i32 { xs[0] }",
            "a slice in a non-Boolean body is not read as a projection",
        ),
    ];
    for (source, needle) in cases {
        let run = diagnose(source, "#[test] fn t() { let _ = 1; }", "f");
        let reason = extraction_reason(&run);
        assert!(reason.contains(needle), "{source}\n{reason}");
    }

    let standard = diagnose(
        "fn f(xs: &[i32]) -> bool { xs.is_sorted_by(|a, b| a <= b) }",
        "#[test] fn t() { assert!(f(&[])); assert!(!f(&[2, 1])); }",
        "f",
    );
    assert_eq!(axis_names(&standard), ["xs.is_sorted()".to_owned()]);
    bool_checks(&standard, "standard order");
}

#[test]
fn an_unused_slice_has_no_axis() {
    let run = diagnose(
        "fn f(xs: &[i32]) -> bool { true }",
        "#[test] fn t() { assert!(f(&[1, 2])); }",
        "f",
    );
    assert!(
        run.analysis
            .decomposition
            .axes
            .as_ref()
            .is_some_and(Vec::is_empty)
    );
    assert_eq!(run.analysis.decomposition.cell_count, Some(1));
    bool_checks(&run, "unused");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
}

#[test]
fn execute_runs_literal_slice_arguments() {
    let expected = [
        ("short", "short", vec![true, false]),
        ("short-pinned", "short", vec![true, false]),
        ("accepts", "accepts", vec![true, false, false]),
        ("accepts-full", "accepts", vec![true, false, false, false]),
        ("impure", "first_positive", vec![true, false]),
        ("has", "has", vec![true, false]),
        ("has-mixed", "has_positive", vec![true, false]),
    ];
    for (case, function, outputs) in expected {
        let report = execute_report(case, function);
        assert!(report["execution"].get("ran").is_some(), "{case}: {report}");
        assert_eq!(returned(&report), outputs, "{case}");
    }

    // The wishlist writes `|x| x > 0`. `iter()` yields `&i32`, so the
    // file is not a program and the harness stops before any call.
    for case in ["allpos", "allpos-gap", "allpos-noempty"] {
        let report = execute_report(case, "all_positive");
        let reason = report["execution"]["unavailable"]["reason"]
            .as_str()
            .unwrap_or_else(|| panic!("{case}: {report}"));
        assert!(reason.contains("did not compile"), "{case}: {reason}");
        assert!(
            reason.contains("expected `&i32`") || reason.contains("mismatched types"),
            "{case}: {reason}"
        );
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
