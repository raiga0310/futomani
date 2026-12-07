//! Tuple arguments, peeled shared references, and fixed-length arrays.
//!
//! The five acceptance pairs live under `tests/fixtures/phase14-wishlist`.
//! Each form is lowered onto the axes the checks already had: a tuple
//! index is `p.0`, a peeled `&T` is the referent, and an array element
//! is `p[0]`. The signature line keeps the declaration.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use futomani::{
    analyzer::{Analysis, Check, analyze_primary},
    anchored::{AnchoredEvidence, ReasonTag},
    contract::{
        DiagnosticStatus::{Satisfied, Unknown, Violated},
        SkippedReason, SkippedTest, TestCase,
    },
    execute::{self, ExecutionSection},
    frontend::{FrontendError, ParsedImplementation, parse_implementation, parse_tests},
    ir::Value,
};
use serde_json::Value as Json;

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase14-wishlist")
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
        skipped: parsed.skipped,
        params: implementation.signature.params().to_vec(),
        source: implementation.signature.rust_source(),
        text,
    }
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

fn evidence(check: &Check<AnchoredEvidence>) -> String {
    check.evidence.lines.join("\n")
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

fn unwitnessed(run: &Run) -> Vec<String> {
    require(run.analysis.type_determination.as_ref(), "B1")
        .evidence
        .lines
        .iter()
        .filter(|line| line.starts_with("Unwitnessed cell:"))
        .cloned()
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

#[test]
fn both_leaves_three_cells_unwitnessed() {
    let run = acceptance("both", "both");
    assert_eq!(run.params, ["p.0".to_owned(), "p.1".to_owned()]);
    assert_eq!(run.skipped, []);
    assert_eq!(
        inputs_of(&run.cases),
        vec![(vec![Value::Int(1), Value::Bool(true)], true)]
    );
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    bool_checks(&run, "both");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        unwitnessed(&run),
        [
            "Unwitnessed cell: p.0 < 1, p.1 = false".to_owned(),
            "Unwitnessed cell: p.0 < 1, p.1 = true".to_owned(),
            "Unwitnessed cell: p.0 >= 1, p.1 = false".to_owned(),
        ]
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(
        run.source.contains("fn both(p: (i32, bool)) -> bool"),
        "{}",
        run.source
    );
    assert!(
        run.text
            .contains("Signature: fn both(p: (i32, bool)) -> bool"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("B1. Type determination: Violated"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("Unwitnessed cell: p.0 < 1, p.1 = true"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("4 cells (extraction complete)"),
        "{}",
        run.text
    );
}

#[test]
fn both_full_satisfies_every_cell() {
    let run = acceptance("both-full", "both");
    assert_eq!(run.params, ["p.0".to_owned(), "p.1".to_owned()]);
    assert_eq!(run.cases.len(), 4);
    assert_eq!(run.skipped, []);
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    bool_checks(&run, "both-full");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert_eq!(unwitnessed(&run), Vec::<String>::new());
    assert!(
        run.text.contains("B1. Type determination: Satisfied"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("B2. Coordinate determination: Satisfied"),
        "{}",
        run.text
    );
}

#[test]
fn neg_peels_the_reference_and_satisfies_both_sides() {
    let run = acceptance("neg", "neg");
    assert_eq!(run.params, ["x".to_owned()]);
    assert_eq!(run.skipped, []);
    assert_eq!(
        inputs_of(&run.cases),
        vec![(vec![Value::Int(-1)], true), (vec![Value::Int(0)], false)]
    );
    assert_eq!(run.analysis.decomposition.cell_count, Some(2));
    bool_checks(&run, "neg");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(
        run.source.contains("fn neg(x: &i32) -> bool"),
        "{}",
        run.source
    );
    assert!(
        run.text.contains("Signature: fn neg(x: &i32) -> bool"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("B1. Type determination: Satisfied"),
        "{}",
        run.text
    );
}

#[test]
fn pair_leaves_the_far_corner_unwitnessed() {
    let run = acceptance("pair", "ordered");
    assert_eq!(run.params, ["p[0]".to_owned(), "p[1]".to_owned()]);
    assert_eq!(run.skipped, []);
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Int(1), Value::Int(9)], true),
            (vec![Value::Int(-1), Value::Int(9)], false),
            (vec![Value::Int(1), Value::Int(10)], false),
        ]
    );
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    bool_checks(&run, "pair");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        unwitnessed(&run),
        ["Unwitnessed cell: p[0] < 1, p[1] >= 10".to_owned()]
    );
    let b2 = evidence(require(
        run.analysis.coordinate_determination.as_ref(),
        "B2",
    ));
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Violated
    );
    assert!(
        b2.contains("Boundary at 1 on p[0]: 1 undetermined point {0}."),
        "{b2}"
    );
    assert!(
        run.source.contains("fn ordered(p: [i32; 2]) -> bool"),
        "{}",
        run.source
    );
    assert!(
        run.text
            .contains("Signature: fn ordered(p: [i32; 2]) -> bool"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("Unwitnessed cell: p[0] < 1, p[1] >= 10"),
        "{}",
        run.text
    );
}

#[test]
fn big_arr_is_rejected_at_the_signature() {
    let source = wishlist("big-arr", "impl.rs");
    let reason = unsupported(&source, "sum5");
    assert_eq!(reason, "fixed-length arrays longer than 4 are unsupported");
    let text = cli(
        &wishlist_path("big-arr", "impl.rs"),
        &wishlist_path("big-arr", "tests.rs"),
        "sum5",
        &["--color", "never"],
    );
    assert!(
        text.contains("fixed-length arrays longer than 4 are unsupported"),
        "{text}"
    );
    assert!(text.contains("Unsupported:"), "{text}");
}

#[test]
fn nested_tuples_let_bindings_and_repeat_arrays_are_read() {
    let nested = diagnose(
        "fn deep(p: ((i32, bool), i32)) -> bool { p.0.0 > 0 && p.0.1 && p.1 > 0 }",
        "#[test] fn t() { assert!(deep(((1, true), 3))); assert!(!deep(((0, true), 3))); }",
        "deep",
    );
    assert_eq!(
        nested.params,
        ["p.0.0".to_owned(), "p.0.1".to_owned(), "p.1".to_owned()]
    );
    assert_eq!(nested.skipped, []);
    assert_eq!(
        inputs_of(&nested.cases),
        vec![
            (vec![Value::Int(1), Value::Bool(true), Value::Int(3)], true),
            (vec![Value::Int(0), Value::Bool(true), Value::Int(3)], false),
        ]
    );
    assert!(
        nested
            .source
            .contains("fn deep(p: ((i32, bool), i32)) -> bool"),
        "{}",
        nested.source
    );

    let bound = diagnose(
        "fn both(p: (i32, bool)) -> bool { p.0 > 0 && p.1 }",
        "#[test] fn t() { let p = (1, true); assert!(both(p)); let (a, b) = (0, false); assert!(!both((a, b))); }",
        "both",
    );
    assert_eq!(bound.skipped, []);
    assert_eq!(
        inputs_of(&bound.cases),
        vec![
            (vec![Value::Int(1), Value::Bool(true)], true),
            (vec![Value::Int(0), Value::Bool(false)], false),
        ]
    );

    let repeated = diagnose(
        "fn zeros(p: [i32; 3]) -> bool { p[0] == 0 && p[1] == 0 && p[2] == 0 }",
        "#[test] fn direct() { assert!(zeros([0, 0, 0])); } #[test] fn repeated() { assert!(zeros([0; 3])); let p = [0; 3]; assert!(zeros(p)); }",
        "zeros",
    );
    assert_eq!(
        repeated.params,
        ["p[0]".to_owned(), "p[1]".to_owned(), "p[2]".to_owned()]
    );
    assert_eq!(repeated.skipped, []);
    assert_eq!(repeated.cases.len(), 3);
    assert!(
        repeated
            .cases
            .iter()
            .all(|case| case.inputs == vec![Value::Int(0), Value::Int(0), Value::Int(0)])
    );

    let referred = diagnose(
        "fn neg(x: &i32) -> bool { *x < 0 }",
        "#[test] fn t() { let x = &-1; assert!(neg(x)); assert!(!neg(&0)); }",
        "neg",
    );
    assert_eq!(referred.skipped, []);
    assert_eq!(
        inputs_of(&referred.cases),
        vec![(vec![Value::Int(-1)], true), (vec![Value::Int(0)], false)]
    );
}

#[test]
fn an_array_literal_bound_by_let_stays_a_table() {
    // Phase 9 stores `[1, 9]` as rows for `for` loops. That name is
    // not spliced back into a call, so the case is skipped. The
    // repeat form is not a table and is read above.
    let run = diagnose(
        "fn ordered(p: [i32; 2]) -> bool { p[0] > 0 }",
        "#[test] fn t() { let p = [1, 9]; assert!(ordered(p)); }",
        "ordered",
    );
    assert_eq!(run.cases, []);
    assert_eq!(run.skipped.len(), 1);
    assert_eq!(run.skipped[0].reason, SkippedReason::NonLiteralArguments);
}

#[test]
fn str_stays_a_string_axis() {
    let run = diagnose(
        r#"fn paid(s: &str) -> bool { s == "ok" }"#,
        r#"#[test] fn t() { assert!(paid("ok")); assert!(!paid("no")); }"#,
        "paid",
    );
    assert_eq!(run.params, ["s".to_owned()]);
    assert_eq!(run.skipped, []);
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Str("ok".to_owned())], true),
            (vec![Value::Str("no".to_owned())], false),
        ]
    );
    assert!(
        run.source.contains("fn paid(s: &str) -> bool"),
        "{}",
        run.source
    );
    assert!(!run.source.contains("static"), "{}", run.source);
}

#[test]
fn bool_and_enum_arrays_are_independent_axes() {
    let flags = diagnose(
        "fn all(p: [bool; 2]) -> bool { p[0] && p[1] }",
        "#[test] fn t() { assert!(all([true, true])); assert!(!all([true, false])); }",
        "all",
    );
    assert_eq!(flags.params, ["p[0]".to_owned(), "p[1]".to_owned()]);
    assert_eq!(flags.skipped, []);
    assert_eq!(
        inputs_of(&flags.cases),
        vec![
            (vec![Value::Bool(true), Value::Bool(true)], true),
            (vec![Value::Bool(true), Value::Bool(false)], false),
        ]
    );

    let lights = diagnose(
        "enum Light { On, Off } fn all_on(p: [Light; 2]) -> bool { p[0] == Light::On && p[1] == Light::On }",
        "#[test] fn t() { assert!(all_on([Light::On, Light::On])); assert!(!all_on([Light::Off, Light::On])); }",
        "all_on",
    );
    assert_eq!(lights.params, ["p[0]".to_owned(), "p[1]".to_owned()]);
    assert_eq!(lights.skipped, []);
    assert_eq!(
        inputs_of(&lights.cases),
        vec![
            (
                vec![
                    Value::Variant("Light::On".to_owned()),
                    Value::Variant("Light::On".to_owned())
                ],
                true
            ),
            (
                vec![
                    Value::Variant("Light::Off".to_owned()),
                    Value::Variant("Light::On".to_owned())
                ],
                false
            ),
        ]
    );
    assert!(
        lights.source.contains("fn all_on(p: [Light; 2]) -> bool"),
        "{}",
        lights.source
    );
}

#[test]
fn four_elements_are_accepted_and_a_short_literal_is_skipped() {
    let quad = diagnose(
        "fn quad(p: [bool; 4]) -> bool { p[0] && p[1] && p[2] && p[3] }",
        "#[test] fn good() { assert!(quad([true, true, true, true])); } #[test] fn short() { assert!(quad([true, true])); }",
        "quad",
    );
    assert_eq!(
        quad.params,
        [
            "p[0]".to_owned(),
            "p[1]".to_owned(),
            "p[2]".to_owned(),
            "p[3]".to_owned()
        ]
    );
    assert_eq!(quad.cases.len(), 1);
    assert_eq!(quad.skipped.len(), 1);
    assert_eq!(quad.skipped[0].reason, SkippedReason::NonLiteralArguments);
    assert!(
        quad.source.contains("fn quad(p: [bool; 4]) -> bool"),
        "{}",
        quad.source
    );
}

#[test]
fn a_fixed_index_pair_is_relational_and_a_variable_index_stays_unread() {
    // Phase 51 reads `p[0] < p[1]` because the expanded elements are
    // integer axes. A variable index is still not a parameter name.
    let diagonal = diagnose(
        "fn ordered(p: [i32; 2]) -> bool { p[0] < p[1] }",
        "#[test] fn t() { assert!(ordered([1, 2])); }",
        "ordered",
    );
    assert!(diagonal.analysis.decomposition.complete);
    assert_eq!(diagonal.analysis.decomposition.cell_count, Some(3));
    assert_eq!(diagonal.params, ["p[0]".to_owned(), "p[1]".to_owned()]);
    assert!(
        diagonal.source.contains("fn ordered(p: [i32; 2]) -> bool"),
        "{}",
        diagonal.source
    );
    let axes = diagonal.analysis.decomposition.axes.as_ref().expect("axes");
    assert_eq!(axes.len(), 1);
    assert_eq!(axes[0].parameter, "p[0], p[1]");
    let labels: Vec<&str> = axes[0]
        .segments
        .iter()
        .map(|segment| segment.label.as_str())
        .collect();
    assert_eq!(labels, ["p[0] < p[1]", "p[0] == p[1]", "p[0] > p[1]"]);
    let cells = diagonal
        .analysis
        .decomposition
        .cells
        .as_ref()
        .expect("cells");
    assert!(cells[0].witnessed);
    assert!(!cells[1].witnessed);
    assert!(!cells[2].witnessed);
    assert_eq!(
        cells[1].suggestion.as_deref(),
        Some("ordered(p[0]: 0, p[1]: 0)")
    );
    assert_eq!(
        cells[2].suggestion.as_deref(),
        Some("ordered(p[0]: 0, p[1]: -1)")
    );
    assert_eq!(diagonal.analysis.consistency.status, Satisfied);
    assert_eq!(diagonal.analysis.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(diagonal.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(diagonal.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert_eq!(
        diagonal.analysis.implementation_conformance.status,
        Satisfied
    );
    let domains = &diagonal.analysis.metadata.inferred_domains;
    assert_eq!(domains[0].parameter, "p[0]");
    assert_eq!(domains[0].points, [0, 1, 2]);
    assert_eq!(domains[0].cut_points, [1]);
    assert_eq!(domains[1].parameter, "p[1]");
    assert_eq!(domains[1].points, [1, 2, 3]);
    assert_eq!(domains[1].cut_points, [2]);

    let indexed = diagnose(
        "fn ordered(p: [i32; 2], i: i32) -> bool { p[i] > 0 }",
        "#[test] fn t() { assert!(ordered([1, 2], 0)); }",
        "ordered",
    );
    assert!(!indexed.analysis.decomposition.complete);
    assert_eq!(
        indexed.params,
        ["p[0]".to_owned(), "p[1]".to_owned(), "i".to_owned()]
    );
    let b1 = require(indexed.analysis.type_determination.as_ref(), "B1");
    assert_eq!(b1.status, Unknown);
    assert_eq!(b1.reason_tag, Some(ReasonTag::ExtractionLimit));
    let reason = b1.reason.as_deref().unwrap_or("");
    assert!(reason.contains("抽出の限界"), "{reason}");
    assert!(
        reason.contains("expected an integer parameter compared against an integer literal"),
        "{reason}"
    );
    assert_eq!(indexed.analysis.anchored_feasibility.status, Unknown);
    assert_eq!(
        require(indexed.analysis.coordinate_determination.as_ref(), "B2").status,
        Unknown
    );
    assert!(
        indexed
            .source
            .contains("fn ordered(p: [i32; 2], i: i32) -> bool"),
        "{}",
        indexed.source
    );
}

#[test]
fn out_of_scope_forms_are_rejected_with_a_reason() {
    let cases = [
        (
            "fn f((a, b): (i32, bool)) -> bool { a > 0 && b }",
            "tuple patterns in parameters are unsupported; parameters must be plain names",
        ),
        (
            "fn f(p: ()) -> bool { true }",
            "empty tuple parameters are unsupported",
        ),
        (
            "fn f(n: i32) -> (i32, i32, i32, i32, i32) { (n, n, n, n, n) }",
            "a tuple return must have 2 to 4 elements, not 5",
        ),
        (
            "fn f(p: [i32; 2]) -> [i32; 2] { p }",
            "array return types are unsupported",
        ),
        (
            "fn f(x: &i32) -> &i32 { x }",
            "reference return types are unsupported",
        ),
        (
            "fn f(x: &mut i32) -> &mut i32 { x }",
            "mutable reference return types are unsupported",
        ),
        (
            "fn f(x: &mut i32) -> bool { *x > 0 }",
            "mutable references are unsupported",
        ),
        (
            "fn f(x: &&i32) -> bool { **x > 0 }",
            "nested references are unsupported",
        ),
        (
            "fn f(p: [i32; 0]) -> bool { true }",
            "fixed-length arrays must have at least one element",
        ),
        (
            "fn f(p: [i32; 1 + 1]) -> bool { true }",
            "fixed-length array length must be an integer literal",
        ),
        (
            "fn f(p: [String; 5]) -> bool { true }",
            "fixed-length arrays longer than 4 are unsupported",
        ),
        (
            "fn f(p: [String; 2]) -> bool { true }",
            "array element `p[0]` must be bool, an integer, or a declared enum",
        ),
        (
            "struct Point { x: i32 } fn f(p: (Point, bool)) -> bool { p.1 }",
            "tuple element `p.0` must be a scalar or a nested tuple",
        ),
        (
            "fn f(p: (&i32, bool)) -> bool { p.1 }",
            "tuple element `p.0` must be a scalar or a nested tuple",
        ),
    ];
    for (source, expected) in cases {
        let reason = unsupported(source, "f");
        assert_eq!(reason, expected, "{source}");
    }
}

#[test]
fn a_reference_to_a_tuple_or_a_struct_expands_once() {
    let tuple = diagnose(
        "fn both(p: &(i32, bool)) -> bool { (*p).0 > 0 && p.1 }",
        "#[test] fn t() { assert!(both(&(1, true))); }",
        "both",
    );
    assert_eq!(tuple.params, ["p.0".to_owned(), "p.1".to_owned()]);
    assert_eq!(tuple.skipped, []);
    assert_eq!(
        inputs_of(&tuple.cases),
        vec![(vec![Value::Int(1), Value::Bool(true)], true)]
    );
    assert!(
        tuple.source.contains("fn both(p: &(i32, bool)) -> bool"),
        "{}",
        tuple.source
    );

    let source = "struct Point { x: i32 }\nfn inside(p: &Point) -> bool { p.x > 0 }\n";
    let tests = "#[test]\nfn t() { assert!(inside(&Point { x: 1 })); }\n";
    let point = diagnose(source, tests, "inside");
    assert_eq!(point.params, ["p.x".to_owned()]);
    assert_eq!(inputs_of(&point.cases), vec![(vec![Value::Int(1)], true)]);
    let implementation = parse_implementation(source, "inside").unwrap();
    let section = execute::run(
        &implementation.signature,
        source,
        Path::new("inside.rs"),
        &point.cases,
        None,
        &execute::ExecutionOptions::default(),
    );
    match section {
        ExecutionSection::Unavailable { reason } => {
            assert!(
                reason.contains(
                    "struct arguments are expanded into field paths for diagnosis; the harness cannot rebuild the struct value"
                ),
                "{reason}"
            );
        }
        ExecutionSection::Ran(_) => panic!("a reference to a struct must not be executed"),
    }
}

#[test]
fn execute_runs_the_tuple_the_reference_and_the_array() {
    let both = execute_report("both", "both");
    assert!(both["execution"].get("ran").is_some(), "{both}");
    assert_eq!(outputs(&both), vec![true]);

    let neg = execute_report("neg", "neg");
    assert!(neg["execution"].get("ran").is_some(), "{neg}");
    assert_eq!(outputs(&neg), vec![true, false]);

    let pair = execute_report("pair", "ordered");
    assert!(pair["execution"].get("ran").is_some(), "{pair}");
    assert_eq!(outputs(&pair), vec![true, false, false]);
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

fn outputs(report: &Json) -> Vec<bool> {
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
