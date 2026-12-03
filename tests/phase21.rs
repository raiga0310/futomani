//! A type parameter instantiated as a same-file struct.
//!
//! The five acceptance pairs live under `../.scratch/phase21-wishlist`.
//! Monomorphization substitutes the struct, then the existing struct
//! expansion flattens it into field paths. No separate mechanism
//! reads a generic body.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use contract_lens::{
    analyzer::{Analysis, analyze_primary},
    contract::{
        DiagnosticStatus::{Satisfied, Unknown, Unsupported, Violated},
        SkippedReason, TestCase,
    },
    frontend::{FrontendError, parse_implementation, parse_instantiated, parse_tests},
    ir::Value,
};
use serde_json::Value as Json;

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase21-wishlist")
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
    skipped: Vec<contract_lens::contract::SkippedTest>,
    params: Vec<String>,
    generic: String,
    concrete: String,
    text: String,
    json: Json,
}

fn acceptance(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    let mut instantiated = parse_instantiated(&source, &tests, function)
        .unwrap_or_else(|error| panic!("parse {function}: {error}"));
    let parsed = parse_tests(&tests, &instantiated.implementation.signature)
        .unwrap_or_else(|error| panic!("parse tests for {function}: {error}"));
    instantiated
        .implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains for {function}: {error}"));
    let body = instantiated
        .implementation
        .body
        .as_ref()
        .map_err(ToString::to_string);
    let analysis = analyze_primary(
        &instantiated.implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    );
    let instantiation = instantiated
        .instantiation
        .unwrap_or_else(|| panic!("{function} was generic"));
    let text = cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--color", "never"],
    )
    .stdout;
    let json = serde_json::from_str(
        &cli(
            &wishlist_path(case, "impl.rs"),
            &wishlist_path(case, "tests.rs"),
            function,
            &["--format", "json", "--color", "never"],
        )
        .stdout,
    )
    .unwrap_or_else(|error| panic!("json for {function}: {error}"));
    Run {
        analysis,
        cases: parsed.cases,
        skipped: parsed.skipped,
        params: instantiated.implementation.signature.params().to_vec(),
        generic: instantiation.generic_signature,
        concrete: instantiation.concrete_signature,
        text,
        json,
    }
}

struct CliOutput {
    stdout: String,
    stderr: String,
}

fn cli(implementation: &Path, tests: &Path, function: &str, extra: &[&str]) -> CliOutput {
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
    CliOutput {
        stdout: String::from_utf8(output.stdout).unwrap(),
        stderr: String::from_utf8(output.stderr).unwrap(),
    }
}

fn inputs_of(cases: &[TestCase]) -> Vec<(Vec<Value>, Value)> {
    cases
        .iter()
        .map(|case| (case.inputs.clone(), case.expected.clone()))
        .collect()
}

fn rejection(case: &str, function: &str) -> String {
    match parse_instantiated(
        &wishlist(case, "impl.rs"),
        &wishlist(case, "tests.rs"),
        function,
    ) {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(_) => panic!("{function} should be unsupported"),
        Err(error) => panic!("{error}"),
    }
}

#[test]
fn gfirst_reads_the_quadrant_on_the_concrete_struct() {
    let run = acceptance("gfirst", "in_first");
    assert_eq!(run.params, ["p.x".to_owned(), "p.y".to_owned()]);
    assert_eq!(run.generic, "fn in_first<T>(p: T) -> bool");
    assert_eq!(run.concrete, "fn in_first(p: Point) -> bool");
    assert_eq!(
        run.json["metadata"]["signature"],
        "fn in_first<T>(p: T) -> bool"
    );
    assert_eq!(
        run.json["metadata"]["concrete_signature"],
        "fn in_first(p: Point) -> bool"
    );
    assert!(
        run.text.contains("Signature: fn in_first<T>(p: T) -> bool"),
        "{}",
        run.text
    );
    assert!(
        run.text
            .contains("Concrete signature: fn in_first(p: Point) -> bool"),
        "{}",
        run.text
    );
    assert_eq!(run.skipped, []);
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Int(0), Value::Int(0)], Value::Bool(true)),
            (vec![Value::Int(-1), Value::Int(3)], Value::Bool(false)),
        ]
    );
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Satisfied);
    assert_eq!(
        run.analysis.type_determination.as_ref().expect("B1").status,
        Violated
    );
    assert_eq!(
        run.analysis
            .coordinate_determination
            .as_ref()
            .expect("B2")
            .status,
        Satisfied
    );
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
    assert!(run.text.contains("B1. Type determination: Violated"),);
    assert!(
        run.text.contains("Unwitnessed cell: p.x < 0, p.y < 0"),
        "{}",
        run.text
    );
    assert!(
        run.text
            .contains("Suggested input: in_first(p.x: -1, p.y: -1)"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("Unwitnessed cell: p.x >= 0, p.y < 0"),
        "{}",
        run.text
    );
}

#[test]
fn gfits_keeps_the_concrete_axes_and_the_existing_body_limit() {
    let run = acceptance("gfits", "fits");
    assert_eq!(
        run.params,
        [
            "s.w".to_owned(),
            "s.h".to_owned(),
            "p.x".to_owned(),
            "p.y".to_owned()
        ]
    );
    assert_eq!(run.generic, "fn fits<T>(s: Size, p: T) -> bool");
    assert_eq!(run.concrete, "fn fits(s: Size, p: Point) -> bool");
    assert_eq!(
        run.json["metadata"]["concrete_signature"],
        "fn fits(s: Size, p: Point) -> bool"
    );
    assert_eq!(run.skipped, []);
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (
                vec![Value::Int(10), Value::Int(10), Value::Int(5), Value::Int(5)],
                Value::Bool(true)
            ),
            (
                vec![
                    Value::Int(10),
                    Value::Int(10),
                    Value::Int(11),
                    Value::Int(5)
                ],
                Value::Bool(false)
            ),
        ]
    );
    assert!(!run.analysis.decomposition.complete);
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Unknown);
    assert_eq!(
        run.analysis.type_determination.as_ref().expect("B1").status,
        Unknown
    );
    assert_eq!(
        run.analysis
            .coordinate_determination
            .as_ref()
            .expect("B2")
            .status,
        Unknown
    );
    assert_eq!(run.analysis.implementation_conformance.status, Unsupported);
    let reason = run
        .analysis
        .anchored_feasibility
        .reason
        .as_deref()
        .expect("extraction reason");
    assert!(
        reason.contains("抽出の限界")
            && reason.contains("expected an integer parameter compared against an integer literal"),
        "{reason}"
    );
    assert!(run.text.contains("抽出の限界"), "{}", run.text);

    let concrete = "\
struct Point { x: i32, y: i32 }
struct Size { w: i32, h: i32 }
fn fits(s: Size, p: Point) -> bool { p.x <= s.w && p.y <= s.h }
";
    let direct = parse_implementation(concrete, "fits").unwrap();
    let direct_reason = direct.body.as_ref().unwrap_err().to_string();
    let generic_reason = parse_instantiated(
        &wishlist("gfits", "impl.rs"),
        &wishlist("gfits", "tests.rs"),
        "fits",
    )
    .unwrap()
    .implementation
    .body
    .as_ref()
    .unwrap_err()
    .to_string();
    assert_eq!(generic_reason, direct_reason);
}

#[test]
fn gtwo_rejects_two_struct_instantiations() {
    let reason = rejection("gtwo", "first_x");
    assert!(
        reason.contains("type parameter `T` has multiple instantiations (Point and Size)"),
        "{reason}"
    );
    let output = cli(
        &wishlist_path("gtwo", "impl.rs"),
        &wishlist_path("gtwo", "tests.rs"),
        "first_x",
        &["--color", "never", "--execute"],
    );
    assert!(output.stdout.contains(&reason), "{}", output.stdout);
    assert!(
        output
            .stderr
            .contains("nothing was executed because the analysis did not run"),
        "{}",
        output.stderr
    );
    assert!(!output.stdout.contains("Concrete signature"),);
}

#[test]
fn a_struct_and_a_non_struct_instantiation_still_disagree() {
    let source = "struct Point { x: i32, y: i32 }\nfn id<T>(p: T) -> bool { true }\n";
    let tests = "\
#[test]
fn mixed() {
    assert!(id(Point { x: 1, y: 2 }));
    assert!(id(1));
}
";
    let reason = match parse_instantiated(source, tests, "id") {
        Err(FrontendError::Unsupported(reason)) => reason,
        other => panic!("{other:?}"),
    };
    assert!(
        reason.contains("type parameter `T` has multiple instantiations (Point and i32)"),
        "{reason}"
    );
}

#[test]
fn ggetx_returns_the_instantiated_field() {
    let run = acceptance("ggetx", "get_x");
    assert_eq!(run.params, ["p.x".to_owned(), "p.y".to_owned()]);
    assert_eq!(run.generic, "fn get_x<T>(p: T) -> i32");
    assert_eq!(run.concrete, "fn get_x(p: Point) -> i32");
    assert_eq!(
        run.json["metadata"]["concrete_signature"],
        "fn get_x(p: Point) -> i32"
    );
    assert_eq!(run.skipped, []);
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Int(3), Value::Int(4)], Value::Int(3)),
            (vec![Value::Int(-2), Value::Int(0)], Value::Int(-2)),
        ]
    );
    assert_eq!(run.analysis.decomposition.cell_count, Some(1));
    assert!(run.analysis.type_determination.is_none());
    assert!(run.analysis.coordinate_determination.is_none());
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Satisfied);
    assert_eq!(
        run.analysis
            .partition_determination
            .as_ref()
            .expect("partition")
            .status,
        Satisfied
    );
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
    assert!(
        run.text
            .contains("Concrete signature: fn get_x(p: Point) -> i32"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("Partition determination: Satisfied"),
        "{}",
        run.text
    );
}

#[test]
fn gbag_names_the_field_a_concrete_struct_argument_would_name() {
    let reason = rejection("gbag", "get_v");
    let concrete = "\
struct Bag { items: Vec<i32>, v: i32 }
fn get_v(p: Bag) -> i32 { p.v }
";
    let direct = match parse_implementation(concrete, "get_v") {
        Err(FrontendError::Unsupported(reason)) => reason,
        other => panic!("{other:?}"),
    };
    assert_eq!(reason, direct);
    assert!(reason.contains("field `p.items`"), "{reason}");
    let output = cli(
        &wishlist_path("gbag", "impl.rs"),
        &wishlist_path("gbag", "tests.rs"),
        "get_v",
        &["--color", "never"],
    );
    assert!(
        output.stdout.contains("field `p.items`"),
        "{}",
        output.stdout
    );
    assert!(output.stdout.contains("Unsupported"), "{}", output.stdout);
}

#[test]
fn turbofish_and_ascription_still_outrank_a_struct_literal() {
    let source = "struct Point { x: i32, y: i32 }\nfn id<T>(p: T) -> bool { true }\n";
    let ascribed = "\
#[test]
fn t() {
    let p: Point = Point { x: 1, y: 2 };
    assert!(id(p));
}
";
    let ascribed = parse_instantiated(source, ascribed, "id").unwrap();
    assert_eq!(
        ascribed.instantiation.expect("generic").concrete_signature,
        "fn id(p: Point) -> bool"
    );
    assert_eq!(
        ascribed.implementation.signature.params(),
        ["p.x".to_owned(), "p.y".to_owned()]
    );

    let fish = "\
#[test]
fn t() {
    assert!(id::<i32>(0));
}
";
    let fish = parse_instantiated(source, fish, "id").unwrap();
    assert_eq!(
        fish.instantiation.expect("generic").concrete_signature,
        "fn id(p: i32) -> bool"
    );
}

#[test]
fn a_struct_update_is_skipped_after_the_parameter_is_instantiated() {
    let source = "struct Point { x: i32, y: i32 }\nfn in_first<T>(p: T) -> bool { p.x >= 0 }\n";
    let tests = "\
#[test]
fn t() {
    let base = Point { x: 1, y: 2 };
    assert!(in_first(Point { x: 0, y: 0 }));
    assert!(!in_first(Point { x: -1, ..base }));
}
";
    let instantiated = parse_instantiated(source, tests, "in_first").unwrap();
    let parsed = parse_tests(tests, &instantiated.implementation.signature).unwrap();
    assert_eq!(parsed.cases.len(), 1);
    assert_eq!(parsed.cases[0].inputs, vec![Value::Int(0), Value::Int(0)]);
    assert_eq!(parsed.skipped.len(), 1);
    assert_eq!(parsed.skipped[0].reason, SkippedReason::StructUpdate);
}

#[test]
fn execute_stays_unavailable_when_the_concrete_argument_is_a_struct() {
    let output = cli(
        &wishlist_path("gfirst", "impl.rs"),
        &wishlist_path("gfirst", "tests.rs"),
        "in_first",
        &["--color", "never", "--execute", "--format", "json"],
    );
    let report: Json = serde_json::from_str(&output.stdout).unwrap();
    assert_eq!(
        report["metadata"]["concrete_signature"],
        "fn in_first(p: Point) -> bool"
    );
    let reason = report["execution"]["unavailable"]["reason"]
        .as_str()
        .expect("unavailable");
    assert!(reason.contains("is generic"), "{reason}");
    assert!(
        output
            .stderr
            .contains("will be executed in a generated harness"),
        "{}",
        output.stderr
    );
    assert!(report["execution"].get("ran").is_none(), "{report}");

    let fits = cli(
        &wishlist_path("gfits", "impl.rs"),
        &wishlist_path("gfits", "tests.rs"),
        "fits",
        &["--format", "json", "--color", "never", "--execute"],
    );
    let fits: Json = serde_json::from_str(&fits.stdout).unwrap();
    let reason = fits["execution"]["unavailable"]["reason"]
        .as_str()
        .expect("unavailable");
    assert!(reason.contains("is generic"), "{reason}");

    let get_x = cli(
        &wishlist_path("ggetx", "impl.rs"),
        &wishlist_path("ggetx", "tests.rs"),
        "get_x",
        &["--format", "json", "--color", "never", "--execute"],
    );
    let get_x: Json = serde_json::from_str(&get_x.stdout).unwrap();
    let reason = get_x["execution"]["unavailable"]["reason"]
        .as_str()
        .expect("unavailable");
    assert!(reason.contains("is generic"), "{reason}");
}

#[test]
fn class_sufficiency_does_not_panic_on_an_instantiated_struct() {
    let output = cli(
        &wishlist_path("gfirst", "impl.rs"),
        &wishlist_path("gfirst", "tests.rs"),
        "in_first",
        &["--color", "never", "--class-sufficiency"],
    );
    assert!(output.stdout.contains("クラス十分性"), "{}", output.stdout);
    assert!(
        output.stdout.contains("B1. Type determination: Violated"),
        "{}",
        output.stdout
    );
}
