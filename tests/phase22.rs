//! `f32` and `f64` as an equality lattice.
//!
//! The five acceptance pairs live under `../.scratch/phase22-wishlist`.
//! A finite float literal compared with `==` or `!=` is a point.
//! Every other finite value shares one region. Test literals witness
//! those cells; they do not cut new ones. `-0.0` is the same point
//! as `0.0`. NaN and infinities are not points.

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
    ir::{FloatPoint, FloatWidth, Value},
};
use serde_json::Value as Json;

const INACTIVE: usize = usize::MAX;

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase22-wishlist")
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
    cases: Vec<contract_lens::contract::TestCase>,
    skipped: Vec<contract_lens::contract::SkippedTest>,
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
        cases: parsed.cases,
        skipped: parsed.skipped,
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
        cases: parsed.cases,
        skipped: parsed.skipped,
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

fn unsupported_signature(source: &str, target: &str) -> String {
    match parse_implementation(source, target) {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(_) => panic!("{target} should be unsupported"),
        Err(error) => panic!("{target}: {error}"),
    }
}

fn bool_satisfied(run: &Run, name: &str) {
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
    assert!(
        run.text.contains("B2. Coordinate determination: Satisfied"),
        "{name}\n{}",
        run.text
    );
}

#[test]
fn negative_zero_is_the_same_point_as_zero() {
    let positive = FloatPoint::try_from_f64(0.0).unwrap();
    let negative = FloatPoint::try_from_f64(-0.0).unwrap();
    assert_eq!(positive, negative);
    assert_eq!(positive.literal(), "0.0");
    assert!(FloatPoint::try_from_f64(f64::NAN).is_none());
    assert!(FloatPoint::try_from_f64(f64::INFINITY).is_none());
    assert!(FloatPoint::try_from_f32(f32::NAN).is_none());
    let narrow = FloatPoint::try_from_f32(0.1).unwrap();
    let wide = FloatPoint::try_from_f64(0.1).unwrap();
    assert_ne!(narrow, wide);
    assert_eq!(narrow.width(), FloatWidth::F32);
    let json = serde_json::to_value(Value::Float(wide)).unwrap();
    assert_eq!(json, Json::String(wide.literal()));
    assert!(json.is_string());
}

#[test]
fn fzero_is_satisfied_without_a_cell_for_the_other_test() {
    let run = acceptance("fzero", "is_zero");
    assert_eq!(run.params, ["x".to_owned()]);
    assert!(run.source.contains("fn is_zero(x: f64) -> bool"));
    assert!(run.skipped.is_empty(), "{:?}", run.skipped);
    assert_eq!(run.cases.len(), 2);
    assert_eq!(
        cell_text(&run),
        vec![
            ("x == 0.0".to_owned(), true, None),
            ("x is neither 0.0".to_owned(), true, None),
        ]
    );
    bool_satisfied(&run, "fzero");
}

#[test]
fn fphase_leaves_the_other_region_unwitnessed() {
    let run = acceptance("fphase", "phase");
    // `&'static str` is stored as the string return and printed as `&str`.
    assert!(
        run.source.contains("fn phase(x: f64) -> &str"),
        "{}",
        run.source
    );
    assert!(run.analysis.type_determination.is_none());
    assert_eq!(
        cell_text(&run),
        vec![
            ("x == 0.0".to_owned(), true, None),
            ("x == 100.0".to_owned(), true, None),
            (
                "x is neither 0.0 nor 100.0".to_owned(),
                false,
                Some("phase(1.0)".to_owned())
            ),
        ]
    );
    assert_eq!(
        require(run.analysis.partition_determination.as_ref(), "partition").status,
        Violated
    );
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Satisfied);
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
    assert!(
        run.text.contains("Partition determination: Violated"),
        "{}",
        run.text
    );
    assert!(run.text.contains("phase(1.0)"), "{}", run.text);
}

#[test]
fn ford_rejects_ordering_and_keeps_the_signature() {
    let run = acceptance("ford", "hot");
    assert!(run.source.contains("fn hot(x: f64) -> bool"));
    assert!(run.skipped.is_empty(), "{:?}", run.skipped);
    let reason = extraction_reason(&run);
    assert!(reason.contains("finite float literals"), "{reason}");
    assert!(run.text.contains("抽出の限界"), "{}", run.text);
}

#[test]
fn fnan_rejects_the_body_without_inventing_a_point() {
    let run = acceptance("fnan", "weird");
    assert!(run.source.contains("fn weird(x: f64) -> bool"));
    assert!(run.skipped.is_empty(), "{:?}", run.skipped);
    assert_eq!(run.cases.len(), 1);
    let reason = extraction_reason(&run);
    assert!(reason.contains("NaN is not a float point"), "{reason}");
    assert!(
        run.text.contains("NaN is not a float point"),
        "{}",
        run.text
    );
}

#[test]
fn fnegzero_treats_the_written_negative_zero_as_zero() {
    let run = acceptance("fnegzero", "is_zero2");
    assert_eq!(
        cell_text(&run),
        vec![
            ("x == 0.0".to_owned(), true, None),
            ("x is neither 0.0".to_owned(), true, None),
        ]
    );
    bool_satisfied(&run, "fnegzero");
}

#[test]
fn a_nan_argument_is_skipped_and_a_finite_sibling_is_kept() {
    let run = diagnose(
        "fn weird(x: f64) -> bool { x == 1.0 }",
        r"
        #[test]
        fn mixed() {
            assert!(!weird(f64::NAN));
            assert!(weird(1.0));
        }
        ",
        "weird",
    );
    assert_eq!(run.cases.len(), 1);
    assert_eq!(run.skipped.len(), 1);
    assert_eq!(run.skipped[0].reason, SkippedReason::NotAFloatPoint);
    assert_eq!(
        cell_text(&run),
        vec![
            ("x == 1.0".to_owned(), true, None),
            (
                "x is neither 1.0".to_owned(),
                false,
                Some("weird(2.0)".to_owned())
            ),
        ]
    );
}

#[test]
fn non_finite_and_non_literal_observations_are_extraction_limits() {
    let cases = [
        (
            "fn f(x: f64) -> bool { x == 1e309 }",
            "infinity is not a float point",
        ),
        (
            "fn f(x: f64) -> bool { x == f64::INFINITY }",
            "infinity is not a float point",
        ),
        ("fn f(x: f64) -> bool { x == 0 }", "finite float literals"),
        (
            "fn f(x: f64) -> bool { x.is_nan() }",
            "finite float literals",
        ),
        (
            "fn f(x: f64) -> bool { (x as i32) == 0 }",
            "finite float literals",
        ),
        (
            "fn f(x: f64) -> bool { x + 1.0 > 0.0 }",
            "finite float literals",
        ),
    ];
    for (source, needle) in cases {
        let run = diagnose(source, "fn t() {}", "f");
        let reason = extraction_reason(&run);
        assert!(reason.contains(needle), "{source}\n{reason}");
    }
}

#[test]
fn an_f32_literal_is_read_at_f32_width() {
    let run = diagnose(
        "fn near(x: f32) -> bool { x == 0.1 }",
        r"
        #[test]
        fn at_width() {
            assert!(near(0.1));
            assert!(!near(1.0));
        }
        ",
        "near",
    );
    assert_eq!(
        cell_text(&run),
        vec![
            ("x == 0.1".to_owned(), true, None),
            ("x is neither 0.1".to_owned(), true, None),
        ]
    );
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    let point = FloatPoint::try_from_f32(0.1).unwrap();
    assert_eq!(run.cases[0].inputs, vec![Value::Float(point)]);
}

#[test]
fn a_constant_float_return_and_a_same_width_passthrough_lower() {
    let constant = diagnose(
        "fn one(x: f64) -> f64 { 1.5 }",
        r"
        #[test]
        fn holds() { assert_eq!(one(4.0), 1.5); }
        ",
        "one",
    );
    assert_eq!(
        cell_text(&constant),
        vec![("x (any)".to_owned(), true, None)]
    );
    assert_eq!(
        require(
            constant.analysis.partition_determination.as_ref(),
            "partition"
        )
        .status,
        Satisfied
    );
    let passed = diagnose(
        "fn id(x: f64) -> f64 { x }",
        r"
        #[test]
        fn holds() { assert_eq!(id(4.0), 4.0); }
        ",
        "id",
    );
    assert_eq!(cell_text(&passed), vec![("x (any)".to_owned(), true, None)]);
    assert_eq!(
        require(
            passed.analysis.partition_determination.as_ref(),
            "partition"
        )
        .status,
        Satisfied
    );
    let crossed = diagnose(
        "fn widen(x: f32) -> f64 { 1.0 }",
        r"
        #[test]
        fn holds() { assert_eq!(widen(2.0), 1.0); }
        ",
        "widen",
    );
    assert_eq!(
        require(
            crossed.analysis.partition_determination.as_ref(),
            "partition"
        )
        .status,
        Satisfied
    );
    let rejected = diagnose("fn widen(x: f32) -> f64 { x }", "fn t() {}", "widen");
    let reason = extraction_reason(&rejected);
    assert!(reason.contains("expected a literal"), "{reason}");
}

#[test]
fn float_payloads_and_fields_stay_outside_the_allowlist() {
    let option = unsupported_signature("fn f(x: Option<f64>) -> bool { x.is_some() }", "f");
    assert!(option.contains("Option of a float"), "{option}");
    let field = unsupported_signature(
        "struct Pair { x: f64 } fn f(p: bool) -> Pair { let _ = p; Pair { x: 1.0 } }",
        "f",
    );
    assert!(
        field.contains("float fields and tuple elements are unsupported"),
        "{field}"
    );
    let reference = unsupported_signature("fn f(x: &i32) -> &i32 { x }", "f");
    assert_eq!(reference, "reference return types are unsupported");
}

#[test]
fn execute_writes_float_literals_for_every_wishlist_case() {
    for (case, function) in [
        ("fzero", "is_zero"),
        ("fphase", "phase"),
        ("ford", "hot"),
        ("fnan", "weird"),
        ("fnegzero", "is_zero2"),
    ] {
        let text = cli(
            &wishlist_path(case, "impl.rs"),
            &wishlist_path(case, "tests.rs"),
            function,
            &["--color", "never", "--execute"],
        );
        assert!(
            text.contains("agree with the readable tests"),
            "{case}\n{text}"
        );
        assert!(!text.contains("unavailable"), "{case}\n{text}");
        let json: Json = serde_json::from_str(&cli(
            &wishlist_path(case, "impl.rs"),
            &wishlist_path(case, "tests.rs"),
            function,
            &["--format", "json", "--color", "never", "--execute"],
        ))
        .unwrap_or_else(|error| panic!("json {case}: {error}"));
        let tested = &json["execution"]["ran"]["tested"];
        assert!(tested.is_array(), "{case} {json}");
        for point in tested.as_array().unwrap() {
            for input in point["inputs"].as_array().unwrap() {
                assert!(input.is_string(), "{case} input {input}");
                let text = input.as_str().unwrap();
                let parsed: f64 = text
                    .parse()
                    .unwrap_or_else(|_| panic!("{case} input is not a float literal: {text}"));
                assert!(parsed.is_finite(), "{case} {text}");
                assert!(text.contains('.'), "{case} {text}");
            }
        }
    }
}
