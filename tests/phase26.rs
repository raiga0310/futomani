//! Pure scalar method calls lowered onto the existing shapes.
//!
//! The eight acceptance pairs live under `tests/fixtures/phase26-wishlist`.
//! Integer `abs`, `min`, `max`, `clamp`, and `signum` lower to `if`
//! shapes over the receiver; `pow` with a small literal exponent
//! expands to multiplications; `is_multiple_of`, `is_positive`, and
//! `is_negative` lower to the remainder and comparison predicates.
//! A method whose argument is another parameter stays an extraction
//! limit, because comparisons between parameters are not read.

use std::{
    fs,
    path::{Path, PathBuf},
};

use futomani::{
    analyzer::{Analysis, analyze_primary},
    contract::DiagnosticStatus::Satisfied,
    frontend::{parse_embedded_tests, parse_implementation, parse_tests},
};

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase26-wishlist")
        .join(case)
        .join(file)
}

fn wishlist(case: &str, file: &str) -> String {
    let path = wishlist_path(case, file);
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {}: {error}", path.display()))
}

fn diagnose(case: &str, function: &str) -> Analysis {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    let mut implementation = parse_implementation(&source, function)
        .unwrap_or_else(|error| panic!("parse {case}: {error}"));
    let mut parsed = parse_tests(&tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("tests {case}: {error}"));
    if let Ok(embedded) = parse_embedded_tests(&source, &implementation.signature) {
        parsed.cases.extend(embedded.cases);
        parsed.skipped.extend(embedded.skipped);
    }
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains {case}: {error}"));
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    )
}

fn assert_fully_satisfied(analysis: &Analysis, case: &str) {
    assert_eq!(analysis.consistency.status, Satisfied, "{case} A1");
    assert_eq!(analysis.anchored_feasibility.status, Satisfied, "{case} A2");
    assert_eq!(
        analysis.implementation_conformance.status, Satisfied,
        "{case} C"
    );
}

#[test]
fn boolean_method_bodies_are_fully_determined() {
    for (case, function) in [
        ("multiple", "is_multiple"),
        ("abs", "is_big"),
        ("tag", "has"),
    ] {
        let analysis = diagnose(case, function);
        assert_fully_satisfied(&analysis, case);
        assert_eq!(
            analysis
                .type_determination
                .as_ref()
                .map(|check| check.status),
            Some(Satisfied),
            "{case} B1"
        );
        assert_eq!(
            analysis
                .coordinate_determination
                .as_ref()
                .map(|check| check.status),
            Some(Satisfied),
            "{case} B2"
        );
    }
}

#[test]
fn valued_method_bodies_are_fully_determined() {
    for (case, function) in [
        ("minmax", "capped"),
        ("clamp", "clamp_age"),
        ("signum", "sign"),
        ("pow", "sq"),
    ] {
        let analysis = diagnose(case, function);
        assert_fully_satisfied(&analysis, case);
        assert_eq!(
            analysis
                .partition_determination
                .as_ref()
                .map(|check| check.status),
            Some(Satisfied),
            "{case} partition"
        );
    }
}

#[test]
fn a_method_on_two_parameters_stays_an_extraction_limit() {
    let implementation = parse_implementation(&wishlist("twoparam", "impl.rs"), "smaller")
        .unwrap_or_else(|error| panic!("parse twoparam: {error}"));
    assert!(
        implementation.body.is_err(),
        "a.min(b) must stay unread: {:?}",
        implementation.body
    );
}

#[test]
fn fixture_directory_is_complete() {
    for case in [
        "multiple", "abs", "minmax", "clamp", "signum", "pow", "tag", "twoparam",
    ] {
        for file in ["impl.rs", "tests.rs"] {
            assert!(
                Path::is_file(&wishlist_path(case, file)),
                "missing fixture {case}/{file}"
            );
        }
    }
}
