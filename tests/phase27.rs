//! `Vec` return types, read as sequence values.
//!
//! The six acceptance pairs live under `tests/fixtures/phase27-wishlist`.
//! A `Vec` of integers or Booleans is the slice type in its owned
//! spelling; the body forms are `vec!` literals, a parameter of the
//! same type, and `if` / `match` over those, stored as one sequence
//! shape per cell. Loop and iterator bodies stay extraction limits,
//! but the signature is accepted, so test consistency still runs.
//! Elements of any other type stay unsupported at the signature.

use std::fs;

use futomani::{
    analyzer::{Analysis, analyze_primary},
    contract::DiagnosticStatus::{Satisfied, Unknown, Unsupported},
    frontend::{parse_embedded_tests, parse_implementation, parse_tests},
};

fn wishlist(case: &str, file: &str) -> String {
    let path = format!("tests/fixtures/phase27-wishlist/{case}/{file}");
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {path}: {error}"))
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

#[test]
fn vec_bodies_are_fully_determined() {
    for (case, function) in [
        ("veclit", "pair"),
        ("vecif", "span"),
        ("vecpass", "identity"),
        ("vecbool", "flags"),
    ] {
        let analysis = diagnose(case, function);
        assert_eq!(analysis.consistency.status, Satisfied, "{case} A1");
        assert_eq!(analysis.anchored_feasibility.status, Satisfied, "{case} A2");
        assert_eq!(
            analysis
                .partition_determination
                .as_ref()
                .map(|check| check.status),
            Some(Satisfied),
            "{case} partition"
        );
        assert_eq!(
            analysis.implementation_conformance.status, Satisfied,
            "{case} C"
        );
    }
}

#[test]
fn a_loop_body_stays_a_limit_but_its_tests_are_still_checked() {
    let analysis = diagnose("vecloop", "upto");
    assert_eq!(analysis.consistency.status, Satisfied);
    assert_eq!(analysis.anchored_feasibility.status, Unknown);
    assert_eq!(analysis.implementation_conformance.status, Unsupported);
}

#[test]
fn a_vec_of_strings_stays_unsupported_at_the_signature() {
    let error = match parse_implementation(&wishlist("vecstr", "impl.rs"), "names") {
        Ok(_) => panic!("Vec<String> must stay unsupported"),
        Err(error) => error.to_string(),
    };
    assert!(
        error.contains("Vec element of `return` must be an integer or bool"),
        "{error}"
    );
}

#[test]
fn equality_literals_inside_composite_literals_seed_the_domain() {
    // Regression: the literal collector did not walk tuple, struct,
    // array, or `vec!` elements, so a point predicate inside one
    // failed the within-domain check while the same predicate as a
    // whole body parsed.
    let parsed = parse_implementation("pub fn g(n: i32) -> (bool, i32) { (n == 0, n) }", "g")
        .unwrap_or_else(|error| panic!("parse tuple: {error}"));
    assert!(parsed.body.is_ok(), "{:?}", parsed.body);
}
