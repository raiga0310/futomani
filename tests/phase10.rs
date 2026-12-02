//! Monomorphization of a generic target from its tests.
//!
//! The seven acceptance pairs live under `../.scratch/phase10-wishlist`.
//! A generic diagnosis is compared with the same tests against the
//! concrete signature the tests determine.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use contract_lens::{
    analyzer::{Analysis, Check, analyze_primary},
    anchored::AnchoredEvidence,
    contract::DiagnosticStatus::{Satisfied, Violated},
    frontend::{
        FrontendError, parse_embedded_tests, parse_implementation, parse_instantiated, parse_tests,
    },
};

fn wishlist(name: &str) -> String {
    fs::read_to_string(wishlist_path(name))
        .unwrap_or_else(|error| panic!("read {}: {error}", wishlist_path(name).display()))
}

fn wishlist_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase10-wishlist")
        .join(name)
}

fn diagnose(source: &str, tests: &str, target: &str) -> Analysis {
    let mut instantiated = parse_instantiated(source, tests, target)
        .unwrap_or_else(|error| panic!("parse {target}: {error}"));
    let mut parsed = parse_tests(tests, &instantiated.implementation.signature)
        .unwrap_or_else(|error| panic!("parse tests for {target}: {error}"));
    if let Ok(embedded) = parse_embedded_tests(source, &instantiated.implementation.signature) {
        parsed.cases.extend(embedded.cases);
        parsed.skipped.extend(embedded.skipped);
    }
    instantiated
        .implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains for {target}: {error}"));
    let body = instantiated
        .implementation
        .body
        .as_ref()
        .map_err(ToString::to_string);
    analyze_primary(
        &instantiated.implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    )
}

fn instantiation(source: &str, tests: &str, target: &str) -> (String, String) {
    let parsed = parse_instantiated(source, tests, target)
        .unwrap_or_else(|error| panic!("parse {target}: {error}"));
    let instantiation = parsed
        .instantiation
        .unwrap_or_else(|| panic!("{target} was generic"));
    (
        instantiation.generic_signature,
        instantiation.concrete_signature,
    )
}

fn unsupported(source: &str, tests: &str, target: &str) -> String {
    match parse_instantiated(source, tests, target) {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(_) => panic!("{target} should be unsupported"),
        Err(error) => panic!("{target}: {error}"),
    }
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

fn assert_same_verdict(generic: &Analysis, concrete: &Analysis, name: &str) {
    assert_eq!(
        generic.consistency.status, concrete.consistency.status,
        "{name} A1"
    );
    assert_eq!(
        generic.anchored_feasibility.status, concrete.anchored_feasibility.status,
        "{name} A2"
    );
    assert_eq!(
        generic
            .type_determination
            .as_ref()
            .map(|check| check.status),
        concrete
            .type_determination
            .as_ref()
            .map(|check| check.status),
        "{name} B1"
    );
    let generic_b2 = require(generic.coordinate_determination.as_ref(), name);
    let concrete_b2 = require(concrete.coordinate_determination.as_ref(), name);
    assert_eq!(generic_b2.status, concrete_b2.status, "{name} B2");
    assert_eq!(evidence(generic_b2), evidence(concrete_b2), "{name} B2");
    assert_eq!(
        generic.implementation_conformance.status, concrete.implementation_conformance.status,
        "{name} C"
    );
}

fn assert_settled(result: &Analysis, name: &str) {
    assert!(result.decomposition.complete, "{name}");
    assert_eq!(result.consistency.status, Satisfied, "{name}");
    assert_eq!(result.anchored_feasibility.status, Satisfied, "{name}");
    assert_eq!(
        require(result.type_determination.as_ref(), name).status,
        Satisfied
    );
    assert_eq!(
        require(result.coordinate_determination.as_ref(), name).status,
        Satisfied
    );
    assert!(result.partition_determination.is_none(), "{name}");
    assert_eq!(
        result.implementation_conformance.status, Satisfied,
        "{name}"
    );
}

fn teen(ty: &str) -> String {
    format!("fn is_teen_g(age: {ty}) -> bool {{ age >= 13 && age <= 19 }}")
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

fn assert_cli_signatures(
    impl_name: &str,
    tests_name: &str,
    function: &str,
    generic: &str,
    concrete: &str,
) -> String {
    let text = cli(
        &wishlist_path(impl_name),
        &wishlist_path(tests_name),
        function,
        &["--color", "never"],
    );
    assert!(text.contains(&format!("Signature: {generic}")), "{text}");
    assert!(
        text.contains(&format!("Concrete signature: {concrete}")),
        "{text}"
    );
    text
}

#[test]
fn teen_generic_agrees_with_the_i32_function() {
    let tests = wishlist("teen_generic_tests.rs");
    let generic = diagnose(&wishlist("teen_generic_impl.rs"), &tests, "is_teen_g");
    let concrete = diagnose(&teen("i32"), &tests, "is_teen_g");
    assert_same_verdict(&generic, &concrete, "teen");
    assert_settled(&generic, "teen");
    let (generic_sig, concrete_sig) =
        instantiation(&wishlist("teen_generic_impl.rs"), &tests, "is_teen_g");
    assert_eq!(generic_sig, "fn is_teen_g<T>(age: T) -> bool");
    assert_eq!(concrete_sig, "fn is_teen_g(age: i32) -> bool");
    let text = assert_cli_signatures(
        "teen_generic_impl.rs",
        "teen_generic_tests.rs",
        "is_teen_g",
        "fn is_teen_g<T>(age: T) -> bool",
        "fn is_teen_g(age: i32) -> bool",
    );
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );

    let json = cli(
        &wishlist_path("teen_generic_impl.rs"),
        &wishlist_path("teen_generic_tests.rs"),
        "is_teen_g",
        &["--format", "json", "--color", "never"],
    );
    let report: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert_eq!(
        report["metadata"]["signature"],
        "fn is_teen_g<T>(age: T) -> bool"
    );
    assert_eq!(
        report["metadata"]["concrete_signature"],
        "fn is_teen_g(age: i32) -> bool"
    );
    assert_eq!(report["coordinate_determination"]["status"], "Satisfied");
}

#[test]
fn turbofish_selects_i64() {
    let tests = wishlist("teen_generic_turbofish_tests.rs");
    let generic = diagnose(
        &wishlist("teen_generic_turbofish_impl.rs"),
        &tests,
        "is_teen_g",
    );
    assert_same_verdict(
        &generic,
        &diagnose(&teen("i64"), &tests, "is_teen_g"),
        "turbofish",
    );
    assert_settled(&generic, "turbofish");
    let (generic_sig, concrete_sig) = instantiation(
        &wishlist("teen_generic_turbofish_impl.rs"),
        &tests,
        "is_teen_g",
    );
    assert_eq!(generic_sig, "fn is_teen_g<T>(age: T) -> bool");
    assert_eq!(concrete_sig, "fn is_teen_g(age: i64) -> bool");
    let text = assert_cli_signatures(
        "teen_generic_turbofish_impl.rs",
        "teen_generic_turbofish_tests.rs",
        "is_teen_g",
        "fn is_teen_g<T>(age: T) -> bool",
        "fn is_teen_g(age: i64) -> bool",
    );
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
}

#[test]
fn suffixed_literals_select_u8() {
    let tests = wishlist("teen_generic_suffixed_tests.rs");
    let generic = diagnose(
        &wishlist("teen_generic_suffixed_impl.rs"),
        &tests,
        "is_teen_g",
    );
    assert_same_verdict(&generic, &diagnose(&teen("u8"), &tests, "is_teen_g"), "u8");
    assert_settled(&generic, "u8");
    let (_, concrete_sig) = instantiation(
        &wishlist("teen_generic_suffixed_impl.rs"),
        &tests,
        "is_teen_g",
    );
    assert_eq!(concrete_sig, "fn is_teen_g(age: u8) -> bool");
    let text = assert_cli_signatures(
        "teen_generic_suffixed_impl.rs",
        "teen_generic_suffixed_tests.rs",
        "is_teen_g",
        "fn is_teen_g<T>(age: T) -> bool",
        "fn is_teen_g(age: u8) -> bool",
    );
    assert!(text.contains("B1. Type determination: Satisfied"), "{text}");
}

#[test]
fn mixed_instantiations_are_rejected() {
    let reason = unsupported(
        &wishlist("teen_generic_mixed_impl.rs"),
        &wishlist("teen_generic_mixed_tests.rs"),
        "is_teen_g",
    );
    assert_eq!(
        reason,
        "type parameter `T` has multiple instantiations (i32 and i64)"
    );
    let text = cli(
        &wishlist_path("teen_generic_mixed_impl.rs"),
        &wishlist_path("teen_generic_mixed_tests.rs"),
        "is_teen_g",
        &["--color", "never"],
    );
    assert!(text.contains("Unsupported:"), "{text}");
    assert!(text.contains(&reason), "{text}");
    assert!(!text.contains("Concrete signature:"), "{text}");
}

#[test]
fn unconstrained_parameter_is_not_determined() {
    let reason = unsupported(
        &wishlist("generic_unconstrained_impl.rs"),
        &wishlist("generic_unconstrained_tests.rs"),
        "either",
    );
    assert_eq!(reason, "type parameter `T` is not determined by the tests");
    let text = cli(
        &wishlist_path("generic_unconstrained_impl.rs"),
        &wishlist_path("generic_unconstrained_tests.rs"),
        "either",
        &["--color", "never"],
    );
    assert!(text.contains(&reason), "{text}");
    assert!(text.contains("Unsupported:"), "{text}");
}

#[test]
fn enum_argument_instantiates_the_declared_enum() {
    let tests = wishlist("generic_enum_tests.rs");
    let generic = diagnose(&wishlist("generic_enum_impl.rs"), &tests, "is_top");
    let concrete_source = "\
pub enum Tier { Basic, Pro }
pub fn is_top(tier: Tier) -> bool { tier == Tier::Pro }
";
    assert_same_verdict(
        &generic,
        &diagnose(concrete_source, &tests, "is_top"),
        "tier",
    );
    assert_settled(&generic, "tier");
    let (generic_sig, concrete_sig) =
        instantiation(&wishlist("generic_enum_impl.rs"), &tests, "is_top");
    assert_eq!(generic_sig, "fn is_top<T>(tier: T) -> bool");
    assert_eq!(concrete_sig, "fn is_top(tier: Tier) -> bool");
    let text = assert_cli_signatures(
        "generic_enum_impl.rs",
        "generic_enum_tests.rs",
        "is_top",
        "fn is_top<T>(tier: T) -> bool",
        "fn is_top(tier: Tier) -> bool",
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
}

#[test]
fn missing_boundaries_match_the_concrete_i32_gap() {
    let tests = wishlist("teen_generic_missing_tests.rs");
    let generic = diagnose(
        &wishlist("teen_generic_missing_impl.rs"),
        &tests,
        "is_teen_g",
    );
    let concrete = diagnose(&teen("i32"), &tests, "is_teen_g");
    assert_same_verdict(&generic, &concrete, "missing");
    let coordinate = require(generic.coordinate_determination.as_ref(), "B2");
    assert_eq!(coordinate.status, Violated);
    // Tests sit at 10, 15, and 25, so the slack is the open span up to
    // each cut, the same span the concrete i32 function reports.
    let lines = evidence(coordinate);
    assert!(lines.contains("Boundary at 13"), "{lines}");
    assert!(lines.contains("{11, 12, 13, 14}"), "{lines}");
    assert!(lines.contains("Boundary at 20"), "{lines}");
    assert!(lines.contains("9 undetermined points"), "{lines}");
    assert_eq!(generic.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(generic.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    let text = assert_cli_signatures(
        "teen_generic_missing_impl.rs",
        "teen_generic_missing_tests.rs",
        "is_teen_g",
        "fn is_teen_g<T>(age: T) -> bool",
        "fn is_teen_g(age: i32) -> bool",
    );
    assert!(
        text.contains("B2. Coordinate determination: Violated"),
        "{text}"
    );
    assert!(text.contains("{11, 12, 13, 14}"), "{text}");
    assert!(text.contains("9 undetermined points"), "{text}");
}

#[test]
fn non_generic_reports_omit_the_concrete_signature() {
    let source = include_str!("../examples/xor/implementation.rs");
    let tests = include_str!("../examples/xor/tests.rs");
    let plain = parse_implementation(source, "xor").unwrap();
    let via = parse_instantiated(source, tests, "xor").unwrap();
    assert!(via.instantiation.is_none());
    assert_eq!(
        via.implementation.signature.rust_source(),
        plain.signature.rust_source()
    );
    assert!(via.implementation.body.is_ok());

    let implementation =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/xor/implementation.rs");
    let tests_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/xor/tests.rs");
    let text = cli(&implementation, &tests_path, "xor", &["--color", "never"]);
    assert!(!text.contains("Concrete signature:"), "{text}");
    let json = cli(
        &implementation,
        &tests_path,
        "xor",
        &["--format", "json", "--color", "never"],
    );
    let report: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert!(report["metadata"].get("concrete_signature").is_none());
    assert!(
        report["metadata"]["signature"]
            .as_str()
            .unwrap()
            .contains("fn xor")
    );
}

#[test]
fn annotation_bound_and_wide_literal_choose_the_integer() {
    let annotated = instantiation(
        "fn f<T>(n: T) -> bool { n > 0 }",
        "#[test] fn t() { let n: i64 = 1; assert!(f(n)); }",
        "f",
    );
    assert_eq!(annotated.1, "fn f(n: i64) -> bool");

    let bounded = instantiation(
        "fn f<T: Ord>(n: T) -> bool { n > 0 }",
        "#[test] fn t() { assert!(f(1)); }",
        "f",
    );
    assert_eq!(bounded.0, "fn f<T: Ord>(n: T) -> bool");
    assert_eq!(bounded.1, "fn f(n: i32) -> bool");

    let widened = instantiation(
        "fn f<T>(n: T) -> bool { n > 0 }",
        "#[test] fn t() { assert!(f(1)); assert!(f(2147483648)); }",
        "f",
    );
    assert_eq!(widened.1, "fn f(n: i64) -> bool");
}

#[test]
fn lifetime_const_and_lifetime_where_stay_unsupported() {
    let lifetime = unsupported("fn f<'a>(s: &'a str) -> bool { true }", "fn t() {}", "f");
    assert!(
        lifetime.contains("lifetime parameters are unsupported"),
        "{lifetime}"
    );

    let const_generic = unsupported(
        "fn f<const N: usize>(x: bool) -> bool { x }",
        "fn t() {}",
        "f",
    );
    assert!(
        const_generic.contains("const generics are unsupported"),
        "{const_generic}"
    );

    let where_lifetime = unsupported(
        "fn f<T>(n: T) -> bool where T: 'static { true }",
        "#[test] fn t() { assert!(f(1)); }",
        "f",
    );
    assert!(
        where_lifetime.contains("where clauses that mention lifetimes are unsupported"),
        "{where_lifetime}"
    );
}

#[test]
fn a_where_clause_without_a_lifetime_is_skipped() {
    let source = "fn f(x: bool) -> bool where bool: Copy { x }";
    let tests = "#[test] fn t() { assert!(f(true)); }";
    let parsed = parse_instantiated(source, tests, "f").unwrap();
    assert!(parsed.instantiation.is_none());
    assert_eq!(
        parsed.implementation.signature.rust_source(),
        "fn f(x: bool) -> bool"
    );
    assert!(parsed.implementation.body.is_ok());
    assert!(matches!(
        parse_implementation(source, "f"),
        Err(FrontendError::Unsupported(_))
    ));
}
