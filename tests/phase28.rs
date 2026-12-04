//! Phase 28 acceptance tests: state diagnosis for an in-memory store (D45–D48).

use std::fs;
use std::path::PathBuf;

use futomani::contract::DiagnosticStatus;
use futomani::state::{
    StateAnalysis, analyze_state, parse_state_implementation, parse_state_traces,
};

fn case(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase28-wishlist")
        .join(name)
}

fn diagnose(name: &str, method: &str) -> StateAnalysis {
    let dir = case(name);
    let implementation = fs::read_to_string(dir.join("impl.rs")).unwrap();
    let tests = fs::read_to_string(dir.join("tests.rs")).unwrap();
    let (imp, target) = parse_state_implementation(&implementation, Some("Db"), method)
        .unwrap_or_else(|error| panic!("{name}: signature rejected: {error}"));
    let set = parse_state_traces(&tests, &imp, target).unwrap();
    analyze_state(&imp, &imp.methods[target], &set)
}

#[test]
fn insert_full_is_satisfied() {
    let analysis = diagnose("kv-insert-full", "insert");
    assert_eq!(analysis.cells, 3);
    assert_eq!(analysis.consistency.status, DiagnosticStatus::Satisfied);
    assert_eq!(
        analysis.anchored_feasibility.status,
        DiagnosticStatus::Satisfied
    );
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Satisfied
    );
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied
    );
}

#[test]
fn insert_partial_misses_the_present_cells() {
    let analysis = diagnose("kv-insert-partial", "insert");
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Violated
    );
    assert_eq!(analysis.consistency.status, DiagnosticStatus::Satisfied);
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied
    );
}

#[test]
fn get_and_remove_full_are_satisfied() {
    for (name, method) in [("kv-get-full", "get"), ("kv-remove-full", "remove")] {
        let analysis = diagnose(name, method);
        assert_eq!(analysis.cells, 2, "{name}");
        assert_eq!(
            analysis.partition_determination.status,
            DiagnosticStatus::Satisfied,
            "{name}"
        );
        assert_eq!(
            analysis.implementation_conformance.status,
            DiagnosticStatus::Satisfied,
            "{name}"
        );
    }
}

#[test]
fn put_if_absent_cells_split_on_presence_only() {
    let full = diagnose("kv-putifabsent-full", "put_if_absent");
    assert_eq!(full.cells, 2);
    assert_eq!(
        full.partition_determination.status,
        DiagnosticStatus::Satisfied
    );
    let partial = diagnose("kv-putifabsent-partial", "put_if_absent");
    assert_eq!(
        partial.partition_determination.status,
        DiagnosticStatus::Violated
    );
}

#[test]
fn contradicting_samples_violate_consistency() {
    let analysis = diagnose("kv-contradict", "insert");
    assert_eq!(analysis.consistency.status, DiagnosticStatus::Violated);
}

#[test]
fn a_setup_lie_violates_anchored_feasibility() {
    let analysis = diagnose("kv-setup-lie", "get");
    assert_eq!(
        analysis.anchored_feasibility.status,
        DiagnosticStatus::Violated
    );
}

#[test]
fn wrong_assertions_violate_conformance() {
    let analysis = diagnose("kv-wrong-return", "insert");
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Violated
    );
    assert_eq!(analysis.consistency.status, DiagnosticStatus::Satisfied);
}

#[test]
fn out_of_scope_types_are_rejected_with_a_reason() {
    for (name, needle) in [
        ("kv-twofields", "exactly one field"),
        ("kv-stringkey", "integer types"),
    ] {
        let dir = case(name);
        let implementation = fs::read_to_string(dir.join("impl.rs")).unwrap();
        let error = parse_state_implementation(&implementation, Some("Db"), "insert")
            .err()
            .unwrap_or_else(|| panic!("{name}: signature unexpectedly accepted"));
        assert!(
            error.to_string().contains(needle),
            "{name}: {error} should mention {needle}"
        );
    }
}

#[test]
fn the_type_is_discovered_when_not_named() {
    let dir = case("kv-insert-full");
    let implementation = fs::read_to_string(dir.join("impl.rs")).unwrap();
    let tests = fs::read_to_string(dir.join("tests.rs")).unwrap();
    let (imp, target) = parse_state_implementation(&implementation, None, "insert")
        .expect("the type should be discovered");
    assert_eq!(imp.type_name, "Db");
    let set = parse_state_traces(&tests, &imp, target).unwrap();
    let analysis = analyze_state(&imp, &imp.methods[target], &set);
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Satisfied
    );
}

#[test]
fn an_ambiguous_method_asks_for_a_type() {
    let source = "
use std::collections::HashMap;

pub struct A { map: HashMap<i64, i64> }
impl A {
    pub fn new() -> Self { A { map: HashMap::new() } }
    pub fn insert(&mut self, key: i64, value: i64) -> Option<i64> { self.map.insert(key, value) }
}

pub struct B { map: HashMap<i64, i64> }
impl B {
    pub fn new() -> Self { B { map: HashMap::new() } }
    pub fn insert(&mut self, key: i64, value: i64) -> Option<i64> { self.map.insert(key, value) }
}
";
    let error = parse_state_implementation(source, None, "insert")
        .err()
        .expect("discovery should be ambiguous");
    assert!(
        error.to_string().contains("--type"),
        "the error should point at --type: {error}"
    );
    let (imp, _) = parse_state_implementation(source, Some("B"), "insert").unwrap();
    assert_eq!(imp.type_name, "B");
}
