//! Phase 57: generic and lifetime-parameterized impls are discovered
//! and instantiated from the tests (D74).
//!
//! `Store<K>` is a state type once the tests pin `K = i64`; the binding
//! in the tests carries the annotation `Store<i64>`, which the trace
//! reader unwraps to the constructor call. `Counter<'a>` is a state
//! type whose only lifetime borrows, so it is erased. `Echo<T>` is
//! discovered as an `&self` method, but no test determines `T`, so the
//! method route refuses it with that reason.

use std::fs;
use std::path::PathBuf;

use futomani::contract::DiagnosticStatus;
use futomani::frontend::{method_types, parse_instantiated_method};
use futomani::state::{
    StateAnalysis, TraceSet, analyze_state, parse_state_implementation, parse_state_traces,
    render_state_text,
};

fn case(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase57-wishlist")
        .join(name)
}

fn load(name: &str) -> (String, String) {
    let dir = case(name);
    let implementation = fs::read_to_string(dir.join("impl.rs")).expect("read impl");
    let tests = fs::read_to_string(dir.join("tests.rs")).expect("read tests");
    (implementation, tests)
}

fn diagnose(name: &str, type_name: &str, method: &str) -> (StateAnalysis, TraceSet) {
    let (implementation, tests) = load(name);
    let (imp, target) =
        parse_state_implementation(&implementation, &tests, Some(type_name), method)
            .unwrap_or_else(|error| panic!("{type_name}::{method} rejected: {error}"));
    let set = parse_state_traces(&tests, &imp, target).expect("traces");
    let analysis = analyze_state(&imp, &imp.methods[target], &set);
    (analysis, set)
}

fn assert_satisfied(label: &str, analysis: &StateAnalysis) {
    let report = render_state_text(analysis);
    for (check, status) in [
        ("A1", analysis.consistency.status),
        ("A2", analysis.anchored_feasibility.status),
        ("Partition", analysis.partition_determination.status),
        ("C", analysis.implementation_conformance.status),
    ] {
        assert_eq!(
            status,
            DiagnosticStatus::Satisfied,
            "{label} {check}\n{report}"
        );
    }
}

#[test]
fn generic_map_state_type_is_instantiated_from_the_tests() {
    let (analysis, set) = diagnose("generic-map", "Store", "get");
    assert_eq!(analysis.cells, 2);
    assert_eq!(set.traces, 1);
    assert_satisfied("Store::get", &analysis);
}

#[test]
fn lifetime_impl_state_type_is_erased() {
    let (analysis, set) = diagnose("lifetime-impl", "Counter", "incr");
    assert_eq!(analysis.cells, 1);
    assert_eq!(set.traces, 1);
    assert_satisfied("Counter::incr", &analysis);
}

#[test]
fn undetermined_impl_type_parameter_is_refused_with_the_reason() {
    let (implementation, tests) = load("generic-undetermined");
    assert_eq!(method_types(&implementation, "has"), ["Echo"]);
    let error = parse_instantiated_method(&implementation, &tests, "has", None)
        .expect_err("an undetermined type parameter must be refused");
    assert!(
        error
            .to_string()
            .contains("type parameter `T` is not determined by the tests"),
        "{error}"
    );
}
