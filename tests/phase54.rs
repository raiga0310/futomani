//! Phase 54: state components — several maps, and a custom collection (D71).
//!
//! Each `HashMap` or `BTreeMap` field is its own component. A same-crate
//! struct is a map component when its methods match the map vocabulary by
//! signature: insert a key and a value, get a key, optionally remove a key,
//! optionally report a length. A custom collection is simulated as an
//! abstract map. Get returns the first value inserted for a key. Length is
//! a feature only when the declared `len` is that key count; otherwise the
//! report says why and does not split on it. A type whose methods do not
//! match the vocabulary is still rejected by the shared type parser.
//! A key that is another field is not distinguished, and the checks are
//! Unknown. Equivalence of post-states is left for later.

use std::fs;
use std::path::PathBuf;

use futomani::contract::DiagnosticStatus;
use futomani::state::{
    StateAnalysis, analyze_state, parse_state_implementation, parse_state_traces, render_state_text,
};

fn case(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase54-wishlist")
        .join(name)
}

fn diagnose(name: &str, type_name: &str, method: &str) -> StateAnalysis {
    let dir = case(name);
    let implementation = fs::read_to_string(dir.join("impl.rs")).unwrap();
    let tests = fs::read_to_string(dir.join("tests.rs")).unwrap();
    let (imp, target) =
        parse_state_implementation(&implementation, &tests, Some(type_name), method)
            .unwrap_or_else(|error| panic!("{name}: signature rejected: {error}"));
    let set = parse_state_traces(&tests, &imp, target).unwrap();
    assert!(
        set.skipped.is_empty(),
        "{name}: skipped traces: {:?}",
        set.skipped
    );
    analyze_state(&imp, &imp.methods[target], &set)
}

fn assert_satisfied(name: &str, analysis: &StateAnalysis) {
    let report = render_state_text(analysis);
    for (label, status) in [
        ("A1", analysis.consistency.status),
        ("A2", analysis.anchored_feasibility.status),
        ("partition", analysis.partition_determination.status),
        ("C", analysis.implementation_conformance.status),
    ] {
        assert_eq!(
            status,
            DiagnosticStatus::Satisfied,
            "{name} {label}\n{report}"
        );
    }
}

#[test]
fn two_maps_keep_the_unread_map_out_of_the_cells() {
    let analysis = diagnose("two-maps", "Db", "get_user");
    let report = render_state_text(&analysis);
    assert_eq!(analysis.cells, 2, "{report}");
    assert_eq!(analysis.samples, 4, "{report}");
    assert_eq!(analysis.traces, 1, "{report}");
    assert!(analysis.notes.is_empty(), "{report}");
    assert!(
        analysis.partition_determination.lines.is_empty(),
        "{report}"
    );
    assert_satisfied("two-maps", &analysis);
    assert!(
        !report.contains("scores"),
        "an unread map must not appear in the report:\n{report}"
    );
}

#[test]
fn a_custom_collection_is_an_abstract_map_with_first_get() {
    let analysis = diagnose("custom-collection", "Store", "get");
    let report = render_state_text(&analysis);
    assert_eq!(analysis.cells, 2, "{report}");
    assert_eq!(analysis.samples, 4, "{report}");
    assert_satisfied("custom-collection", &analysis);
    assert_eq!(
        analysis.notes,
        vec![
            "`m` is an abstract map; `MultiMap::len` counts entries of `entries`, not distinct keys, so length is not a feature"
                .to_string(),
        ],
        "{report}"
    );
    assert!(report.contains("Note:"), "{report}");
    assert!(
        report.contains("not distinct keys"),
        "the length mismatch must be stated:\n{report}"
    );
}

#[test]
fn a_struct_outside_the_map_vocabulary_is_not_a_component() {
    let dir = case("custom-not-map");
    let implementation = fs::read_to_string(dir.join("impl.rs")).unwrap();
    let named = parse_state_implementation(&implementation, "", Some("Holder"), "bump")
        .expect_err("Counter is not a map component");
    let message = named.to_string();
    assert!(
        message.contains(
            "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter"
        ),
        "{message}"
    );
    let discovered = parse_state_implementation(&implementation, "", None, "bump")
        .expect_err("discovery should surface Holder's rejection");
    assert_eq!(discovered.to_string(), message);
}

#[test]
fn a_key_taken_from_another_field_is_unknown() {
    let source = "
use std::collections::HashMap;

pub struct Db {
    users: HashMap<i64, String>,
    current: i64,
}

impl Db {
    pub fn new() -> Self {
        Db { users: HashMap::new(), current: 0 }
    }

    pub fn get_current(&self) -> Option<String> {
        self.users.get(&self.current).cloned()
    }
}
";
    let tests = "
#[test]
fn missing() {
    let db = Db::new();
    assert_eq!(db.get_current(), None);
}
";
    let (imp, target) = parse_state_implementation(source, tests, Some("Db"), "get_current")
        .expect("the type is a state type");
    let set = parse_state_traces(tests, &imp, target).unwrap();
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    let analysis = analyze_state(&imp, &imp.methods[target], &set);
    let report = render_state_text(&analysis);
    assert_eq!(analysis.cells, 0, "{report}");
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Unknown,
        "{report}"
    );
    let reason = analysis
        .partition_determination
        .reason
        .as_deref()
        .unwrap_or("");
    assert!(reason.contains("depends on field `current`"), "{report}");
    assert_eq!(analysis.consistency.status, DiagnosticStatus::Unknown);
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Unknown
    );
}
