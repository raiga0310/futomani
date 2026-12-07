//! Phase 40 acceptance tests: string keys and values, and scalar fields (D55).

use std::fs;
use std::path::PathBuf;

use futomani::contract::DiagnosticStatus;
use futomani::state::{
    StateAnalysis, analyze_state, parse_state_implementation, parse_state_traces, render_state_text,
};

fn case(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase40-wishlist")
        .join(name)
}

fn diagnose(name: &str, method: &str) -> StateAnalysis {
    let dir = case(name);
    let implementation = fs::read_to_string(dir.join("impl.rs")).unwrap();
    let tests = fs::read_to_string(dir.join("tests.rs")).unwrap();
    let (imp, target) = parse_state_implementation(&implementation, &tests, Some("Db"), method)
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
    assert_eq!(
        analysis.consistency.status,
        DiagnosticStatus::Satisfied,
        "{name}\n{report}"
    );
    assert_eq!(
        analysis.anchored_feasibility.status,
        DiagnosticStatus::Satisfied,
        "{name}\n{report}"
    );
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Satisfied,
        "{name}\n{report}"
    );
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied,
        "{name}\n{report}"
    );
}

#[test]
fn string_keys_decompose_like_integer_keys() {
    let analysis = diagnose("stringkey-full", "insert");
    assert_eq!(analysis.cells, 3);
    assert_satisfied("stringkey-full", &analysis);
}

#[test]
fn string_values_refine_presence_by_equality() {
    let analysis = diagnose("string-value", "insert");
    assert_eq!(analysis.cells, 3);
    assert_satisfied("string-value", &analysis);
}

#[test]
fn a_scalar_guard_splits_only_the_branch_that_uses_the_key() {
    let analysis = diagnose("field-gate-full", "insert");
    assert_eq!(analysis.cells, 4, "{}", render_state_text(&analysis));
    assert_satisfied("field-gate-full", &analysis);
}

#[test]
fn an_unwitnessed_scalar_cell_is_proposed() {
    let analysis = diagnose("field-gate-partial", "insert");
    assert_eq!(analysis.cells, 4, "{}", render_state_text(&analysis));
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Violated,
        "{}",
        render_state_text(&analysis)
    );
    assert_eq!(analysis.consistency.status, DiagnosticStatus::Satisfied);
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied
    );
    let lines = analysis.partition_determination.lines.join("\n");
    assert!(lines.contains("unwitnessed cell: capacity == 0"), "{lines}");
    assert!(
        lines.contains("with_capacity(0)"),
        "the proposal should name the constructor: {lines}"
    );
}

#[test]
fn two_map_fields_are_separate_components() {
    // Phase 54 (D71) admits every map field. `insert` reads only `a`, so
    // `b` does not multiply the cells. The one sample still witnesses
    // only the absent cell, the same three cells as a single map.
    let analysis = diagnose("two-maps-out", "insert");
    let report = render_state_text(&analysis);
    assert_eq!(analysis.cells, 3, "{report}");
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Violated,
        "{report}"
    );
    let lines = analysis.partition_determination.lines.join("\n");
    assert!(
        lines.contains("unwitnessed cell: key present, storing the value argument"),
        "{lines}"
    );
    assert!(
        lines.contains("unwitnessed cell: key present, storing a different value"),
        "{lines}"
    );
    assert!(!report.contains("2 map fields"), "{report}");
}

#[test]
fn an_unread_scalar_does_not_split_cells() {
    let analysis = diagnose("extra-field-inert", "insert");
    assert_eq!(analysis.cells, 3, "{}", render_state_text(&analysis));
    assert_satisfied("extra-field-inert", &analysis);
}

#[test]
fn a_btree_map_with_string_keys_is_still_in_scope() {
    let source = "
use std::collections::BTreeMap;

pub struct Db {
    map: BTreeMap<String, i64>,
}

impl Db {
    pub fn new() -> Self {
        Db { map: BTreeMap::new() }
    }

    pub fn insert(&mut self, key: String, value: i64) -> Option<i64> {
        self.map.insert(key, value)
    }
}
";
    let tests = "
#[test]
fn absent() {
    let mut db = Db::new();
    assert_eq!(db.insert(\"a\".to_string(), 1), None);
}
#[test]
fn same() {
    let mut db = Db::new();
    db.insert(\"a\".to_string(), 1);
    assert_eq!(db.insert(\"a\".to_string(), 1), Some(1));
}
#[test]
fn different() {
    let mut db = Db::new();
    db.insert(\"a\".to_string(), 1);
    assert_eq!(db.insert(\"a\".to_string(), 2), Some(1));
}
";
    let (imp, target) = parse_state_implementation(source, tests, Some("Db"), "insert").unwrap();
    let set = parse_state_traces(tests, &imp, target).unwrap();
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    let analysis = analyze_state(&imp, &imp.methods[target], &set);
    assert_eq!(analysis.cells, 3);
    assert_satisfied("btree", &analysis);
}

#[test]
fn a_scalar_assignment_is_simulated() {
    // `seal` writes `capacity = 0` after an insert. The next insert of the
    // same key returns `None` only if that write is part of the store.
    let source = "
use std::collections::HashMap;

pub struct Db {
    map: HashMap<i64, i64>,
    capacity: usize,
}

impl Db {
    pub fn new() -> Self {
        Db { map: HashMap::new(), capacity: 1 }
    }

    pub fn seal(&mut self) {
        self.capacity = 0;
    }

    pub fn insert(&mut self, key: i64, value: i64) -> Option<i64> {
        if self.capacity == 0 {
            None
        } else {
            self.map.insert(key, value)
        }
    }

    pub fn get(&self, key: i64) -> Option<i64> {
        self.map.get(&key).copied()
    }
}
";
    let tests = "
#[test]
fn sealed_insert_keeps_the_old_value() {
    let mut db = Db::new();
    assert_eq!(db.insert(1, 10), None);
    db.seal();
    assert_eq!(db.insert(1, 20), None);
    assert_eq!(db.get(1), Some(10));
}
";
    let (imp, target) = parse_state_implementation(source, tests, Some("Db"), "insert").unwrap();
    let set = parse_state_traces(tests, &imp, target).unwrap();
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    let analysis = analyze_state(&imp, &imp.methods[target], &set);
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied,
        "{}",
        render_state_text(&analysis)
    );
    assert!(
        !analysis
            .partition_determination
            .lines
            .iter()
            .any(|line| line == "unwitnessed cell: capacity == 0"),
        "{}",
        render_state_text(&analysis)
    );
}

#[test]
fn integer_add_assign_is_simulated() {
    let source = "
use std::collections::HashMap;

pub struct Db {
    map: HashMap<i64, i64>,
    capacity: usize,
}

impl Db {
    pub fn new() -> Self {
        Db { map: HashMap::new(), capacity: 0 }
    }

    pub fn grow(&mut self) {
        self.capacity += 1;
    }

    pub fn insert(&mut self, key: i64, value: i64) -> Option<i64> {
        if self.capacity == 0 {
            None
        } else {
            self.map.insert(key, value)
        }
    }
}
";
    let tests = "
#[test]
fn grow_then_replace() {
    let mut db = Db::new();
    assert_eq!(db.insert(1, 10), None);
    db.grow();
    assert_eq!(db.insert(1, 10), None);
    assert_eq!(db.insert(1, 20), Some(10));
}
";
    let (imp, target) = parse_state_implementation(source, tests, Some("Db"), "insert").unwrap();
    let set = parse_state_traces(tests, &imp, target).unwrap();
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    let analysis = analyze_state(&imp, &imp.methods[target], &set);
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied,
        "{}",
        render_state_text(&analysis)
    );
}

#[test]
fn an_undeclared_len_is_the_map_length() {
    // extra-field-inert calls `len` without declaring it. The observation
    // is the map's length, and a mismatch is reported rather than ignored.
    let source = "
use std::collections::HashMap;

pub struct Db {
    map: HashMap<i64, i64>,
    capacity: usize,
}

impl Db {
    pub fn new() -> Self {
        Db { map: HashMap::new(), capacity: 16 }
    }

    pub fn insert(&mut self, key: i64, value: i64) -> Option<i64> {
        self.map.insert(key, value)
    }
}
";
    let tests = "
#[test]
fn wrong_len() {
    let mut db = Db::new();
    assert_eq!(db.insert(1, 10), None);
    assert_eq!(db.len(), 2);
}
";
    let (imp, target) = parse_state_implementation(source, tests, Some("Db"), "insert").unwrap();
    let set = parse_state_traces(tests, &imp, target).unwrap();
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    let analysis = analyze_state(&imp, &imp.methods[target], &set);
    assert_eq!(
        analysis.anchored_feasibility.status,
        DiagnosticStatus::Violated,
        "{}",
        render_state_text(&analysis)
    );
    let lines = analysis.anchored_feasibility.lines.join("\n");
    assert!(lines.contains("len()"), "{lines}");
}

#[test]
fn an_assignment_from_a_map_observation_is_rejected() {
    let source = "
use std::collections::HashMap;

pub struct Db {
    map: HashMap<i64, i64>,
    capacity: usize,
}

impl Db {
    pub fn new() -> Self {
        Db { map: HashMap::new(), capacity: 0 }
    }

    pub fn sync(&mut self) {
        self.capacity = self.map.len();
    }
}
";
    let error = parse_state_implementation(source, "", Some("Db"), "sync")
        .expect_err("a map observation is not a tracked scalar assignment");
    let message = error.to_string();
    assert!(
        message.contains("assigning `capacity`"),
        "the reason should name the untracked assignment: {message}"
    );
}
