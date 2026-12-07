//! Phase 56: a scalar return is judged as a shape of the pre-state (D73).
//!
//! `Counter::incr` returns `count` after adding one. The three asserts in
//! one trace name 1, 2, and 3. Those agree with the shape, so A1 is
//! Satisfied. `Gate::bump` returns `count >= 10` after the increment, so
//! the pre-state cut is `count >= 9`. Three `false` asserts leave that
//! cell unwitnessed. `Acc::add` returns `total` after adding the argument.
//!
//! `Named::renames` returns the field itself. Phase 46 records that one
//! trace asserts both 0 and 1; under this rule both match the pre-state,
//! so A1 is Satisfied. That is a spec change: the Phase 46 test does not
//! pin the A1 status.
//!
//! A vocabulary-complete type with a constructor keeps an unreadable
//! `&mut self` body on the state route. The report names the `let`
//! binding. A type with no constructor keeps the receiver boundary.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use futomani::contract::DiagnosticStatus;
use futomani::state::{
    StateAnalysis, TraceSet, analyze_state, parse_state_implementation, parse_state_traces,
    render_state_text,
};

fn case(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase56-wishlist")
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
    diagnose_sources(&implementation, &tests, type_name, method)
}

fn diagnose_sources(
    implementation: &str,
    tests: &str,
    type_name: &str,
    method: &str,
) -> (StateAnalysis, TraceSet) {
    let (imp, target) = parse_state_implementation(implementation, tests, Some(type_name), method)
        .unwrap_or_else(|error| panic!("{type_name}::{method} rejected: {error}"));
    let set = parse_state_traces(tests, &imp, target).expect("traces");
    let analysis = analyze_state(&imp, &imp.methods[target], &set);
    (analysis, set)
}

fn assert_satisfied(label: &str, analysis: &StateAnalysis) {
    let report = render_state_text(analysis);
    assert_eq!(
        analysis.consistency.status,
        DiagnosticStatus::Satisfied,
        "{label}\n{report}"
    );
    assert_eq!(
        analysis.anchored_feasibility.status,
        DiagnosticStatus::Satisfied,
        "{label}\n{report}"
    );
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Satisfied,
        "{label}\n{report}"
    );
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied,
        "{label}\n{report}"
    );
}

fn run_cli(implementation: &PathBuf, tests: &PathBuf, function: &str, extra: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--tests")
        .arg(tests)
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .args(extra)
        .output()
        .expect("run futomani");
    let stdout = String::from_utf8(output.stdout).unwrap_or_default();
    let stderr = String::from_utf8(output.stderr).unwrap_or_default();
    assert!(
        output.status.success(),
        "futomani failed\n{stderr}\n{stdout}"
    );
    stdout
}

const UNREADABLE_IMPL: &str = r"
pub struct Counter {
    count: i32,
}

impl Counter {
    pub fn new() -> Self {
        Counter { count: 0 }
    }

    pub fn broken(&mut self) -> i32 {
        let n = self.count;
        n
    }
}
";

const UNREADABLE_TESTS: &str = r"
#[test]
fn broken_cases() {
    let mut c = Counter::new();
    assert_eq!(c.broken(), 0);
}
";

const LET_REASON: &str = "a let binding in a state method body must bind a map observation";

#[test]
fn counter_incr_matches_the_field_shape() {
    let (analysis, set) = diagnose("counter-incr", "Counter", "incr");
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.target, "Counter::incr");
    assert_eq!(analysis.cells, 1);
    assert_eq!(analysis.samples, 3);
    assert_eq!(analysis.traces, 1);
    assert!(analysis.notes.is_empty(), "{:?}", analysis.notes);
    assert_satisfied("counter-incr", &analysis);
    let report = render_state_text(&analysis);
    assert!(
        !report.contains("different returns"),
        "raw return inequality must not be A1 when each sample matches count + 1:\n{report}"
    );
    assert!(
        report.contains("Decomposition: 1 cells (state features), 3 samples from 1 traces"),
        "{report}"
    );

    let stdout = run_cli(
        &case("counter-incr").join("impl.rs"),
        &case("counter-incr").join("tests.rs"),
        "incr",
        &[],
    );
    assert!(
        stdout.contains("Target: Counter::incr (method)"),
        "{stdout}"
    );
    assert!(
        stdout.contains("A1. Test Consistency: Satisfied"),
        "{stdout}"
    );
    assert!(
        !stdout.contains("&mut self` methods are outside this diagnosis"),
        "{stdout}"
    );
}

#[test]
fn gate_bump_leaves_the_shifted_threshold_unwitnessed() {
    let (analysis, set) = diagnose("gate-bump-unwitnessed", "Gate", "bump");
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.target, "Gate::bump");
    assert_eq!(analysis.cells, 2);
    assert_eq!(analysis.samples, 3);
    assert_eq!(analysis.traces, 1);
    assert_eq!(
        analysis.consistency.status,
        DiagnosticStatus::Satisfied,
        "{}",
        render_state_text(&analysis)
    );
    assert_eq!(
        analysis.anchored_feasibility.status,
        DiagnosticStatus::Satisfied,
        "{}",
        render_state_text(&analysis)
    );
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Violated,
        "{}",
        render_state_text(&analysis)
    );
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied,
        "{}",
        render_state_text(&analysis)
    );
    let lines = analysis.partition_determination.lines.join("\n");
    assert!(lines.contains("unwitnessed cell: count >= 9"), "{lines}");
    assert!(!lines.contains("unwitnessed cell: count < 9"), "{lines}");
    assert!(
        lines.contains("proposal: construct `Gate::new()`, then call `bump()` × 9 so that count >= 9; then call bump(..) and observe its return value and the fields of Gate afterwards"),
        "{lines}"
    );
}

#[test]
fn accumulator_matches_total_plus_the_argument() {
    let (analysis, set) = diagnose("accumulator", "Acc", "add");
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.target, "Acc::add");
    assert_eq!(analysis.cells, 1);
    assert_eq!(analysis.samples, 3);
    assert_eq!(analysis.traces, 2);
    assert!(analysis.notes.is_empty(), "{:?}", analysis.notes);
    assert_satisfied("accumulator", &analysis);
    let report = render_state_text(&analysis);
    assert!(
        report.contains("Decomposition: 1 cells (state features), 3 samples from 2 traces"),
        "{report}"
    );

    // Same argument, different pre-states. The raw returns differ, and
    // both equal the pre-state total plus that argument.
    let (implementation, _) = load("accumulator");
    let repeated = r"
        #[test]
        fn twice() {
            let mut a = Acc::new();
            assert_eq!(a.add(1), 1);
            assert_eq!(a.add(1), 2);
        }
    ";
    let (again, again_set) = diagnose_sources(&implementation, repeated, "Acc", "add");
    assert!(again_set.skipped.is_empty(), "{:?}", again_set.skipped);
    assert_eq!(again.cells, 1);
    assert_eq!(again.samples, 2);
    assert_eq!(again.traces, 1);
    assert_satisfied("add(1) twice", &again);
    let again_report = render_state_text(&again);
    assert!(
        !again_report.contains("different returns"),
        "{again_report}"
    );
}

#[test]
fn renames_matches_the_field_it_returns() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase45-wishlist/string-field-state");
    let implementation = fs::read_to_string(dir.join("impl.rs")).expect("read impl");
    let tests = fs::read_to_string(dir.join("tests.rs")).expect("read tests");
    let (analysis, set) = diagnose_sources(&implementation, &tests, "Named", "renames");
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.cells, 1);
    assert_eq!(analysis.samples, 3);
    assert_eq!(analysis.traces, 1);
    assert_satisfied("Named::renames", &analysis);
    let report = render_state_text(&analysis);
    assert!(
        !report.contains("different returns"),
        "0 and 1 both equal the pre-state count:\n{report}"
    );
}

#[test]
fn a_post_observation_matches_the_observers_shape() {
    let implementation = r"
        pub struct Counter {
            count: i32,
        }
        impl Counter {
            pub fn new() -> Self { Counter { count: 0 } }
            pub fn incr(&mut self) -> i32 { self.count += 1; self.count }
            pub fn current(&self) -> i32 { self.count }
        }
    ";
    let tests = r"
        #[test]
        fn watched() {
            let mut c = Counter::new();
            assert_eq!(c.incr(), 1);
            assert_eq!(c.current(), 1);
            assert_eq!(c.incr(), 2);
            assert_eq!(c.current(), 2);
        }
    ";
    let (analysis, set) = diagnose_sources(implementation, tests, "Counter", "incr");
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.samples, 2);
    assert_eq!(set.samples[0].post.len(), 1);
    assert_eq!(set.samples[1].post.len(), 1);
    assert_satisfied("post current()", &analysis);
    let report = render_state_text(&analysis);
    assert!(!report.contains("different post-observations"), "{report}");
}

#[test]
fn an_unreadable_let_stays_on_the_state_route() {
    let dir = std::env::temp_dir().join(format!(
        "futomani-phase56-unreadable-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).expect("create src");
    fs::create_dir_all(dir.join("tests")).expect("create tests");
    let implementation = dir.join("impl.rs");
    let tests = dir.join("tests.rs");
    fs::write(&implementation, UNREADABLE_IMPL).expect("write impl");
    fs::write(&tests, UNREADABLE_TESTS).expect("write tests");

    let untyped = run_cli(&implementation, &tests, "broken", &[]);
    assert!(untyped.contains("Target: broken"), "{untyped}");
    assert!(untyped.contains("Signature: unavailable"), "{untyped}");
    assert!(untyped.contains(LET_REASON), "{untyped}");
    assert!(
        !untyped.contains("`&mut self` methods are outside this diagnosis"),
        "{untyped}"
    );

    let typed = run_cli(&implementation, &tests, "broken", &["--type", "Counter"]);
    assert!(typed.contains("Target: Counter::broken"), "{typed}");
    assert!(typed.contains(LET_REASON), "{typed}");
    assert!(
        !typed.contains("`&mut self` methods are outside this diagnosis"),
        "{typed}"
    );

    fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"phase56-unreadable\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .expect("write manifest");
    fs::write(dir.join("src/lib.rs"), UNREADABLE_IMPL).expect("write lib");
    fs::write(dir.join("tests/api.rs"), UNREADABLE_TESTS).expect("write api");
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .args(["--function", "broken", "--color", "never"])
        .arg("--manifest-path")
        .arg(dir.join("Cargo.toml"))
        .output()
        .expect("project run");
    let stdout = String::from_utf8(output.stdout).unwrap_or_default();
    let stderr = String::from_utf8(output.stderr).unwrap_or_default();
    assert!(output.status.success(), "{stderr}\n{stdout}");
    assert!(stdout.contains("Target: broken"), "{stderr}\n{stdout}");
    assert!(stdout.contains(LET_REASON), "{stderr}\n{stdout}");
    assert!(
        !stdout.contains("`&mut self` methods are outside this diagnosis"),
        "{stderr}\n{stdout}"
    );

    let typed_project = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .args([
            "--function",
            "broken",
            "--type",
            "Counter",
            "--color",
            "never",
        ])
        .arg("--manifest-path")
        .arg(dir.join("Cargo.toml"))
        .output()
        .expect("typed project run");
    let typed_stdout = String::from_utf8(typed_project.stdout).unwrap_or_default();
    let typed_stderr = String::from_utf8(typed_project.stderr).unwrap_or_default();
    assert!(
        typed_project.status.success(),
        "{typed_stderr}\n{typed_stdout}"
    );
    assert!(
        typed_stdout.contains("Target: Counter::broken"),
        "{typed_stderr}\n{typed_stdout}"
    );
    assert!(
        typed_stdout.contains(LET_REASON),
        "{typed_stderr}\n{typed_stdout}"
    );
    assert!(
        !typed_stdout.contains("`&mut self` methods are outside this diagnosis"),
        "{typed_stderr}\n{typed_stdout}"
    );
    let _ = fs::remove_dir_all(&dir);
}
