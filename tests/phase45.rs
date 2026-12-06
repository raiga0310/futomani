//! Phase 45: a struct with no map is a state type when it has scalar fields (D61).
//!
//! Map-bearing types keep the Phase 40 cells. A loop in a trace is still
//! not read: `counter` therefore leaves the high cell unwitnessed, and the
//! same threshold written as straight-line calls witnesses both cells.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use futomani::contract::DiagnosticStatus;
use futomani::frontend::receiver_out_of_scope;
use futomani::ir::Value;
use futomani::state::{
    StateAnalysis, TraceSet, analyze_state, parse_state_implementation, parse_state_traces,
    render_state_text,
};

fn case(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase45-wishlist")
        .join(name)
}

fn load(name: &str) -> (String, String) {
    let dir = case(name);
    let implementation = fs::read_to_string(dir.join("impl.rs")).unwrap();
    let tests = fs::read_to_string(dir.join("tests.rs")).unwrap();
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
    let (imp, target) = parse_state_implementation(implementation, Some(type_name), method)
        .unwrap_or_else(|error| panic!("{type_name}::{method} rejected: {error}"));
    let set = parse_state_traces(tests, &imp, target).unwrap();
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

fn count_of(sample: &futomani::state::Sample) -> Option<i128> {
    match sample.pre.scalars.get("count") {
        Some(Value::Int(number)) => Some(*number),
        _ => None,
    }
}

#[test]
fn a_bool_field_alone_is_two_cells_and_both_are_witnessed() {
    let (analysis, set) = diagnose("bool-gate", "Gate", "flip");
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.cells, 2, "{}", render_state_text(&analysis));
    assert_eq!(analysis.samples, 3);
    assert_eq!(analysis.traces, 1);
    assert_satisfied("bool-gate", &analysis);
    let closed = set
        .samples
        .iter()
        .find(|sample| sample.pre.scalars.get("open") == Some(&Value::Bool(false)))
        .expect("a flip from the closed gate");
    let open = set
        .samples
        .iter()
        .find(|sample| sample.pre.scalars.get("open") == Some(&Value::Bool(true)))
        .expect("a flip from the open gate");
    assert_eq!(closed.asserted, Some(Value::Bool(true)));
    assert_eq!(open.asserted, Some(Value::Bool(false)));

    let (implementation, _) = load("bool-gate");
    let (only_closed, _) = diagnose_sources(
        &implementation,
        "#[test]\nfn once() {\n    let mut g = Gate::closed();\n    assert!(g.flip());\n}\n",
        "Gate",
        "flip",
    );
    let lines = only_closed.partition_determination.lines.join("\n");
    assert!(
        lines.contains("unwitnessed cell: open"),
        "the true cell should be the one a single closed flip misses:\n{lines}"
    );
    assert!(
        !lines.contains("unwitnessed cell: !open"),
        "the false cell is witnessed by the first flip:\n{lines}"
    );
}

#[test]
fn a_threshold_on_an_integer_field_is_diagnosed_without_reading_loops() {
    let (analysis, set) = diagnose("counter", "Counter", "reset_if_high");
    assert_eq!(analysis.cells, 2, "{}", render_state_text(&analysis));
    assert_eq!(
        analysis.samples, 1,
        "only the straight-line test is a sample"
    );
    assert_eq!(analysis.traces, 1);
    assert_eq!(
        set.skipped,
        vec![
            "at_threshold: a loop is not read as a trace; the setup has to be a straight line of calls"
                .to_string()
        ]
    );
    assert_eq!(analysis.consistency.status, DiagnosticStatus::Satisfied);
    assert_eq!(
        analysis.anchored_feasibility.status,
        DiagnosticStatus::Satisfied,
        "the straight-line incr() == 3 after a refused reset is the post-state check"
    );
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Violated
    );
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied
    );
    let lines = analysis.partition_determination.lines.join("\n");
    assert!(lines.contains("unwitnessed cell: count >= 10"), "{lines}");
    assert!(
        !lines.contains("unwitnessed cell: count < 10"),
        "the below-threshold test witnesses count < 10:\n{lines}"
    );
    let low = set.samples.first().expect("the one readable sample");
    assert_eq!(count_of(low), Some(2));
    assert_eq!(low.asserted, Some(Value::Bool(false)));

    let (unwitnessed, unwitnessed_set) =
        diagnose("counter-unwitnessed", "Counter", "reset_if_high");
    assert_eq!(unwitnessed_set.skipped, Vec::<String>::new());
    assert_eq!(
        unwitnessed.partition_determination.lines, analysis.partition_determination.lines,
        "dropping the loop leaves the same unwitnessed cell and the same proposal"
    );
}

#[test]
fn an_unwitnessed_threshold_proposes_reaching_that_state() {
    let (analysis, set) = diagnose("counter-unwitnessed", "Counter", "reset_if_high");
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.cells, 2);
    assert_eq!(analysis.samples, 1);
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Violated
    );
    assert_eq!(analysis.consistency.status, DiagnosticStatus::Satisfied);
    assert_eq!(
        analysis.anchored_feasibility.status,
        DiagnosticStatus::Satisfied
    );
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Satisfied
    );
    let lines = analysis.partition_determination.lines.join("\n");
    assert!(lines.contains("unwitnessed cell: count >= 10"), "{lines}");
    assert!(
        lines.contains("proposal: reach a state where count >= 10; then call reset_if_high(..) and observe its return value and the fields of Counter afterwards"),
        "{lines}"
    );
}

#[test]
fn a_straight_line_of_increments_witnesses_both_threshold_cells() {
    let (implementation, _) = load("counter");
    let tests = r"
        #[test]
        fn below_threshold() {
            let mut c = Counter::new();
            assert_eq!(c.incr(), 1);
            assert_eq!(c.incr(), 2);
            assert!(!c.reset_if_high());
            assert_eq!(c.incr(), 3);
        }
        #[test]
        fn at_threshold() {
            let mut c = Counter::new();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            assert!(c.reset_if_high());
            assert_eq!(c.incr(), 1);
        }
    ";
    let (analysis, set) = diagnose_sources(&implementation, tests, "Counter", "reset_if_high");
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.cells, 2, "{}", render_state_text(&analysis));
    assert_eq!(analysis.samples, 2);
    assert_satisfied("unrolled counter", &analysis);
    assert!(
        set.samples.iter().any(
            |sample| count_of(sample) == Some(2) && sample.asserted == Some(Value::Bool(false))
        ),
        "the low cell is the reset that returns false"
    );
    assert!(
        set.samples.iter().any(
            |sample| count_of(sample) == Some(10) && sample.asserted == Some(Value::Bool(true))
        ),
        "ten increments leave count == 10, which is the high cell"
    );

    let lying = r"
        #[test]
        fn at_threshold() {
            let mut c = Counter::new();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            let _ = c.incr();
            assert!(c.reset_if_high());
            assert_eq!(c.incr(), 99);
        }
    ";
    let (lied, lied_set) = diagnose_sources(&implementation, lying, "Counter", "reset_if_high");
    assert_eq!(
        lied.anchored_feasibility.status,
        DiagnosticStatus::Violated,
        "incr() after the reset is checked against the store the reset left"
    );
    let failure = lied_set.setup_failures.join("\n");
    assert!(
        failure.contains("incr") && failure.contains("99") && failure.contains('1'),
        "the post-state observation should name the actual return 1: {failure}"
    );
}

#[test]
fn a_string_field_compared_with_its_argument_is_two_cells() {
    let (analysis, set) = diagnose("string-field-state", "Named", "set_name");
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.cells, 2, "{}", render_state_text(&analysis));
    assert_eq!(analysis.samples, 3);
    assert_eq!(analysis.traces, 1);
    assert_satisfied("string-field-state", &analysis);
    assert!(
        set.samples.iter().any(|sample| {
            sample.args.first() == Some(&Value::Str("anon".to_string()))
                && sample.asserted == Some(Value::Bool(false))
                && sample.post.iter().any(|obs| obs.expected == Value::Int(0))
        }),
        "the equal name is witnessed, and renames() observes count == 0"
    );
    assert!(
        set.samples.iter().any(|sample| {
            sample.args.first() == Some(&Value::Str("bob".to_string()))
                && sample.asserted == Some(Value::Bool(true))
                && sample.post.iter().any(|obs| obs.expected == Value::Int(1))
        }),
        "the differing name is witnessed, and renames() observes count == 1"
    );

    let (implementation, _) = load("string-field-state");
    let (only_same, _) = diagnose_sources(
        &implementation,
        "#[test]\nfn same() {\n    let mut n = Named::new();\n    assert!(!n.set_name(\"anon\".to_string()));\n}\n",
        "Named",
        "set_name",
    );
    let lines = only_same.partition_determination.lines.join("\n");
    assert!(
        lines.contains("unwitnessed cell: name != parameter `name`"),
        "{lines}"
    );
    assert!(
        !lines.contains("unwitnessed cell: name == parameter `name`"),
        "{lines}"
    );
}

#[test]
fn a_struct_with_no_fields_is_not_a_state_type() {
    let (implementation, _) = load("empty-struct-out");
    let error = parse_state_implementation(&implementation, Some("Marker"), "ping")
        .expect_err("a fieldless struct is not a state type");
    let message = error.to_string();
    assert!(
        message.contains("a type with no fields is not a state type"),
        "{message}"
    );
    assert!(message.contains("`Marker` has no fields"), "{message}");
    let reason = receiver_out_of_scope(&implementation, "ping", None)
        .expect("the receiver boundary should name the empty struct");
    assert!(
        reason.contains("a type with no fields is not a state type"),
        "{reason}"
    );
    assert!(reason.contains("`Marker` has no fields"), "{reason}");
    assert!(
        !reason.contains("&mut self"),
        "the fieldless boundary replaces the receiver sentence: {reason}"
    );

    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(case("empty-struct-out").join("impl.rs"))
        .arg("--tests")
        .arg(case("empty-struct-out").join("tests.rs"))
        .args(["--function", "ping", "--color", "never"])
        .output()
        .expect("run empty-struct-out");
    let stdout = String::from_utf8(output.stdout).unwrap_or_default();
    let stderr = String::from_utf8(output.stderr).unwrap_or_default();
    assert!(output.status.success(), "{stderr}\n{stdout}");
    assert!(stdout.contains("Signature: unavailable"), "{stdout}");
    assert!(
        stdout.contains(
            "Unsupported: a type with no fields is not a state type; `Marker` has no fields"
        ),
        "{stdout}"
    );
}
