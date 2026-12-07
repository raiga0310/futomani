//! Phase 50: bounded unrolling of literal loops in state traces (D67).
//!
//! `for _ in 0..N` with a body of receiver calls is unrolled, at most
//! 64 times. A larger bound is unrolled up to the cap and the report
//! says the loop was truncated. A loop variable, a non-literal range,
//! a body that is not a straight line of calls, and `while` / `loop`
//! skip the trace with a reason.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use futomani::contract::DiagnosticStatus;
use futomani::ir::Value;
use futomani::state::{
    StateAnalysis, TraceSet, analyze_state, parse_state_implementation, parse_state_traces,
    render_state_text,
};

fn case(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase50-wishlist")
        .join(name)
}

fn load(name: &str) -> (String, String) {
    let dir = case(name);
    let implementation = fs::read_to_string(dir.join("impl.rs")).unwrap();
    let tests = fs::read_to_string(dir.join("tests.rs")).unwrap();
    (implementation, tests)
}

fn diagnose(name: &str) -> (StateAnalysis, TraceSet) {
    let (implementation, tests) = load(name);
    diagnose_sources(&implementation, &tests)
}

fn diagnose_sources(implementation: &str, tests: &str) -> (StateAnalysis, TraceSet) {
    let (imp, target) =
        parse_state_implementation(implementation, tests, Some("Counter"), "reset_if_high")
            .unwrap_or_else(|error| panic!("Counter::reset_if_high rejected: {error}"));
    let set = parse_state_traces(tests, &imp, target).unwrap();
    let analysis = analyze_state(&imp, &imp.methods[target], &set);
    (analysis, set)
}

fn count_of(sample: &futomani::state::Sample) -> Option<i128> {
    match sample.pre.scalars.get("count") {
        Some(Value::Int(number)) => Some(*number),
        _ => None,
    }
}

#[test]
fn a_loop_past_the_cap_is_truncated_and_still_diagnosed() {
    let (analysis, set) = diagnose("loop-over-cap");
    let report = render_state_text(&analysis);
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(analysis.traces, 1);
    assert_eq!(analysis.samples, 1, "{report}");
    assert_eq!(analysis.cells, 2, "{report}");
    assert_eq!(
        set.truncated_loops,
        vec![
            "far_past_threshold: `for _ in 0..100` unrolled 64 of 100 iterations (truncated)"
                .to_string()
        ]
    );
    assert_eq!(analysis.truncated_loops, set.truncated_loops);
    assert!(
        report.contains(
            "Truncated: far_past_threshold: `for _ in 0..100` unrolled 64 of 100 iterations (truncated)"
        ),
        "{report}"
    );
    let sample = set
        .samples
        .first()
        .expect("the reset after the truncated loop");
    assert_eq!(count_of(sample), Some(64));
    assert_eq!(sample.asserted, Some(Value::Bool(true)));
    assert!(
        set.setup_failures.is_empty(),
        "incr() == 1 after the reset agrees with the store the reset left: {:?}",
        set.setup_failures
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
    // The fixture calls reset_if_high only after the loop, so the
    // pre-state is the high cell. The low cell is not a sample.
    assert_eq!(
        analysis.partition_determination.status,
        DiagnosticStatus::Violated
    );
    let lines = analysis.partition_determination.lines.join("\n");
    assert!(lines.contains("unwitnessed cell: count < 10"), "{lines}");
    assert!(
        !lines.contains("unwitnessed cell: count >= 10"),
        "64 increments are still past the threshold:\n{lines}"
    );

    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(case("loop-over-cap").join("impl.rs"))
        .arg("--tests")
        .arg(case("loop-over-cap").join("tests.rs"))
        .args(["--function", "reset_if_high", "--color", "never"])
        .output()
        .expect("run loop-over-cap");
    let stdout = String::from_utf8(output.stdout).unwrap_or_default();
    let stderr = String::from_utf8(output.stderr).unwrap_or_default();
    assert!(output.status.success(), "{stderr}\n{stdout}");
    assert!(
        stdout.contains("(truncated)"),
        "the CLI report names the cut:\n{stdout}"
    );
    assert!(stdout.contains("unrolled 64 of 100"), "{stdout}");
}

#[test]
fn a_loop_at_the_cap_is_not_truncated() {
    let (implementation, _) = load("loop-over-cap");
    let tests = r"
        #[test]
        fn at_cap() {
            let mut c = Counter::new();
            for _ in 0..64 {
                c.incr();
            }
            assert!(c.reset_if_high());
        }
    ";
    let (analysis, set) = diagnose_sources(&implementation, tests);
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert!(
        set.truncated_loops.is_empty(),
        "64 is the cap, not past it: {:?}",
        set.truncated_loops
    );
    assert_eq!(count_of(set.samples.first().expect("one sample")), Some(64));
    assert_eq!(analysis.truncated_loops, Vec::<String>::new());
    assert!(
        !render_state_text(&analysis).contains("Truncated:"),
        "{}",
        render_state_text(&analysis)
    );
}

#[test]
fn one_past_the_cap_is_truncated_at_64() {
    let (implementation, _) = load("loop-over-cap");
    let tests = r"
        #[test]
        fn just_over() {
            let mut c = Counter::new();
            for _ in 0..65 {
                c.incr();
            }
            assert!(c.reset_if_high());
        }
    ";
    let (analysis, set) = diagnose_sources(&implementation, tests);
    assert_eq!(
        set.truncated_loops,
        vec!["just_over: `for _ in 0..65` unrolled 64 of 65 iterations (truncated)".to_string()]
    );
    assert_eq!(count_of(set.samples.first().expect("one sample")), Some(64));
    assert!(render_state_text(&analysis).contains("(truncated)"));
}

#[test]
fn a_loop_variable_used_as_an_argument_is_skipped() {
    let (analysis, set) = diagnose("loop-var-used");
    assert_eq!(
        set.skipped,
        vec![
            "var_used_as_argument: the loop variable `i` is used, so the loop is not unrolled"
                .to_string()
        ]
    );
    assert_eq!(set.truncated_loops, Vec::<String>::new());
    assert_eq!(analysis.traces, 0);
    assert_eq!(analysis.samples, 0);
    assert!(
        !render_state_text(&analysis).contains("Truncated:"),
        "a skipped loop is not reported as truncated"
    );
}

#[test]
fn a_nonliteral_range_is_skipped() {
    let (analysis, set) = diagnose("loop-nonliteral");
    assert_eq!(
        set.skipped,
        vec![
            "nonliteral_bound: the loop range is not an integer literal `0..N`, so the loop is not unrolled"
                .to_string()
        ]
    );
    assert_eq!(analysis.traces, 0);
    assert_eq!(analysis.samples, 0);
    assert_eq!(set.truncated_loops, Vec::<String>::new());
}

#[test]
fn a_branch_in_the_loop_body_is_skipped() {
    let (analysis, set) = diagnose("loop-branch-body");
    assert_eq!(
        set.skipped,
        vec![
            "branch_in_body: the loop body is not a straight line of calls on the store, so the loop is not unrolled"
                .to_string()
        ]
    );
    assert_eq!(analysis.traces, 0);
    assert_eq!(analysis.samples, 0);
    assert_eq!(set.truncated_loops, Vec::<String>::new());
}

#[test]
fn while_and_loop_are_still_skipped() {
    let (implementation, _) = load("loop-over-cap");
    let while_test = r"
        #[test]
        fn keeps_going() {
            let mut c = Counter::new();
            while c.incr() < 12 {}
            assert!(c.reset_if_high());
        }
    ";
    let (_, while_set) = diagnose_sources(&implementation, while_test);
    assert_eq!(
        while_set.skipped,
        vec![
            "keeps_going: a loop is not read as a trace; the setup has to be a straight line of calls"
                .to_string()
        ]
    );
    let loop_test = r"
        #[test]
        fn forever() {
            let mut c = Counter::new();
            loop {
                c.incr();
                break;
            }
            assert!(c.reset_if_high());
        }
    ";
    let (_, loop_set) = diagnose_sources(&implementation, loop_test);
    assert_eq!(
        loop_set.skipped,
        vec![
            "forever: a loop is not read as a trace; the setup has to be a straight line of calls"
                .to_string()
        ]
    );
}

#[test]
fn literal_arguments_in_a_wildcard_loop_are_unrolled() {
    let (implementation, _) = load("loop-var-used");
    let tests = r"
        #[test]
        fn add_three() {
            let mut c = Counter::new();
            for _ in 0..3 {
                c.add(1);
            }
            assert!(!c.reset_if_high());
        }
    ";
    let (analysis, set) = diagnose_sources(&implementation, tests);
    assert!(set.skipped.is_empty(), "{:?}", set.skipped);
    assert_eq!(set.truncated_loops, Vec::<String>::new());
    assert_eq!(analysis.samples, 1);
    let sample = set.samples.first().expect("the reset");
    assert_eq!(count_of(sample), Some(3));
    assert_eq!(sample.asserted, Some(Value::Bool(false)));
}

#[test]
fn a_let_that_is_not_a_loop_bound_still_skips_the_trace() {
    let (implementation, _) = load("loop-over-cap");
    let tests = r"
        #[test]
        fn named() {
            let mut c = Counter::new();
            let n = 12;
            let _ = c.incr();
            assert!(!c.reset_if_high());
        }
    ";
    let (_, set) = diagnose_sources(&implementation, tests);
    assert_eq!(
        set.skipped,
        vec!["named: a let binding is not a discarded call on the store".to_string()]
    );
    assert_eq!(set.traces, 0);
}
