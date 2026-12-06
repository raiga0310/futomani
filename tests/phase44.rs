//! Phase 44: `&self` methods are diagnosis targets (D60).
//!
//! `self` is the leading argument. A struct expands into field axes and
//! an enum is a variant axis. Integer equality is still three intervals,
//! so `Point::is_origin` is nine cells, the same lattice as
//! `fn is_origin(x: i32, y: i32)`. Comparing a field of `self` with
//! another argument is the existing extraction limit.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use futomani::contract::SkippedReason;
use futomani::frontend::{
    parse_instantiated, parse_instantiated_method, parse_tests_for_method, receiver_out_of_scope,
};
use futomani::ir::Value;

fn wishlist(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase44-wishlist")
        .join(case)
        .join(file)
}

fn project_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/phase44-project")
}

fn run(case: &str, function: &str, extra: &[&str]) -> (bool, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(wishlist(case, "impl.rs"))
        .arg("--tests")
        .arg(wishlist(case, "tests.rs"))
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .args(extra)
        .output()
        .unwrap_or_else(|error| panic!("run {case}: {error}"));
    (
        output.status.success(),
        String::from_utf8(output.stdout).unwrap_or_default(),
        String::from_utf8(output.stderr).unwrap_or_default(),
    )
}

fn assert_success(case: &str, function: &str, extra: &[&str]) -> String {
    let (ok, stdout, stderr) = run(case, function, extra);
    assert!(ok, "{case}: {stderr}\n{stdout}");
    stdout
}

fn run_at(dir: &Path, function: &str, extra: &[&str]) -> (bool, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .args(["--function", function, "--color", "never"])
        .args(extra)
        .current_dir(dir)
        .output()
        .unwrap_or_else(|error| panic!("run in {}: {error}", dir.display()));
    (
        output.status.success(),
        String::from_utf8(output.stdout).unwrap_or_default(),
        String::from_utf8(output.stderr).unwrap_or_default(),
    )
}

/// The six integer cells `== 0` leaves unwitnessed on two `i32` fields.
const UNWITNESSED_ORIGIN: [&str; 6] = [
    "self.x < 0, self.y < 0",
    "self.x < 0, self.y == 0",
    "self.x < 0, self.y >= 1",
    "self.x == 0, self.y < 0",
    "self.x >= 1, self.y < 0",
    "self.x >= 1, self.y >= 1",
];

#[test]
fn struct_literal_receivers_keep_the_integer_lattice() {
    let text = assert_success("struct-self", "is_origin", &[]);
    assert!(
        text.contains("Signature: fn is_origin(self: Point) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 9 cells (extraction complete)"),
        "{text}"
    );
    assert!(!text.contains("Skipped tests"), "{text}");
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Violated"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    for cell in UNWITNESSED_ORIGIN {
        assert!(
            text.contains(&format!("Unwitnessed cell: {cell}")),
            "{cell} should stay unwitnessed:\n{text}"
        );
    }
    assert!(
        text.contains("Suggested input: is_origin(self.x: -1, self.y: -1)"),
        "{text}"
    );
    let selected = assert_success("struct-self", "is_origin", &["--type", "Point"]);
    assert!(
        selected.contains("Signature: fn is_origin(self: Point) -> bool"),
        "{selected}"
    );
    assert!(
        selected.contains("Decomposition: 9 cells (extraction complete)"),
        "{selected}"
    );
}

#[test]
fn constructor_receivers_are_read_and_axis_comparison_stops() {
    let text = assert_success("ctor-self", "contains", &[]);
    assert!(
        text.contains("Signature: fn contains(self: Range, v: i32) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: extraction incomplete"),
        "{text}"
    );
    assert!(
        text.contains("expected an integer parameter compared against an integer literal"),
        "{text}"
    );
    assert!(text.contains("self.lo"), "{text}");
    assert!(text.contains("self.hi"), "{text}");
    assert!(
        text.contains("v in {-2, -1, 0, 1, 5, 6, 10, 11, 12}"),
        "the five calls should be samples:\n{text}"
    );
    assert!(!text.contains("Skipped tests"), "{text}");
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(text.contains("A2. Anchored feasibility: Unknown"), "{text}");
    let implementation = fs::read_to_string(wishlist("ctor-self", "impl.rs")).unwrap();
    let tests = fs::read_to_string(wishlist("ctor-self", "tests.rs")).unwrap();
    let method = parse_instantiated_method(&implementation, &tests, "contains", None)
        .unwrap_or_else(|error| panic!("method: {error}"));
    let free = parse_instantiated(
        "fn contains(lo: i32, hi: i32, v: i32) -> bool { v >= lo && v <= hi }\n",
        "#[test]\nfn t() { assert!(contains(0, 10, 5)); }\n",
        "contains",
    )
    .unwrap_or_else(|error| panic!("free: {error}"));
    let method_reason = method.implementation.body.as_ref().unwrap_err().to_string();
    let free_reason = free.implementation.body.as_ref().unwrap_err().to_string();
    assert!(
        method_reason.contains("expected an integer parameter compared against an integer literal"),
        "{method_reason}"
    );
    assert_eq!(method_reason, free_reason);
}

#[test]
fn enum_receiver_and_match_self_satisfy_every_check() {
    let text = assert_success("enum-self", "is_dot", &[]);
    assert!(
        text.contains("Signature: fn is_dot(self: Shape) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(!text.contains("Skipped tests"), "{text}");
    assert!(text.contains("B1. Type determination: Satisfied"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        !text.contains("Violated") && !text.contains("Unknown") && !text.contains("Unsupported"),
        "every check should be Satisfied:\n{text}"
    );
}

#[test]
fn field_plus_argument_is_one_cell() {
    let text = assert_success("self-with-args", "add", &[]);
    assert!(
        text.contains("Signature: fn add(self: Counter, x: i32) -> i32"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 1 cells (extraction complete)"),
        "{text}"
    );
    assert!(!text.contains("Skipped tests"), "{text}");
    assert!(
        text.contains("Partition determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert!(
        !text.contains("Violated") && !text.contains("Unknown"),
        "the sum should satisfy every check:\n{text}"
    );
}

#[test]
fn a_map_field_stays_on_the_state_route() {
    let text = assert_success("state-type-priority", "get", &[]);
    assert!(text.contains("Target: Db::get (method)"), "{text}");
    assert!(
        text.contains("Decomposition: 2 cells (state features)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert!(
        !text.contains("fn get(self:"),
        "the anchored route should not claim Db::get:\n{text}"
    );
}

#[test]
fn a_mutable_receiver_names_the_boundary() {
    let text = assert_success("mut-self-stays-out", "flip", &[]);
    assert!(text.contains("Signature: unavailable"), "{text}");
    assert!(
        text.contains(
            "Unsupported: `&mut self` methods are outside this diagnosis; `Gate::flip` takes `&mut self`"
        ),
        "{text}"
    );
}

#[test]
fn project_mode_diagnoses_is_origin() {
    let (ok, stdout, stderr) = run_at(&project_dir(), "is_origin", &[]);
    assert!(ok, "project run failed: {stderr}\n{stdout}");
    assert!(
        stdout.contains("Signature: fn is_origin(self: Point) -> bool"),
        "{stdout}"
    );
    assert!(
        stdout.contains("Decomposition: 9 cells (extraction complete)"),
        "{stdout}"
    );
    assert!(
        stdout.contains("B1. Type determination: Violated"),
        "{stdout}"
    );
    assert!(
        stdout.contains("Unwitnessed cell: self.x >= 1, self.y >= 1"),
        "{stdout}"
    );
    let (selected_ok, selected, selected_err) =
        run_at(&project_dir(), "is_origin", &["--type", "Point"]);
    assert!(
        selected_ok,
        "project --type failed: {selected_err}\n{selected}"
    );
    assert!(
        selected.contains("Decomposition: 9 cells (extraction complete)"),
        "{selected}"
    );
}

#[test]
fn an_unreadable_receiver_is_counted_and_rebinding_is_a_new_sample() {
    let implementation = r"
        struct Point { x: i32, y: i32 }
        impl Point {
            fn is_origin(&self) -> bool { self.x == 0 && self.y == 0 }
        }
    ";
    let tests = r"
        fn make() -> Point { Point { x: 1, y: 1 } }
        #[test]
        fn unread() {
            let p = make();
            assert!(p.is_origin());
        }
        #[test]
        fn compound() {
            let p = Point { x: 0, y: 0 };
            assert!(p.is_origin() && !p.is_origin());
        }
        #[test]
        fn rebound() {
            let mut p = Point { x: 0, y: 0 };
            assert!(p.is_origin());
            p = Point { x: 1, y: 1 };
            assert!(!p.is_origin());
        }
    ";
    let parsed = parse_instantiated_method(implementation, tests, "is_origin", None)
        .unwrap_or_else(|error| panic!("parse: {error}"));
    let read = parse_tests_for_method(
        tests,
        &parsed.implementation.signature,
        implementation,
        "Point",
    )
    .unwrap_or_else(|error| panic!("tests: {error}"));
    let mut cases = read.cases.iter();
    let origin = cases.next().expect("the first receiver");
    let moved = cases.next().expect("the rebound receiver");
    assert!(
        cases.next().is_none(),
        "only the two rebound calls are cases"
    );
    assert_eq!(origin.inputs, vec![Value::Int(0), Value::Int(0)]);
    assert_eq!(origin.expected, Value::Bool(true));
    assert_eq!(moved.inputs, vec![Value::Int(1), Value::Int(1)]);
    assert_eq!(moved.expected, Value::Bool(false));
    assert!(
        read.skipped
            .iter()
            .any(|skip| skip.reason == SkippedReason::NonLiteralArguments
                && skip.test.as_deref() == Some("unread"))
    );
    assert!(
        read.skipped
            .iter()
            .any(|skip| skip.reason == SkippedReason::UnsupportedAssertion
                && skip.test.as_deref() == Some("compound"))
    );
}

#[test]
fn two_types_ask_for_type() {
    let source = r"
        struct Alpha { n: i32 }
        struct Beta { n: i32 }
        impl Alpha { fn code(&self) -> bool { self.n == 0 } }
        impl Beta { fn code(&self) -> bool { self.n == 1 } }
    ";
    let tests = "#[test]\nfn t() { assert!(Alpha { n: 0 }.code()); }\n";
    let error = parse_instantiated_method(source, tests, "code", None)
        .expect_err("two types should be ambiguous");
    let message = error.to_string();
    assert!(message.contains("Alpha"), "{message}");
    assert!(message.contains("Beta"), "{message}");
    assert!(message.contains("--type"), "{message}");
    let chosen = parse_instantiated_method(source, tests, "code", Some("Beta"))
        .unwrap_or_else(|error| panic!("--type Beta: {error}"));
    assert!(
        chosen
            .implementation
            .signature
            .rust_source()
            .contains("fn code(self: Beta) -> bool"),
        "{}",
        chosen.implementation.signature.rust_source()
    );
}

#[test]
fn by_value_self_names_the_boundary() {
    let source = "struct Bag { n: i32 }\nimpl Bag { fn take(self) -> i32 { self.n } }\n";
    let reason =
        receiver_out_of_scope(source, "take", None).expect("by-value self is out of scope");
    assert!(
        reason.contains("`by-value self` methods are outside this diagnosis"),
        "{reason}"
    );
    assert!(
        reason.contains("`Bag::take` takes `self by value`"),
        "{reason}"
    );
}
