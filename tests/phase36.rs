//! Associated functions with no receiver are diagnosed like free functions.
//!
//! `Self` is read as the impl's self type. Path calls (`Type::name(...)`,
//! `name(...)`) count; method calls do not. `--type` chooses among types.
//! An `&self` method is diagnosed on its own route: `Counter::get` is that
//! route, not an unavailable associated function.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use futomani::frontend::{associated_types, parse_instantiated_assoc, parse_tests};
use futomani::project::function_view;

fn wishlist(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase36-wishlist")
        .join(case)
        .join(file)
}

fn project_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/phase36-project")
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

fn assert_extracted(text: &str) {
    assert!(
        text.contains("extraction complete"),
        "decomposition should be complete:\n{text}"
    );
    assert!(!text.contains("Unsupported"), "{text}");
}

/// The body compares against 0, and the tests name other integers.
/// Those test literals become cuts of the inferred domain, so the
/// partition check still has unpinned boundaries. That is the
/// free-function pipeline, unchanged; the fixtures do not pin them.
fn assert_integer_sign_partition(text: &str) {
    assert_extracted(text);
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert!(text.contains("Partition determination: Violated"), "{text}");
}

#[test]
fn namespace_scalar_is_diagnosed_with_the_free_function_pipeline() {
    let text = assert_success("namespace-scalar", "level", &[]);
    assert!(
        text.contains("Signature: fn level(code: i32) -> i32"),
        "{text}"
    );
    assert_integer_sign_partition(&text);
}

#[test]
fn self_in_the_body_leaves_blue_unwitnessed() {
    let text = assert_success("self-in-body", "is_default", &[]);
    assert!(
        text.contains("extraction complete"),
        "the body should lower after Self is read as Color:\n{text}"
    );
    assert!(text.contains("B1. Type determination: Violated"), "{text}");
    assert!(text.contains("Unwitnessed cell: c = Color::Blue"), "{text}");
    assert!(
        text.contains("Suggested input: is_default(Color::Blue)"),
        "{text}"
    );
}

#[test]
fn self_return_satisfies_every_check() {
    let text = assert_success("self-return", "other", &[]);
    assert!(
        text.contains("Signature: fn other(c: Color) -> Color"),
        "{text}"
    );
    assert!(
        text.contains("Partition determination: Satisfied"),
        "{text}"
    );
    assert_extracted(&text);
    assert!(
        !text.contains("Violated") && !text.contains("Unknown"),
        "every check should be Satisfied:\n{text}"
    );
    assert!(text.contains("Not verified: none"), "{text}");
}

#[test]
fn two_types_ask_for_type() {
    let (ok, stdout, stderr) = run("ambiguous", "code", &[]);
    assert!(!ok, "ambiguity should fail the process:\n{stdout}");
    assert!(
        stderr.contains("Alpha") && stderr.contains("Beta") && stderr.contains("--type"),
        "the error should name both types and --type:\n{stderr}"
    );
}

#[test]
fn type_flag_selects_beta() {
    let text = assert_success("ambiguous", "code", &["--type", "Beta"]);
    assert!(
        text.contains("Signature: fn code(x: i32) -> bool"),
        "{text}"
    );
    assert!(text.contains("extraction complete"), "{text}");
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
}

#[test]
fn a_shared_receiver_method_is_diagnosed() {
    let text = assert_success("self-only", "get", &[]);
    assert!(
        text.contains("Signature: fn get(self: Counter) -> i32"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 1 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("Partition determination: Satisfied"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert!(
        !text.contains("Violated") && !text.contains("Unknown"),
        "passing the field through should satisfy every check:\n{text}"
    );
}

#[test]
fn project_mode_diagnoses_classify() {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .args(["analyze", "--function", "classify", "--color", "never"])
        .current_dir(project_dir())
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap_or_default();
    let stderr = String::from_utf8(output.stderr).unwrap_or_default();
    assert!(
        output.status.success(),
        "project run failed: {stderr}\n{stdout}"
    );
    assert!(
        stdout.contains("Signature: fn classify(code: i32) -> i32"),
        "{stdout}"
    );
    assert_integer_sign_partition(&stdout);
}

#[test]
fn project_mode_type_flag_selects_limits() {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .args([
            "analyze",
            "--function",
            "classify",
            "--type",
            "Limits",
            "--color",
            "never",
        ])
        .current_dir(project_dir())
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap_or_default();
    let stderr = String::from_utf8(output.stderr).unwrap_or_default();
    assert!(
        output.status.success(),
        "project --type run failed: {stderr}\n{stdout}"
    );
    assert!(
        stdout.contains("Signature: fn classify(code: i32) -> i32"),
        "{stdout}"
    );
    assert_integer_sign_partition(&stdout);
}

#[test]
fn path_calls_count_and_method_calls_do_not() {
    // The test reader already treats a path call by its last segment
    // and ignores method calls. Phase 36 pins that reading.
    let implementation = "\
struct Widget { n: i32 }
impl Widget {
    fn score(n: i32) -> bool { n > 0 }
}
";
    let tests = "\
#[test]
fn mixed() {
    assert!(Widget::score(1));
    assert!(!score(0));
    let widget = Widget { n: 1 };
    assert!(widget.score());
}
";
    let parsed = parse_instantiated_assoc(implementation, tests, "score", Some("Widget"))
        .unwrap_or_else(|error| panic!("{error}"));
    let read = parse_tests(tests, &parsed.implementation.signature)
        .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(read.cases.len(), 2, "path calls only: {read:?}");
    assert_eq!(read.skipped, Vec::new(), "{:?}", read.skipped);

    let method_only = "\
#[test]
fn only_the_method() {
    let widget = Widget { n: 1 };
    assert!(widget.score());
}
";
    let read = parse_tests(method_only, &parsed.implementation.signature)
        .unwrap_or_else(|error| panic!("{error}"));
    assert!(
        read.cases.is_empty(),
        "a method call is not a case: {:?}",
        read.cases
    );
    // The assertion macro's tokens still contain the name, so a test
    // that mentions it only as a method is skipped rather than read.
    assert_eq!(read.skipped.len(), 1, "{:?}", read.skipped);
    assert!(
        matches!(
            read.skipped.first().map(|skipped| skipped.reason),
            Some(futomani::contract::SkippedReason::NonLiteralArguments)
        ),
        "{:?}",
        read.skipped
    );
}

#[test]
fn a_free_function_wins_over_an_associated_function() {
    let dir = std::env::temp_dir().join("futomani-phase36-free-wins");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("impl.rs"),
        "struct S { v: bool }\nimpl S { fn flag(x: bool) -> bool { !x } }\nfn flag(x: bool) -> bool { x }\n",
    )
    .unwrap();
    fs::write(
        dir.join("tests.rs"),
        "#[test]\nfn cases() {\n    assert!(flag(true));\n    assert!(!flag(false));\n}\n",
    )
    .unwrap();
    let text = run_files(&dir, "flag", &[]);
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "the free function `x`, not the associated `!x`, should be diagnosed:\n{text}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_trait_impl_is_not_a_target() {
    let source = "\
trait Flag { fn flag(x: bool) -> bool; }
impl Flag for u8 {
    fn flag(x: bool) -> bool { x }
}
";
    assert_eq!(associated_types(source, "flag"), Vec::<String>::new());
}

#[test]
fn a_generic_impl_is_a_target_since_phase57() {
    // Phase 36 pinned generic impls out of discovery. Phase 57 (D74)
    // reverses that pin on purpose: the impl is discovered, and its
    // type parameters are decided from the tests at lowering time.
    let source = "\
struct Wrap<T> { value: T }
impl<T> Wrap<T> {
    fn flag(x: bool) -> bool { x }
}
";
    assert_eq!(associated_types(source, "flag"), ["Wrap"]);
}

#[test]
fn self_in_the_signature_needs_a_local_type() {
    let source = "\
impl Color {
    fn paint(c: Self) -> bool { true }
}
";
    let error = parse_instantiated_assoc(source, "", "paint", Some("Color"))
        .unwrap_err()
        .to_string();
    assert!(error.contains("Self") && error.contains("Color"), "{error}");
}

#[test]
fn an_associated_function_can_live_apart_from_its_type() {
    let implementation = "\
impl Color {
    fn positive(n: i32) -> bool { n > 0 }
}
";
    let tests = "\
#[test]
fn cases() {
    assert!(Color::positive(1));
    assert!(!Color::positive(-1));
}
";
    let parsed = parse_instantiated_assoc(implementation, tests, "positive", Some("Color"))
        .unwrap_or_else(|error| panic!("{error}"));
    assert!(
        parsed.implementation.body.is_ok(),
        "{:?}",
        parsed.implementation.body
    );
    let read = parse_tests(tests, &parsed.implementation.signature).unwrap();
    assert_eq!(read.cases.len(), 2, "{:?}", read.skipped);
}

#[test]
fn function_view_keeps_inherent_impls_and_drops_trait_impls() {
    let source = "\
struct S { v: bool }
impl S { fn kept(x: bool) -> bool { x } }
impl Drop for S { fn drop(&mut self) {} }
fn free(x: bool) -> bool { x }
";
    let view = function_view(source);
    assert!(view.contains("fn kept"), "{view}");
    assert!(view.contains("fn free"), "{view}");
    assert!(!view.contains("fn drop"), "{view}");
}

#[test]
fn a_generic_associated_function_instantiates_from_the_tests() {
    let implementation = "\
enum Tier { Basic, Pro }
impl Tier {
    fn is_top<T>(tier: T) -> bool { tier == Tier::Pro }
}
";
    let tests = "\
#[test]
fn top_tier() {
    assert!(Tier::is_top(Tier::Pro));
    assert!(!Tier::is_top(Tier::Basic));
}
";
    let parsed = parse_instantiated_assoc(implementation, tests, "is_top", Some("Tier"))
        .unwrap_or_else(|error| panic!("{error}"));
    let instantiation = parsed
        .instantiation
        .as_ref()
        .expect("the type parameter should be instantiated");
    assert!(
        instantiation.concrete_signature.contains("Tier"),
        "{}",
        instantiation.concrete_signature
    );
    assert!(
        parsed.implementation.body.is_ok(),
        "{:?}",
        parsed.implementation.body
    );
}

fn run_files(dir: &Path, function: &str, extra: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(dir.join("impl.rs"))
        .arg("--tests")
        .arg(dir.join("tests.rs"))
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .args(extra)
        .output()
        .unwrap_or_else(|error| panic!("{error}"));
    let stdout = String::from_utf8(output.stdout).unwrap_or_default();
    let stderr = String::from_utf8(output.stderr).unwrap_or_default();
    assert!(
        output.status.success(),
        "status {:?}: {stderr}\n{stdout}",
        output.status
    );
    stdout
}
