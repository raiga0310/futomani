//! A declaration is lowered only when the target, a field type, or a
//! test literal references it. An unreferenced declaration does not
//! make the diagnosis unavailable.

use std::path::PathBuf;
use std::process::Command;

use futomani::frontend::{parse_implementation, parse_instantiated};

fn wishlist(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase37-wishlist")
        .join(case)
        .join(file)
}

fn project_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/phase37-project")
}

fn run(case: &str, function: &str) -> (bool, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(wishlist(case, "impl.rs"))
        .arg("--tests")
        .arg(wishlist(case, "tests.rs"))
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .output()
        .unwrap_or_else(|error| panic!("run {case}: {error}"));
    (
        output.status.success(),
        String::from_utf8(output.stdout).unwrap_or_default(),
        String::from_utf8(output.stderr).unwrap_or_default(),
    )
}

fn assert_success(case: &str, function: &str) -> String {
    let (ok, stdout, stderr) = run(case, function);
    assert!(ok, "{case}: {stderr}\n{stdout}");
    stdout
}

/// `x < 10` with tests at 3, 10, and 25 leaves the open boundary
/// `4..=9` unpinned. Extraction finishes; B2 stays Violated. That is
/// the integer pipeline, and these fixtures do not close the gap.
fn assert_is_short(text: &str) {
    assert!(
        text.contains("Signature: fn is_short(x: i32) -> bool"),
        "{text}"
    );
    assert!(text.contains("extraction complete"), "{text}");
    assert!(
        !text.contains("expected an enum declaration without generics"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Satisfied"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Violated"),
        "{text}"
    );
    assert!(
        text.contains("Boundary at 10 on x: 6 undetermined points {4, 5, 6, 7, 8, 9}."),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
}

#[test]
fn an_unused_generic_enum_does_not_block_is_short() {
    let text = assert_success("unused-generic-enum", "is_short");
    assert_is_short(&text);
}

#[test]
fn a_used_generic_enum_stays_unavailable_for_its_own_reason() {
    let text = assert_success("used-generic-enum", "is_empty");
    assert!(text.contains("Signature: unavailable"), "{text}");
    assert!(
        text.contains("expected an enum declaration without generics"),
        "the unavailable reason should be the declaration's own:\n{text}"
    );
}

#[test]
fn an_unused_struct_with_a_hashmap_field_does_not_block_is_short() {
    let text = assert_success("unused-bad-struct", "is_short");
    assert_is_short(&text);
}

#[test]
fn a_struct_field_demands_the_referenced_enum() {
    let text = assert_success("transitive", "is_positive");
    assert!(text.contains("Signature: unavailable"), "{text}");
    assert!(
        text.contains("expected unit variants without attributes or discriminants"),
        "the unavailable reason should be Tok's own:\n{text}"
    );
}

#[test]
fn an_associated_function_ignores_an_unused_generic_enum() {
    let text = assert_success("assoc-unused-generic-enum", "accepts");
    assert!(
        text.contains("Signature: fn accepts(x: i32) -> bool"),
        "{text}"
    );
    assert!(text.contains("extraction complete"), "{text}");
    assert!(
        !text.contains("Violated") && !text.contains("Unknown"),
        "every check should be Satisfied:\n{text}"
    );
    assert!(
        !text.contains("expected an enum declaration without generics"),
        "{text}"
    );
}

#[test]
fn project_mode_diagnoses_is_short_beside_an_unused_generic_enum() {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .args(["analyze", "--function", "is_short", "--color", "never"])
        .current_dir(project_dir())
        .output()
        .unwrap_or_else(|error| panic!("project run: {error}"));
    let stdout = String::from_utf8(output.stdout).unwrap_or_default();
    let stderr = String::from_utf8(output.stderr).unwrap_or_default();
    assert!(
        output.status.success(),
        "project run failed: {stderr}\n{stdout}"
    );
    assert_is_short(&stdout);
}

#[test]
fn an_unreferenced_duplicate_enum_does_not_block() {
    let source = r"
        enum Color { Red, Blue }
        enum Color { Green }
        fn is_short(x: i32) -> bool { x < 10 }
    ";
    let parsed = parse_implementation(source, "is_short")
        .unwrap_or_else(|error| panic!("unused duplicate should not block: {error}"));
    assert!(parsed.signature.rust_source().contains("is_short"));
}

#[test]
fn a_referenced_duplicate_enum_reports_the_enum_wording() {
    let source = r"
        enum Color { Red, Blue }
        enum Color { Green }
        fn is_red(c: Color) -> bool { matches!(c, Color::Red) }
    ";
    let error = parse_implementation(source, "is_red")
        .expect_err("a used duplicate name should fail")
        .to_string();
    assert!(
        error.contains("duplicate enum definition `Color`"),
        "{error}"
    );
}

#[test]
fn a_referenced_enum_and_struct_share_the_type_name_error() {
    let source = r"
        enum Color { Red }
        struct Color { n: i32 }
        fn is_red(c: Color) -> bool { matches!(c, Color::Red) }
    ";
    let error = parse_implementation(source, "is_red")
        .expect_err("a used shared name should fail")
        .to_string();
    assert!(error.contains("duplicate type name `Color`"), "{error}");
}

#[test]
fn an_unreferenced_shared_type_name_does_not_block() {
    let source = r"
        enum Color { Red }
        struct Color { n: i32 }
        fn is_short(x: i32) -> bool { x < 10 }
    ";
    parse_implementation(source, "is_short")
        .unwrap_or_else(|error| panic!("unused shared name should not block: {error}"));
}

#[test]
fn a_missing_target_is_not_hidden_by_an_unused_generic_enum() {
    let source = r"
        enum Entry<'a> { Text(&'a str), Empty }
        fn is_short(x: i32) -> bool { x < 10 }
    ";
    let error = parse_implementation(source, "missing")
        .expect_err("a missing target should fail")
        .to_string();
    assert!(
        error.contains("expected exactly one definition of `missing`"),
        "{error}"
    );
    assert!(
        !error.contains("expected an enum declaration without generics"),
        "{error}"
    );
}

#[test]
fn a_test_literal_demands_the_declaration_it_names() {
    let implementation = r"
        enum Entry<'a> { Text(&'a str), Empty }
        fn is_short(x: i32) -> bool { x < 10 }
    ";
    let tests = r"
        #[test]
        fn names_entry() {
            let _value = Entry::Empty;
            assert!(is_short(3));
        }
    ";
    let error = parse_instantiated(implementation, tests, "is_short")
        .expect_err("a test that names Entry should fail")
        .to_string();
    assert!(
        error.contains("expected an enum declaration without generics"),
        "{error}"
    );
}
