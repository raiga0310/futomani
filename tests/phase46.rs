//! Phase 46: an empty state read falls back to `&self`, and a lifetime that
//! only borrows an in-vocabulary type is that value (D62, D63).
//!
//! `Err::line_of` is a scalar state type. The tests build the receiver as a
//! struct literal, so the state route reads no traces and the report is the
//! `&self` diagnosis. `Named::set_name` is `&mut self` and stays a state
//! method. `Named::renames` reads traces, so it stays on the state route too.
//!
//! `shout` and `is_num` erase a lifetime used only as a borrow. `len_of`
//! names `Wrap<'a>`, which keeps that declaration's own reason.
//! `make_err` returns a struct whose `msg` field is a `String`. The cut
//! `code == 0` leaves the same boundaries unpinned as an `i32` field with
//! the same three tests, so partition determination is Violated.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use futomani::frontend::{FrontendError, parse_implementation, parse_instantiated};

fn wishlist(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase46-wishlist")
        .join(case)
        .join(file)
}

fn phase45(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase45-wishlist")
        .join(case)
        .join(file)
}

fn run_paths(
    implementation: &PathBuf,
    tests: &PathBuf,
    function: &str,
    extra: &[&str],
) -> (bool, String, String) {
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
        .unwrap_or_else(|error| panic!("run {function}: {error}"));
    (
        output.status.success(),
        String::from_utf8(output.stdout).unwrap_or_default(),
        String::from_utf8(output.stderr).unwrap_or_default(),
    )
}

fn assert_files(
    implementation: &PathBuf,
    tests: &PathBuf,
    function: &str,
    extra: &[&str],
) -> String {
    let (ok, stdout, stderr) = run_paths(implementation, tests, function, extra);
    assert!(ok, "{function}: {stderr}\n{stdout}");
    stdout
}

fn assert_case(case: &str, function: &str, extra: &[&str]) -> String {
    assert_files(
        &wishlist(case, "impl.rs"),
        &wishlist(case, "tests.rs"),
        function,
        extra,
    )
}

fn scratch_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("futomani-phase46-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).unwrap_or_else(|error| panic!("create {name}: {error}"));
    fs::create_dir_all(dir.join("tests")).unwrap_or_else(|error| panic!("create {name}: {error}"));
    dir
}

fn assert_sources(name: &str, implementation: &str, tests: &str, function: &str) -> String {
    let dir = scratch_dir(name);
    let implementation_path = dir.join("impl.rs");
    let tests_path = dir.join("tests.rs");
    fs::write(&implementation_path, implementation)
        .unwrap_or_else(|error| panic!("write {name} impl: {error}"));
    fs::write(&tests_path, tests).unwrap_or_else(|error| panic!("write {name} tests: {error}"));
    let text = assert_files(&implementation_path, &tests_path, function, &[]);
    let _ = fs::remove_dir_all(&dir);
    text
}

fn assert_satisfied(text: &str, label: &str) {
    assert!(
        !text.contains("Violated") && !text.contains("Unknown") && !text.contains("Unsupported"),
        "{label} should satisfy every check:\n{text}"
    );
}

#[test]
fn an_untraced_self_method_falls_back_to_the_self_route() {
    let text = assert_case("route-fallback", "line_of", &[]);
    assert!(
        text.contains("Signature: fn line_of(self: Err) -> i32"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 1 cells (extraction complete)"),
        "{text}"
    );
    assert!(!text.contains("state features"), "{text}");
    assert!(!text.contains("Target: Err::line_of"), "{text}");
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("Partition determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
    assert_satisfied(&text, "line_of");

    let selected = assert_case("route-fallback", "line_of", &["--type", "Err"]);
    assert!(
        selected.contains("Signature: fn line_of(self: Err) -> i32"),
        "{selected}"
    );
    assert!(!selected.contains("state features"), "{selected}");
    assert_satisfied(&selected, "line_of --type Err");
}

#[test]
fn a_mutable_method_and_a_traced_self_method_stay_on_the_state_route() {
    let set_name = assert_files(
        &phase45("string-field-state", "impl.rs"),
        &phase45("string-field-state", "tests.rs"),
        "set_name",
        &[],
    );
    assert!(
        set_name.contains("Target: Named::set_name (method)"),
        "{set_name}"
    );
    assert!(
        set_name.contains("Decomposition: 2 cells (state features), 3 samples from 1 traces"),
        "{set_name}"
    );
    assert!(!set_name.contains("fn set_name(self:"), "{set_name}");
    assert_satisfied(&set_name, "set_name");

    let renames = assert_files(
        &phase45("string-field-state", "impl.rs"),
        &phase45("string-field-state", "tests.rs"),
        "renames",
        &[],
    );
    assert!(
        renames.contains("Target: Named::renames (method)"),
        "{renames}"
    );
    assert!(
        renames.contains("Decomposition: 1 cells (state features), 3 samples from 1 traces"),
        "{renames}"
    );
    assert!(!renames.contains("fn renames(self:"), "{renames}");

    // `&mut self` with no readable trace stays a state report. The
    // fallback requires an `&self` method, not merely an empty trace set.
    let bump = assert_sources(
        "bump",
        "pub struct Counter { n: i32 }\n\
         impl Counter {\n\
             pub fn new(n: i32) -> Self { Counter { n } }\n\
             pub fn bump(&mut self) -> i32 { self.n += 1; self.n }\n\
         }\n",
        "#[test]\nfn bump_cases() {\n    let mut c = Counter { n: 1 };\n    assert_eq!(c.bump(), 2);\n}\n",
        "bump",
    );
    assert!(bump.contains("Target: Counter::bump (method)"), "{bump}");
    assert!(
        bump.contains("Decomposition: 1 cells (state features), 0 samples from 0 traces"),
        "{bump}"
    );
    assert!(bump.contains("no traces were read"), "{bump}");
    assert!(!bump.contains("fn bump(self:"), "{bump}");
}

#[test]
fn project_mode_falls_back_when_the_state_read_has_no_traces() {
    let dir = scratch_dir("route-project");
    fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"phase46-route\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap_or_else(|error| panic!("write manifest: {error}"));
    fs::write(
        dir.join("src/lib.rs"),
        fs::read_to_string(wishlist("route-fallback", "impl.rs"))
            .unwrap_or_else(|error| panic!("read impl: {error}")),
    )
    .unwrap_or_else(|error| panic!("write lib: {error}"));
    fs::write(
        dir.join("tests/api.rs"),
        fs::read_to_string(wishlist("route-fallback", "tests.rs"))
            .unwrap_or_else(|error| panic!("read tests: {error}")),
    )
    .unwrap_or_else(|error| panic!("write tests: {error}"));
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .args(["--function", "line_of", "--color", "never"])
        .arg("--manifest-path")
        .arg(dir.join("Cargo.toml"))
        .output()
        .unwrap_or_else(|error| panic!("project run: {error}"));
    let stdout = String::from_utf8(output.stdout).unwrap_or_default();
    let stderr = String::from_utf8(output.stderr).unwrap_or_default();
    assert!(output.status.success(), "{stderr}\n{stdout}");
    assert!(
        stdout.contains("Signature: fn line_of(self: Err) -> i32"),
        "{stderr}\n{stdout}"
    );
    assert!(!stdout.contains("state features"), "{stderr}\n{stdout}");
    assert_satisfied(&stdout, "project line_of");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_borrowed_str_lifetime_is_the_string_axis() {
    let text = assert_case("lifetime-str", "shout", &[]);
    assert!(
        text.contains("Signature: fn shout(s: &str) -> &str"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("Partition determination: Satisfied"),
        "{text}"
    );
    assert_satisfied(&text, "shout");
}

#[test]
fn a_borrowed_enum_lifetime_is_the_enum() {
    let text = assert_case("lifetime-borrow-enum", "is_num", &[]);
    assert!(
        text.contains("Signature: fn is_num(t: &Tok) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Satisfied"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert_satisfied(&text, "is_num");
}

#[test]
fn a_lifetime_on_the_declared_type_names_that_type() {
    let text = assert_case("lifetime-out", "len_of", &[]);
    assert!(text.contains("Signature: unavailable"), "{text}");
    assert!(
        text.contains("lifetime parameters are unsupported; `Wrap` has a lifetime parameter"),
        "{text}"
    );
}

#[test]
fn a_string_field_is_diagnosed_and_the_integer_cut_stays_unpinned() {
    let text = assert_case("return-struct-string", "make_err", &[]);
    assert!(
        text.contains("Signature: fn make_err(code: i32) -> Err"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 3 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("Partition determination: Violated"), "{text}");
    assert!(
        text.contains("Boundary at 0 on code: 1 undetermined point {-1}."),
        "{text}"
    );
    assert!(text.contains("Suggested input: make_err(-1)"), "{text}");
    assert!(
        text.contains("Boundary at 1 on code: 2 undetermined points {1, 2}."),
        "{text}"
    );
    assert!(
        text.contains("Suggested inputs: make_err(1), make_err(2)"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );

    // The same three tests against an `i32` field leave the same gaps.
    // The `String` field is not what leaves the cut unpinned.
    let twin = assert_sources(
        "i32-field",
        "pub struct Err { pub msg: i32, pub code: i32 }\n\
         pub fn make_err(code: i32) -> Err {\n\
             if code == 0 { Err { msg: 1, code } } else { Err { msg: 2, code } }\n\
         }\n",
        "#[test]\nfn err_cases() {\n\
             assert_eq!(make_err(0), Err { msg: 1, code: 0 });\n\
             assert_eq!(make_err(3), Err { msg: 2, code: 3 });\n\
             assert_eq!(make_err(-2), Err { msg: 2, code: -2 });\n\
         }\n",
        "make_err",
    );
    assert!(
        twin.contains("Boundary at 0 on code: 1 undetermined point {-1}."),
        "{twin}"
    );
    assert!(
        twin.contains("Boundary at 1 on code: 2 undetermined points {1, 2}."),
        "{twin}"
    );
    assert!(twin.contains("Partition determination: Violated"), "{twin}");
    assert!(twin.contains("A1. Test Consistency: Satisfied"), "{twin}");
    assert!(
        twin.contains("C. Implementation–Test Conformance: Satisfied"),
        "{twin}"
    );
}

#[test]
fn borrow_lifetimes_lower_to_the_borrowed_value() {
    let borrowed = parse_instantiated(
        "fn f<'a>(s: &'a str) -> bool { s == \"hi\" }",
        "#[test] fn t() { assert!(f(\"hi\")); }",
        "f",
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert!(borrowed.instantiation.is_none());
    assert_eq!(
        borrowed.implementation.signature.rust_source(),
        "fn f(s: &str) -> bool"
    );

    let mutable = parse_instantiated(
        "fn pos<'a>(n: &'a mut i32) -> bool { *n > 0 }",
        "#[test] fn t() { assert!(pos(&1)); }",
        "pos",
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        mutable.implementation.signature.rust_source(),
        "fn pos(n: &i32) -> bool"
    );

    let returned = parse_instantiated(
        "fn same<'a>(n: &'a i32) -> &'a i32 { n }",
        "#[test] fn t() { assert_eq!(same(&1), 1); }",
        "same",
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        returned.implementation.signature.rust_source(),
        "fn same(n: &i32) -> i32"
    );

    let static_str = parse_instantiated(
        "fn shout(s: &'static str) -> &'static str { if s == \"hi\" { \"HI\" } else { s } }",
        "#[test] fn t() { assert_eq!(shout(\"hi\"), \"HI\"); }",
        "shout",
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert!(static_str.instantiation.is_none());
    assert_eq!(
        static_str.implementation.signature.rust_source(),
        "fn shout(s: &str) -> &str"
    );
}

#[test]
fn a_slice_lifetime_stays_unsupported() {
    let error = parse_instantiated(
        "fn len_of<'a>(xs: &'a [i32]) -> bool { true }",
        "fn t() {}",
        "len_of",
    )
    .expect_err("a slice borrow is not an in-vocabulary value");
    let FrontendError::Unsupported(reason) = error else {
        panic!("expected an unsupported reason, got {error}");
    };
    assert!(
        reason.contains("lifetime parameters are unsupported"),
        "{reason}"
    );
    assert!(!reason.contains("has a lifetime parameter"), "{reason}");
}

#[test]
fn returned_struct_fields_use_the_argument_vocabulary() {
    for source in [
        "struct Note { msg: &str }\nfn f() -> Note { Note { msg: \"ok\" } }\n",
        "struct Bag { xs: Vec<i32> }\nfn f() -> Bag { Bag { xs: vec![1] } }\n",
        "enum Kind { Ok, Bad }\nstruct Mark { kind: Kind }\nfn f() -> Mark { Mark { kind: Kind::Ok } }\n",
        "struct Err { msg: String }\nfn f() -> Err { Err { msg: \"ok\".to_string() } }\n",
    ] {
        parse_implementation(source, "f").unwrap_or_else(|error| panic!("{source}: {error}"));
    }
    let error = parse_implementation(
        "struct Bag { xs: Vec<String> }\nfn f() -> Bag { Bag { xs: Vec::new() } }\n",
        "f",
    )
    .expect_err("a Vec element must stay an integer or bool");
    let FrontendError::Unsupported(reason) = error else {
        panic!("expected an unsupported reason, got {error}");
    };
    assert!(
        reason.contains("field `xs`") && reason.contains("Bag"),
        "{reason}"
    );
    assert!(reason.contains("must be an integer or bool"), "{reason}");
}
