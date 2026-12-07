//! Phase 49: a cross-file lowering failure degrades the demand that
//! needed the declaration (D66).
//!
//! `line_of` does not use `Bad`. A sample that names `Bad`, resolved
//! through `use crate::bad::Bad`, must not turn that diagnosis into the
//! tuple-payload failure. `is_many` and `first` name `Bad` in their own
//! signatures, so the failure stays theirs.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const PAYLOAD: &str = "a tuple payload must be an integer, bool, char, &str, or String";

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

struct Scratch {
    root: PathBuf,
}

impl Scratch {
    fn new(name: &str) -> Self {
        let root =
            std::env::temp_dir().join(format!("futomani-phase49-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap_or_else(|error| panic!("create {name}: {error}"));
        Self { root }
    }

    fn write(&self, relative: &str, text: &str) {
        let path = self.root.join(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap_or_else(|error| panic!("dir {relative}: {error}"));
        }
        fs::write(&path, text).unwrap_or_else(|error| panic!("write {relative}: {error}"));
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name)
}

fn command_output(mut command: Command, label: &str) -> Run {
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("run {label}: {error}"));
    Run {
        code: output.status.code().unwrap_or(-1),
        stdout: String::from_utf8(output.stdout).unwrap_or_else(|error| panic!("{label}: {error}")),
        stderr: String::from_utf8(output.stderr).unwrap_or_else(|error| panic!("{label}: {error}")),
    }
}

fn analyze_project(dir: &Path, function: &str) -> Run {
    let mut command = Command::new(env!("CARGO_BIN_EXE_futomani"));
    command
        .args(["analyze", "--function", function, "--color", "never"])
        .current_dir(dir);
    command_output(command, function)
}

fn analyze_files(implementation: &Path, tests: &Path, function: &str) -> Run {
    let implementation = implementation.display().to_string();
    let tests = tests.display().to_string();
    let mut command = Command::new(env!("CARGO_BIN_EXE_futomani"));
    command.args([
        "analyze",
        "--implementation",
        &implementation,
        "--tests",
        &tests,
        "--function",
        function,
        "--color",
        "never",
    ]);
    command_output(command, function)
}

fn assert_exit_ok(run: &Run, label: &str) {
    assert_eq!(
        run.code, 0,
        "{label} exit {}\nstderr: {}\n{}",
        run.code, run.stderr, run.stdout
    );
}

fn assert_value_satisfied(text: &str, label: &str) {
    for line in [
        "A1. Test Consistency: Satisfied",
        "A2. Anchored feasibility: Satisfied",
        "Partition determination: Satisfied",
        "C. Implementation–Test Conformance: Satisfied",
    ] {
        assert!(text.contains(line), "{label} missing {line}\n{text}");
    }
    assert!(
        !text.contains("Violated") && !text.contains("Unknown") && !text.contains("Unsupported"),
        "{label} should satisfy every check:\n{text}"
    );
}

fn assert_payload_unavailable(text: &str, file: &str) {
    assert!(text.contains("Signature: unavailable"), "{text}");
    assert!(text.contains(PAYLOAD), "{text}");
    assert!(
        text.contains(file),
        "the failure should name {file}:\n{text}"
    );
}

#[test]
fn line_of_stays_diagnosable_beside_an_unlowerable_enum() {
    let run = analyze_project(&fixture("phase49-project"), "line_of");
    assert_exit_ok(&run, "line_of");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn line_of(self: Err) -> i32"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 1 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("self.line in {0, 1, 2, 8, 9}"), "{text}");
    assert_value_satisfied(text, "line_of");
    assert!(!text.contains(PAYLOAD), "{text}");
}

#[test]
fn file_mode_line_of_matches_the_project_report() {
    let root = fixture("phase49-project");
    let run = analyze_files(
        &root.join("src/errors.rs"),
        &root.join("tests/api.rs"),
        "line_of",
    );
    assert_exit_ok(&run, "file-mode line_of");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn line_of(self: Err) -> i32"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 1 cells (extraction complete)"),
        "{text}"
    );
    assert_value_satisfied(text, "file-mode line_of");
}

#[test]
fn is_many_surfaces_its_own_tuple_payload() {
    let run = analyze_project(&fixture("phase49-project"), "is_many");
    assert_exit_ok(&run, "is_many");
    assert_payload_unavailable(&run.stdout, "bad.rs");
}

#[test]
fn first_surfaces_the_foreign_payload_its_signature_names() {
    let run = analyze_project(&fixture("phase49-project"), "first");
    assert_exit_ok(&run, "first");
    let text = &run.stdout;
    assert_payload_unavailable(text, "errors.rs");
    assert!(
        !text.contains("instantiated type is outside the supported subset"),
        "{text}"
    );
}

#[test]
fn a_sample_that_names_bad_does_not_poison_line_of() {
    let scratch = Scratch::new("sample");
    scratch.write(
        "Cargo.toml",
        "[package]\nname = \"p49sample\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\nname = \"p49sample\"\npath = \"src/lib.rs\"\n",
    );
    scratch.write("src/lib.rs", "pub mod bad;\npub mod errors;\n");
    scratch.write(
        "src/bad.rs",
        "pub enum Bad {\n    Many(Vec<i32>),\n    One(i32),\n}\n",
    );
    scratch.write(
        "src/errors.rs",
        r"
        use crate::bad::Bad;
        pub struct Err { pub msg: String, pub line: i32 }
        impl Err {
            pub fn new(msg: String, line: i32) -> Self { Err { msg, line } }
            pub fn line_of(&self) -> i32 { self.line }
        }
        ",
    );
    scratch.write(
        "tests/api.rs",
        r#"
        use p49sample::bad::Bad;
        use p49sample::errors::Err;
        #[test]
        fn line_cases() {
            assert_eq!(Err { msg: "a".to_string(), line: 1 }.line_of(), 1);
            assert_eq!(Err { msg: "b".to_string(), line: 8 }.line_of(), 8);
            let _ = Bad::One(1);
        }
        "#,
    );
    let run = analyze_project(&scratch.root, "line_of");
    assert_exit_ok(&run, "sample line_of");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn line_of(self: Err) -> i32"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 1 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("self.line in {0, 1, 2, 8, 9}"), "{text}");
    assert_value_satisfied(text, "sample line_of");
    assert!(!text.contains(PAYLOAD), "{text}");
}

#[test]
fn a_body_that_names_bad_is_an_extraction_limit() {
    let scratch = Scratch::new("body");
    scratch.write(
        "Cargo.toml",
        "[package]\nname = \"p49body\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\nname = \"p49body\"\npath = \"src/lib.rs\"\n",
    );
    scratch.write("src/lib.rs", "pub mod bad;\npub mod logic;\n");
    scratch.write(
        "src/bad.rs",
        "pub enum Bad {\n    Many(Vec<i32>),\n    One(i32),\n}\n",
    );
    scratch.write(
        "src/logic.rs",
        r"
        use crate::bad::Bad;
        pub fn sees(n: i32) -> bool {
            match Bad::One(n) {
                Bad::One(v) => v > 0,
                Bad::Many(_) => false,
            }
        }
        ",
    );
    scratch.write(
        "tests/api.rs",
        r"
        use p49body::logic::sees;
        #[test]
        fn positive() {
            assert!(sees(1));
            assert!(!sees(0));
        }
        ",
    );
    let run = analyze_project(&scratch.root, "sees");
    assert_exit_ok(&run, "sees");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn sees(n: i32) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: extraction incomplete"),
        "{text}"
    );
    assert!(text.contains("抽出の限界"), "{text}");
    assert!(
        !text.contains(PAYLOAD),
        "a body demand must not surface the foreign payload:\n{text}"
    );
    assert!(!text.contains("Signature: unavailable"), "{text}");
}
