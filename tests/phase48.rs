//! Phase 48: cross-file declaration resolution in project mode (D65).
//!
//! File mode stays inside the given file. The fixture `is_word` tests
//! both `Tok::Word` and `Tok::Eof`, so the report is 2 cells and every
//! check is Satisfied. That is not the phase 42 shape (3 cells, Eof
//! unwitnessed, B1 Violated). A crate with that shape, and a same-file
//! copy of the fixture, pin the two outcomes separately. `is_origin`
//! is the 9-cell integer lattice, B1 Violated and B2 Satisfied.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const ALLOWLIST: &str =
    "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter";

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
            std::env::temp_dir().join(format!("futomani-phase48-{name}-{}", std::process::id()));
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

fn assert_all_satisfied(text: &str, label: &str) {
    for line in [
        "A1. Test Consistency: Satisfied",
        "A2. Anchored feasibility: Satisfied",
        "B1. Type determination: Satisfied",
        "B2. Coordinate determination: Satisfied",
        "C. Implementation–Test Conformance: Satisfied",
    ] {
        assert!(text.contains(line), "{label} missing {line}\n{text}");
    }
    assert!(
        !text.contains("Violated") && !text.contains("Unknown") && !text.contains("Unsupported"),
        "{label} should satisfy every check:\n{text}"
    );
}

#[test]
fn is_word_resolves_a_used_enum_from_another_file() {
    let run = analyze_project(&fixture("phase48-project"), "is_word");
    assert_exit_ok(&run, "is_word");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn is_word(t: Tok) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert_all_satisfied(text, "is_word");
    assert!(!text.contains("Unwitnessed"), "{text}");
    assert!(
        !text.contains("t.Word"),
        "an unread string payload adds no axis:\n{text}"
    );
}

#[test]
fn the_same_is_word_in_one_file_has_the_same_report() {
    let scratch = Scratch::new("same-word");
    scratch.write(
        "impl.rs",
        r"
        pub enum Tok { Word(String), Eof }
        pub fn is_word(t: Tok) -> bool {
            match t {
                Tok::Word(_) => true,
                Tok::Eof => false,
            }
        }
        ",
    );
    scratch.write(
        "tests.rs",
        r#"
        #[test]
        fn word_cases() {
            assert!(is_word(Tok::Word("a".to_string())));
            assert!(!is_word(Tok::Eof));
        }
        "#,
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "is_word",
    );
    assert_exit_ok(&run, "same-file is_word");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn is_word(t: Tok) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert_all_satisfied(text, "same-file is_word");
    assert!(!text.contains("Unwitnessed"), "{text}");
}

#[test]
fn a_phase42_shaped_enum_leaves_eof_unwitnessed_across_files() {
    let scratch = Scratch::new("phase42-shape");
    scratch.write(
        "Cargo.toml",
        "[package]\nname = \"phase48-shape\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    scratch.write("src/lib.rs", "pub mod logic;\npub mod types;\n");
    scratch.write(
        "src/types.rs",
        "pub enum Tok { Word(String), Num(i32), Eof }\n",
    );
    scratch.write(
        "src/logic.rs",
        r"
        use crate::types::Tok;
        pub fn is_word(t: Tok) -> bool {
            match t {
                Tok::Word(_) => true,
                _ => false,
            }
        }
        ",
    );
    scratch.write(
        "tests/api.rs",
        r#"
        use phase48_shape::logic::is_word;
        use phase48_shape::types::Tok;
        #[test]
        fn word_cases() {
            assert!(is_word(Tok::Word("a".to_string())));
            assert!(!is_word(Tok::Num(1)));
        }
        "#,
    );
    let run = analyze_project(&scratch.root, "is_word");
    assert_exit_ok(&run, "phase42 shape");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn is_word(t: Tok) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 3 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Violated"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(text.contains("Unwitnessed cell: t = Tok::Eof"), "{text}");
    assert!(
        text.contains("Suggested input: is_word(Tok::Eof)"),
        "{text}"
    );
    assert!(
        !text.contains("t.Word"),
        "an unread string payload adds no axis:\n{text}"
    );
}

#[test]
fn is_origin_keeps_the_nine_cell_integer_lattice() {
    let run = analyze_project(&fixture("phase48-project"), "is_origin");
    assert_exit_ok(&run, "is_origin");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn is_origin(p: Point) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 9 cells (extraction complete)"),
        "{text}"
    );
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
    assert!(text.contains("p.x in {-1, 0, 1, 2}"), "{text}");
    assert!(text.contains("p.y in {-1, 0, 1, 2}"), "{text}");
    for (cell, suggestion) in [
        ("p.x < 0, p.y < 0", "is_origin(p.x: -1, p.y: -1)"),
        ("p.x < 0, p.y == 0", "is_origin(p.x: -1, p.y: 0)"),
        ("p.x < 0, p.y >= 1", "is_origin(p.x: -1, p.y: 1)"),
        ("p.x == 0, p.y < 0", "is_origin(p.x: 0, p.y: -1)"),
        ("p.x >= 1, p.y < 0", "is_origin(p.x: 1, p.y: -1)"),
        ("p.x >= 1, p.y >= 1", "is_origin(p.x: 1, p.y: 1)"),
    ] {
        assert!(
            text.contains(&format!("Unwitnessed cell: {cell}")),
            "missing {cell}\n{text}"
        );
        assert!(
            text.contains(&format!("Suggested input: {suggestion}")),
            "missing {suggestion}\n{text}"
        );
    }
}

#[test]
fn the_same_is_origin_in_one_file_has_the_same_lattice() {
    let scratch = Scratch::new("same-origin");
    scratch.write(
        "impl.rs",
        r"
        pub struct Point { pub x: i32, pub y: i32 }
        pub fn is_origin(p: Point) -> bool {
            p.x == 0 && p.y == 0
        }
        ",
    );
    scratch.write(
        "tests.rs",
        r"
        #[test]
        fn origin_cases() {
            assert!(is_origin(Point { x: 0, y: 0 }));
            assert!(!is_origin(Point { x: 1, y: 0 }));
            assert!(!is_origin(Point { x: 0, y: 1 }));
        }
        ",
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "is_origin",
    );
    assert_exit_ok(&run, "same-file is_origin");
    let text = &run.stdout;
    assert!(
        text.contains("Decomposition: 9 cells (extraction complete)"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Violated"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("Unwitnessed cell: p.x < 0, p.y < 0"),
        "{text}"
    );
    assert!(
        text.contains("Suggested input: is_origin(p.x: -1, p.y: -1)"),
        "{text}"
    );
    assert!(
        text.contains("Unwitnessed cell: p.x >= 1, p.y >= 1"),
        "{text}"
    );
}

#[test]
fn a_pub_use_reexport_resolves_to_the_declared_enum() {
    let run = analyze_project(&fixture("phase48-project"), "is_word_reexported");
    assert_exit_ok(&run, "is_word_reexported");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn is_word_reexported(t: Tok) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert_all_satisfied(text, "is_word_reexported");
}

#[test]
fn a_reexport_resolves_when_the_function_file_has_no_local_use() {
    let scratch = Scratch::new("reexport");
    scratch.write(
        "Cargo.toml",
        "[package]\nname = \"phase48-reexport\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    scratch.write(
        "src/lib.rs",
        "pub mod logic;\npub mod types;\npub use types::Tok;\n",
    );
    scratch.write("src/types.rs", "pub enum Tok { Word(String), Eof }\n");
    scratch.write(
        "src/logic.rs",
        r"
        pub fn is_word_reexported(t: crate::Tok) -> bool {
            match t {
                crate::Tok::Word(_) => true,
                crate::Tok::Eof => false,
            }
        }
        ",
    );
    scratch.write(
        "tests/api.rs",
        r#"
        use phase48_reexport::{Tok, is_word_reexported};
        #[test]
        fn cases() {
            assert!(is_word_reexported(Tok::Word("a".to_string())));
            assert!(!is_word_reexported(Tok::Eof));
        }
        "#,
    );
    let run = analyze_project(&scratch.root, "is_word_reexported");
    assert_exit_ok(&run, "reexport without local use");
    let text = &run.stdout;
    assert!(
        text.contains("Signature: fn is_word_reexported(t: Tok) -> bool"),
        "{text}"
    );
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert_all_satisfied(text, "reexport without local use");
}

#[test]
fn a_missing_type_keeps_the_allowlist_and_is_not_a_cfg_gap() {
    let run = analyze_project(&fixture("phase48-project"), "classify_missing");
    assert_exit_ok(&run, "classify_missing");
    let text = &run.stdout;
    assert!(text.contains("Signature: unavailable"), "{text}");
    assert!(text.contains(ALLOWLIST), "{text}");
    assert!(
        !text.contains("cfg leaves"),
        "a missing name is not a cfg gap:\n{text}"
    );
}

#[test]
fn a_cfg_gated_module_is_indeterminate_rather_than_missing() {
    let run = analyze_project(&fixture("phase48-cfg-project"), "is_a");
    assert_exit_ok(&run, "is_a");
    let text = &run.stdout;
    assert!(text.contains("Signature: unavailable"), "{text}");
    assert!(
        text.contains("cfg leaves `gated::Tok` indeterminate"),
        "{text}"
    );
    assert!(
        !text.contains(ALLOWLIST),
        "cfg must not fall through to the allowlist:\n{text}"
    );
}

#[test]
fn file_mode_does_not_resolve_a_declaration_from_another_file() {
    let root = fixture("phase48-project");
    let run = analyze_files(
        &root.join("src/logic.rs"),
        &root.join("tests/api.rs"),
        "is_word",
    );
    assert_exit_ok(&run, "file-mode is_word");
    let text = &run.stdout;
    assert!(text.contains("Signature: unavailable"), "{text}");
    assert!(text.contains(ALLOWLIST), "{text}");
    assert!(!text.contains("cfg leaves"), "{text}");
}
