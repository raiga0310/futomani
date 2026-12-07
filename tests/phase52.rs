//! Phase 52: one-level inlining of small pure helpers (D69).
//!
//! A free-function call is replaced with the helper body when the helper
//! is in the same file, or the same crate in project mode, is not on a
//! call cycle, and its body is one expression or at most eight statements
//! without a loop or a method call. A call that remains after that one
//! level, a recursive helper, and a helper over the statement limit stay
//! extraction limits. The reason names which of those it was.
//!
//! An inlined affine comparison such as `(x + 1) > 10` is read as `x > 9`.
//! The same comparison written by hand is still an extraction limit.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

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
            std::env::temp_dir().join(format!("futomani-phase52-{name}-{}", std::process::id()));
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

fn wishlist(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase52-wishlist")
        .join(case)
        .join(file)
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

fn run(case: &str, function: &str, extra: &[&str]) -> Run {
    let mut command = Command::new(env!("CARGO_BIN_EXE_futomani"));
    command
        .arg("analyze")
        .arg("--implementation")
        .arg(wishlist(case, "impl.rs"))
        .arg("--tests")
        .arg(wishlist(case, "tests.rs"))
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .args(extra);
    command_output(command, case)
}

fn assert_success(case: &str, function: &str) -> String {
    let run = run(case, function, &[]);
    assert_eq!(run.code, 0, "{case}: {}\n{}", run.stderr, run.stdout);
    run.stdout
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

fn assert_extraction_limit(case: &str, function: &str, reason: &str) {
    let text = assert_success(case, function);
    assert!(
        text.contains("Decomposition: extraction incomplete"),
        "{text}"
    );
    assert!(text.contains("A1. Test Consistency: Satisfied"), "{text}");
    for check in [
        "A2. Anchored feasibility: Unknown",
        "B1. Type determination: Unknown",
        "B2. Coordinate determination: Unknown",
    ] {
        assert!(text.contains(check), "{check}\n{text}");
    }
    let prefixed = format!("抽出の限界: Unsupported: {reason}");
    assert!(text.contains(&prefixed), "{text}");
    assert!(
        text.contains("C. Implementation–Test Conformance: Unsupported"),
        "{text}"
    );
    assert!(text.contains(&format!("Unsupported: {reason}")), "{text}");
    assert!(!text.contains("Violated"), "{text}");
    let violated = run(case, function, &["--fail-on", "violated"]);
    assert_eq!(violated.code, 0, "{case} violated: {}", violated.stdout);
    let unknown = run(case, function, &["--fail-on", "unknown"]);
    assert_eq!(
        unknown.code, 1,
        "{case} unknown should fail:\n{}",
        unknown.stdout
    );
}

#[test]
fn a_predicate_helper_is_inlined_and_both_boundaries_are_witnessed() {
    let text = assert_success("helper-predicate", "can_drink");
    assert!(
        text.contains("Decomposition: 3 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("age in {16, 17, 18, 19, 64, 65, 66} (cut points 17, 18, 64, 65 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert_all_satisfied(&text, "can_drink");
    let unknown = run("helper-predicate", "can_drink", &["--fail-on", "unknown"]);
    assert_eq!(unknown.code, 0, "{}", unknown.stdout);
}

#[test]
fn a_valued_helper_in_a_comparison_is_inlined() {
    let text = assert_success("helper-valued", "f");
    assert!(
        text.contains("Decomposition: 2 cells (extraction complete)"),
        "{text}"
    );
    assert!(
        text.contains("x in {-1, 0, 1, 9, 10, 11} (cut points 0, 9, 10 split the domain; the remaining values each sample one interval)"),
        "{text}"
    );
    assert_all_satisfied(&text, "f");
}

#[test]
fn a_helper_over_the_statement_limit_is_not_inlined() {
    assert_extraction_limit(
        "helper-cost-over",
        "pass",
        "helper `score` was not inlined: its body has 20 statements, above the limit of 8",
    );
}

#[test]
fn a_recursive_helper_is_not_inlined() {
    assert_extraction_limit(
        "helper-recursive",
        "quick",
        "helper `steps` was not inlined: it is recursive",
    );
}

#[test]
fn one_level_leaves_the_inner_helper_call() {
    assert_extraction_limit(
        "helper-chain",
        "f",
        "function call `h` remains after one level of helper inlining",
    );
}

#[test]
fn a_handwritten_offset_comparison_stays_an_extraction_limit() {
    let scratch = Scratch::new("hand");
    scratch.write(
        "impl.rs",
        "pub fn handwritten(x: i32) -> bool { x + 1 > 10 }\n",
    );
    scratch.write(
        "tests.rs",
        "#[test]\nfn cases() {\n    assert!(!handwritten(9));\n    assert!(handwritten(10));\n}\n",
    );
    let run = analyze_files(
        &scratch.root.join("impl.rs"),
        &scratch.root.join("tests.rs"),
        "handwritten",
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stderr, run.stdout);
    assert!(
        run.stdout.contains("Decomposition: extraction incomplete"),
        "{}",
        run.stdout
    );
    assert!(
        run.stdout.contains(
            "抽出の限界: Unsupported: expected an integer parameter compared against an integer literal"
        ),
        "{}",
        run.stdout
    );
}

#[test]
fn project_mode_inlines_a_helper_from_another_module() {
    let scratch = Scratch::new("proj");
    scratch.write(
        "Cargo.toml",
        "[package]\nname = \"p52proj\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    scratch.write(
        "src/lib.rs",
        "mod util;\nuse util::is_adult;\n\npub fn can_drink(age: i32) -> bool {\n    is_adult(age) && age < 65\n}\n\npub fn can_drink_qualified(age: i32) -> bool {\n    util::is_adult(age) && age < 65\n}\n\npub fn via_secret(age: i32) -> bool {\n    util::secret(age)\n}\n",
    );
    scratch.write(
        "src/util.rs",
        "pub fn is_adult(age: i32) -> bool {\n    age >= 18\n}\n\nfn secret(age: i32) -> bool {\n    age >= 18\n}\n",
    );
    scratch.write(
        "tests/drink.rs",
        "use p52proj::{can_drink, can_drink_qualified, via_secret};\n\n#[test]\nfn cases() {\n    assert!(!can_drink(17));\n    assert!(can_drink(18));\n    assert!(can_drink(64));\n    assert!(!can_drink(65));\n    assert!(!can_drink_qualified(17));\n    assert!(can_drink_qualified(18));\n    assert!(can_drink_qualified(64));\n    assert!(!can_drink_qualified(65));\n    assert!(!via_secret(17));\n    assert!(via_secret(18));\n}\n",
    );
    for function in ["can_drink", "can_drink_qualified"] {
        let run = analyze_project(&scratch.root, function);
        assert_eq!(run.code, 0, "{function}: {}\n{}", run.stderr, run.stdout);
        assert!(
            run.stdout
                .contains("Decomposition: 3 cells (extraction complete)"),
            "{function}\n{}",
            run.stdout
        );
        assert_all_satisfied(&run.stdout, function);
    }
    let hidden = analyze_project(&scratch.root, "via_secret");
    assert_eq!(hidden.code, 0, "{}\n{}", hidden.stderr, hidden.stdout);
    assert!(
        hidden.stdout.contains(
            "抽出の限界: Unsupported: function `secret` was not inlined: it is not visible from this module"
        ),
        "{}",
        hidden.stdout
    );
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
