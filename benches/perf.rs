//! End-to-end performance scenarios for the `futomani` binary.
//!
//! Dependency-free harness: each scenario runs the built binary as
//! a subprocess and reports the median wall time. Run with
//! `cargo bench`. The scenarios are: file mode on a small example,
//! project mode on the small Phase 30 fixture, and project mode on
//! a generated 400-file project (the scan-scaling case).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

fn binary() -> PathBuf {
    if let Some(path) = option_env!("CARGO_BIN_EXE_futomani") {
        return PathBuf::from(path);
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/debug/futomani")
}

fn manifest_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn time_runs(label: &str, runs: usize, mut command: impl FnMut() -> Command) {
    let mut times: Vec<Duration> = Vec::new();
    for _ in 0..runs {
        let start = Instant::now();
        let output = command().output().expect("the futomani binary should run");
        assert!(
            output.status.success(),
            "{label}: the run failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        times.push(start.elapsed());
    }
    times.sort();
    let median = times.get(times.len() / 2).copied().unwrap_or_default();
    let min = times.first().copied().unwrap_or_default();
    println!("{label}: median {median:?} (min {min:?}, {runs} runs)");
}

/// Generates a project of `files` modules, each with one documented
/// function and two tests; the diagnosis target sits in the middle
/// file and is mentioned nowhere else.
fn generate_large_project(files: usize) -> PathBuf {
    let root = std::env::temp_dir().join("futomani-perf-project");
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("src")).expect("create the project");
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"perfproj\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .expect("write the manifest");
    let mut lib = String::new();
    for index in 0..files {
        use std::fmt::Write as _;
        let _ = writeln!(lib, "pub mod m{index:03};");
        let name = if index == files / 2 {
            "wanted".to_string()
        } else {
            format!("worker_{index:03}")
        };
        let module = format!(
            "/// Documentation for {name}.\npub fn {name}(x: i64) -> bool {{\n    x > {index}\n}}\n\n#[cfg(test)]\nmod tests {{\n    use super::*;\n\n    #[test]\n    fn positive() {{\n        assert!({name}(100000));\n    }}\n\n    #[test]\n    fn negative() {{\n        assert!(!{name}(-1));\n    }}\n}}\n"
        );
        fs::write(root.join(format!("src/m{index:03}.rs")), module).expect("write a module");
    }
    fs::write(root.join("src/lib.rs"), lib).expect("write lib.rs");
    root
}

fn run_in(dir: &Path, function: &str) -> Command {
    let mut command = Command::new(binary());
    command
        .args(["analyze", "--function", function])
        .current_dir(dir);
    command
}

fn main() {
    let root = manifest_dir();
    time_runs("file mode, eligible example", 15, || {
        let mut command = Command::new(binary());
        command.args([
            "analyze",
            "--implementation",
            "examples/eligible/implementation.rs",
            "--tests",
            "examples/eligible/tests.rs",
            "--function",
            "eligible",
        ]);
        command.current_dir(&root);
        command
    });
    let fixture = root.join("tests/fixtures/phase30-project");
    time_runs("project mode, phase30 fixture (insert)", 15, || {
        run_in(&fixture, "insert")
    });
    let large = generate_large_project(400);
    time_runs(
        "project mode, generated 400-file project (wanted)",
        5,
        || run_in(&large, "wanted"),
    );
    time_runs(
        "project mode, generated 400-file project (absent name)",
        5,
        || run_in(&large, "zzz_absent"),
    );
}
