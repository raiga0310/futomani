//! End-to-end performance scenarios for the `futomani` binary.
//!
//! Dependency-free harness: each scenario runs the built binary as
//! a subprocess and reports the median wall time. Run with
//! `cargo bench`. The scenarios are: file mode on a small example,
//! project mode on the small Phase 30 fixture, project mode on a
//! generated 400-file project (the scan-scaling case), and the three
//! Phase 41 stress shapes (a 47-variant enum, four cut integers, and
//! a string-key state method).
//!
//! Regression gate: the results are compared against
//! `benches/baseline.json` (best-of-N per scenario, with tolerance).
//! A slower run fails the bench, so a version cut cannot silently
//! get slower. Timings are machine-specific: regenerate the
//! baseline on the machine that cuts versions with
//! `FUTOMANI_BENCH_UPDATE=1 cargo bench`.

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

/// One scenario's best and median wall times, in milliseconds.
#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
struct Timing {
    min_ms: f64,
    median_ms: f64,
}

/// The gate: the current best time may exceed the baseline best by
/// at most 30% plus a millisecond of noise.
fn regressed(baseline: Timing, current: Timing) -> bool {
    current.min_ms > baseline.min_ms * 1.3 + 1.0
}

fn time_runs(
    label: &str,
    runs: usize,
    results: &mut Vec<(String, Timing)>,
    mut command: impl FnMut() -> Command,
) {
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
    results.push((
        label.to_string(),
        Timing {
            min_ms: min.as_secs_f64() * 1000.0,
            median_ms: median.as_secs_f64() * 1000.0,
        },
    ));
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

fn holds_band(values: [i64; 4]) -> bool {
    let [a, b, c, d] = values;
    !(0..=2).contains(&a) && !(1..=3).contains(&b) && !(2..=4).contains(&c) && !(3..=5).contains(&d)
}

/// Four integers, three intervals each, and forty tests. The product
/// is 81 cells, under the cell cap.
fn write_band_fixture() -> PathBuf {
    use std::fmt::Write as _;
    let root = std::env::temp_dir().join("futomani-perf-s2");
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("create the band fixture");
    fs::write(
        root.join("implementation.rs"),
        "fn band(a: i64, b: i64, c: i64, d: i64) -> bool {\n    (a < 0 || a > 2) && (b < 1 || b > 3) && (c < 2 || c > 4) && (d < 3 || d > 5)\n}\n",
    )
    .expect("write the band implementation");
    let mut tests = String::from("#[test]\nfn cases() {\n");
    let mut count = 0_usize;
    for a in -1..=1 {
        for b in 0..=2 {
            for c in 1..=3 {
                for d in 2..=4 {
                    if count == 40 {
                        tests.push_str("}\n");
                        fs::write(root.join("tests.rs"), tests).expect("write the band tests");
                        return root;
                    }
                    let expected = holds_band([a, b, c, d]);
                    let _ = writeln!(
                        tests,
                        "    assert_eq!(band({a}, {b}, {c}, {d}), {expected});"
                    );
                    count = count.saturating_add(1);
                }
            }
        }
    }
    tests.push_str("}\n");
    fs::write(root.join("tests.rs"), tests).expect("write the band tests");
    root
}

/// Twenty-four string-key traces, each inserting a distinct key.
fn write_string_key_fixture() -> PathBuf {
    use std::fmt::Write as _;
    let root = std::env::temp_dir().join("futomani-perf-s3");
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("create the string-key fixture");
    fs::write(
        root.join("implementation.rs"),
        "use std::collections::HashMap;\n\npub struct Db {\n    map: HashMap<String, i64>,\n}\n\nimpl Db {\n    pub fn new() -> Self {\n        Db { map: HashMap::new() }\n    }\n\n    pub fn insert(&mut self, key: String, value: i64) -> Option<i64> {\n        self.map.insert(key, value)\n    }\n\n    pub fn get(&self, key: String) -> Option<i64> {\n        self.map.get(&key).copied()\n    }\n}\n",
    )
    .expect("write the string-key implementation");
    let mut tests = String::new();
    for index in 0..24 {
        let _ = writeln!(
            tests,
            "#[test]\nfn insert_k{index:02}() {{\n    let mut db = Db::new();\n    assert_eq!(db.insert(\"k{index:02}\".to_string(), {index}), None);\n}}\n"
        );
    }
    fs::write(root.join("tests.rs"), tests).expect("write the string-key tests");
    root
}

fn run_files(implementation: &Path, tests: &Path, function: &str) -> Command {
    let mut command = Command::new(binary());
    command.args([
        "analyze",
        "--implementation",
        &implementation.to_string_lossy(),
        "--tests",
        &tests.to_string_lossy(),
        "--function",
        function,
    ]);
    command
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
    let mut results: Vec<(String, Timing)> = Vec::new();
    time_runs("file mode, eligible example", 15, &mut results, || {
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
    time_runs(
        "project mode, phase30 fixture (insert)",
        15,
        &mut results,
        || run_in(&fixture, "insert"),
    );
    let large = generate_large_project(400);
    time_runs(
        "project mode, generated 400-file project (wanted)",
        5,
        &mut results,
        || run_in(&large, "wanted"),
    );
    time_runs(
        "project mode, generated 400-file project (absent name)",
        5,
        &mut results,
        || run_in(&large, "zzz_absent"),
    );
    let variants = root.join("tests/fixtures/phase41-wishlist/undistinguished-variants");
    time_runs(
        "S1: 47-variant enum bool function (file)",
        15,
        &mut results,
        || {
            run_files(
                &variants.join("impl.rs"),
                &variants.join("tests.rs"),
                "is_operator",
            )
        },
    );
    let band = write_band_fixture();
    time_runs(
        "S2: four cut integers, 40 tests (file)",
        15,
        &mut results,
        || {
            run_files(
                &band.join("implementation.rs"),
                &band.join("tests.rs"),
                "band",
            )
        },
    );
    let string_keys = write_string_key_fixture();
    time_runs(
        "S3: string-key state, 24 traces (file)",
        15,
        &mut results,
        || {
            run_files(
                &string_keys.join("implementation.rs"),
                &string_keys.join("tests.rs"),
                "insert",
            )
        },
    );
    gate(&root, &results);
}

/// Compares the results with `benches/baseline.json`, or rewrites
/// it when `FUTOMANI_BENCH_UPDATE` is set. Exits nonzero on a
/// regression so the harness stage fails.
fn gate(root: &Path, results: &[(String, Timing)]) {
    let path = root.join("benches/baseline.json");
    let current: serde_json::Map<String, serde_json::Value> = results
        .iter()
        .map(|(label, timing)| {
            (
                label.clone(),
                serde_json::to_value(timing).unwrap_or_default(),
            )
        })
        .collect();
    if std::env::var_os("FUTOMANI_BENCH_UPDATE").is_some() {
        let text = serde_json::to_string_pretty(&current).unwrap_or_default();
        if fs::write(&path, format!("{text}\n")).is_ok() {
            println!("baseline updated: {}", path.display());
        }
        return;
    }
    let Ok(text) = fs::read_to_string(&path) else {
        println!(
            "no baseline at {}; run with FUTOMANI_BENCH_UPDATE=1 to create one",
            path.display()
        );
        return;
    };
    let baseline: serde_json::Map<String, serde_json::Value> =
        serde_json::from_str(&text).unwrap_or_default();
    let mut failures: u32 = 0;
    for (label, timing) in results {
        let Some(base) = baseline
            .get(label)
            .and_then(|value| serde_json::from_value::<Timing>(value.clone()).ok())
        else {
            println!("{label}: no baseline entry (not gated)");
            continue;
        };
        if regressed(base, *timing) {
            println!(
                "{label}: REGRESSED (best {:.2} ms vs baseline {:.2} ms)",
                timing.min_ms, base.min_ms
            );
            failures = failures.saturating_add(1);
        } else {
            println!(
                "{label}: ok (best {:.2} ms vs baseline {:.2} ms)",
                timing.min_ms, base.min_ms
            );
        }
    }
    if failures > 0 {
        eprintln!("benchmark gate: {failures} scenario(s) regressed");
        std::process::exit(1);
    }
}
