//! Golden snapshots of the full CLI reports (plain text and JSON).
//!
//! These pin the exact output bytes for a spread of scenarios, so any
//! drift in wording, JSON keys, representative expressions, or the
//! exploration counters fails here instead of slipping through. This is
//! the mechanical guard behind the design rule that existing reports
//! stay byte-identical unless a change is deliberate. Phase 8 replaced
//! the default candidate-class checks with the anchored cell
//! decomposition, and these goldens were regenerated for that layout.
//!
//! Regenerate the goldens with `UPDATE_GOLDEN=1 cargo test --test snapshots`
//! and review the diff like any other intentional output change.

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

struct Scenario {
    name: &'static str,
    function: &'static str,
    extra_args: &'static [&'static str],
}

const SCENARIOS: &[Scenario] = &[
    Scenario {
        name: "basic",
        function: "eligible",
        extra_args: &[],
    },
    Scenario {
        name: "contradiction",
        function: "f",
        extra_args: &[],
    },
    Scenario {
        name: "duplicates",
        function: "f",
        extra_args: &[],
    },
    Scenario {
        name: "unrealisable",
        function: "xor",
        extra_args: &[],
    },
    Scenario {
        name: "insufficient",
        function: "both",
        extra_args: &[],
    },
    Scenario {
        name: "truncated",
        function: "both",
        extra_args: &["--max-candidates", "40"],
    },
    Scenario {
        name: "unsupported-body",
        function: "f",
        extra_args: &[],
    },
    Scenario {
        name: "unsupported-file",
        function: "f",
        extra_args: &[],
    },
    Scenario {
        name: "empty-tests",
        function: "f",
        extra_args: &[],
    },
    Scenario {
        name: "option-basic",
        function: "is_ready",
        extra_args: &[],
    },
    Scenario {
        name: "option-insufficient",
        function: "is_ready",
        extra_args: &[],
    },
    Scenario {
        name: "enum-basic",
        function: "is_red",
        extra_args: &[],
    },
    Scenario {
        name: "enum-mixed",
        function: "ready",
        extra_args: &[],
    },
    Scenario {
        name: "bounded-basic",
        function: "is_zero",
        extra_args: &[],
    },
    Scenario {
        name: "bounded-out-of-domain",
        function: "is_zero",
        extra_args: &[],
    },
    Scenario {
        name: "inferred-basic",
        function: "is_teen",
        extra_args: &[],
    },
    Scenario {
        name: "return-int-basic",
        function: "classify",
        extra_args: &[],
    },
    Scenario {
        name: "return-enum-basic",
        function: "next",
        extra_args: &[],
    },
    Scenario {
        name: "assert-forms",
        function: "f",
        extra_args: &[],
    },
    Scenario {
        name: "embedded-tests",
        function: "f",
        extra_args: &[],
    },
    Scenario {
        name: "skipped-tests",
        function: "f",
        extra_args: &[],
    },
    Scenario {
        name: "negative-clash",
        function: "f",
        extra_args: &[],
    },
    Scenario {
        name: "helper-alias",
        function: "f",
        extra_args: &[],
    },
];

fn manifest_dir() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn run_scenario(scenario: &Scenario, format: &str) -> Output {
    // Relative fixture paths keep the paths embedded in unsupported
    // reports stable, so goldens do not depend on the checkout location.
    let fixture = PathBuf::from("tests/fixtures").join(scenario.name);
    let mut command = Command::new(env!("CARGO_BIN_EXE_contract-lens"));
    command
        .current_dir(manifest_dir())
        .arg("analyze")
        .arg("--implementation")
        .arg(fixture.join("implementation.rs"))
        .arg("--tests")
        .arg(fixture.join("tests.rs"))
        .args(["--function", scenario.function])
        .args(["--format", format, "--color", "never"])
        .args(scenario.extra_args);
    command.output().unwrap()
}

fn check_golden(scenario: &Scenario, format: &str, extension: &str) {
    let output = run_scenario(scenario, format);
    assert!(output.status.success(), "{}: {output:?}", scenario.name);
    assert_eq!(output.stderr, b"", "{}: stderr not empty", scenario.name);
    let golden = manifest_dir()
        .join("tests/golden")
        .join(format!("{}.{extension}", scenario.name));
    if env::var_os("UPDATE_GOLDEN").is_some() {
        fs::write(&golden, &output.stdout).unwrap();
        return;
    }
    let expected = fs::read(&golden).unwrap_or_else(|error| {
        panic!(
            "missing golden {} ({error}); generate it with UPDATE_GOLDEN=1",
            golden.display()
        )
    });
    assert!(
        expected == output.stdout,
        "golden mismatch for {} ({format}); if this change is deliberate, \
         regenerate with UPDATE_GOLDEN=1 and review the diff\nexpected:\n{}\nactual:\n{}",
        scenario.name,
        String::from_utf8_lossy(&expected),
        String::from_utf8_lossy(&output.stdout),
    );
}

#[test]
fn text_reports_match_goldens() {
    for scenario in SCENARIOS {
        check_golden(scenario, "text", "txt");
    }
}

#[test]
fn json_reports_match_goldens() {
    for scenario in SCENARIOS {
        check_golden(scenario, "json", "json");
    }
}
