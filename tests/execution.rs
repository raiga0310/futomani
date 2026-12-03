//! Integration tests for the opt-in execution layer (redesign D24).
//!
//! These run real harnesses on tiny synthetic inputs: each build is
//! a std-only crate (or, for the crate path, path-only dependencies),
//! so the tests are hermetic and take about a second each. The
//! report section's exact shape is pinned separately by goldens over
//! a recorded result, so rendering drift fails without paying for a
//! build.

use std::{
    env, fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use contract_lens::{
    analyzer::{Analysis, analyze},
    candidate::generate_typed,
    contract::{DiagnosticStatus, TestCase},
    execute::{
        ExecutionOptions, ExecutionPath, ExecutionSection, PointOutcome, candidate_outputs, run,
    },
    frontend::{ParsedImplementation, parse_implementation, parse_tests},
    ir::Value,
    report,
};

/// A unique scratch directory per test, removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let count = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "contract-lens-test-{label}-{}-{count}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, relative: &str, contents: &str) -> PathBuf {
        let path = self.0.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, contents).unwrap();
        path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Parses an implementation and a tests source the way the CLI
/// does: cases read, domains finalized.
fn parse(source: &str, target: &str, tests_source: &str) -> (ParsedImplementation, Vec<TestCase>) {
    let mut implementation = parse_implementation(source, target).unwrap();
    let parsed = parse_tests(tests_source, &implementation.signature).unwrap();
    implementation.finalize_domains(&parsed.cases).unwrap();
    (implementation, parsed.cases)
}

/// Runs execution on sources, writing the implementation to a
/// scratch file for the self-contained harness to include.
fn execute(
    dir: &TempDir,
    source: &str,
    target: &str,
    tests_source: &str,
    options: &ExecutionOptions,
) -> ExecutionSection {
    let (implementation, tests) = parse(source, target, tests_source);
    let path = dir.write("implementation.rs", source);
    run(
        &implementation.signature,
        source,
        &path,
        &tests,
        None,
        options,
    )
}

fn fast_options() -> ExecutionOptions {
    ExecutionOptions {
        manifest_path: None,
        sample_stated: false,
        timeout_ms: 300,
    }
}

const IS_SQUARE: &str = "\
fn is_square(n: i32) -> bool {
    if n < 0 {
        return false;
    }
    let mut i = 0;
    while i * i < n {
        i += 1;
    }
    i * i == n
}
";

const IS_SQUARE_TESTS: &str = "\
#[test]
fn cases() {
    assert_eq!(is_square(0), true);
    assert_eq!(is_square(1), true);
    assert_eq!(is_square(2), false);
    assert_eq!(is_square(4), true);
    assert_eq!(is_square(3), false);
    assert_eq!(is_square(-4), false);
}
";

#[test]
fn self_contained_execution_agrees_where_static_conformance_cannot() {
    // The body loops, so the static conformance check is
    // Unsupported; execution still measures every tested point.
    let (implementation, tests) = parse(IS_SQUARE, "is_square", IS_SQUARE_TESTS);
    let space = generate_typed(implementation.signature.param_types(), 7, 100_000);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &[],
        &space,
    );
    assert_eq!(
        analysis.implementation_conformance.status,
        DiagnosticStatus::Unsupported
    );

    let dir = TempDir::new("self-contained");
    let section = execute(
        &dir,
        IS_SQUARE,
        "is_square",
        IS_SQUARE_TESTS,
        &fast_options(),
    );
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    assert_eq!(results.path, ExecutionPath::SelfContained);
    assert_eq!(results.tested.len(), 6);
    assert_eq!(results.tested_agreeing(), 6);
    assert_eq!(results.samples, Vec::new());
}

#[test]
fn execution_reports_a_mismatch() {
    // The implementation is wrong at 4, and the section says so
    // while the agreeing points stay silent.
    let source = "\
fn is_square(n: i32) -> bool {
    n == 0 || n == 1
}
";
    let dir = TempDir::new("mismatch");
    let section = execute(&dir, source, "is_square", IS_SQUARE_TESTS, &fast_options());
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    assert_eq!(results.tested_agreeing(), 5);
    let disagreements: Vec<&contract_lens::execute::TestedPoint> = results
        .tested
        .iter()
        .filter(|point| !point.agrees())
        .collect();
    assert_eq!(disagreements.len(), 1);
    assert_eq!(disagreements[0].inputs, [Value::Int(4)]);
    assert_eq!(
        disagreements[0].outcome,
        PointOutcome::Returned {
            output: Value::Bool(false)
        }
    );
}

#[test]
fn negative_cases_are_checked_by_execution() {
    // assert_ne! excludes a value: producing it disagrees,
    // producing anything else agrees.
    let source = "\
fn classify(n: i32) -> i32 {
    let mut total = 0;
    let mut i = 0;
    while i < n {
        total += 1;
        i += 1;
    }
    total
}
";
    let tests = "\
#[test]
fn cases() {
    assert_eq!(classify(3), 3);
    assert_ne!(classify(3), 4);
    assert_ne!(classify(2), 2);
}
";
    let dir = TempDir::new("negative");
    let section = execute(&dir, source, "classify", tests, &fast_options());
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    assert_eq!(results.tested.len(), 3);
    // The positive case and the first exclusion agree; the second
    // exclusion names the value the function does produce.
    assert!(results.tested[0].agrees());
    assert!(results.tested[1].agrees());
    assert!(results.tested[1].negative);
    assert!(!results.tested[2].agrees());
    assert!(results.tested[2].negative);
}

#[test]
fn a_panic_becomes_a_panic_row() {
    let source = "\
fn divide(a: i32, b: i32) -> i32 {
    a / b
}
";
    let tests = "\
#[test]
fn cases() {
    assert_eq!(divide(6, 3), 2);
    assert_eq!(divide(1, 0), 0);
}
";
    let dir = TempDir::new("panic");
    let section = execute(&dir, source, "divide", tests, &fast_options());
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    assert!(results.tested[0].agrees());
    let PointOutcome::Panic { message } = &results.tested[1].outcome else {
        panic!("expected a panic row, got {:?}", results.tested[1].outcome);
    };
    assert!(message.contains("divide"), "{message}");
    assert!(!results.tested[1].agrees());
}

#[test]
fn a_timeout_becomes_a_timeout_row_and_later_points_still_run() {
    // The looping point comes first: its timeout must not end the
    // run, and the ordinary point after it still returns.
    let source = "\
fn waits(n: i32) -> bool {
    if n == 13 {
        loop {}
    }
    n > 0
}
";
    let tests = "\
#[test]
fn cases() {
    assert_eq!(waits(13), true);
    assert_eq!(waits(2), true);
}
";
    let dir = TempDir::new("timeout");
    let section = execute(&dir, source, "waits", tests, &fast_options());
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    assert_eq!(
        results.tested[0].outcome,
        PointOutcome::Timeout { timeout_ms: 300 }
    );
    assert_eq!(
        results.tested[1].outcome,
        PointOutcome::Returned {
            output: Value::Bool(true)
        }
    );
}

#[test]
fn an_uncompilable_implementation_is_unavailable_not_a_failure() {
    // The body calls a helper that does not exist: the harness
    // cannot compile, which is unavailability, not a verdict.
    let source = "\
fn f(x: i32) -> bool {
    helper(x)
}
";
    let tests = "\
#[test]
fn cases() {
    assert_eq!(f(1), true);
}
";
    let dir = TempDir::new("uncompilable");
    let section = execute(&dir, source, "f", tests, &fast_options());
    let ExecutionSection::Unavailable { reason } = section else {
        panic!("expected unavailability, got {section:?}");
    };
    assert!(reason.contains("did not compile"), "{reason}");
}

#[test]
fn stated_domain_sampling_covers_untested_points_only_on_request() {
    let source = "\
fn is_zero(n: i32) -> bool {
    assert!((0..=3).contains(&n));
    n.to_string().len() == 1 && n == 0
}
";
    let tests = "\
#[test]
fn cases() {
    assert_eq!(is_zero(0), true);
    assert_eq!(is_zero(1), false);
}
";
    let dir = TempDir::new("stated");
    let mut options = fast_options();
    options.sample_stated = true;
    let section = execute(&dir, source, "is_zero", tests, &options);
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    let sampled: Vec<Vec<Value>> = results
        .samples
        .iter()
        .map(|point| point.inputs.clone())
        .collect();
    assert_eq!(sampled, [[Value::Int(2)], [Value::Int(3)]]);
    assert!(results.samples_note.is_none(), "{:?}", results.samples_note);
    for point in &results.samples {
        assert_eq!(
            point.outcome,
            PointOutcome::Returned {
                output: Value::Bool(false)
            }
        );
    }

    // Without the option, nothing extra runs.
    let section = execute(&dir, source, "is_zero", tests, &fast_options());
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    assert_eq!(results.samples, Vec::new());
}

#[test]
fn inferred_domains_are_never_sampled() {
    // is_square's domain is inferred: its rows are interval
    // representatives, so sampling is skipped with a note.
    let dir = TempDir::new("inferred");
    let mut options = fast_options();
    options.sample_stated = true;
    let section = execute(&dir, IS_SQUARE, "is_square", IS_SQUARE_TESTS, &options);
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    assert_eq!(results.samples, Vec::new());
    let note = results.samples_note.expect("a note explains the skip");
    assert!(note.contains("inferred"), "{note}");
}

#[test]
fn candidate_disagreement_is_reported() {
    // At five nodes the tests pin the unique candidate (n == 0)
    // over the stated domain 0..=3. The implementation also
    // answers true at the untested point 2; sampling that point
    // shows the measured behavior leaving the candidate.
    let source = "\
fn f(n: i32) -> bool {
    assert!((0..=3).contains(&n));
    n == 0 || n == 2
}
";
    let tests_source = "\
#[test]
fn cases() {
    assert_eq!(f(0), true);
    assert_eq!(f(1), false);
    assert_eq!(f(3), false);
}
";
    let (implementation, tests) = parse(source, "f", tests_source);
    let space = generate_typed(implementation.signature.param_types(), 5, 100_000);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &[],
        &space,
    );
    assert_eq!(
        analysis.sufficiency.status,
        DiagnosticStatus::Satisfied,
        "{analysis:?}"
    );
    let candidate = candidate_outputs(
        &implementation.signature,
        analysis.sufficiency.evidence.as_ref(),
    )
    .expect("sufficiency pinned a unique candidate");

    let dir = TempDir::new("candidate");
    let path = dir.write("implementation.rs", source);
    let mut options = fast_options();
    options.sample_stated = true;
    let section = run(
        &implementation.signature,
        source,
        &path,
        &tests,
        Some(&candidate),
        &options,
    );
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    let agreement = results.candidate.expect("candidate comparison ran");
    assert_eq!(agreement.compared_points, 4);
    assert!(!agreement.agrees);
    let disagreement = agreement
        .first_disagreement
        .expect("a disagreement was recorded");
    assert_eq!(disagreement.inputs, [Value::Int(2)]);
    assert_eq!(disagreement.candidate_output, Value::Bool(false));
    assert_eq!(
        disagreement.outcome,
        PointOutcome::Returned {
            output: Value::Bool(true)
        }
    );
}

#[test]
fn crate_path_executes_a_reexported_public_function() {
    // A synthetic target crate: a private module re-exported at a
    // shorter public path, calling into a path dependency. The
    // harness links the crate by path and finds the re-export.
    let dir = TempDir::new("crate-path");
    dir.write(
        "littler/Cargo.toml",
        "[package]\nname = \"littler\"\nversion = \"0.0.0\"\nedition = \"2021\"\n",
    );
    dir.write("littler/src/lib.rs", "pub fn base() -> i32 {\n    40\n}\n");
    dir.write(
        "target/Cargo.toml",
        "[package]\nname = \"targetcrate\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[dependencies]\nlittler = { path = \"../littler\" }\n",
    );
    dir.write(
        "target/src/lib.rs",
        "mod inner;\n\npub use inner::add_base;\n",
    );
    let implementation = dir.write(
        "target/src/inner.rs",
        "pub fn add_base(x: i32) -> i32 {\n    littler::base() + x\n}\n",
    );
    let tests_source = "\
#[test]
fn cases() {
    assert_eq!(add_base(2), 42);
    assert_eq!(add_base(-1), 39);
}
";
    let source = fs::read_to_string(&implementation).unwrap();
    let (parsed, tests) = parse(&source, "add_base", tests_source);
    let options = ExecutionOptions {
        manifest_path: Some(dir.0.join("target").join("Cargo.toml")),
        sample_stated: false,
        timeout_ms: 300,
    };
    let section = run(
        &parsed.signature,
        &source,
        &implementation,
        &tests,
        None,
        &options,
    );
    let ExecutionSection::Ran(results) = section else {
        panic!("expected a completed run, got {section:?}");
    };
    assert_eq!(results.path, ExecutionPath::CrateDependency);
    assert_eq!(results.tested_agreeing(), 2);
}

/// A recorded execution result over a small analysis, so the
/// section's text and JSON shapes are pinned byte-for-byte without
/// paying for a harness build in the golden test.
fn recorded_analysis() -> Analysis {
    use contract_lens::candidate::generate;
    use contract_lens::execute::{
        CandidateAgreement, CandidateDisagreement, ExecutionResults, SampledPoint, TestedPoint,
    };

    let source = "fn f(x: bool) -> bool {\n    x\n}\n";
    let tests_source = "#[test]\nfn cases() {\n    assert_eq!(f(true), true);\n}\n";
    let (implementation, tests) = parse(source, "f", tests_source);
    let space = generate(1, 7, 100_000);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let mut analysis = analyze(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &tests,
        &[],
        &space,
    );
    let tested = vec![
        TestedPoint {
            inputs: vec![Value::Bool(true)],
            expected: Value::Bool(true),
            negative: false,
            outcome: PointOutcome::Returned {
                output: Value::Bool(true),
            },
        },
        TestedPoint {
            inputs: vec![Value::Bool(false)],
            expected: Value::Bool(true),
            negative: false,
            outcome: PointOutcome::Returned {
                output: Value::Bool(false),
            },
        },
        TestedPoint {
            inputs: vec![Value::Bool(true)],
            expected: Value::Bool(false),
            negative: true,
            outcome: PointOutcome::Panic {
                message: "boom".to_owned(),
            },
        },
        TestedPoint {
            inputs: vec![Value::Bool(false)],
            expected: Value::Bool(false),
            negative: false,
            outcome: PointOutcome::Timeout { timeout_ms: 5000 },
        },
    ];
    analysis.execution = Some(ExecutionSection::Ran(Box::new(ExecutionResults {
        path: ExecutionPath::SelfContained,
        tested,
        samples: vec![SampledPoint {
            inputs: vec![Value::Bool(true)],
            outcome: PointOutcome::Returned {
                output: Value::Bool(false),
            },
        }],
        samples_note: Some("sampling was capped for this recording".to_owned()),
        candidate: Some(CandidateAgreement {
            compared_points: 2,
            agrees: false,
            first_disagreement: Some(CandidateDisagreement {
                inputs: vec![Value::Bool(false)],
                candidate_output: Value::Bool(false),
                outcome: PointOutcome::Returned {
                    output: Value::Bool(true),
                },
            }),
        }),
    })));
    analysis
}

#[test]
fn execution_section_shape_matches_goldens() {
    let analysis = recorded_analysis();
    let mut text = Vec::new();
    report::write_text(&mut text, &analysis).unwrap();
    check_golden("execution-section", "txt", &text);
    let mut json = Vec::new();
    report::write_json(&mut json, &analysis).unwrap();
    check_golden("execution-section", "json", &json);
}

fn check_golden(name: &str, extension: &str, actual: &[u8]) {
    let golden = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/golden")
        .join(format!("{name}.{extension}"));
    if env::var_os("UPDATE_GOLDEN").is_some() {
        fs::write(&golden, actual).unwrap();
        return;
    }
    let expected = fs::read(&golden).unwrap_or_else(|error| {
        panic!(
            "missing golden {} ({error}); generate it with UPDATE_GOLDEN=1",
            golden.display()
        )
    });
    assert!(
        expected == actual,
        "golden mismatch for {name} ({extension}); if this change is deliberate, \
         regenerate with UPDATE_GOLDEN=1 and review the diff\nexpected:\n{}\nactual:\n{}",
        String::from_utf8_lossy(&expected),
        String::from_utf8_lossy(actual),
    );
}
