//! Opt-in execution of the target function (redesign D24).
//!
//! Nothing in this module runs unless the caller explicitly asks:
//! the CLI gates it behind `--execute`. When it runs, a throwaway
//! harness crate is generated in a scratch directory and the target
//! function is executed there, once per sampled point, each time in
//! its own process with a timeout. Two harness shapes exist:
//!
//! - *Self-contained*: the harness `include!`s the implementation
//!   file, for implementations that compile on their own.
//! - *Crate*: the harness depends on the target crate by path and
//!   calls the public function, so the target's toolchain, edition
//!   and dependencies apply through cargo. The target crate is
//!   never modified.
//!
//! The sampled points are the readable test cases' inputs. Untested
//! points of a *stated* domain may be added behind their own
//! option; rows of an inferred domain are never sampled, because
//! they are interval representatives of the candidate class, not
//! points the code ever named, and a measurement at a
//! representative is not a claim about the function on the whole
//! interval.
//!
//! The results are an additional section of the report model. They
//! never replace or alter the static conformance verdict.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use serde::Serialize;

use crate::analyzer::SufficiencyEvidence;
use crate::contract::{TestCase, is_false};
use crate::ir::{ArgShape, Body, FloatPoint, RecordForm, SeqForm, Signature, Ty, Value};
use crate::semantics::{assignments, eval};

/// Default per-point timeout for execution, in milliseconds.
pub const DEFAULT_TIMEOUT_MS: u64 = 5_000;

/// How long a harness build may take before execution is given up
/// as unavailable. Building a path dependency the first time can
/// legitimately take minutes; the bound exists so a stuck build
/// cannot hang the CLI forever.
const BUILD_TIMEOUT: Duration = Duration::from_secs(600);

/// Upper bound on additionally sampled untested points, so a wide
/// stated domain cannot turn one run into thousands of processes.
const MAX_SAMPLED_POINTS: usize = 256;

/// Upper bound on candidate call paths tried for the crate harness.
const MAX_PATH_ATTEMPTS: usize = 4;

/// Poll interval while waiting on a child process.
const POLL_INTERVAL: Duration = Duration::from_millis(5);

/// Marker the harness prints before a measured output.
const OUTPUT_MARKER: &str = "CL_OUT ";
/// Marker the harness prints before a panic message.
const PANIC_MARKER: &str = "CL_PANIC ";

/// How execution was requested: which harness shape, whether
/// stated-domain points are sampled, and the per-point timeout.
#[derive(Debug, Clone)]
pub struct ExecutionOptions {
    /// Path to the target crate's `Cargo.toml`. When present, the
    /// crate harness is used; when absent, the self-contained one.
    pub manifest_path: Option<PathBuf>,
    /// Also execute untested points of stated domains and report
    /// the measured outputs as samples.
    pub sample_stated: bool,
    /// Per-point timeout in milliseconds.
    pub timeout_ms: u64,
}

impl Default for ExecutionOptions {
    fn default() -> Self {
        Self {
            manifest_path: None,
            sample_stated: false,
            timeout_ms: DEFAULT_TIMEOUT_MS,
        }
    }
}

/// The outcome of an execution run, as an additional report
/// section. Absent from the report unless execution was requested.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ExecutionSection {
    /// Execution could not run at all; the reason summarises why
    /// (a harness that does not compile, a generic target, no
    /// points to run, ...). This is not a conformance failure.
    Unavailable {
        /// Why execution was unavailable.
        reason: String,
    },
    /// Execution ran; per-point outcomes follow.
    ///
    /// Boxed so the unavailable reason does not pay for the results.
    Ran(Box<ExecutionResults>),
}

/// Which harness shape produced the results.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ExecutionPath {
    /// The harness included the implementation file directly.
    SelfContained,
    /// The harness depended on the target crate by path.
    CrateDependency,
}

impl ExecutionPath {
    /// Wording naming this harness shape in text reports.
    #[must_use]
    pub fn describe(self) -> &'static str {
        match self {
            Self::SelfContained => "generated harness including the implementation file",
            Self::CrateDependency => "generated harness depending on the target crate by path",
        }
    }
}

/// Per-point results of a completed execution run.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ExecutionResults {
    /// Which harness shape produced these results.
    pub path: ExecutionPath,
    /// One row per readable test case, in suite order, with exact
    /// duplicates removed.
    pub tested: Vec<TestedPoint>,
    /// Rows for additionally sampled untested points of a stated
    /// domain, in domain order. Empty unless stated-domain
    /// sampling was requested and applied; omitted from JSON
    /// when empty.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub samples: Vec<SampledPoint>,
    /// Why stated-domain sampling was limited or skipped, when it
    /// was requested but did not fully apply. Omitted from JSON
    /// when absent.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub samples_note: Option<String>,
    /// Agreement between the measured outputs and the unique
    /// candidate behavior pinned by the realisability and
    /// sufficiency checks, when they pinned one. Omitted from
    /// JSON when there is no unique candidate.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub candidate: Option<CandidateAgreement>,
}

impl ExecutionResults {
    /// How many tested points agree with their test case.
    #[must_use]
    pub fn tested_agreeing(&self) -> usize {
        self.tested.iter().filter(|point| point.agrees()).count()
    }
}

/// One readable test case and what executing it did.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TestedPoint {
    /// Arguments of the test case, in signature order.
    pub inputs: Vec<Value>,
    /// Output the test requires (or excludes, when negative).
    pub expected: Value,
    /// The test is a negative expectation (`assert_ne!`): it is
    /// met when the function does *not* produce `expected`.
    /// Omitted from JSON when false.
    #[serde(skip_serializing_if = "is_false")]
    pub negative: bool,
    /// What the call did.
    pub outcome: PointOutcome,
}

impl TestedPoint {
    /// Whether the outcome meets the test case: a returned output
    /// equal to the expected value (or, for a negative case,
    /// different from the excluded value). A panic or a timeout
    /// never meets a test case.
    #[must_use]
    pub fn agrees(&self) -> bool {
        match &self.outcome {
            PointOutcome::Returned { output } => {
                if self.negative {
                    output != &self.expected
                } else {
                    output == &self.expected
                }
            }
            PointOutcome::Panic { .. } | PointOutcome::Timeout { .. } => false,
        }
    }
}

/// One additionally sampled untested point and its measured
/// outcome. A sample is a concrete point: the output is what the
/// function produced at exactly that point, and claims nothing
/// about neighbouring values.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SampledPoint {
    /// Arguments of the sampled point, in signature order.
    pub inputs: Vec<Value>,
    /// What the call did.
    pub outcome: PointOutcome,
}

/// What one executed call did.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PointOutcome {
    /// The call returned this output.
    Returned {
        /// The measured output.
        output: Value,
    },
    /// The call panicked; the row records the panic message.
    Panic {
        /// The panic payload rendered as text, or a note that the
        /// harness process ended without reporting one.
        message: String,
    },
    /// The call did not finish within the per-point timeout and
    /// its process was killed.
    Timeout {
        /// The timeout that expired, in milliseconds.
        timeout_ms: u64,
    },
}

/// Agreement between the measured outputs and the unique candidate
/// behavior, over the sampled points that lie in the analysis
/// domain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CandidateAgreement {
    /// Sampled points that have a candidate output to compare
    /// against.
    pub compared_points: usize,
    /// Whether every compared point agreed.
    pub agrees: bool,
    /// The first point where measurement and candidate disagreed,
    /// when any. Omitted from JSON when absent.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub first_disagreement: Option<CandidateDisagreement>,
}

/// The first sampled point where the measured behavior left the
/// unique candidate behavior.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CandidateDisagreement {
    /// Arguments of the point, in signature order.
    pub inputs: Vec<Value>,
    /// Output of the unique candidate at this point.
    pub candidate_output: Value,
    /// What the call did instead.
    pub outcome: PointOutcome,
}

/// The unique candidate's output per domain row, as a map from
/// inputs to output, when the sufficiency evidence pins exactly
/// one behavior. `None` for ambiguous, unknown, or unsupported
/// sufficiency — there is then nothing to compare execution
/// against.
#[must_use]
pub fn candidate_outputs(
    signature: &Signature,
    evidence: Option<&SufficiencyEvidence>,
) -> Option<BTreeMap<Vec<Value>, Value>> {
    let outputs: Vec<Value> = match evidence {
        Some(SufficiencyEvidence::Unique(representative)) => representative
            .truth_table
            .iter()
            .copied()
            .map(Value::Bool)
            .collect(),
        Some(SufficiencyEvidence::UniqueValued(representative)) => representative.outputs.clone(),
        Some(SufficiencyEvidence::Ambiguous(_)) | None => return None,
    };
    let rows = domain_rows(signature);
    if outputs.len() != rows.len() {
        return None;
    }
    Some(rows.into_iter().zip(outputs).collect())
}

fn row_enumerated(ty: &Ty) -> bool {
    match ty {
        Ty::Option(inner) if inner.is_bool() || ty.is_flat_option() => true,
        Ty::Option(_)
        | Ty::Result { .. }
        | Ty::Str
        | Ty::String
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Slice { .. }
        | Ty::Record { .. } => false,
        Ty::Bool | Ty::Int { .. } | Ty::Enum { .. } | Ty::Unit => true,
    }
}

/// The analysis domain rows, in the order candidate behaviors are
/// tabulated: every assignment of the parameter types, filtered
/// by the signature's precondition when one was read.
fn domain_rows(signature: &Signature) -> Vec<Vec<Value>> {
    // `Option` of an integer and `Result` are not point domains.
    // Enumerating them would ask [`Ty::values`] for a list it does
    // not have.
    if signature.param_types().iter().any(|ty| !row_enumerated(ty)) {
        return Vec::new();
    }
    let rows = assignments(signature.param_types());
    match signature.precondition() {
        Some(precondition) => rows
            .into_iter()
            .filter(|row| eval(precondition, row))
            .collect(),
        None => rows,
    }
}

/// Tests that stay inside the function domain for `--execute`.
///
/// An unguarded literal slice index puts every shorter slice outside
/// the domain. The analyzer already records those as skipped tests.
/// Execution drops them and does not record the skip again: running
/// one would panic on the index. A body that did not parse, or an
/// index walk that cannot decide a floor, leaves the suite unchanged.
#[must_use]
pub fn tests_inside_domain(
    signature: &Signature,
    body: Option<&Body>,
    tests: &[TestCase],
) -> Vec<TestCase> {
    let Some(body) = body else {
        return tests.to_vec();
    };
    let Ok(plans) = crate::depend::index_plans(signature, body) else {
        return tests.to_vec();
    };
    let floors = crate::depend::domain_floors(&plans);
    crate::depend::without_short_slices(&floors, tests).0
}

/// Executes the target function on the sampled points and returns
/// the report section. Every failure to run — an uncompilable
/// harness, a generic target, no points — is an
/// [`ExecutionSection::Unavailable`] with the reason, never a
/// panic and never a conformance verdict.
///
/// `tests` are the readable test cases; their inputs are always
/// sampled. `candidate` is the unique candidate's outputs per
/// domain row, from [`candidate_outputs`], when one was pinned.
#[must_use]
pub fn run(
    signature: &Signature,
    implementation_source: &str,
    implementation_path: &Path,
    tests: &[TestCase],
    candidate: Option<&BTreeMap<Vec<Value>, Value>>,
    options: &ExecutionOptions,
) -> ExecutionSection {
    if let Some(reason) = generic_target_reason(implementation_source, signature.name()) {
        return ExecutionSection::Unavailable { reason };
    }
    // Structs stay field paths. The harness does not rebuild
    // `Point { .. }`. Tuples, arrays, and one shared reference are
    // rebuilt from their shapes when the call is rendered.
    if signature.arg_shapes.iter().any(ArgShape::contains_struct) {
        return ExecutionSection::Unavailable {
            reason: STRUCT_HARNESS_REASON.to_owned(),
        };
    }
    let tested = dedupe_tests(tests);
    let (samples, samples_note) = if options.sample_stated {
        stated_samples(signature, &tested)
    } else {
        (Vec::new(), None)
    };
    let mut points: Vec<Vec<Value>> = tested.iter().map(|test| test.inputs.clone()).collect();
    points.extend(samples.iter().cloned());
    if points.is_empty() {
        return ExecutionSection::Unavailable {
            reason: "there are no points to execute: the suite has no readable test cases and no \
                 stated-domain points were sampled"
                .to_owned(),
        };
    }
    let timeout = Duration::from_millis(options.timeout_ms);
    let (path, outcomes) = match options.manifest_path.as_deref() {
        Some(manifest) => {
            match run_crate(signature, implementation_path, manifest, &points, timeout) {
                Ok(outcomes) => (ExecutionPath::CrateDependency, outcomes),
                Err(reason) => return ExecutionSection::Unavailable { reason },
            }
        }
        None => match run_self_contained(signature, implementation_path, &points, timeout) {
            Ok(outcomes) => (ExecutionPath::SelfContained, outcomes),
            Err(reason) => return ExecutionSection::Unavailable { reason },
        },
    };
    let (tested_outcomes, sample_outcomes) = outcomes.split_at(tested.len());
    let tested_points: Vec<TestedPoint> = tested
        .into_iter()
        .zip(tested_outcomes.iter())
        .map(|(test, outcome)| TestedPoint {
            inputs: test.inputs,
            expected: test.expected,
            negative: test.negative,
            outcome: outcome.clone(),
        })
        .collect();
    let sampled_points: Vec<SampledPoint> = samples
        .into_iter()
        .zip(sample_outcomes.iter())
        .map(|(inputs, outcome)| SampledPoint {
            inputs,
            outcome: outcome.clone(),
        })
        .collect();
    let candidate = candidate.map(|outputs| {
        compare_candidate(
            outputs,
            tested_points.iter().map(point_view).chain(
                sampled_points
                    .iter()
                    .map(|point| (&point.inputs, &point.outcome)),
            ),
        )
    });
    ExecutionSection::Ran(Box::new(ExecutionResults {
        path,
        tested: tested_points,
        samples: sampled_points,
        samples_note,
        candidate,
    }))
}

fn point_view(point: &TestedPoint) -> (&Vec<Value>, &PointOutcome) {
    (&point.inputs, &point.outcome)
}

/// Compares measured outcomes against the unique candidate's
/// outputs on the points that lie in the analysis domain.
fn compare_candidate<'a>(
    outputs: &BTreeMap<Vec<Value>, Value>,
    points: impl Iterator<Item = (&'a Vec<Value>, &'a PointOutcome)>,
) -> CandidateAgreement {
    let mut compared_points = 0_usize;
    let mut first_disagreement = None;
    for (inputs, outcome) in points {
        let Some(candidate_output) = outputs.get(inputs) else {
            continue;
        };
        compared_points = compared_points.saturating_add(1);
        let agrees =
            matches!(outcome, PointOutcome::Returned { output } if output == candidate_output);
        if !agrees && first_disagreement.is_none() {
            first_disagreement = Some(CandidateDisagreement {
                inputs: inputs.clone(),
                candidate_output: candidate_output.clone(),
                outcome: outcome.clone(),
            });
        }
    }
    CandidateAgreement {
        compared_points,
        agrees: first_disagreement.is_none(),
        first_disagreement,
    }
}

/// Removes exact duplicate test cases (same inputs, same expected
/// value, same polarity), keeping the first occurrence of each.
fn dedupe_tests(tests: &[TestCase]) -> Vec<TestCase> {
    let mut seen = BTreeSet::new();
    tests
        .iter()
        .filter(|test| seen.insert((test.inputs.clone(), test.expected.clone(), test.negative)))
        .cloned()
        .collect()
}

/// The untested points of a stated domain, and a note when
/// sampling did not fully apply.
///
/// Sampling is all-or-nothing across integer parameters: when any
/// integer parameter's domain is inferred, its rows are interval
/// representatives of the candidate class rather than points the
/// code stated, so nothing is sampled and the note says why.
/// Finite parameter types contribute their exact values.
fn stated_samples(signature: &Signature, tested: &[TestCase]) -> (Vec<Vec<Value>>, Option<String>) {
    for (param, ty) in signature.params().iter().zip(signature.param_types()) {
        if ty.inferred_domain().is_some() {
            return (
                Vec::new(),
                Some(format!(
                    "no untested points were sampled: parameter `{param}` has an inferred \
                     domain, whose rows are interval representatives, and a measurement at a \
                     representative does not speak for the function on the interval"
                )),
            );
        }
    }
    let tested_inputs: BTreeSet<&[Value]> =
        tested.iter().map(|test| test.inputs.as_slice()).collect();
    let untested: Vec<Vec<Value>> = domain_rows(signature)
        .into_iter()
        .filter(|row| !tested_inputs.contains(row.as_slice()))
        .collect();
    if untested.len() > MAX_SAMPLED_POINTS {
        let total = untested.len();
        let kept: Vec<Vec<Value>> = untested.into_iter().take(MAX_SAMPLED_POINTS).collect();
        return (
            kept,
            Some(format!(
                "sampling was capped: {total} untested points in the stated domain, of which \
                 the first {MAX_SAMPLED_POINTS} in domain order were executed"
            )),
        );
    }
    (untested, None)
}

/// Why a generic target cannot be executed, when the target
/// declaration in the source has generic parameters.
///
/// The frontend admits only plain signatures, so a generic target
/// normally fails before execution is reached; this guard keeps
/// the executor's own boundary honest for direct callers. A
/// generic function could only run monomorphised at concrete
/// types, and the readable tests are read against a plain
/// signature, so they never determine the type parameters.
fn generic_target_reason(source: &str, target: &str) -> Option<String> {
    let file = syn::parse_file(source).ok()?;
    let function = file.items.iter().find_map(|item| match item {
        syn::Item::Fn(function) if function.sig.ident == target => Some(function),
        _ => None,
    })?;
    let generics = &function.sig.generics;
    if generics.params.is_empty() && generics.where_clause.is_none() {
        return None;
    }
    Some(format!(
        "the target function `{target}` is generic; execution would need concrete types for \
         its type parameters, and the readable tests do not determine them"
    ))
}

/// A scratch directory for one execution run, removed on drop.
struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new() -> Result<Self, String> {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let base = env::temp_dir();
        loop {
            let count = COUNTER.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!(
                "contract-lens-execute-{}-{count}",
                std::process::id()
            ));
            match fs::create_dir(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => {
                    return Err(format!(
                        "the harness scratch directory {} could not be created: {error}",
                        dir.display()
                    ));
                }
            }
        }
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// The cargo program: the one that built this binary when known,
/// else `cargo` from `PATH`.
fn cargo_program() -> OsString {
    env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"))
}

/// How a waited-on child ended.
enum Waited {
    /// The child exited with this status.
    Exited(ExitStatus),
    /// The timeout expired; the child was killed.
    TimedOut,
}

/// Waits for a child, polling, and kills it once `timeout` passes.
fn wait_for(child: &mut Child, timeout: Duration) -> std::io::Result<Waited> {
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(Waited::Exited(status));
        }
        if start.elapsed() >= timeout {
            child.kill()?;
            child.wait()?;
            return Ok(Waited::TimedOut);
        }
        std::thread::sleep(POLL_INTERVAL);
    }
}

/// Runs a command with stdout and stderr redirected to files (so a
/// verbose or chatty child cannot deadlock on a full pipe), waits
/// at most `timeout`, and returns its exit status.
fn run_captured(
    command: &mut Command,
    stdout_path: &Path,
    stderr_path: &Path,
    timeout: Duration,
) -> Result<ExitStatus, String> {
    let stdout_file = fs::File::create(stdout_path)
        .map_err(|error| format!("could not create {}: {error}", stdout_path.display()))?;
    let stderr_file = fs::File::create(stderr_path)
        .map_err(|error| format!("could not create {}: {error}", stderr_path.display()))?;
    let mut child = command
        .stdout(Stdio::from(stdout_file))
        .stderr(Stdio::from(stderr_file))
        .spawn()
        .map_err(|error| {
            format!(
                "could not start {}: {error}",
                command.get_program().to_string_lossy()
            )
        })?;
    match wait_for(&mut child, timeout) {
        Ok(Waited::Exited(status)) => Ok(status),
        Ok(Waited::TimedOut) => Err(format!(
            "the command did not finish within {} seconds",
            timeout.as_secs()
        )),
        Err(error) => Err(format!("waiting on the command failed: {error}")),
    }
}

/// Reads a file the harness or cargo wrote, tolerating its absence.
fn read_log(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_default()
}

/// Summarises a failed build from its captured stderr.
///
/// Cargo's progress line ends with `\r`, so a diagnostic can share a
/// `\n` line with the progress bar. Split on either, then keep one
/// line: the first rustc `error[E…]` line, otherwise the first
/// `error` line, otherwise the last non-empty line. The line is
/// truncated so the report stays readable.
fn summarize_compiler_errors(stderr: &str) -> String {
    let lines: Vec<&str> = stderr
        .split(['\n', '\r'])
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect();
    let line = lines
        .iter()
        .find(|line| line.starts_with("error["))
        .or_else(|| lines.iter().find(|line| line.starts_with("error")))
        .or_else(|| lines.last())
        .copied()
        .unwrap_or("unknown compiler error");
    line.chars().take(240).collect()
}

/// Builds the harness crate in `dir` and returns the binary path.
/// `working_dir` is where cargo runs, which is how the crate
/// harness inherits the target crate's toolchain file.
fn build_harness(dir: &Path, working_dir: &Path) -> Result<PathBuf, String> {
    let stderr_path = dir.join("build.log");
    let mut command = Command::new(cargo_program());
    command
        .arg("build")
        .arg("--manifest-path")
        .arg(dir.join("Cargo.toml"))
        .current_dir(working_dir)
        .env("CARGO_TARGET_DIR", dir.join("target"))
        .env("CARGO_TERM_COLOR", "never")
        .stdout(Stdio::null());
    let status = run_captured(
        &mut command,
        &dir.join("build.out"),
        &stderr_path,
        BUILD_TIMEOUT,
    )
    .map_err(|reason| format!("the harness build failed to run: {reason}"))?;
    if !status.success() {
        return Err(format!(
            "the harness did not compile: {}",
            summarize_compiler_errors(&read_log(&stderr_path))
        ));
    }
    Ok(dir
        .join("target")
        .join("debug")
        .join(format!("contract-lens-harness{}", env::consts::EXE_SUFFIX)))
}

/// Executes one point in its own harness process, bounded by the
/// per-point timeout. A hang becomes a timeout row and a crash a
/// panic row, so one bad point never ends the run.
fn run_point(
    binary: &Path,
    dir: &Path,
    index: usize,
    timeout: Duration,
    timeout_ms: u64,
    return_ty: &Ty,
) -> PointOutcome {
    let log_path = dir.join("point.log");
    let Ok(log_file) = fs::File::create(&log_path) else {
        return PointOutcome::Panic {
            message: format!("could not create {}", log_path.display()),
        };
    };
    let spawned = Command::new(binary)
        .arg(index.to_string())
        .current_dir(dir)
        .stdout(Stdio::from(log_file))
        .stderr(Stdio::null())
        .spawn();
    let mut child = match spawned {
        Ok(child) => child,
        Err(error) => {
            return PointOutcome::Panic {
                message: format!("the harness process could not be started: {error}"),
            };
        }
    };
    match wait_for(&mut child, timeout) {
        Ok(Waited::TimedOut) => PointOutcome::Timeout { timeout_ms },
        Ok(Waited::Exited(status)) => interpret_point_log(&read_log(&log_path), status, return_ty),
        Err(error) => PointOutcome::Panic {
            message: format!("waiting on the harness process failed: {error}"),
        },
    }
}

/// Reads a finished point's outcome from its log: the last marker
/// line the harness printed. Target code may print its own output
/// before the marker; a process that ended with no marker (an
/// abort, a stack overflow) is recorded as a panic row.
fn interpret_point_log(log: &str, status: ExitStatus, return_ty: &Ty) -> PointOutcome {
    for line in log.lines().rev() {
        if let Some(text) = line.strip_prefix(OUTPUT_MARKER) {
            return match parse_output(text.trim(), return_ty) {
                Some(output) => PointOutcome::Returned { output },
                None => PointOutcome::Panic {
                    message: format!(
                        "the harness reported an output that does not parse as {}: {}",
                        return_ty.rust_source(),
                        text.trim()
                    ),
                },
            };
        }
        if let Some(message) = line.strip_prefix(PANIC_MARKER) {
            return PointOutcome::Panic {
                message: message.trim().to_owned(),
            };
        }
    }
    PointOutcome::Panic {
        message: format!("the harness process exited ({status}) without reporting a result"),
    }
}

/// Parses a measured output back into a value of the return type.
fn parse_output(text: &str, return_ty: &Ty) -> Option<Value> {
    match return_ty {
        Ty::Bool => match text {
            "true" => Some(Value::Bool(true)),
            "false" => Some(Value::Bool(false)),
            _ => None,
        },
        Ty::Int { name, .. } => {
            let limits = crate::ir::integer_type_bounds(name)?;
            let value = text.parse::<i128>().ok()?;
            limits.contains(value).then_some(Value::Int(value))
        }
        Ty::Option(_) => match text {
            "None" => Some(Value::Option(None)),
            "Some(true)" => Some(Value::Option(Some(true))),
            "Some(false)" => Some(Value::Option(Some(false))),
            _ => None,
        },
        Ty::Enum { name, variants } => variants
            .iter()
            .any(|variant| text == format!("{name}::{variant}"))
            .then(|| Value::Variant(text.to_owned())),
        Ty::Char => parse_char_output(text),
        Ty::String | Ty::Str => parse_string_output(text),
        Ty::Float { width } => FloatPoint::parse_finite(text, *width).map(Value::Float),
        Ty::Record {
            name,
            fields,
            form: RecordForm::Struct,
        } => parse_record_output(text, name, fields),
        Ty::Record {
            fields,
            form: RecordForm::Tuple,
            ..
        } => parse_tuple_output(text, fields),
        // A slice, `Result`, or unit return is rejected before a
        // harness is built.
        Ty::Slice { .. } | Ty::Result { .. } | Ty::Unit => None,
    }
}

/// Parses `Pair { lo: -5, hi: 0 }` back into a record value.
fn parse_record_output(text: &str, name: &str, fields: &[(String, Ty)]) -> Option<Value> {
    let parsed: syn::Expr = syn::parse_str(text).ok()?;
    let syn::Expr::Struct(literal) = parsed else {
        return None;
    };
    if literal.rest.is_some() || literal.qself.is_some() || !literal.attrs.is_empty() {
        return None;
    }
    let ident = literal.path.get_ident()?;
    if ident != name || literal.fields.len() != fields.len() {
        return None;
    }
    let mut values = Vec::with_capacity(fields.len());
    for (field_name, field_ty) in fields {
        let mut found = None;
        for field in &literal.fields {
            let syn::Member::Named(member) = &field.member else {
                return None;
            };
            if member != field_name {
                continue;
            }
            if found.is_some() {
                return None;
            }
            found = Some(&field.expr);
        }
        values.push((field_name.clone(), value_from_expr(found?, field_ty)?));
    }
    Some(Value::Record {
        name: name.to_owned(),
        fields: values,
        form: RecordForm::Struct,
    })
}

/// Parses `(2, true)` back into a tuple record.
fn parse_tuple_output(text: &str, fields: &[(String, Ty)]) -> Option<Value> {
    let parsed: syn::Expr = syn::parse_str(text).ok()?;
    let syn::Expr::Tuple(tuple) = parsed else {
        return None;
    };
    if tuple.elems.len() != fields.len() {
        return None;
    }
    let mut values = Vec::with_capacity(fields.len());
    for ((field_name, field_ty), element) in fields.iter().zip(&tuple.elems) {
        values.push((field_name.clone(), value_from_expr(element, field_ty)?));
    }
    Some(Value::Record {
        name: String::new(),
        fields: values,
        form: RecordForm::Tuple,
    })
}

/// Parses a `String` printed with `{:?}`.
fn parse_string_output(text: &str) -> Option<Value> {
    let parsed: syn::Expr = syn::parse_str(text).ok()?;
    let syn::Expr::Lit(literal) = parsed else {
        return None;
    };
    let syn::Lit::Str(value) = &literal.lit else {
        return None;
    };
    Some(Value::Str(value.value()))
}

fn value_from_expr(expr: &syn::Expr, ty: &Ty) -> Option<Value> {
    let expr = match expr {
        syn::Expr::Paren(paren) if paren.attrs.is_empty() => paren.expr.as_ref(),
        other => other,
    };
    match ty {
        Ty::Bool => {
            let syn::Expr::Lit(literal) = expr else {
                return None;
            };
            let syn::Lit::Bool(value) = &literal.lit else {
                return None;
            };
            Some(Value::Bool(value.value()))
        }
        Ty::Int { name, .. } => {
            let limits = crate::ir::integer_type_bounds(name)?;
            let value = expr_int(expr, name)?;
            limits.contains(value).then_some(Value::Int(value))
        }
        Ty::Char => {
            let syn::Expr::Lit(literal) = expr else {
                return None;
            };
            let syn::Lit::Char(ch) = &literal.lit else {
                return None;
            };
            Some(Value::Char(ch.value()))
        }
        Ty::Str => {
            let syn::Expr::Lit(literal) = expr else {
                return None;
            };
            let syn::Lit::Str(value) = &literal.lit else {
                return None;
            };
            Some(Value::Str(value.value()))
        }
        Ty::Option(inner) if inner.is_bool() => option_bool_expr(expr),
        Ty::Enum { name, variants } => enum_expr(expr, name, variants),
        _ => None,
    }
}

fn option_bool_expr(expr: &syn::Expr) -> Option<Value> {
    match expr {
        syn::Expr::Path(path) if path.path.is_ident("None") => Some(Value::Option(None)),
        syn::Expr::Call(call) if call.args.len() == 1 && expr_is_some(&call.func) => {
            let arg = call.args.first()?;
            let syn::Expr::Lit(literal) = arg else {
                return None;
            };
            let syn::Lit::Bool(value) = &literal.lit else {
                return None;
            };
            Some(Value::Option(Some(value.value())))
        }
        _ => None,
    }
}

fn expr_is_some(expr: &syn::Expr) -> bool {
    matches!(expr, syn::Expr::Path(path) if path.path.is_ident("Some"))
}

fn enum_expr(expr: &syn::Expr, name: &str, variants: &[String]) -> Option<Value> {
    let syn::Expr::Path(path) = expr else {
        return None;
    };
    let mut segments = path.path.segments.iter();
    let qualifier = segments.next()?;
    let variant = segments.next()?;
    if segments.next().is_some() || qualifier.ident != name {
        return None;
    }
    let variant = variant.ident.to_string();
    variants
        .iter()
        .any(|declared| declared == &variant)
        .then(|| Value::Variant(format!("{name}::{variant}")))
}

fn expr_int(expr: &syn::Expr, name: &str) -> Option<i128> {
    match expr {
        syn::Expr::Unary(unary)
            if unary.attrs.is_empty() && matches!(unary.op, syn::UnOp::Neg(_)) =>
        {
            expr_int(&unary.expr, name).and_then(i128::checked_neg)
        }
        syn::Expr::Lit(literal) if literal.attrs.is_empty() => {
            let syn::Lit::Int(value) = &literal.lit else {
                return None;
            };
            let suffix = value.suffix();
            if !suffix.is_empty() && suffix != name {
                return None;
            }
            value.base10_parse().ok()
        }
        _ => None,
    }
}

/// Reads a `char` literal printed with `{:?}`.
fn parse_char_output(text: &str) -> Option<Value> {
    let parsed: syn::Expr = syn::parse_str(text).ok()?;
    let syn::Expr::Lit(literal) = parsed else {
        return None;
    };
    let syn::Lit::Char(ch) = &literal.lit else {
        return None;
    };
    Some(Value::Char(ch.value()))
}

/// Runs every point through an already-built harness binary.
fn run_all_points(
    binary: &Path,
    dir: &Path,
    points: &[Vec<Value>],
    timeout: Duration,
    timeout_ms: u64,
    return_ty: &Ty,
) -> Vec<PointOutcome> {
    points
        .iter()
        .enumerate()
        .map(|(index, _)| run_point(binary, dir, index, timeout, timeout_ms, return_ty))
        .collect()
}

/// The self-contained path: the harness includes the
/// implementation file and calls the target by name.
fn run_self_contained(
    signature: &Signature,
    implementation_path: &Path,
    points: &[Vec<Value>],
    timeout: Duration,
) -> Result<Vec<PointOutcome>, String> {
    let scratch = ScratchDir::new()?;
    let dir = scratch.path();
    let absolute = fs::canonicalize(implementation_path).map_err(|error| {
        format!(
            "the implementation file {} could not be located: {error}",
            implementation_path.display()
        )
    })?;
    write_harness_crate(dir, None)?;
    let call = signature.name().to_owned();
    let main = harness_main(Some(&absolute), &call, signature, points)?;
    fs::write(dir.join("src").join("main.rs"), main)
        .map_err(|error| format!("could not write the harness source: {error}"))?;
    let binary = build_harness(dir, dir)?;
    Ok(run_all_points(
        &binary,
        dir,
        points,
        timeout,
        timeout.as_millis().try_into().unwrap_or(u64::MAX),
        signature.return_ty(),
    ))
}

/// Writes the harness crate's manifest and source directory. The
/// manifest declares its own empty workspace so the harness never
/// joins a workspace an ancestor directory might define.
fn write_harness_crate(dir: &Path, dependency: Option<(&str, &Path)>) -> Result<(), String> {
    let mut manifest = String::from(
        "[package]\nname = \"contract-lens-harness\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[workspace]\n",
    );
    if let Some((crate_name, crate_dir)) = dependency {
        // Writing into a String is infallible.
        let _ = writeln!(
            manifest,
            "\n[dependencies]\n{crate_name} = {{ path = {:?} }}",
            crate_dir.display().to_string()
        );
    }
    fs::create_dir_all(dir.join("src"))
        .map_err(|error| format!("could not create the harness directory: {error}"))?;
    fs::write(dir.join("Cargo.toml"), manifest)
        .map_err(|error| format!("could not write the harness manifest: {error}"))?;
    Ok(())
}

/// Generates the harness `main.rs`: a table of the sampled points,
/// each evaluated in `catch_unwind` and reported on one marker
/// line. `include` is the implementation file for the
/// self-contained path; `call` is the function name there, or the
/// full crate path for the crate path.
fn harness_main(
    include: Option<&Path>,
    call: &str,
    signature: &Signature,
    points: &[Vec<Value>],
) -> Result<String, String> {
    let mut arms = String::new();
    for (index, inputs) in points.iter().enumerate() {
        let rendered = render_call(call, signature, inputs)?;
        // Writing into a String is infallible.
        let _ = writeln!(arms, "            {index} => {rendered},");
    }
    let mut main = include.map_or_else(String::new, |path| {
        format!("include!({:?});\n\n", path.display().to_string())
    });
    main.push_str("use std::io::Write as _;\n\n");
    main.push_str(
        "fn __cl_panic_message(payload: &(dyn std::any::Any + Send)) -> String {\n    \
         if let Some(message) = payload.downcast_ref::<&str>() {\n        \
         (*message).to_string()\n    \
         } else if let Some(message) = payload.downcast_ref::<String>() {\n        \
         message.clone()\n    \
         } else {\n        \
         \"unknown panic\".to_string()\n    \
         }\n\
         }\n\n",
    );
    main.push_str(
        "fn main() {\n    \
         std::panic::set_hook(Box::new(|_| {}));\n    \
         let Some(index) = std::env::args()\n        \
         .nth(1)\n        \
         .and_then(|arg| arg.parse::<usize>().ok())\n    \
         else {\n        \
         std::process::exit(2);\n    \
         };\n    \
         let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> String {\n        \
         match index {\n",
    );
    main.push_str(&arms);
    main.push_str(
        "            _ => std::process::exit(2),\n        \
         }\n    \
         }));\n    \
         let mut stdout = std::io::stdout().lock();\n    \
         match result {\n        \
         Ok(text) => {\n            \
         let _ = writeln!(stdout, \"",
    );
    main.push_str(OUTPUT_MARKER);
    main.push_str(
        "{text}\");\n        \
         }\n        \
         Err(payload) => {\n            \
         let _ = writeln!(stdout, \"",
    );
    main.push_str(PANIC_MARKER);
    main.push_str(
        "{}\", __cl_panic_message(&*payload));\n        \
         }\n    \
         }\n    \
         let _ = stdout.flush();\n\
         }\n",
    );
    Ok(main)
}

/// Why a struct argument is not executed. Kept verbatim: reports
/// already name this sentence.
const STRUCT_HARNESS_REASON: &str = concat!(
    "struct arguments are expanded into field paths for diagnosis; the harness ",
    "cannot rebuild the struct value"
);

/// Walks flattened analysis values while a shaped argument is rendered.
struct ArgCursor<'a> {
    types: &'a [Ty],
    values: &'a [Value],
    index: usize,
}

impl<'a> ArgCursor<'a> {
    fn next_leaf(&mut self) -> Result<(&'a Ty, &'a Value), String> {
        let ty = self.types.get(self.index).ok_or_else(|| {
            "the harness could not line an expanded argument up with its type".to_owned()
        })?;
        let value = self.values.get(self.index).ok_or_else(|| {
            "the harness could not line an expanded argument up with its value".to_owned()
        })?;
        self.index = self.index.saturating_add(1);
        Ok((ty, value))
    }

    fn finish(&self) -> Result<(), String> {
        if self.index == self.types.len() && self.index == self.values.len() {
            Ok(())
        } else {
            Err(
                "the harness could not line the expanded arguments up with the signature"
                    .to_owned(),
            )
        }
    }
}

/// Renders one call of the target as an expression producing the
/// output's canonical text form, for the harness's point table.
///
/// An unexpanded signature renders one literal per analysis
/// parameter, as before. An expanded signature rebuilds each
/// declared argument: a tuple or array is written as that literal,
/// and a shared reference is passed with `&`.
fn render_call(call: &str, signature: &Signature, inputs: &[Value]) -> Result<String, String> {
    let args = render_arguments(signature, inputs)?;
    let call = format!("{call}({args})");
    Ok(match signature.return_ty() {
        Ty::Bool | Ty::Int { .. } => format!("format!(\"{{}}\", {call})"),
        Ty::Option(_) => format!(
            "match {call} {{ None => \"None\".to_string(), Some(value) => format!(\"Some({{value}})\"), }}"
        ),
        Ty::Enum { name, variants } => {
            let arms = variants
                .iter()
                .map(|variant| format!("{name}::{variant} => \"{name}::{variant}\".to_string()"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("match {call} {{ {arms} }}")
        }
        Ty::Str | Ty::Char | Ty::String | Ty::Float { .. } => {
            format!("format!(\"{{:?}}\", {call})")
        }
        Ty::Slice { .. } => {
            return Err("slice return types have no harness output form".to_owned());
        }
        Ty::Result { .. } => {
            return Err("Result return types have no harness output form".to_owned());
        }
        Ty::Unit => return Err("unit return types have no harness output form".to_owned()),
        Ty::Record {
            name,
            fields,
            form: RecordForm::Struct,
        } => return render_record_call(&call, name, fields),
        Ty::Record {
            fields,
            form: RecordForm::Tuple,
            ..
        } => return render_tuple_call(&call, fields),
    })
}

/// Renders a struct return as text the report can parse back.
///
/// The harness `include!`s the implementation, so private fields are
/// visible. Braces in the format string are doubled so `format!` prints
/// one struct literal.
fn render_record_call(call: &str, name: &str, fields: &[(String, Ty)]) -> Result<String, String> {
    let mut parts = Vec::with_capacity(fields.len());
    let mut args = Vec::with_capacity(fields.len());
    for (field, ty) in fields {
        parts.push(format!("{field}: {{}}"));
        args.push(record_field_expr(field, ty)?);
    }
    let body = parts.join(", ");
    let args = args.join(", ");
    Ok(format!(
        "{{ let value = {call}; format!(\"{name} {{{{ {body} }}}}\", {args}) }}"
    ))
}

/// Renders a tuple return as `(...)` text the report can parse back.
fn render_tuple_call(call: &str, fields: &[(String, Ty)]) -> Result<String, String> {
    let mut parts = Vec::with_capacity(fields.len());
    let mut args = Vec::with_capacity(fields.len());
    for (index, (_, ty)) in fields.iter().enumerate() {
        parts.push("{}");
        args.push(tuple_element_expr(index, ty)?);
    }
    let body = parts.join(", ");
    let args = args.join(", ");
    Ok(format!(
        "{{ let value = {call}; format!(\"({body})\", {args}) }}"
    ))
}

fn tuple_element_expr(index: usize, ty: &Ty) -> Result<String, String> {
    match ty {
        Ty::Bool | Ty::Int { .. } => Ok(format!("value.{index}")),
        Ty::Char | Ty::Str => Ok(format!("format!(\"{{:?}}\", value.{index})")),
        _ => Err(format!(
            "element `{index}` of a returned tuple has no harness output form"
        )),
    }
}

fn record_field_expr(field: &str, ty: &Ty) -> Result<String, String> {
    match ty {
        Ty::Bool | Ty::Int { .. } => Ok(format!("value.{field}")),
        Ty::Char => Ok(format!("format!(\"{{:?}}\", value.{field})")),
        Ty::Option(inner) if inner.is_bool() => Ok(format!(
            "match value.{field} {{ None => \"None\".to_string(), Some(inner) => format!(\"Some({{inner}})\"), }}"
        )),
        Ty::Enum { name, variants } => {
            let arms = variants
                .iter()
                .map(|variant| format!("{name}::{variant} => \"{name}::{variant}\".to_string()"))
                .collect::<Vec<_>>()
                .join(", ");
            Ok(format!("match value.{field} {{ {arms} }}"))
        }
        _ => Err(format!(
            "field `{field}` of a returned struct has no harness output form"
        )),
    }
}

/// Renders the argument list. Empty shapes mean nothing was expanded,
/// so each analysis parameter is one positional literal.
fn render_arguments(signature: &Signature, inputs: &[Value]) -> Result<String, String> {
    if signature.arg_shapes.is_empty() {
        let mut rendered_args = Vec::new();
        for (ty, value) in signature.param_types().iter().zip(inputs) {
            rendered_args.push(argument_literal(value, ty)?);
        }
        return Ok(rendered_args.join(", "));
    }
    let mut cursor = ArgCursor {
        types: signature.param_types(),
        values: inputs,
        index: 0,
    };
    let mut rendered_args = Vec::new();
    for shape in &signature.arg_shapes {
        rendered_args.push(render_shape(shape, &mut cursor)?);
    }
    cursor.finish()?;
    Ok(rendered_args.join(", "))
}

/// Renders one declared argument. A one-element tuple keeps the
/// trailing comma so the expression is a tuple, not a parenthesized
/// value.
fn render_shape(shape: &ArgShape, cursor: &mut ArgCursor<'_>) -> Result<String, String> {
    match shape {
        ArgShape::Leaf | ArgShape::Slice => {
            let (ty, value) = cursor.next_leaf()?;
            argument_literal(value, ty)
        }
        ArgShape::Tuple(elements) => {
            let inner = render_shape_list(elements, cursor)?;
            if elements.len() == 1 {
                Ok(format!("({inner},)"))
            } else {
                Ok(format!("({inner})"))
            }
        }
        ArgShape::Array(elements) => Ok(format!("[{}]", render_shape_list(elements, cursor)?)),
        ArgShape::Ref(inner) => Ok(format!("&({})", render_shape(inner, cursor)?)),
        ArgShape::Struct { .. } => Err(STRUCT_HARNESS_REASON.to_owned()),
    }
}

fn render_shape_list(shapes: &[ArgShape], cursor: &mut ArgCursor<'_>) -> Result<String, String> {
    let mut parts = Vec::new();
    for shape in shapes {
        parts.push(render_shape(shape, cursor)?);
    }
    Ok(parts.join(", "))
}

/// Renders a value as a Rust expression of the parameter's type.
///
/// Values that fit in `i64` keep the `as` cast (the `i64` extremes
/// are written `i64::MIN` / `i64::MAX`, whose bare literals do not
/// parse). Wider values take a type suffix. A value outside the
/// type is refused: a cast would wrap, and the harness must not
/// emit that.
fn argument_literal(value: &Value, ty: &Ty) -> Result<String, String> {
    match (value, ty) {
        (Value::Int(value), Ty::Int { name, .. }) => {
            let Some(limits) = crate::ir::integer_type_bounds(name) else {
                return Err(format!("integer type `{name}` has no harness literal"));
            };
            if !limits.contains(*value) {
                return Err(format!(
                    "value {value} is outside the range of `{name}`, so no harness literal is generated"
                ));
            }
            if let Ok(narrow) = i64::try_from(*value) {
                let core = match narrow {
                    i64::MIN => "i64::MIN".to_owned(),
                    i64::MAX => "i64::MAX".to_owned(),
                    other => other.to_string(),
                };
                Ok(format!("({core} as {name})"))
            } else {
                Ok(format!("{value}{name}"))
            }
        }
        (Value::Slice(elements), Ty::Slice { elem, form }) => {
            render_slice_literal(elements, elem, *form)
        }
        (Value::OptionInt(None), Ty::Option(inner)) if inner.is_int() => Ok("None".to_owned()),
        (Value::OptionInt(Some(value)), Ty::Option(inner)) if inner.is_int() => Ok(format!(
            "Some({})",
            argument_literal(&Value::Int(*value), inner)?
        )),
        (Value::Ok(payload), Ty::Result { ok, .. }) => {
            Ok(format!("Ok({})", argument_literal(payload, ok)?))
        }
        (Value::Err(payload), Ty::Result { err, .. }) => {
            Ok(format!("Err({})", argument_literal(payload, err)?))
        }
        (Value::Unit, Ty::Unit) => Ok("()".to_owned()),
        (Value::Str(text), Ty::String) => Ok(format!("String::from({text:?})")),
        (Value::Float(point), Ty::Float { width }) if point.width() == *width => {
            let literal = point.literal();
            if FloatPoint::parse_finite(&literal, *width) != Some(*point) {
                return Err(format!(
                    "value {literal} cannot be written as a {} literal",
                    width.name()
                ));
            }
            Ok(literal)
        }
        (Value::Float(point), Ty::Float { width }) => Err(format!(
            "float value {} does not match {}",
            point.width().name(),
            width.name()
        )),
        _ => Ok(value.render()),
    }
}

fn render_slice_literal(elements: &[Value], elem: &Ty, form: SeqForm) -> Result<String, String> {
    let (open, close) = match form {
        SeqForm::Slice => ("&[", "]"),
        SeqForm::Vec => ("vec![", "]"),
        SeqForm::RefVec => ("&vec![", "]"),
    };
    if elements.is_empty() {
        return Ok(format!("{open}{close}"));
    }
    let repeated = elements.len() >= 2
        && elements
            .iter()
            .skip(1)
            .all(|element| elements.first().is_some_and(|first| first == element));
    if repeated {
        let Some(first) = elements.first() else {
            return Ok(format!("{open}{close}"));
        };
        return Ok(format!(
            "{open}{}; {}{close}",
            argument_literal(first, elem)?,
            elements.len()
        ));
    }
    let mut parts = Vec::new();
    for element in elements {
        parts.push(argument_literal(element, elem)?);
    }
    Ok(format!("{open}{}{close}", parts.join(", ")))
}

/// The crate path: the harness depends on the target crate by
/// path and calls the public function. Candidate paths to the
/// function are tried in order — public re-exports first, since
/// they are the crate's intended surface — and the first one that
/// compiles is used. The target crate is never modified.
fn run_crate(
    signature: &Signature,
    implementation_path: &Path,
    manifest_path: &Path,
    points: &[Vec<Value>],
    timeout: Duration,
) -> Result<Vec<PointOutcome>, String> {
    if let Some(ty) = enum_in_signature(signature) {
        return Err(format!(
            "the signature uses the enum `{ty}`, whose variants cannot be named from outside \
             the target crate without knowing the enum's module path; the crate harness \
             supports bool, integer, Option, Result, (), and slice arguments"
        ));
    }
    let target = read_target_crate(manifest_path)?;
    let candidates = candidate_call_paths(&target, implementation_path, signature.name());
    if candidates.is_empty() {
        return Err(format!(
            "no path to a public `{}` was found in the crate at {}",
            signature.name(),
            manifest_path.display()
        ));
    }
    let scratch = ScratchDir::new()?;
    let dir = scratch.path();
    write_harness_crate(dir, Some((&target.lib_name, &target.crate_dir)))?;
    let mut last_error = String::new();
    for call in candidates.iter().take(MAX_PATH_ATTEMPTS) {
        let main = harness_main(None, call, signature, points)?;
        fs::write(dir.join("src").join("main.rs"), main)
            .map_err(|error| format!("could not write the harness source: {error}"))?;
        match build_harness(dir, &target.crate_dir) {
            Ok(binary) => {
                return Ok(run_all_points(
                    &binary,
                    dir,
                    points,
                    timeout,
                    timeout.as_millis().try_into().unwrap_or(u64::MAX),
                    signature.return_ty(),
                ));
            }
            Err(reason) => last_error = reason,
        }
    }
    Err(format!(
        "the harness did not compile for any of the {} candidate path(s) to `{}`; last error: \
         {last_error}",
        candidates.len().min(MAX_PATH_ATTEMPTS),
        signature.name()
    ))
}

/// The name of an enum type used by the signature, if any: enum
/// values are the one form the crate harness cannot construct.
fn enum_in_signature(signature: &Signature) -> Option<String> {
    fn enum_name(ty: &Ty) -> Option<String> {
        match ty {
            Ty::Enum { name, .. } => Some(name.clone()),
            Ty::Option(inner) | Ty::Slice { elem: inner, .. } => enum_name(inner),
            Ty::Result { ok, err } => enum_name(ok).or_else(|| enum_name(err)),
            Ty::Record { fields, .. } => fields.iter().find_map(|(_, ty)| enum_name(ty)),
            Ty::Bool
            | Ty::Int { .. }
            | Ty::Str
            | Ty::String
            | Ty::Char
            | Ty::Float { .. }
            | Ty::Unit => None,
        }
    }
    signature
        .param_types()
        .iter()
        .find_map(enum_name)
        .or_else(|| enum_name(signature.return_ty()))
}

/// What the crate harness needs to know about the target crate.
struct TargetCrate {
    /// Library target name, used as the dependency and extern
    /// crate name.
    lib_name: String,
    /// Directory holding the target's `Cargo.toml`.
    crate_dir: PathBuf,
    /// Directory holding the library's source root file.
    lib_root_dir: PathBuf,
    /// The library's root source file.
    lib_src: PathBuf,
}

/// Reads the target crate's library target through
/// `cargo metadata`, so names come from cargo rather than from
/// parsing TOML by hand.
fn read_target_crate(manifest_path: &Path) -> Result<TargetCrate, String> {
    let crate_dir = manifest_path
        .parent()
        .map(Path::to_path_buf)
        .ok_or_else(|| format!("{} has no parent directory", manifest_path.display()))?;
    let scratch = ScratchDir::new()?;
    let stdout_path = scratch.path().join("metadata.json");
    let mut command = Command::new(cargo_program());
    command
        .arg("metadata")
        .arg("--format-version")
        .arg("1")
        .arg("--no-deps")
        .arg("--manifest-path")
        .arg(manifest_path)
        .current_dir(&crate_dir);
    let status = run_captured(
        &mut command,
        &stdout_path,
        &scratch.path().join("metadata.err"),
        BUILD_TIMEOUT,
    )
    .map_err(|reason| format!("`cargo metadata` on the target crate failed: {reason}"))?;
    if !status.success() {
        return Err(format!(
            "the target crate at {} could not be read: {}",
            manifest_path.display(),
            summarize_compiler_errors(&read_log(&scratch.path().join("metadata.err")))
        ));
    }
    let text = read_log(&stdout_path);
    let json: serde_json::Value = serde_json::from_str(&text)
        .map_err(|error| format!("`cargo metadata` output did not parse: {error}"))?;
    let canonical_manifest =
        fs::canonicalize(manifest_path).unwrap_or_else(|_| manifest_path.to_path_buf());
    let packages = json
        .get("packages")
        .and_then(serde_json::Value::as_array)
        .ok_or("`cargo metadata` output has no packages")?;
    let package = packages
        .iter()
        .find(|package| {
            package
                .get("manifest_path")
                .and_then(serde_json::Value::as_str)
                .is_some_and(|path| {
                    fs::canonicalize(path).unwrap_or_else(|_| PathBuf::from(path))
                        == canonical_manifest
                })
        })
        .ok_or("the target manifest does not name a package (a virtual workspace manifest cannot be a path dependency)")?;
    let targets = package
        .get("targets")
        .and_then(serde_json::Value::as_array)
        .ok_or("the target package has no targets")?;
    let lib = targets
        .iter()
        .find(|target| {
            target
                .get("kind")
                .and_then(serde_json::Value::as_array)
                .is_some_and(|kinds| {
                    kinds
                        .iter()
                        .any(|kind| matches!(kind.as_str(), Some("lib" | "rlib")))
                })
        })
        .ok_or("the target package has no library target")?;
    let lib_name = lib
        .get("name")
        .and_then(serde_json::Value::as_str)
        .ok_or("the library target has no name")?
        .replace('-', "_");
    let lib_src = PathBuf::from(
        lib.get("src_path")
            .and_then(serde_json::Value::as_str)
            .ok_or("the library target has no source path")?,
    );
    let lib_root_dir = lib_src
        .parent()
        .map(Path::to_path_buf)
        .ok_or("the library source path has no parent directory")?;
    Ok(TargetCrate {
        lib_name,
        crate_dir,
        lib_root_dir,
        lib_src,
    })
}

/// Candidate paths at which the harness might call the target:
/// public re-exports naming it (the crate's intended surface),
/// its definition site, the implementation file's own position,
/// and the crate root. Compilation arbitrates: private modules
/// and shadowed names simply fail their attempt.
fn candidate_call_paths(
    target: &TargetCrate,
    implementation_path: &Path,
    name: &str,
) -> Vec<String> {
    let mut reexports: Vec<String> = Vec::new();
    let mut definitions: Vec<String> = Vec::new();
    let mut files = Vec::new();
    collect_rs_files(&target.lib_root_dir, &mut files);
    files.sort();
    for file in &files {
        let Some(module) = module_path(target, file) else {
            continue;
        };
        let Ok(source) = fs::read_to_string(file) else {
            continue;
        };
        let Ok(parsed) = syn::parse_file(&source) else {
            continue;
        };
        for item in &parsed.items {
            match item {
                syn::Item::Use(item_use) if matches!(item_use.vis, syn::Visibility::Public(_)) => {
                    let mut exported = Vec::new();
                    collect_exported_names(&item_use.tree, &mut exported);
                    if exported.iter().any(|exported| exported == name) {
                        reexports.push(join_path(&target.lib_name, &module, name));
                    }
                }
                syn::Item::Fn(function)
                    if matches!(function.vis, syn::Visibility::Public(_))
                        && function.sig.ident == name =>
                {
                    definitions.push(join_path(&target.lib_name, &module, name));
                }
                _ => {}
            }
        }
    }
    let mut candidates = reexports;
    candidates.extend(definitions);
    if let Ok(absolute) = fs::canonicalize(implementation_path)
        && let Some(module) = module_path(target, &absolute)
    {
        candidates.push(join_path(&target.lib_name, &module, name));
    }
    candidates.push(format!("{}::{name}", target.lib_name));
    candidates.dedup();
    candidates
}

/// Joins a crate name, a module path, and an item name into a
/// call path.
fn join_path(lib_name: &str, module: &[String], name: &str) -> String {
    let mut parts = vec![lib_name.to_owned()];
    parts.extend(module.iter().cloned());
    parts.push(name.to_owned());
    parts.join("::")
}

/// The module path of a source file inside the library tree, as
/// segments below the crate root: `src/math/mod.rs` is `["math"]`,
/// `src/math/perfect_square.rs` is `["math", "perfect_square"]`,
/// and the root file itself is `[]`.
fn module_path(target: &TargetCrate, file: &Path) -> Option<Vec<String>> {
    if file == target.lib_src {
        return Some(Vec::new());
    }
    let relative = file.strip_prefix(&target.lib_root_dir).ok()?;
    let mut segments: Vec<String> = Vec::new();
    if let Some(parent) = relative.parent() {
        for component in parent.components() {
            segments.push(component.as_os_str().to_string_lossy().into_owned());
        }
    }
    let stem = relative.file_stem()?.to_string_lossy().into_owned();
    if stem != "mod" {
        segments.push(stem);
    }
    Some(segments)
}

/// Collects `.rs` files below a directory, recursively.
fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            out.push(path);
        }
    }
}

/// Collects the names a `use` tree exports: the last segment of
/// each path, or the rename when there is one. Globs export an
/// unknown set and are skipped.
fn collect_exported_names(tree: &syn::UseTree, out: &mut Vec<String>) {
    match tree {
        syn::UseTree::Path(path) => collect_exported_names(&path.tree, out),
        syn::UseTree::Name(name) => out.push(name.ident.to_string()),
        syn::UseTree::Rename(rename) => out.push(rename.rename.to_string()),
        syn::UseTree::Group(group) => {
            for item in &group.items {
                collect_exported_names(item, out);
            }
        }
        syn::UseTree::Glob(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::IntDomain;

    #[test]
    fn argument_literal_casts_and_handles_extremes() {
        let i32_ty = Ty::Int {
            name: "i32".to_owned(),
            domain: IntDomain::inferred(i32::MIN.into(), i32::MAX.into(), &[]),
        };
        assert_eq!(
            argument_literal(&Value::Int(-19), &i32_ty),
            Ok("(-19 as i32)".to_owned())
        );
        let i64_ty = Ty::Int {
            name: "i64".to_owned(),
            domain: IntDomain::inferred(i128::from(i64::MIN), i128::from(i64::MAX), &[]),
        };
        assert_eq!(
            argument_literal(&Value::Int(i128::from(i64::MIN)), &i64_ty),
            Ok("(i64::MIN as i64)".to_owned())
        );
        assert_eq!(
            argument_literal(&Value::Int(i128::from(i64::MAX)), &i64_ty),
            Ok("(i64::MAX as i64)".to_owned())
        );
        let u64_ty = Ty::Int {
            name: "u64".to_owned(),
            domain: IntDomain::inferred(0, i128::from(u64::MAX), &[]),
        };
        assert_eq!(
            argument_literal(&Value::Int(i128::from(u64::MAX)), &u64_ty),
            Ok(format!("{}u64", u64::MAX))
        );
        let usize_ty = Ty::Int {
            name: "usize".to_owned(),
            domain: IntDomain::inferred_open(0, &[100]),
        };
        assert_eq!(
            argument_literal(&Value::Int(10_000), &usize_ty),
            Ok("(10000 as usize)".to_owned())
        );
        assert!(argument_literal(&Value::Int(-1), &usize_ty).is_err());
        assert_eq!(
            argument_literal(&Value::Bool(true), &Ty::Bool),
            Ok("true".to_owned())
        );
        assert_eq!(
            argument_literal(&Value::Option(Some(false)), &Ty::Option(Box::new(Ty::Bool))),
            Ok("Some(false)".to_owned())
        );
    }

    #[test]
    fn argument_literal_renders_option_int_and_result() {
        let i32_ty = Ty::Int {
            name: "i32".to_owned(),
            domain: IntDomain::inferred(i32::MIN.into(), i32::MAX.into(), &[]),
        };
        let option = Ty::Option(Box::new(i32_ty.clone()));
        assert_eq!(
            argument_literal(&Value::OptionInt(None), &option),
            Ok("None".to_owned())
        );
        assert_eq!(
            argument_literal(&Value::OptionInt(Some(i128::from(i32::MIN))), &option),
            Ok("Some((-2147483648 as i32))".to_owned())
        );
        let i64_ty = Ty::Int {
            name: "i64".to_owned(),
            domain: IntDomain::inferred(i128::from(i64::MIN), i128::from(i64::MAX), &[]),
        };
        assert_eq!(
            argument_literal(
                &Value::OptionInt(Some(i128::from(i64::MIN))),
                &Ty::Option(Box::new(i64_ty))
            ),
            Ok("Some((i64::MIN as i64))".to_owned())
        );
        assert_eq!(
            argument_literal(&Value::OptionInt(Some(18)), &option),
            Ok("Some((18 as i32))".to_owned())
        );
        let result = Ty::Result {
            ok: Box::new(i32_ty),
            err: Box::new(Ty::Unit),
        };
        assert_eq!(
            argument_literal(&Value::Ok(Box::new(Value::Int(1))), &result),
            Ok("Ok((1 as i32))".to_owned())
        );
        assert_eq!(
            argument_literal(&Value::Err(Box::new(Value::Unit)), &result),
            Ok("Err(())".to_owned())
        );
        assert_eq!(
            argument_literal(&Value::Unit, &Ty::Unit),
            Ok("()".to_owned())
        );
    }

    #[test]
    fn shaped_calls_rebuild_tuples_arrays_and_references() {
        let both = crate::frontend::parse_implementation(
            "fn both(p: (i32, bool)) -> bool { p.0 > 0 && p.1 }",
            "both",
        )
        .expect("both");
        assert_eq!(
            render_call("both", &both.signature, &[Value::Int(1), Value::Bool(true)]),
            Ok(r#"format!("{}", both(((1 as i32), true)))"#.to_owned())
        );
        let only =
            crate::frontend::parse_implementation("fn only(p: (i32,)) -> bool { p.0 > 0 }", "only")
                .expect("only");
        assert_eq!(
            render_call("only", &only.signature, &[Value::Int(1)]),
            Ok(r#"format!("{}", only(((1 as i32),)))"#.to_owned())
        );
        let neg =
            crate::frontend::parse_implementation("fn neg(x: &i32) -> bool { *x < 0 }", "neg")
                .expect("neg");
        assert_eq!(
            render_call("neg", &neg.signature, &[Value::Int(-1)]),
            Ok(r#"format!("{}", neg(&((-1 as i32))))"#.to_owned())
        );
        let borrowed = crate::frontend::parse_implementation(
            "fn both(p: &(i32, bool)) -> bool { p.0 > 0 && p.1 }",
            "both",
        )
        .expect("borrowed tuple");
        assert_eq!(
            render_call(
                "both",
                &borrowed.signature,
                &[Value::Int(1), Value::Bool(true)]
            ),
            Ok(r#"format!("{}", both(&(((1 as i32), true))))"#.to_owned())
        );
        let pair = crate::frontend::parse_implementation(
            "fn ordered(p: [i32; 2]) -> bool { p[0] > 0 && p[1] < 10 }",
            "ordered",
        )
        .expect("pair");
        assert_eq!(
            render_call("ordered", &pair.signature, &[Value::Int(1), Value::Int(9)]),
            Ok(r#"format!("{}", ordered([(1 as i32), (9 as i32)]))"#.to_owned())
        );
    }

    #[test]
    fn parse_output_reads_each_return_form() {
        assert_eq!(parse_output("true", &Ty::Bool), Some(Value::Bool(true)));
        assert_eq!(parse_output("yes", &Ty::Bool), None);
        let i32_ty = Ty::Int {
            name: "i32".to_owned(),
            domain: IntDomain::inferred(0, 10, &[5]),
        };
        assert_eq!(parse_output("-7", &i32_ty), Some(Value::Int(-7)));
        assert_eq!(parse_output("1.5", &i32_ty), None);
        let option_ty = Ty::Option(Box::new(Ty::Bool));
        assert_eq!(parse_output("None", &option_ty), Some(Value::Option(None)));
        assert_eq!(
            parse_output("Some(true)", &option_ty),
            Some(Value::Option(Some(true)))
        );
        let enum_ty = Ty::Enum {
            name: "Light".to_owned(),
            variants: vec!["On".to_owned(), "Off".to_owned()],
        };
        assert_eq!(
            parse_output("Light::On", &enum_ty),
            Some(Value::Variant("Light::On".to_owned()))
        );
        assert_eq!(parse_output("Light::Dim", &enum_ty), None);
        let record_ty = Ty::Record {
            name: "Pair".to_owned(),
            fields: vec![
                (
                    "lo".to_owned(),
                    Ty::Int {
                        name: "i32".to_owned(),
                        domain: IntDomain::inferred(0, 1, &[]),
                    },
                ),
                (
                    "hi".to_owned(),
                    Ty::Int {
                        name: "i32".to_owned(),
                        domain: IntDomain::inferred(0, 1, &[]),
                    },
                ),
            ],
            form: RecordForm::Struct,
        };
        assert_eq!(
            parse_output("Pair { hi: 0, lo: -5 }", &record_ty),
            Some(Value::Record {
                name: "Pair".to_owned(),
                fields: vec![
                    ("lo".to_owned(), Value::Int(-5)),
                    ("hi".to_owned(), Value::Int(0))
                ],
                form: RecordForm::Struct,
            })
        );
        assert_eq!(parse_output("Pair { lo: -5 }", &record_ty), None);
        let tuple_ty = Ty::Record {
            name: String::new(),
            fields: vec![
                ("0".to_owned(), Ty::Bool),
                (
                    "1".to_owned(),
                    Ty::Int {
                        name: "i32".to_owned(),
                        domain: IntDomain::inferred(0, 1, &[]),
                    },
                ),
            ],
            form: RecordForm::Tuple,
        };
        assert_eq!(
            parse_output("(false, 1)", &tuple_ty),
            Some(Value::Record {
                name: String::new(),
                fields: vec![
                    ("0".to_owned(), Value::Bool(false)),
                    ("1".to_owned(), Value::Int(1)),
                ],
                form: RecordForm::Tuple,
            })
        );
        assert_eq!(parse_output("(false,)", &tuple_ty), None);
        assert_eq!(
            parse_output("\"hey!\"", &Ty::String),
            Some(Value::Str("hey!".to_owned()))
        );
        assert_eq!(parse_output("hey!", &Ty::String), None);
    }

    #[test]
    fn tuple_and_string_returns_have_harness_text() {
        let swap = crate::frontend::parse_implementation(
            "fn swap(p: (i32, bool)) -> (i32, bool) { (p.0, p.1) }",
            "swap",
        )
        .expect("tuple return");
        assert_eq!(
            render_call("swap", &swap.signature, &[Value::Int(2), Value::Bool(true)]),
            Ok(
                "{ let value = swap(((2 as i32), true)); format!(\"({}, {})\", value.0, value.1) }"
                    .to_owned()
            )
        );
        let letters = crate::frontend::parse_implementation(
            "fn letters(c: char, s: &str) -> (char, &str) { (c, s) }",
            "letters",
        )
        .expect("char and str tuple");
        assert_eq!(
            render_call(
                "letters",
                &letters.signature,
                &[Value::Char('a'), Value::Str("z".to_owned())]
            ),
            Ok(
                "{ let value = letters('a', \"z\"); format!(\"({}, {})\", format!(\"{:?}\", value.0), format!(\"{:?}\", value.1)) }"
                    .to_owned()
            )
        );
        let label = crate::frontend::parse_implementation(
            "fn label(adult: bool) -> String { if adult { \"a\".to_string() } else { \"b\".to_string() } }",
            "label",
        )
        .expect("String return");
        assert_eq!(
            render_call("label", &label.signature, &[Value::Bool(true)]),
            Ok("format!(\"{:?}\", label(true))".to_owned())
        );
    }

    #[test]
    fn compiler_error_summary_prefers_the_first_error_line() {
        let stderr = "   Compiling harness v0.0.0\nerror[E0308]: mismatched types\n  --> src/main.rs:3:5\nerror: aborting due to 1 previous error\n";
        assert_eq!(
            summarize_compiler_errors(stderr),
            "error[E0308]: mismatched types"
        );
        // A progress rewrite ends at `\r`, so the diagnostic shares
        // that `\n` line. The rustc line still wins over cargo's
        // `could not compile` wrapper.
        let glued = "    Building [                             ] 0/1: harness(bin)\rerror[E0308]: mismatched types\n  --> src/main.rs:3:5\nerror: could not compile `harness` due to 1 previous error\n";
        assert_eq!(
            summarize_compiler_errors(glued),
            "error[E0308]: mismatched types"
        );
        assert_eq!(summarize_compiler_errors(""), "unknown compiler error");
        assert_eq!(
            summarize_compiler_errors("warning: unused\nlast line\n"),
            "last line"
        );
    }

    #[test]
    fn generic_targets_are_named_by_the_guard() {
        let generic = "pub fn pick<T>(x: T) -> T { x }";
        let reason = generic_target_reason(generic, "pick").expect("generic must be named");
        assert!(reason.contains("generic"), "{reason}");
        let plain = "pub fn pick(x: i32) -> i32 { x }";
        assert_eq!(generic_target_reason(plain, "pick"), None);
        let with_where = "pub fn pick<T>(x: T) -> T where T: Copy { x }";
        assert!(generic_target_reason(with_where, "pick").is_some());
    }

    #[test]
    fn tested_point_agreement_respects_polarity() {
        let returned = |value: i128| PointOutcome::Returned {
            output: Value::Int(value),
        };
        let positive = TestedPoint {
            inputs: vec![Value::Int(1)],
            expected: Value::Int(2),
            negative: false,
            outcome: returned(2),
        };
        assert!(positive.agrees());
        let negative = TestedPoint {
            negative: true,
            outcome: returned(2),
            ..positive.clone()
        };
        assert!(!negative.agrees());
        let panicked = TestedPoint {
            outcome: PointOutcome::Panic {
                message: "boom".to_owned(),
            },
            ..positive
        };
        assert!(!panicked.agrees());
    }
}
