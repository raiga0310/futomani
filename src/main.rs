//! Command-line entry point for diagnosing a small Rust function from source files.

use std::{
    env,
    error::Error,
    fs,
    io::{self, IsTerminal, Write as _},
    path::PathBuf,
    process::ExitCode,
};

use clap::{Parser, Subcommand, ValueEnum};
use futomani::{
    analyzer::{Analysis, analyze, analyze_primary, analyze_valued},
    candidate::{generate, generate_typed, generate_valued},
    contract::{DiagnosticStatus, ParsedTests, SkippedTest, TestCase},
    execute::{self, DEFAULT_TIMEOUT_MS, ExecutionOptions},
    frontend::{
        FrontendError, associated_types, method_types, parse_embedded_module_tests,
        parse_embedded_module_tests_for_method, parse_embedded_tests,
        parse_embedded_tests_for_method, parse_instantiated, parse_instantiated_assoc,
        parse_instantiated_assoc_project, parse_instantiated_method,
        parse_instantiated_method_project, parse_instantiated_project, parse_tests,
        parse_tests_and_embedded_modules, parse_tests_and_embedded_modules_for_method,
        parse_tests_for_method, receiver_out_of_scope, return_constants,
    },
    ir::{Body, Signature, Ty},
    report::{self, TextStyle, UnsupportedReport},
};

#[derive(Parser)]
#[command(about = "Diagnose tests for a small Rust function")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    Analyze(AnalyzeArgs),
}

#[derive(clap::Args)]
struct AnalyzeArgs {
    /// Implementation source file (with --tests; omit both to scan
    /// the whole Cargo project).
    #[arg(long)]
    implementation: Option<PathBuf>,
    /// File with #[test] functions (with --implementation).
    #[arg(long)]
    tests: Option<PathBuf>,
    #[arg(long)]
    function: String,
    /// Choose the type for a state method, an associated function, or an `&self` method.
    ///
    /// A readable state method of this type takes priority. When the
    /// name is not a state method, an associated function of this type
    /// is diagnosed. When that is absent too, an `&self` method of this
    /// type is diagnosed.
    #[arg(long = "type")]
    type_name: Option<String>,
    #[arg(long, default_value_t = 7)]
    max_nodes: usize,
    #[arg(long, default_value_t = 100_000)]
    max_candidates: usize,
    #[arg(long, value_enum, default_value = "text")]
    format: Format,
    /// Control ANSI styling for text reports.
    #[arg(long, value_enum, default_value = "auto")]
    color: Color,
    /// Execute the target function in a generated harness and append a development trace.
    #[arg(long)]
    execute: bool,
    /// Path to the target crate's Cargo.toml.
    #[arg(long)]
    manifest_path: Option<PathBuf>,
    /// With --execute, also run untested points of stated domains and report their measured outputs as samples.
    #[arg(long, requires = "execute")]
    execute_sample_stated: bool,
    /// Per-point timeout for --execute, in milliseconds.
    #[arg(long, requires = "execute", default_value_t = DEFAULT_TIMEOUT_MS)]
    execute_timeout_ms: u64,
    /// Also enumerate the candidate class and print it as 「クラス十分性」.
    #[arg(long)]
    class_sufficiency: bool,
    /// Exit 1 when a verdict check reaches this level. For CI, pass `--fail-on violated`.
    ///
    /// `violated` matches Violated. `unknown` also matches Unknown.
    /// The checks are A1, A2, B1, B2, partition determination, and C,
    /// including the state diagnosis. The report text and JSON stay the same.
    #[arg(long, value_enum)]
    fail_on: Option<FailOn>,
}

#[derive(Clone, Copy, ValueEnum)]
enum Format {
    Text,
    Json,
}

#[derive(Clone, Copy, ValueEnum)]
enum Color {
    Auto,
    Always,
    Never,
}

/// How severe a verdict check must be before the process exits 1.
#[derive(Clone, Copy, ValueEnum)]
enum FailOn {
    /// Any Violated check among A1, A2, B1, B2, partition determination, and C.
    Violated,
    /// Violated, and also Unknown, on those same checks.
    Unknown,
}

/// How a finished diagnosis exits. A failure before any report stays `Err` and exits 2.
enum DiagnosisExit {
    /// A report was written and `--fail-on` did not match.
    Reported,
    /// A report was written and a verdict check matched `--fail-on`.
    ChecksFailed,
}

type RunResult = Result<DiagnosisExit, Box<dyn Error>>;

impl Color {
    fn text_style(self, stdout: &impl IsTerminal) -> TextStyle {
        match self {
            Self::Always => TextStyle::Ansi,
            Self::Auto if stdout.is_terminal() && env::var_os("NO_COLOR").is_none() => {
                TextStyle::Ansi
            }
            Self::Auto | Self::Never => TextStyle::Plain,
        }
    }
}

fn main() -> ExitCode {
    let mut os_args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    if os_args.get(1).is_some_and(|arg| arg == "futomani") {
        os_args.remove(1);
    }
    let Command::Analyze(args) = Cli::parse_from(os_args).command;
    match run(&args) {
        Ok(DiagnosisExit::Reported) => ExitCode::SUCCESS,
        Ok(DiagnosisExit::ChecksFailed) => ExitCode::from(1),
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::from(2)
        }
    }
}

/// Exit 1 when `--fail-on` matches one of the verdict statuses.
///
/// Absent checks are omitted by the caller. Unsupported and Inconsistent
/// do not match either level. Class sufficiency and the development trace
/// are not verdict checks, so they are not passed in.
fn fail_gate(
    args: &AnalyzeArgs,
    statuses: impl IntoIterator<Item = DiagnosticStatus>,
) -> DiagnosisExit {
    let Some(level) = args.fail_on else {
        return DiagnosisExit::Reported;
    };
    let failed = statuses.into_iter().any(|status| match level {
        FailOn::Violated => status == DiagnosticStatus::Violated,
        FailOn::Unknown => {
            matches!(
                status,
                DiagnosticStatus::Violated | DiagnosticStatus::Unknown
            )
        }
    });
    if failed {
        DiagnosisExit::ChecksFailed
    } else {
        DiagnosisExit::Reported
    }
}

/// A1, A2, B1, B2, partition determination, and C, skipping a check the return kind does not have.
fn anchored_statuses(analysis: &Analysis) -> impl Iterator<Item = DiagnosticStatus> {
    [
        Some(analysis.consistency.status),
        Some(analysis.anchored_feasibility.status),
        analysis
            .type_determination
            .as_ref()
            .map(|check| check.status),
        analysis
            .coordinate_determination
            .as_ref()
            .map(|check| check.status),
        analysis
            .partition_determination
            .as_ref()
            .map(|check| check.status),
        Some(analysis.implementation_conformance.status),
    ]
    .into_iter()
    .flatten()
}

/// The state diagnosis checks that correspond to A1, A2, partition determination, and C.
fn state_statuses(analysis: &futomani::state::StateAnalysis) -> [DiagnosticStatus; 4] {
    [
        analysis.consistency.status,
        analysis.anchored_feasibility.status,
        analysis.partition_determination.status,
        analysis.implementation_conformance.status,
    ]
}

/// Runs the opt-in execution layer over a finished analysis and attaches its section.
fn attach_execution(
    args: &AnalyzeArgs,
    signature: &futomani::ir::Signature,
    body: Option<&Body>,
    implementation_source: &str,
    implementation_path: &std::path::Path,
    tests: &[TestCase],
    analysis: &mut Analysis,
) {
    eprintln!(
        "note: --execute: the target function `{}` will be executed in a generated harness",
        args.function
    );
    let inside = execute::tests_inside_domain(signature, body, tests);
    let candidate = execute::candidate_outputs(signature, analysis.sufficiency.evidence.as_ref());
    let options = ExecutionOptions {
        manifest_path: args.manifest_path.clone(),
        sample_stated: args.execute_sample_stated,
        timeout_ms: args.execute_timeout_ms,
    };
    analysis.execution = Some(execute::run(
        signature,
        implementation_source,
        implementation_path,
        &inside,
        candidate.as_ref(),
        &options,
    ));
}

fn diagnose(
    args: &AnalyzeArgs,
    signature: &Signature,
    body: Result<&Body, &str>,
    implementation_body: &Result<Body, FrontendError>,
    tests: &[TestCase],
    skipped: &[SkippedTest],
) -> Analysis {
    let mut analysis = if args.class_sufficiency {
        if signature.return_ty().is_bool() {
            // The all-Boolean generator is frozen; signatures with a
            // typed parameter use the typed generator.
            // The all-Boolean generator's tables are `u16`, so it stops
            // at four parameters. A struct can expand past that; the
            // typed generator follows the field paths and lets the
            // 64-row cap decide.
            let space = if signature.param_types().iter().all(Ty::is_bool)
                && (1..=4).contains(&signature.arity())
            {
                generate(signature.arity(), args.max_nodes, args.max_candidates)
            } else {
                generate_typed(signature.param_types(), args.max_nodes, args.max_candidates)
            };
            analyze(signature, body, tests, skipped, &space)
        } else {
            let constants = return_constants(signature, tests, implementation_body);
            let space = generate_valued(
                signature.param_types(),
                signature.return_ty(),
                &constants,
                args.max_nodes,
                args.max_candidates,
            );
            analyze_valued(signature, body, tests, skipped, &space)
        }
    } else {
        analyze_primary(
            signature,
            body,
            tests,
            skipped,
            args.max_nodes,
            args.max_candidates,
        )
    };
    if args.class_sufficiency {
        analysis.publish_class_sufficiency();
    }
    analysis
}

fn run(args: &AnalyzeArgs) -> RunResult {
    let (implementation_path, tests_path) = match (&args.implementation, &args.tests) {
        (Some(implementation), Some(tests)) => (implementation, tests),
        (None, None) => return run_project(args),
        _ => {
            return Err(
                "--implementation and --tests must be given together, or neither (project mode)"
                    .into(),
            );
        }
    };
    let read = |path: &PathBuf| {
        fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
    };
    let implementation_source = read(implementation_path)?;
    let tests_source = read(tests_path)?;
    // `--type` tries a state method, then an associated function, then
    // an `&self` method, when the named type is not a state type.
    if let Some(type_name) = &args.type_name {
        return route_typed_file(
            args,
            type_name,
            implementation_path,
            tests_path,
            &implementation_source,
            &tests_source,
        );
    }
    // Without `--type`: a free function, then one readable state
    // method, then one associated function, then one `&self` method.
    route_untyped_file(
        args,
        implementation_path,
        tests_path,
        &implementation_source,
        &tests_source,
    )
}

/// File mode with no `--type`: free function, state method, associated
/// function, then an `&self` method.
fn route_untyped_file(
    args: &AnalyzeArgs,
    implementation_path: &std::path::Path,
    tests_path: &std::path::Path,
    implementation_source: &str,
    tests_source: &str,
) -> RunResult {
    if futomani::state::has_free_function(implementation_source, &args.function) {
        return diagnose_files(
            args,
            &file_set(
                implementation_path,
                tests_path,
                implementation_source,
                tests_source,
                DiagnosisEntry::FreeFunction,
            ),
            true,
            None,
        );
    }
    if let Some(result) = route_state_file(
        args,
        implementation_path,
        tests_path,
        implementation_source,
        tests_source,
    ) {
        return result;
    }
    let assoc_types = associated_types(implementation_source, &args.function);
    let assoc_types = readable_only(assoc_types, |type_name| {
        parse_instantiated_assoc(
            implementation_source,
            tests_source,
            &args.function,
            Some(type_name),
        )
        .is_ok()
    });
    match assoc_types.as_slice() {
        [] => {}
        [only] => {
            return diagnose_files(
                args,
                &file_set(
                    implementation_path,
                    tests_path,
                    implementation_source,
                    tests_source,
                    DiagnosisEntry::Associated {
                        type_name: Some(only.clone()),
                    },
                ),
                true,
                None,
            );
        }
        several => return Err(ambiguous_associated(&args.function, several).into()),
    }
    let method_type_names = method_types(implementation_source, &args.function);
    let method_type_names = readable_only(method_type_names, |type_name| {
        parse_instantiated_method(
            implementation_source,
            tests_source,
            &args.function,
            Some(type_name),
        )
        .is_ok()
    });
    match method_type_names.as_slice() {
        [] => {}
        [only] => {
            return diagnose_files(
                args,
                &file_set(
                    implementation_path,
                    tests_path,
                    implementation_source,
                    tests_source,
                    DiagnosisEntry::Method {
                        type_name: only.clone(),
                    },
                ),
                true,
                None,
            );
        }
        several => return Err(ambiguous_method(&args.function, several).into()),
    }
    if let Some(reason) = receiver_out_of_scope(implementation_source, &args.function, None) {
        return report_boundary(args, &reason);
    }
    diagnose_files(
        args,
        &file_set(
            implementation_path,
            tests_path,
            implementation_source,
            tests_source,
            DiagnosisEntry::FreeFunction,
        ),
        true,
        None,
    )
}

/// Which pipeline reads the implementation text.
enum DiagnosisEntry {
    /// A top-level function.
    FreeFunction,
    /// An associated function. `type_name` chooses the impl when the caller already resolved it.
    Associated { type_name: Option<String> },
    /// An `&self` method. `type_name` is the self type the discovery already chose.
    Method { type_name: String },
}

/// The sources one diagnosis runs over: a single implementation text
/// plus every text tests are read from.
struct SourceSet {
    entry: DiagnosisEntry,
    embedded_module_only: bool,
    /// Project mode reads each test text's module-embedded tests in
    /// the same parse, so `embedded_sources` stays empty there.
    combined_module_tests: bool,
    implementation_path: Option<PathBuf>,
    /// The on-disk file that defines the target. Project mode sets this
    /// so declaration lookup reads that module, not the sliced view.
    module_file: Option<PathBuf>,
    implementation_label: String,
    tests_label: String,
    implementation: String,
    test_texts: Vec<String>,
    embedded_sources: Vec<String>,
}

/// Reads the test cases from every source in the set: plain test
/// files first, then tests embedded in implementation sources.
fn collect_tests(set: &SourceSet, signature: &Signature) -> Result<ParsedTests, FrontendError> {
    let method = match &set.entry {
        DiagnosisEntry::Method { type_name } => Some(type_name.as_str()),
        DiagnosisEntry::FreeFunction | DiagnosisEntry::Associated { .. } => None,
    };
    let mut total: Option<ParsedTests> = None;
    let mut embedded_total = ParsedTests {
        cases: Vec::new(),
        skipped: Vec::new(),
    };
    for text in &set.test_texts {
        let (parsed, embedded) = if let Some(type_name) = method {
            if set.combined_module_tests {
                let (parsed, embedded) = parse_tests_and_embedded_modules_for_method(
                    text,
                    signature,
                    &set.implementation,
                    type_name,
                )?;
                (parsed, Some(embedded))
            } else {
                (
                    parse_tests_for_method(text, signature, &set.implementation, type_name)?,
                    None,
                )
            }
        } else if set.combined_module_tests {
            let (parsed, embedded) = parse_tests_and_embedded_modules(text, signature)?;
            (parsed, Some(embedded))
        } else {
            (parse_tests(text, signature)?, None)
        };
        match &mut total {
            Some(total) => {
                total.cases.extend(parsed.cases);
                total.skipped.extend(parsed.skipped);
            }
            None => total = Some(parsed),
        }
        if let Some(embedded) = embedded {
            embedded_total.cases.extend(embedded.cases);
            embedded_total.skipped.extend(embedded.skipped);
        }
    }
    let mut total = total.unwrap_or(ParsedTests {
        cases: Vec::new(),
        skipped: Vec::new(),
    });
    // Embedded cases keep their place after every plain case, as
    // when the two reads happen separately.
    total.cases.extend(embedded_total.cases);
    total.skipped.extend(embedded_total.skipped);
    for text in &set.embedded_sources {
        let embedded = if let Some(type_name) = method {
            if set.embedded_module_only {
                parse_embedded_module_tests_for_method(
                    text,
                    signature,
                    &set.implementation,
                    type_name,
                )
            } else {
                parse_embedded_tests_for_method(text, signature, &set.implementation, type_name)
            }
        } else if set.embedded_module_only {
            parse_embedded_module_tests(text, signature)
        } else {
            parse_embedded_tests(text, signature)
        };
        if let Ok(embedded) = embedded {
            total.cases.extend(embedded.cases);
            total.skipped.extend(embedded.skipped);
        }
    }
    Ok(total)
}

/// Parses the target, using the crate index when project mode named a module file.
fn parse_entry(
    function: &str,
    set: &SourceSet,
    tests_joined: &str,
    project_root: Option<&std::path::Path>,
) -> Result<futomani::frontend::Instantiated, FrontendError> {
    match (&set.entry, project_root, set.module_file.as_deref()) {
        (DiagnosisEntry::FreeFunction, Some(root), Some(file)) => {
            parse_instantiated_project(&set.implementation, tests_joined, function, root, file)
        }
        (DiagnosisEntry::Associated { type_name }, Some(root), Some(file)) => {
            parse_instantiated_assoc_project(
                &set.implementation,
                tests_joined,
                function,
                type_name.as_deref(),
                root,
                file,
            )
        }
        (DiagnosisEntry::Method { type_name }, Some(root), Some(file)) => {
            parse_instantiated_method_project(
                &set.implementation,
                tests_joined,
                function,
                Some(type_name),
                root,
                file,
            )
        }
        (DiagnosisEntry::FreeFunction, _, _) => {
            parse_instantiated(&set.implementation, tests_joined, function)
        }
        (DiagnosisEntry::Associated { type_name }, _, _) => parse_instantiated_assoc(
            &set.implementation,
            tests_joined,
            function,
            type_name.as_deref(),
        ),
        (DiagnosisEntry::Method { type_name }, _, _) => {
            parse_instantiated_method(&set.implementation, tests_joined, function, Some(type_name))
        }
    }
}

/// The free-function diagnosis over one source set.
fn diagnose_files(
    args: &AnalyzeArgs,
    set: &SourceSet,
    allow_execute: bool,
    project_root: Option<&std::path::Path>,
) -> RunResult {
    let tests_joined = set.test_texts.join("\n");
    let mut parsed = parse_entry(&args.function, set, &tests_joined, project_root);
    let mut out = io::stdout().lock();
    let style = args.color.text_style(&out);

    let (signature, reason) = match &mut parsed {
        Ok(instantiated) => {
            let instantiation = instantiated.instantiation.clone();
            let implementation = &mut instantiated.implementation;
            match collect_tests(set, &implementation.signature) {
                Ok(parsed_tests) => {
                    let tests = parsed_tests.cases;
                    let skipped = parsed_tests.skipped;
                    // Test literals complete any inferred domains
                    // before candidates are generated over them.
                    match implementation.finalize_domains(&tests) {
                        Ok(()) => {
                            let signature = &implementation.signature;
                            let body = implementation.body.as_ref().map_err(ToString::to_string);
                            let body = body.as_ref().map_err(String::as_str).copied();
                            let mut analysis = diagnose(
                                args,
                                signature,
                                body,
                                &implementation.body,
                                &tests,
                                &skipped,
                            );
                            if let Some(instantiation) = instantiation {
                                analysis.metadata.signature = instantiation.generic_signature;
                                analysis.metadata.concrete_signature =
                                    Some(instantiation.concrete_signature);
                            }
                            if args.execute && allow_execute {
                                let Some(implementation_path) = &set.implementation_path else {
                                    return Err("--execute needs an implementation file".into());
                                };
                                attach_execution(
                                    args,
                                    signature,
                                    implementation.body.as_ref().ok(),
                                    &set.implementation,
                                    implementation_path,
                                    &tests,
                                    &mut analysis,
                                );
                            } else if args.execute {
                                eprintln!("note: --execute is not available in project mode yet");
                            }
                            match args.format {
                                Format::Text => {
                                    report::write_styled_text(&mut out, &analysis, style)?;
                                }
                                Format::Json => report::write_json(&mut out, &analysis)?,
                            }
                            return Ok(fail_gate(args, anchored_statuses(&analysis)));
                        }
                        Err(error) => (
                            Some(&implementation.signature),
                            format!("{}: {error}", set.tests_label),
                        ),
                    }
                }
                Err(error) => (
                    Some(&implementation.signature),
                    format!("{}: {error}", set.tests_label),
                ),
            }
        }
        Err(error) => (None, format!("{}: {error}", set.implementation_label)),
    };
    if args.execute && allow_execute {
        eprintln!("note: --execute: nothing was executed because the analysis did not run");
    }
    let report = UnsupportedReport::new(
        &args.function,
        signature,
        args.max_nodes,
        args.max_candidates,
        reason,
    );
    match args.format {
        Format::Text => report.write_styled_text(&mut out, style)?,
        Format::Json => report::write_json(&mut out, &report)?,
    }
    Ok(DiagnosisExit::Reported)
}

fn run_state(
    args: &AnalyzeArgs,
    type_name: Option<&str>,
    implementation_source: &str,
    tests_source: &str,
) -> RunResult {
    if args.execute || args.class_sufficiency {
        eprintln!("note: --execute and --class-sufficiency are not available for method diagnosis");
    }
    let parsed = futomani::state::parse_state_implementation(
        implementation_source,
        tests_source,
        type_name,
        &args.function,
    );
    let target_label = match type_name {
        Some(type_name) => format!("{type_name}::{}", args.function),
        None => args.function.clone(),
    };
    match parsed {
        Ok((imp, target)) => {
            report_state(args, &imp, target, tests_source, &[implementation_source])
        }
        Err(error) => report_state_unavailable(args, &target_label, &error.to_string()),
    }
}

/// Runs the state checks for one parsed target and prints the report.
/// Traces come from the primary source (whose read errors surface)
/// plus every extra source that reads cleanly.
fn report_state(
    args: &AnalyzeArgs,
    imp: &futomani::state::StateImpl,
    target: usize,
    primary_source: &str,
    extra_sources: &[&str],
) -> RunResult {
    let mut set = futomani::state::parse_state_traces(primary_source, imp, target)?;
    for source in extra_sources {
        if let Ok(more) = futomani::state::parse_state_traces(source, imp, target) {
            set.extend(more);
        }
    }
    let Some(method) = imp.methods.get(target) else {
        return Err("the target method index is out of range".into());
    };
    let analysis = futomani::state::analyze_state(imp, method, &set);
    let mut out = io::stdout().lock();
    match args.format {
        Format::Text => write!(out, "{}", futomani::state::render_state_text(&analysis))?,
        Format::Json => {
            writeln!(out, "{}", serde_json::to_string_pretty(&analysis)?)?;
        }
    }
    Ok(fail_gate(args, state_statuses(&analysis)))
}

/// Trace count over the same sources [`report_state`] reads.
///
/// The primary source's parse error is returned. An extra source that
/// does not parse is skipped, matching the report.
fn counted_state_traces(
    imp: &futomani::state::StateImpl,
    target: usize,
    primary: &str,
    extras: &[&str],
) -> Result<usize, FrontendError> {
    let mut set = futomani::state::parse_state_traces(primary, imp, target)?;
    for source in extras {
        if let Ok(more) = futomani::state::parse_state_traces(source, imp, target) {
            set.extend(more);
        }
    }
    Ok(set.traces)
}

/// Whether an empty state diagnosis should be replaced by the `&self` route.
///
/// The target must be an `&self` method of a state type with no map, the
/// state read must have found zero traces, and the `&self` route must be
/// able to lower the method, read the tests, and close the domains. A
/// primary source that does not parse keeps the state route's error.
fn method_fallback_ready(
    args: &AnalyzeArgs,
    imp: &futomani::state::StateImpl,
    target: usize,
    primary: &str,
    extras: &[&str],
    method_source: &str,
    set: &SourceSet,
) -> bool {
    if !imp.field.is_empty() {
        return false;
    }
    let Some(method) = imp.methods.get(target) else {
        return false;
    };
    if !method.has_receiver {
        return false;
    }
    let shared = method_types(method_source, &args.function)
        .iter()
        .any(|name| name == &imp.type_name);
    if !shared {
        return false;
    }
    let Ok(traces) = counted_state_traces(imp, target, primary, extras) else {
        return false;
    };
    if traces != 0 {
        return false;
    }
    method_route_ready(set, &args.function)
}

/// The `&self` route can lower this source set through domain closure.
///
/// Checked before any report is printed. [`diagnose_files`] still returns
/// `Ok` for an unsupported report, so success here is the parse, the test
/// read, and domain closure, not that function's result.
fn method_route_ready(set: &SourceSet, function: &str) -> bool {
    let DiagnosisEntry::Method { type_name } = &set.entry else {
        return false;
    };
    let tests_joined = set.test_texts.join("\n");
    let Ok(mut instantiated) = parse_instantiated_method(
        &set.implementation,
        &tests_joined,
        function,
        Some(type_name),
    ) else {
        return false;
    };
    let Ok(parsed) = collect_tests(set, &instantiated.implementation.signature) else {
        return false;
    };
    instantiated
        .implementation
        .finalize_domains(&parsed.cases)
        .is_ok()
}

/// Prints the method-diagnosis unavailable report.
fn report_state_unavailable(args: &AnalyzeArgs, target_label: &str, reason: &str) -> RunResult {
    let mut out = io::stdout().lock();
    match args.format {
        Format::Text => writeln!(
            out,
            "Target: {target_label}\nSignature: unavailable\n{reason}"
        )?,
        Format::Json => writeln!(
            out,
            "{}",
            serde_json::json!({
                "target": target_label,
                "signature": "unavailable",
                "reason": reason,
            })
        )?,
    }
    Ok(DiagnosisExit::Reported)
}

/// File mode with `--type`: a readable state method of that type, then
/// an associated function, then an `&self` method. Anything else keeps
/// the state route's unavailable report, unless the name is only an
/// `&mut self` or by-value method, which names that boundary.
fn route_typed_file(
    args: &AnalyzeArgs,
    type_name: &str,
    implementation_path: &std::path::Path,
    tests_path: &std::path::Path,
    implementation_source: &str,
    tests_source: &str,
) -> RunResult {
    match futomani::state::parse_state_implementation(
        implementation_source,
        tests_source,
        Some(type_name),
        &args.function,
    ) {
        Ok((imp, target)) => {
            if let Some(set) = file_method_fallback(
                args,
                &imp,
                target,
                implementation_path,
                tests_path,
                implementation_source,
                tests_source,
            ) {
                return diagnose_files(args, &set, true, None);
            }
            return run_state(args, Some(type_name), implementation_source, tests_source);
        }
        Err(error)
            if futomani::state::mutable_state_target(
                implementation_source,
                Some(type_name),
                &args.function,
            ) =>
        {
            // The body failed, but the type is still a state type. Name
            // that failure instead of the receiver boundary.
            note_state_flags(args);
            return report_state_unavailable(
                args,
                &format!("{type_name}::{}", args.function),
                &error.to_string(),
            );
        }
        Err(_) => {}
    }
    if associated_types(implementation_source, &args.function)
        .iter()
        .any(|name| name == type_name)
    {
        return diagnose_files(
            args,
            &file_set(
                implementation_path,
                tests_path,
                implementation_source,
                tests_source,
                DiagnosisEntry::Associated {
                    type_name: Some(type_name.to_owned()),
                },
            ),
            true,
            None,
        );
    }
    if method_types(implementation_source, &args.function)
        .iter()
        .any(|name| name == type_name)
    {
        return diagnose_files(
            args,
            &file_set(
                implementation_path,
                tests_path,
                implementation_source,
                tests_source,
                DiagnosisEntry::Method {
                    type_name: type_name.to_owned(),
                },
            ),
            true,
            None,
        );
    }
    if let Some(reason) =
        receiver_out_of_scope(implementation_source, &args.function, Some(type_name))
    {
        return report_boundary(args, &reason);
    }
    run_state(args, Some(type_name), implementation_source, tests_source)
}

/// Prints an unavailable report whose reason is the receiver boundary.
fn report_boundary(args: &AnalyzeArgs, reason: &str) -> RunResult {
    let report = UnsupportedReport::new(
        &args.function,
        None,
        args.max_nodes,
        args.max_candidates,
        reason.to_owned(),
    );
    let mut out = io::stdout().lock();
    let style = args.color.text_style(&out);
    match args.format {
        Format::Text => report.write_styled_text(&mut out, style)?,
        Format::Json => report::write_json(&mut out, &report)?,
    }
    Ok(DiagnosisExit::Reported)
}

fn file_set(
    implementation_path: &std::path::Path,
    tests_path: &std::path::Path,
    implementation: &str,
    tests: &str,
    entry: DiagnosisEntry,
) -> SourceSet {
    SourceSet {
        entry,
        embedded_module_only: false,
        combined_module_tests: false,
        implementation_path: Some(implementation_path.to_path_buf()),
        module_file: None,
        implementation_label: implementation_path.display().to_string(),
        tests_label: tests_path.display().to_string(),
        implementation: implementation.to_owned(),
        test_texts: vec![tests.to_owned()],
        embedded_sources: vec![implementation.to_owned()],
    }
}

/// File mode without `--type`: one readable state method, or the `&self`
/// route when that method's state read found no traces.
fn route_state_file(
    args: &AnalyzeArgs,
    implementation_path: &std::path::Path,
    tests_path: &std::path::Path,
    implementation_source: &str,
    tests_source: &str,
) -> Option<RunResult> {
    match futomani::state::parse_state_implementation(
        implementation_source,
        tests_source,
        None,
        &args.function,
    ) {
        Ok((imp, target)) => {
            if let Some(set) = file_method_fallback(
                args,
                &imp,
                target,
                implementation_path,
                tests_path,
                implementation_source,
                tests_source,
            ) {
                return Some(diagnose_files(args, &set, true, None));
            }
            Some(run_state(args, None, implementation_source, tests_source))
        }
        Err(error)
            if futomani::state::mutable_state_target(
                implementation_source,
                None,
                &args.function,
            ) =>
        {
            note_state_flags(args);
            Some(report_state_unavailable(
                args,
                &args.function,
                &error.to_string(),
            ))
        }
        Err(_) => None,
    }
}

/// File mode: the `&self` set when an empty state read should use that route.
fn file_method_fallback(
    args: &AnalyzeArgs,
    imp: &futomani::state::StateImpl,
    target: usize,
    implementation_path: &std::path::Path,
    tests_path: &std::path::Path,
    implementation_source: &str,
    tests_source: &str,
) -> Option<SourceSet> {
    let set = file_set(
        implementation_path,
        tests_path,
        implementation_source,
        tests_source,
        DiagnosisEntry::Method {
            type_name: imp.type_name.clone(),
        },
    );
    let ready = method_fallback_ready(
        args,
        imp,
        target,
        tests_source,
        &[implementation_source],
        implementation_source,
        &set,
    );
    ready.then_some(set)
}

/// Project mode: the same source set [`diagnose_method_sites`] diagnoses.
fn method_project_set(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    file: &futomani::project::ProjectFile,
    type_name: &str,
) -> SourceSet {
    let test_texts: Vec<String> = project
        .files
        .iter()
        .filter(|candidate| candidate.source.contains(&args.function))
        .map(|candidate| candidate.source.clone())
        .collect();
    SourceSet {
        entry: DiagnosisEntry::Method {
            type_name: type_name.to_owned(),
        },
        embedded_module_only: true,
        combined_module_tests: true,
        implementation_path: None,
        module_file: Some(file.path.clone()),
        implementation_label: file.path.display().to_string(),
        tests_label: "the project".to_string(),
        implementation: futomani::project::function_view(&file.source),
        test_texts,
        embedded_sources: Vec::new(),
    }
}

/// Project mode: the `&self` set when one site's empty state read should use that route.
///
/// Several sites for the same type keep the state result.
fn project_method_fallback(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    imp: &futomani::state::StateImpl,
    target: usize,
    file: &futomani::project::ProjectFile,
) -> Option<SourceSet> {
    let sites = project_methods(args, project, Some(&imp.type_name));
    if sites.len() != 1 {
        return None;
    }
    let sources = trace_sources(project, &imp.type_name);
    let set = method_project_set(args, project, file, &imp.type_name);
    let ready = method_fallback_ready(args, imp, target, "", &sources, &file.source, &set);
    ready.then_some(set)
}

/// Routes method diagnosis across a whole project: with `--type`,
/// the files defining that type with a readable target method; without,
/// The sources of the mentioning files other than `file` itself, joined
/// as the tests a generic state type is specialized from.
fn other_sources(
    mentioning: &[&futomani::project::ProjectFile],
    file: &futomani::project::ProjectFile,
) -> String {
    mentioning
        .iter()
        .filter(|other| other.path != file.path)
        .map(|other| other.source.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

/// state discovery in every file, unless a free function claims the
/// name first.
fn route_state_project(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    free_function_claims: bool,
) -> Option<RunResult> {
    // A file that never mentions the target name cannot define it,
    // call it, or hold its traces: only mentioning files are parsed.
    // The substring scan itself is the cheap part.
    let mentioning: Vec<&futomani::project::ProjectFile> = project
        .files
        .iter()
        .filter(|file| file.source.contains(&args.function))
        .collect();
    if let Some(type_name) = &args.type_name {
        return Some(route_typed_project(args, project, type_name, &mentioning));
    }
    if free_function_claims {
        return None;
    }
    let mut candidates: Vec<(
        futomani::state::StateImpl,
        usize,
        &futomani::project::ProjectFile,
    )> = Vec::new();
    let mut blocked_state: Option<String> = None;
    for file in &mentioning {
        let tests = other_sources(&mentioning, file);
        match futomani::state::parse_state_implementation(
            &file.source,
            &tests,
            None,
            &args.function,
        ) {
            Ok((imp, target)) => {
                if candidates
                    .iter()
                    .any(|(existing, _, _)| existing.type_name == imp.type_name)
                {
                    return Some(Err(format!(
                        "state type `{}` is defined in several files; use file mode to pick one",
                        imp.type_name
                    )
                    .into()));
                }
                candidates.push((imp, target, *file));
            }
            Err(error) => {
                if blocked_state.is_none()
                    && futomani::state::mutable_state_target(&file.source, None, &args.function)
                {
                    blocked_state = Some(error.to_string());
                }
            }
        }
    }
    match candidates.as_slice() {
        [(imp, target, file)] => {
            if let Some(set) = project_method_fallback(args, project, imp, *target, file) {
                return Some(diagnose_files(args, &set, false, Some(&project.root)));
            }
            note_state_flags(args);
            Some(report_state(
                args,
                imp,
                *target,
                "",
                &trace_sources(project, &imp.type_name),
            ))
        }
        [] => blocked_state.map(|reason| {
            note_state_flags(args);
            report_state_unavailable(args, &args.function, &reason)
        }),
        several => Some(Err(format!(
            "method `{}` is readable on several state types ({}); pass --type to choose",
            args.function,
            several
                .iter()
                .map(|(imp, _, _)| imp.type_name.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        )
        .into())),
    }
}

/// Project mode with `--type`: a readable state method of that type,
/// then an associated function, then an `&self` method.
fn route_typed_project(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    type_name: &str,
    mentioning: &[&futomani::project::ProjectFile],
) -> RunResult {
    let mut candidates: Vec<(
        futomani::state::StateImpl,
        usize,
        &futomani::project::ProjectFile,
    )> = Vec::new();
    let mut struct_error: Option<String> = None;
    let mut blocked_state: Option<String> = None;
    for file in mentioning {
        let tests = other_sources(mentioning, file);
        match futomani::state::parse_state_implementation(
            &file.source,
            &tests,
            Some(type_name),
            &args.function,
        ) {
            Ok((imp, target)) => candidates.push((imp, target, file)),
            Err(error) => {
                let message = error.to_string();
                if blocked_state.is_none()
                    && futomani::state::mutable_state_target(
                        &file.source,
                        Some(type_name),
                        &args.function,
                    )
                {
                    blocked_state = Some(message.clone());
                }
                if file.source.contains(&format!("struct {type_name}")) {
                    struct_error = Some(message);
                }
            }
        }
    }
    match candidates.as_slice() {
        [(imp, target, file)] => {
            if let Some(set) = project_method_fallback(args, project, imp, *target, file) {
                return diagnose_files(args, &set, false, Some(&project.root));
            }
            note_state_flags(args);
            report_state(
                args,
                imp,
                *target,
                "",
                &trace_sources(project, &imp.type_name),
            )
        }
        [] => {
            if let Some(reason) = blocked_state {
                note_state_flags(args);
                return report_state_unavailable(
                    args,
                    &format!("{type_name}::{}", args.function),
                    &reason,
                );
            }
            if let Some(result) = project_associated_result(args, project, Some(type_name)) {
                result
            } else if let Some(result) = project_method_result(args, project, Some(type_name)) {
                result
            } else if let Some(reason) = project_receiver_boundary(args, project, Some(type_name)) {
                report_boundary(args, &reason)
            } else {
                note_state_flags(args);
                let reason = struct_error.unwrap_or_else(|| {
                    format!(
                        "no file defines state type `{type_name}` with a readable method `{}`",
                        args.function
                    )
                });
                report_state_unavailable(args, &format!("{type_name}::{}", args.function), &reason)
            }
        }
        _ => {
            note_state_flags(args);
            Err(format!(
                "state type `{type_name}` with method `{}` is defined in several files; use file mode to pick one",
                args.function
            )
            .into())
        }
    }
}

fn trace_sources<'a>(project: &'a futomani::project::Project, type_name: &str) -> Vec<&'a str> {
    project
        .files
        .iter()
        .filter(|file| file.source.contains(type_name))
        .map(|file| file.source.as_str())
        .collect()
}

/// Prints the flags note shared by every method-diagnosis route.
fn note_state_flags(args: &AnalyzeArgs) {
    if args.execute || args.class_sufficiency {
        eprintln!("note: --execute and --class-sufficiency are not available for method diagnosis");
    }
}

/// Project mode: no files named, so the target and its tests are
/// resolved across the whole Cargo project.
fn run_project(args: &AnalyzeArgs) -> RunResult {
    let project = futomani::project::load_project(args.manifest_path.as_deref())?;
    eprintln!(
        "note: project mode: scanned {} files under {}",
        project.files.len(),
        project.root.display()
    );
    // The free-function scan runs once here; the state route reuses
    // its outcome instead of parsing the mentioning files again.
    let defining: Vec<&futomani::project::ProjectFile> = project
        .files
        .iter()
        .filter(|file| {
            file.source.contains(&args.function)
                && futomani::state::has_free_function(&file.source, &args.function)
        })
        .collect();
    if let Some(result) = route_state_project(args, &project, !defining.is_empty()) {
        return result;
    }
    match defining.as_slice() {
        [only] => {
            // Tests for the target can only live in files that
            // mention its name; the rest are not parsed at all.
            let all: Vec<String> = project
                .files
                .iter()
                .filter(|file| file.source.contains(&args.function))
                .map(|file| file.source.clone())
                .collect();
            diagnose_files(
                args,
                &SourceSet {
                    entry: DiagnosisEntry::FreeFunction,
                    embedded_module_only: true,
                    combined_module_tests: true,
                    implementation_path: None,
                    module_file: Some(only.path.clone()),
                    implementation_label: only.path.display().to_string(),
                    tests_label: "the project".to_string(),
                    implementation: futomani::project::function_view(&only.source),
                    test_texts: all,
                    embedded_sources: Vec::new(),
                },
                false,
                Some(&project.root),
            )
        }
        [] => {
            if let Some(result) = project_associated_result(args, &project, None) {
                return result;
            }
            if let Some(result) = project_method_result(args, &project, None) {
                return result;
            }
            if let Some(reason) = project_receiver_boundary(args, &project, None) {
                return report_boundary(args, &reason);
            }
            let report = UnsupportedReport::new(
                &args.function,
                None,
                args.max_nodes,
                args.max_candidates,
                format!(
                    "no function or state method named `{}` in the project",
                    args.function
                ),
            );
            let mut out = io::stdout().lock();
            let style = args.color.text_style(&out);
            match args.format {
                Format::Text => report.write_styled_text(&mut out, style)?,
                Format::Json => report::write_json(&mut out, &report)?,
            }
            Ok(DiagnosisExit::Reported)
        }
        several => Err(format!(
            "the function `{}` is defined in several files ({}); use file mode to pick one",
            args.function,
            several
                .iter()
                .map(|file| file.path.display().to_string())
                .collect::<Vec<_>>()
                .join(", ")
        )
        .into()),
    }
}

/// Narrows several candidate types to those whose target lowers.
///
/// Discovery registers generic impls (D74), so one name can be defined
/// on several types while only one of them is readable against the
/// tests. A name is ambiguous only when more than one candidate
/// lowers, the same readability test the state route applies to its
/// candidates. When none lowers, the original list is kept, so the
/// ambiguity error still names every candidate.
fn readable_only(types: Vec<String>, lowers: impl Fn(&str) -> bool) -> Vec<String> {
    if types.len() <= 1 {
        return types;
    }
    let readable: Vec<String> = types
        .iter()
        .filter(|type_name| lowers(type_name))
        .cloned()
        .collect();
    if readable.is_empty() { types } else { readable }
}

fn ambiguous_associated(function: &str, types: &[String]) -> String {
    format!(
        "associated function `{function}` is defined on several types ({}); pass --type to choose",
        types.join(", ")
    )
}

fn ambiguous_method(function: &str, types: &[String]) -> String {
    format!(
        "method `{function}` is defined on several types ({}); pass --type to choose",
        types.join(", ")
    )
}

struct AssocSite<'a> {
    file: &'a futomani::project::ProjectFile,
    type_name: String,
}

fn project_associated<'a>(
    args: &AnalyzeArgs,
    project: &'a futomani::project::Project,
    type_filter: Option<&str>,
) -> Vec<AssocSite<'a>> {
    let mut sites = Vec::new();
    for file in &project.files {
        if !file.source.contains(&args.function) {
            continue;
        }
        for type_name in associated_types(&file.source, &args.function) {
            if type_filter.is_some_and(|wanted| wanted != type_name) {
                continue;
            }
            sites.push(AssocSite { file, type_name });
        }
    }
    sites
}

/// One associated-function diagnosis, or an ambiguity error.
/// `None` when no file defines a matching function.
fn project_associated_result(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    type_filter: Option<&str>,
) -> Option<RunResult> {
    let sites = project_associated(args, project, type_filter);
    if sites.is_empty() {
        return None;
    }
    Some(diagnose_associated_sites(args, project, &sites))
}

fn diagnose_associated_sites(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    sites: &[AssocSite<'_>],
) -> RunResult {
    if sites.len() > 1 {
        let mentioning: String = project
            .files
            .iter()
            .filter(|file| file.source.contains(&args.function))
            .map(|file| file.source.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let readable: Vec<AssocSite<'_>> = sites
            .iter()
            .filter(|site| {
                parse_instantiated_assoc_project(
                    &futomani::project::function_view(&site.file.source),
                    &mentioning,
                    &args.function,
                    Some(&site.type_name),
                    &project.root,
                    &site.file.path,
                )
                .is_ok()
            })
            .map(|site| AssocSite {
                file: site.file,
                type_name: site.type_name.clone(),
            })
            .collect();
        if readable.len() == 1 {
            return diagnose_associated_sites(args, project, &readable);
        }
        if readable.len() > 1 {
            return Err(associated_site_ambiguity(&args.function, &readable).into());
        }
    }
    let [site] = sites else {
        return Err(associated_site_ambiguity(&args.function, sites).into());
    };
    let mentioning: Vec<String> = project
        .files
        .iter()
        .filter(|file| file.source.contains(&args.function))
        .map(|file| file.source.clone())
        .collect();
    diagnose_files(
        args,
        &SourceSet {
            entry: DiagnosisEntry::Associated {
                type_name: Some(site.type_name.clone()),
            },
            embedded_module_only: true,
            combined_module_tests: true,
            implementation_path: None,
            module_file: Some(site.file.path.clone()),
            implementation_label: site.file.path.display().to_string(),
            tests_label: "the project".to_string(),
            implementation: futomani::project::function_view(&site.file.source),
            test_texts: mentioning,
            embedded_sources: Vec::new(),
        },
        false,
        Some(&project.root),
    )
}

fn associated_site_ambiguity(function: &str, sites: &[AssocSite<'_>]) -> String {
    let mut types = Vec::new();
    for site in sites {
        if !types.iter().any(|seen: &String| seen == &site.type_name) {
            types.push(site.type_name.clone());
        }
    }
    if types.len() > 1 {
        return ambiguous_associated(function, &types);
    }
    let type_name = types.first().map_or(function, String::as_str);
    let mut files = Vec::new();
    for site in sites {
        let path = site.file.path.display().to_string();
        if !files.contains(&path) {
            files.push(path);
        }
    }
    format!(
        "associated function `{function}` of type `{type_name}` is defined in several files ({}); use file mode to pick one",
        files.join(", ")
    )
}

struct MethodSite<'a> {
    file: &'a futomani::project::ProjectFile,
    type_name: String,
}

fn project_methods<'a>(
    args: &AnalyzeArgs,
    project: &'a futomani::project::Project,
    type_filter: Option<&str>,
) -> Vec<MethodSite<'a>> {
    let mut sites = Vec::new();
    for file in &project.files {
        if !file.source.contains(&args.function) {
            continue;
        }
        for type_name in method_types(&file.source, &args.function) {
            if type_filter.is_some_and(|wanted| wanted != type_name) {
                continue;
            }
            sites.push(MethodSite { file, type_name });
        }
    }
    sites
}

/// One `&self` method diagnosis, or an ambiguity error.
/// `None` when no file defines a matching method.
fn project_method_result(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    type_filter: Option<&str>,
) -> Option<RunResult> {
    let sites = project_methods(args, project, type_filter);
    if sites.is_empty() {
        return None;
    }
    Some(diagnose_method_sites(args, project, &sites))
}

fn diagnose_method_sites(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    sites: &[MethodSite<'_>],
) -> RunResult {
    if sites.len() > 1 {
        let mentioning: String = project
            .files
            .iter()
            .filter(|file| file.source.contains(&args.function))
            .map(|file| file.source.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let readable: Vec<MethodSite<'_>> = sites
            .iter()
            .filter(|site| {
                parse_instantiated_method_project(
                    &futomani::project::function_view(&site.file.source),
                    &mentioning,
                    &args.function,
                    Some(&site.type_name),
                    &project.root,
                    &site.file.path,
                )
                .is_ok()
            })
            .map(|site| MethodSite {
                file: site.file,
                type_name: site.type_name.clone(),
            })
            .collect();
        if readable.len() == 1 {
            return diagnose_method_sites(args, project, &readable);
        }
        if readable.len() > 1 {
            return Err(method_site_ambiguity(&args.function, &readable).into());
        }
    }
    let [site] = sites else {
        return Err(method_site_ambiguity(&args.function, sites).into());
    };
    let mentioning: Vec<String> = project
        .files
        .iter()
        .filter(|file| file.source.contains(&args.function))
        .map(|file| file.source.clone())
        .collect();
    diagnose_files(
        args,
        &SourceSet {
            entry: DiagnosisEntry::Method {
                type_name: site.type_name.clone(),
            },
            embedded_module_only: true,
            combined_module_tests: true,
            implementation_path: None,
            module_file: Some(site.file.path.clone()),
            implementation_label: site.file.path.display().to_string(),
            tests_label: "the project".to_string(),
            implementation: futomani::project::function_view(&site.file.source),
            test_texts: mentioning,
            embedded_sources: Vec::new(),
        },
        false,
        Some(&project.root),
    )
}

fn method_site_ambiguity(function: &str, sites: &[MethodSite<'_>]) -> String {
    let mut types = Vec::new();
    for site in sites {
        if !types.iter().any(|seen: &String| seen == &site.type_name) {
            types.push(site.type_name.clone());
        }
    }
    if types.len() > 1 {
        return ambiguous_method(function, &types);
    }
    let type_name = types.first().map_or(function, String::as_str);
    let mut files = Vec::new();
    for site in sites {
        let path = site.file.path.display().to_string();
        if !files.contains(&path) {
            files.push(path);
        }
    }
    format!(
        "method `{function}` of type `{type_name}` is defined in several files ({}); use file mode to pick one",
        files.join(", ")
    )
}

fn project_receiver_boundary(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    type_filter: Option<&str>,
) -> Option<String> {
    let mut reasons = Vec::new();
    for file in &project.files {
        if !file.source.contains(&args.function) {
            continue;
        }
        let Some(reason) = receiver_out_of_scope(&file.source, &args.function, type_filter) else {
            continue;
        };
        if !reasons.contains(&reason) {
            reasons.push(reason);
        }
    }
    if reasons.is_empty() {
        None
    } else {
        Some(reasons.join(" "))
    }
}
