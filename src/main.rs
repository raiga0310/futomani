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
    contract::{ParsedTests, SkippedTest, TestCase},
    execute::{self, DEFAULT_TIMEOUT_MS, ExecutionOptions},
    frontend::{
        FrontendError, parse_embedded_module_tests, parse_embedded_tests, parse_instantiated,
        parse_tests, parse_tests_and_embedded_modules, return_constants,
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
    /// Diagnose a method of this type (a stateful store holding one map) instead of a free function.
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
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::from(2)
        }
    }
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

fn run(args: &AnalyzeArgs) -> Result<(), Box<dyn Error>> {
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
    if let Some(result) = route_state(args, &implementation_source, &tests_source) {
        return result;
    }
    diagnose_files(
        args,
        &SourceSet {
            embedded_module_only: false,
            combined_module_tests: false,
            implementation_path: Some(implementation_path.clone()),
            implementation_label: implementation_path.display().to_string(),
            tests_label: tests_path.display().to_string(),
            implementation: implementation_source.clone(),
            test_texts: vec![tests_source],
            embedded_sources: vec![implementation_source],
        },
        true,
    )
}

/// The sources one diagnosis runs over: a single implementation text
/// plus every text tests are read from.
struct SourceSet {
    embedded_module_only: bool,
    /// Project mode reads each test text's module-embedded tests in
    /// the same parse, so `embedded_sources` stays empty there.
    combined_module_tests: bool,
    implementation_path: Option<PathBuf>,
    implementation_label: String,
    tests_label: String,
    implementation: String,
    test_texts: Vec<String>,
    embedded_sources: Vec<String>,
}

/// Reads the test cases from every source in the set: plain test
/// files first, then tests embedded in implementation sources.
fn collect_tests(set: &SourceSet, signature: &Signature) -> Result<ParsedTests, FrontendError> {
    let mut total: Option<ParsedTests> = None;
    let mut embedded_total = ParsedTests {
        cases: Vec::new(),
        skipped: Vec::new(),
    };
    for text in &set.test_texts {
        let (parsed, embedded) = if set.combined_module_tests {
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
        let embedded = if set.embedded_module_only {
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

/// The free-function diagnosis over one source set.
fn diagnose_files(
    args: &AnalyzeArgs,
    set: &SourceSet,
    allow_execute: bool,
) -> Result<(), Box<dyn Error>> {
    let tests_joined = set.test_texts.join("\n");
    let mut parsed = parse_instantiated(&set.implementation, &tests_joined, &args.function);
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
                            return Ok(());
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
    Ok(())
}

fn run_state(
    args: &AnalyzeArgs,
    type_name: Option<&str>,
    implementation_source: &str,
    tests_source: &str,
) -> Result<(), Box<dyn Error>> {
    if args.execute || args.class_sufficiency {
        eprintln!("note: --execute and --class-sufficiency are not available for method diagnosis");
    }
    let parsed = futomani::state::parse_state_implementation(
        implementation_source,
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
) -> Result<(), Box<dyn Error>> {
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
    Ok(())
}

/// Prints the method-diagnosis unavailable report.
fn report_state_unavailable(
    args: &AnalyzeArgs,
    target_label: &str,
    reason: &str,
) -> Result<(), Box<dyn Error>> {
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
    Ok(())
}

/// Routes to method diagnosis when `--type` is given, or when the
/// target name belongs to no free function and exactly one state type
/// in the file offers it as a readable method.
fn route_state(
    args: &AnalyzeArgs,
    implementation_source: &str,
    tests_source: &str,
) -> Option<Result<(), Box<dyn Error>>> {
    if args.type_name.is_some() {
        return Some(run_state(
            args,
            args.type_name.as_deref(),
            implementation_source,
            tests_source,
        ));
    }
    let discoverable = !futomani::state::has_free_function(implementation_source, &args.function)
        && futomani::state::parse_state_implementation(implementation_source, None, &args.function)
            .is_ok();
    discoverable.then(|| run_state(args, None, implementation_source, tests_source))
}

/// Routes method diagnosis across a whole project: with `--type`,
/// the files defining that type with a readable target method; without,
/// state discovery in every file, unless a free function claims the
/// name first.
fn route_state_project(
    args: &AnalyzeArgs,
    project: &futomani::project::Project,
    free_function_claims: bool,
) -> Option<Result<(), Box<dyn Error>>> {
    // A file that never mentions the target name cannot define it,
    // call it, or hold its traces: only mentioning files are parsed.
    // The substring scan itself is the cheap part.
    let mentioning: Vec<&futomani::project::ProjectFile> = project
        .files
        .iter()
        .filter(|file| file.source.contains(&args.function))
        .collect();
    let trace_sources = |type_name: &str| -> Vec<&str> {
        project
            .files
            .iter()
            .filter(|file| file.source.contains(type_name))
            .map(|file| file.source.as_str())
            .collect()
    };
    if let Some(type_name) = &args.type_name {
        note_state_flags(args);
        let mut candidates: Vec<(futomani::state::StateImpl, usize)> = Vec::new();
        let mut struct_error: Option<String> = None;
        for file in &mentioning {
            match futomani::state::parse_state_implementation(
                &file.source,
                Some(type_name),
                &args.function,
            ) {
                Ok(parsed) => candidates.push(parsed),
                Err(error) => {
                    if file.source.contains(&format!("struct {type_name}")) {
                        struct_error = Some(error.to_string());
                    }
                }
            }
        }
        return Some(match candidates.as_slice() {
            [(imp, target)] => {
                report_state(args, imp, *target, "", &trace_sources(&imp.type_name))
            }
            [] => report_state_unavailable(
                args,
                &format!("{type_name}::{}", args.function),
                &struct_error.unwrap_or_else(|| {
                    format!(
                        "no file defines state type `{type_name}` with a readable method `{}`",
                        args.function
                    )
                }),
            ),
            _ => Err(format!(
                "state type `{type_name}` with method `{}` is defined in several files; use file mode to pick one",
                args.function
            )
            .into()),
        });
    }
    if free_function_claims {
        return None;
    }
    let mut candidates: Vec<(futomani::state::StateImpl, usize)> = Vec::new();
    for file in &mentioning {
        if let Ok((imp, target)) =
            futomani::state::parse_state_implementation(&file.source, None, &args.function)
        {
            if candidates
                .iter()
                .any(|(existing, _)| existing.type_name == imp.type_name)
            {
                return Some(Err(format!(
                    "state type `{}` is defined in several files; use file mode to pick one",
                    imp.type_name
                )
                .into()));
            }
            candidates.push((imp, target));
        }
    }
    match candidates.as_slice() {
        [(imp, target)] => {
            note_state_flags(args);
            Some(report_state(
                args,
                imp,
                *target,
                "",
                &trace_sources(&imp.type_name),
            ))
        }
        [] => None,
        several => Some(Err(format!(
            "method `{}` is readable on several state types ({}); pass --type to choose",
            args.function,
            several
                .iter()
                .map(|(imp, _)| imp.type_name.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        )
        .into())),
    }
}

/// Prints the flags note shared by every method-diagnosis route.
fn note_state_flags(args: &AnalyzeArgs) {
    if args.execute || args.class_sufficiency {
        eprintln!("note: --execute and --class-sufficiency are not available for method diagnosis");
    }
}

/// Project mode: no files named, so the target and its tests are
/// resolved across the whole Cargo project.
fn run_project(args: &AnalyzeArgs) -> Result<(), Box<dyn Error>> {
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
                    embedded_module_only: true,
                    combined_module_tests: true,
                    implementation_path: None,
                    implementation_label: only.path.display().to_string(),
                    tests_label: "the project".to_string(),
                    implementation: futomani::project::function_view(&only.source),
                    test_texts: all,
                    embedded_sources: Vec::new(),
                },
                false,
            )
        }
        [] => {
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
            Ok(())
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
