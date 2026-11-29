//! Command-line entry point for diagnosing Boolean Rust contracts from source files.

use std::{
    env,
    error::Error,
    fs,
    io::{self, IsTerminal},
    path::PathBuf,
    process::ExitCode,
};

use clap::{Parser, Subcommand, ValueEnum};
use contract_lens::{
    analyzer::{Analysis, analyze, analyze_valued},
    candidate::{generate, generate_typed, generate_valued},
    contract::TestCase,
    execute::{self, DEFAULT_TIMEOUT_MS, ExecutionOptions},
    frontend::{parse_embedded_tests, parse_implementation, parse_tests, return_constants},
    ir::Ty,
    report::{self, TextStyle, UnsupportedReport},
};

#[derive(Parser)]
#[command(about = "Analyze tests for Boolean Rust functions")]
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
    #[arg(long)]
    implementation: PathBuf,
    /// File with #[test] functions. Tests are also read from
    /// #[cfg(test)] modules in the implementation file; the two
    /// sources are combined, this file's cases first.
    #[arg(long)]
    tests: PathBuf,
    #[arg(long)]
    function: String,
    #[arg(long, default_value_t = 7)]
    max_nodes: usize,
    #[arg(long, default_value_t = 100_000)]
    max_candidates: usize,
    #[arg(long, value_enum, default_value = "text")]
    format: Format,
    /// Control ANSI styling for text reports.
    #[arg(long, value_enum, default_value = "auto")]
    color: Color,
    /// Execute the target function in a generated harness and add
    /// an execution section to the report. Off by default: without
    /// this flag nothing is executed and the report is unchanged.
    /// The harness includes the implementation file, unless
    /// --manifest-path selects the target crate instead.
    #[arg(long)]
    execute: bool,
    /// Path to the target crate's Cargo.toml. With --execute, the
    /// harness depends on that crate by path and calls the public
    /// function, inheriting the crate's toolchain, edition and
    /// features through cargo. The target crate is never modified.
    #[arg(long, requires = "execute")]
    manifest_path: Option<PathBuf>,
    /// With --execute, also run untested points of stated domains
    /// and report their measured outputs as samples. Inferred
    /// domains are never sampled: their rows are interval
    /// representatives, not points the code stated.
    #[arg(long, requires = "execute")]
    execute_sample_stated: bool,
    /// Per-point timeout for --execute, in milliseconds. A point
    /// that does not finish in time is recorded as a timeout.
    #[arg(long, requires = "execute", default_value_t = DEFAULT_TIMEOUT_MS)]
    execute_timeout_ms: u64,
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
    let Command::Analyze(args) = Cli::parse().command;
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::from(2)
        }
    }
}

/// Runs the opt-in execution layer over a finished analysis and
/// attaches its section. The notice goes to stderr before anything
/// is executed, so a run never executes target code silently.
fn attach_execution(
    args: &AnalyzeArgs,
    signature: &contract_lens::ir::Signature,
    implementation_source: &str,
    tests: &[TestCase],
    analysis: &mut Analysis,
) {
    eprintln!(
        "note: --execute: the target function `{}` will be executed in a generated harness",
        args.function
    );
    let candidate = execute::candidate_outputs(signature, analysis.sufficiency.evidence.as_ref());
    let options = ExecutionOptions {
        manifest_path: args.manifest_path.clone(),
        sample_stated: args.execute_sample_stated,
        timeout_ms: args.execute_timeout_ms,
    };
    analysis.execution = Some(execute::run(
        signature,
        implementation_source,
        &args.implementation,
        tests,
        candidate.as_ref(),
        &options,
    ));
}

fn run(args: &AnalyzeArgs) -> Result<(), Box<dyn Error>> {
    let read = |path: &PathBuf| {
        fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
    };
    let implementation_source = read(&args.implementation)?;
    let tests_source = read(&args.tests)?;
    let mut implementation = parse_implementation(&implementation_source, &args.function);
    let mut out = io::stdout().lock();
    let style = args.color.text_style(&out);

    let (signature, reason) = match &mut implementation {
        Ok(implementation) => {
            match parse_tests(&tests_source, &implementation.signature) {
                Ok(mut parsed) => {
                    // The implementation file's own #[cfg(test)]
                    // tests join the --tests file's: union of both
                    // sources, the file's cases first. The source
                    // already parsed as an implementation, so reading
                    // its embedded tests cannot fail.
                    if let Ok(embedded) =
                        parse_embedded_tests(&implementation_source, &implementation.signature)
                    {
                        parsed.cases.extend(embedded.cases);
                        parsed.skipped.extend(embedded.skipped);
                    }
                    let tests = parsed.cases;
                    let skipped = parsed.skipped;
                    // Test literals complete any inferred domains
                    // before candidates are generated over them.
                    match implementation.finalize_domains(&tests) {
                        Ok(()) => {
                            let signature = &implementation.signature;
                            let body = implementation.body.as_ref().map_err(ToString::to_string);
                            let body = body.as_ref().map_err(String::as_str).copied();
                            let mut analysis = if signature.return_ty().is_bool() {
                                // The all-Boolean generator is frozen;
                                // signatures with a typed parameter use
                                // the typed generator.
                                let space = if signature.param_types().iter().all(Ty::is_bool) {
                                    generate(signature.arity(), args.max_nodes, args.max_candidates)
                                } else {
                                    generate_typed(
                                        signature.param_types(),
                                        args.max_nodes,
                                        args.max_candidates,
                                    )
                                };
                                analyze(signature, body, &tests, &skipped, &space)
                            } else {
                                let constants =
                                    return_constants(signature, &tests, &implementation.body);
                                let space = generate_valued(
                                    signature.param_types(),
                                    signature.return_ty(),
                                    &constants,
                                    args.max_nodes,
                                    args.max_candidates,
                                );
                                analyze_valued(signature, body, &tests, &skipped, &space)
                            };
                            if args.execute {
                                attach_execution(
                                    args,
                                    signature,
                                    &implementation_source,
                                    &tests,
                                    &mut analysis,
                                );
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
                            format!("{}: {error}", args.tests.display()),
                        ),
                    }
                }
                Err(error) => (
                    Some(&implementation.signature),
                    format!("{}: {error}", args.tests.display()),
                ),
            }
        }
        Err(error) => (None, format!("{}: {error}", args.implementation.display())),
    };
    if args.execute {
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
