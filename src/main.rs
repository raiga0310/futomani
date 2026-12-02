//! Command-line entry point for diagnosing a small Rust function from source files.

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
    analyzer::{Analysis, analyze, analyze_primary, analyze_valued},
    candidate::{generate, generate_typed, generate_valued},
    contract::{SkippedTest, TestCase},
    execute::{self, DEFAULT_TIMEOUT_MS, ExecutionOptions},
    frontend::{
        FrontendError, parse_embedded_tests, parse_instantiated, parse_tests, return_constants,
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
    /// Execute the target function in a generated harness and append
    /// a development trace. The trace is not part of the verdict and
    /// is omitted from Verified and Not verified. Off by default:
    /// without this flag nothing is executed. The harness includes
    /// the implementation file, unless --manifest-path selects the
    /// target crate instead.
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
    /// Also enumerate the candidate class and print it as 「クラス十分性」.
    /// The heading states that the section does not change check B.
    /// `--max-candidates` applies only there.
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
    body: Option<&Body>,
    implementation_source: &str,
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
        &args.implementation,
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
    let read = |path: &PathBuf| {
        fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
    };
    let implementation_source = read(&args.implementation)?;
    let tests_source = read(&args.tests)?;
    let mut parsed = parse_instantiated(&implementation_source, &tests_source, &args.function);
    let mut out = io::stdout().lock();
    let style = args.color.text_style(&out);

    let (signature, reason) = match &mut parsed {
        Ok(instantiated) => {
            let instantiation = instantiated.instantiation.clone();
            let implementation = &mut instantiated.implementation;
            match parse_tests(&tests_source, &implementation.signature) {
                Ok(mut parsed_tests) => {
                    // The implementation file's own #[cfg(test)]
                    // tests join the --tests file's: union of both
                    // sources, the file's cases first. The source
                    // already parsed as an implementation, so reading
                    // its embedded tests cannot fail.
                    if let Ok(embedded) =
                        parse_embedded_tests(&implementation_source, &implementation.signature)
                    {
                        parsed_tests.cases.extend(embedded.cases);
                        parsed_tests.skipped.extend(embedded.skipped);
                    }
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
                            if args.execute {
                                attach_execution(
                                    args,
                                    signature,
                                    implementation.body.as_ref().ok(),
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
