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
    analyzer::{analyze, analyze_valued},
    candidate::{generate, generate_typed, generate_valued},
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
                            let analysis = if signature.return_ty().is_bool() {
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
