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
    analyzer::analyze,
    candidate::{generate, generate_typed},
    frontend::{parse_implementation, parse_tests},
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
    #[arg(long)]
    tests: PathBuf,
    #[arg(long)]
    function: String,
    #[arg(long, default_value_t = 7)]
    max_nodes: usize,
    #[arg(long, default_value_t = 100_000)]
    max_candidates: usize,
    /// Declare an integer parameter's domain as NAME=MIN..=MAX.
    /// Repeat for each integer parameter.
    #[arg(long)]
    domain: Vec<String>,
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

/// Parses one `--domain NAME=MIN..=MAX` declaration.
fn parse_domain(declaration: &str) -> Result<(String, i64, i64), Box<dyn Error>> {
    let invalid = || format!("invalid --domain `{declaration}`; expected NAME=MIN..=MAX");
    let (name, range) = declaration.split_once('=').ok_or_else(invalid)?;
    let (min, max) = range.split_once("..=").ok_or_else(invalid)?;
    if name.is_empty() {
        return Err(invalid().into());
    }
    Ok((
        name.to_owned(),
        min.parse().map_err(|_| invalid())?,
        max.parse().map_err(|_| invalid())?,
    ))
}

fn run(args: &AnalyzeArgs) -> Result<(), Box<dyn Error>> {
    let read = |path: &PathBuf| {
        fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
    };
    let implementation_source = read(&args.implementation)?;
    let tests_source = read(&args.tests)?;
    let mut domains: Vec<(String, i64, i64)> = Vec::new();
    for declaration in &args.domain {
        let domain = parse_domain(declaration)?;
        if domains.iter().any(|(name, _, _)| *name == domain.0) {
            return Err(format!("duplicate --domain for `{}`", domain.0).into());
        }
        domains.push(domain);
    }
    let implementation = parse_implementation(&implementation_source, &args.function, &domains);
    let mut out = io::stdout().lock();
    let style = args.color.text_style(&out);

    let (signature, reason) = match &implementation {
        Ok(implementation) => {
            let signature = &implementation.signature;
            match parse_tests(&tests_source, signature) {
                Ok(tests) => {
                    // The all-Boolean generator is frozen; signatures
                    // with a typed parameter use the typed generator.
                    let space = if signature
                        .param_types()
                        .iter()
                        .all(|ty| matches!(ty, Ty::Bool))
                    {
                        generate(signature.arity(), args.max_nodes, args.max_candidates)
                    } else {
                        generate_typed(signature.param_types(), args.max_nodes, args.max_candidates)
                    };
                    let body = implementation.body.as_ref().map_err(ToString::to_string);
                    let analysis = analyze(
                        signature,
                        body.as_ref().map_err(String::as_str).copied(),
                        &tests,
                        &space,
                    );
                    match args.format {
                        Format::Text => report::write_styled_text(&mut out, &analysis, style)?,
                        Format::Json => report::write_json(&mut out, &analysis)?,
                    }
                    return Ok(());
                }
                Err(error) => (
                    Some(signature),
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
