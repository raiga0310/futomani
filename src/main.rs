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
    candidate::generate,
    frontend::{
        FrontendError, check_syntax, parse_implementation, parse_specification, parse_tests,
    },
    report::{self, TextStyle, UnsupportedReport},
};

#[derive(Parser)]
#[command(about = "Analyze Boolean Rust functions, specifications, and tests")]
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
    specification: PathBuf,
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
    let specification_source = read(&args.specification)?;
    let tests_source = read(&args.tests)?;
    let implementation = parse_implementation(&implementation_source, &args.function);
    let specification = parse_specification(&specification_source, &args.function);
    let tests = match &implementation {
        Ok(function) => parse_tests(&tests_source, &function.signature),
        Err(_) => check_syntax(&tests_source).map(|()| Vec::new()),
    };

    let failures = [
        (implementation.as_ref().err(), &args.implementation),
        (specification.as_ref().err(), &args.specification),
        (tests.as_ref().err(), &args.tests),
    ];
    for (failure, path) in failures {
        if let Some(error @ FrontendError::Parse(_)) = failure {
            return Err(format!("{}: {error}", path.display()).into());
        }
    }

    let mut out = io::stdout().lock();
    let style = args.color.text_style(&out);
    if let Some((Some(FrontendError::Unsupported(reason)), path)) =
        failures.into_iter().find(|(failure, _)| failure.is_some())
    {
        let report = UnsupportedReport::new(
            &args.function,
            implementation
                .as_ref()
                .ok()
                .map(|function| &function.signature),
            args.max_nodes,
            args.max_candidates,
            format!("{}: {reason}", path.display()),
        );
        match args.format {
            Format::Text => report.write_styled_text(&mut out, style)?,
            Format::Json => report::write_json(&mut out, &report)?,
        }
    } else {
        let (implementation, specification, tests) = (implementation?, specification?, tests?);
        let space = generate(
            implementation.signature.arity(),
            args.max_nodes,
            args.max_candidates,
        );
        let analysis = analyze(&implementation, &specification, &tests, &space);
        match args.format {
            Format::Text => report::write_styled_text(&mut out, &analysis, style)?,
            Format::Json => report::write_json(&mut out, &analysis)?,
        }
    }
    Ok(())
}
