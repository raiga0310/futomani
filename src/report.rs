//! Serializes completed analyses and skipped runs for CLI consumers.

use std::{
    fmt::Display,
    io::{self, Write},
};

use serde::Serialize;

use crate::analyzer::{Analysis, CHECK_NAMES, Check, GRAMMAR, GUARANTEE_SCOPE, Metadata};
use crate::contract::DiagnosticStatus;
use crate::ir::Signature;

/// Presentation mode for text reports.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TextStyle {
    /// Emit plain text.
    #[default]
    Plain,
    /// Emit ANSI styles.
    Ansi,
}

impl TextStyle {
    fn escape(self, sequence: &'static str) -> &'static str {
        match self {
            Self::Plain => "",
            Self::Ansi => sequence,
        }
    }

    fn label(self, label: &str) -> String {
        let bold = self.escape("\x1b[1m");
        let normal = self.escape("\x1b[22m");
        format!("{bold}{label}{normal}")
    }

    fn metadata(self, label: &str, value: impl Display) -> String {
        let bold_dim = self.escape("\x1b[1;2m");
        let dim = self.escape("\x1b[22;2m");
        let normal = self.escape("\x1b[22m");
        format!("{bold_dim}{label}{dim}{value}{normal}")
    }

    fn status(self, status: DiagnosticStatus) -> String {
        let foreground = self.escape(match status {
            DiagnosticStatus::Satisfied => "\x1b[32m",
            DiagnosticStatus::Violated => "\x1b[31m",
            DiagnosticStatus::Inconsistent => "\x1b[33m",
            DiagnosticStatus::Unknown => "\x1b[90m",
            DiagnosticStatus::Unsupported => "\x1b[35m",
        });
        let reset = self.escape("\x1b[39m");
        format!("{foreground}{status}{reset}")
    }
}

/// Report for an analysis skipped because the input is outside the supported subset.
#[derive(Debug, Serialize)]
pub struct UnsupportedReport<'a> {
    status: DiagnosticStatus,
    reason: String,
    counterexamples: Option<()>,
    metadata: UnsupportedMetadata<'a>,
}

// Keep Analysis intact. A skipped run can lack a signature and has no
// exploration result, so its report uses optional fields for those values.
#[derive(Debug, Serialize)]
struct UnsupportedMetadata<'a> {
    function_name: &'a str,
    signature: Option<String>,
    candidate_class: RequestedClass,
    input_domain_size: Option<usize>,
    max_candidates: usize,
    generated_count: usize,
    truncated: Option<bool>,
    verified: [&'static str; 0],
    not_verified: [&'static str; 4],
    guarantee_scope: &'static str,
}

#[derive(Debug, Serialize)]
struct RequestedClass {
    grammar: &'static str,
    max_nodes: usize,
    arity: Option<usize>,
}

impl<'a> UnsupportedReport<'a> {
    /// Record the requested bounds and any available signature for a skipped analysis.
    pub fn new(
        function_name: &'a str,
        signature: Option<&Signature>,
        max_nodes: usize,
        max_candidates: usize,
        reason: String,
    ) -> Self {
        let arity = signature.map(Signature::arity);
        Self {
            status: DiagnosticStatus::Unsupported,
            reason,
            counterexamples: None,
            metadata: UnsupportedMetadata {
                function_name,
                signature: signature.map(Signature::rust_source),
                candidate_class: RequestedClass {
                    grammar: GRAMMAR,
                    max_nodes,
                    arity,
                },
                input_domain_size: arity.map(|arity| 1 << arity),
                max_candidates,
                generated_count: 0,
                truncated: None,
                verified: [],
                not_verified: CHECK_NAMES,
                guarantee_scope: GUARANTEE_SCOPE,
            },
        }
    }

    /// Render the reason for skipping analysis and the requested candidate scope.
    ///
    /// # Errors
    ///
    /// Returns the underlying write error if output fails.
    pub fn write_text(&self, out: &mut impl Write) -> io::Result<()> {
        self.write_styled_text(out, TextStyle::Plain)
    }

    /// Render the skipped-analysis report with the selected text style.
    ///
    /// # Errors
    ///
    /// Returns the underlying write error if output fails.
    pub fn write_styled_text(&self, out: &mut impl Write, style: TextStyle) -> io::Result<()> {
        let meta = &self.metadata;
        let class = &meta.candidate_class;
        writeln!(out, "{} {}", style.label("Target:"), meta.function_name)?;
        writeln!(
            out,
            "{} {}",
            style.label("Signature:"),
            meta.signature.as_deref().unwrap_or("unavailable")
        )?;
        writeln!(
            out,
            "{}",
            style.metadata(
                "Requested candidate class C_k:",
                format_args!(" {}", class.grammar)
            )
        )?;
        writeln!(
            out,
            "{}",
            style.metadata("Maximum nodes:", format_args!(" {}", class.max_nodes))
        )?;
        if let (Some(arity), Some(size)) = (class.arity, meta.input_domain_size) {
            writeln!(
                out,
                "{}{}",
                style.metadata("Arity:", format_args!(" {arity}; ")),
                style.metadata(
                    "input domain:",
                    format_args!(" all {size} Boolean assignments")
                )
            )?;
        } else {
            writeln!(
                out,
                "{}",
                style.metadata("Arity and input domain:", " unavailable")
            )?;
        }
        writeln!(
            out,
            "{}",
            style.metadata(
                "Exploration:",
                format_args!(" skipped (candidate cap: {})", meta.max_candidates)
            )
        )?;
        writeln!(out, "\n{}: {}", style.status(self.status), self.reason)?;
        writeln!(
            out,
            "{} unavailable (analysis skipped)",
            style.label("Counterexamples:")
        )?;
        summary(
            out,
            &meta.verified,
            &meta.not_verified,
            meta.guarantee_scope,
            style,
        )
    }
}

/// Write a pretty-printed JSON report followed by a newline.
///
/// # Errors
///
/// Returns an I/O error if serialization or writing fails.
pub fn write_json(out: &mut impl Write, report: &impl Serialize) -> io::Result<()> {
    serde_json::to_writer_pretty(&mut *out, report)?;
    writeln!(out)
}

/// Render all four checks with available evidence and the candidate guarantee scope.
///
/// # Errors
///
/// Returns the underlying write error if output fails.
pub fn write_text(out: &mut impl Write, analysis: &Analysis) -> io::Result<()> {
    write_styled_text(out, analysis, TextStyle::Plain)
}

/// Render all four checks with the selected text style.
///
/// # Errors
///
/// Returns the underlying write error if output fails.
pub fn write_styled_text(
    out: &mut impl Write,
    analysis: &Analysis,
    style: TextStyle,
) -> io::Result<()> {
    let meta = &analysis.metadata;
    write_analysis_header(out, meta, style)?;

    write_check(
        out,
        'A',
        CHECK_NAMES[0],
        &analysis.signature_compatibility,
        style,
    )?;
    if analysis.signature_compatibility.status == DiagnosticStatus::Satisfied {
        writeln!(
            out,
            "  A candidate matches the specification on every input."
        )?;
    }

    write_check(out, 'B', CHECK_NAMES[1], &analysis.test_consistency, style)?;
    if analysis.test_consistency.reason.is_none() {
        writeln!(
            out,
            "  {} {}",
            style.label("Tests compared:"),
            analysis.test_consistency.evidence.len()
        )?;
    }
    for test in &analysis.test_consistency.evidence {
        writeln!(
            out,
            "  {} test expects {}, spec returns {}",
            style.label(&format!("Input ({}):", arguments(&test.inputs))),
            test.expected,
            test.spec_output
        )?;
    }

    write_check(out, 'C', CHECK_NAMES[2], &analysis.conformance, style)?;
    if let Some(example) = &analysis.conformance.evidence {
        writeln!(
            out,
            "  {} ({})",
            style.label("Counterexample input:"),
            arguments(&example.inputs)
        )?;
        writeln!(
            out,
            "  {} {}; {} {}",
            style.label("Implementation output:"),
            example.impl_output,
            style.label("spec output:"),
            example.spec_output
        )?;
    } else {
        no_counterexample(out, analysis.conformance.status, style)?;
    }

    write_check(out, 'D', CHECK_NAMES[3], &analysis.sufficiency, style)?;
    if let Some(example) = &analysis.sufficiency.evidence {
        let inputs = arguments(&example.suggested_test.inputs);
        let expected = example.suggested_test.expected;
        writeln!(out, "  {}", style.label("Counterexample candidate:"))?;
        writeln!(out, "{} {{\n    {}\n}}", meta.signature, example.body)?;
        writeln!(
            out,
            "  {} {}",
            style.label("Passes all existing tests:"),
            example.passes_all_tests
        )?;
        writeln!(out, "  {} ({inputs})", style.label("Distinguishing input:"))?;
        writeln!(
            out,
            "  {} {}; {} {expected}",
            style.label("Candidate output:"),
            example.candidate_output,
            style.label("spec output:")
        )?;
        writeln!(out, "  {}", style.label("Suggested additional test:"))?;
        writeln!(
            out,
            "  assert_eq!({}({inputs}), {expected});",
            meta.function_name
        )?;
    } else {
        no_counterexample(out, analysis.sufficiency.status, style)?;
    }

    summary(
        out,
        &meta.verified,
        &meta.not_verified,
        meta.guarantee_scope,
        style,
    )
}

fn write_analysis_header(
    out: &mut impl Write,
    meta: &Metadata,
    style: TextStyle,
) -> io::Result<()> {
    let class = &meta.candidate_class;
    writeln!(out, "{} {}", style.label("Target:"), meta.function_name)?;
    writeln!(out, "{} {}", style.label("Signature:"), meta.signature)?;
    writeln!(
        out,
        "{}",
        style.metadata("Candidate class C_k:", format_args!(" {}", class.grammar))
    )?;
    writeln!(
        out,
        "{}{}",
        style.metadata("Maximum nodes:", format_args!(" {}; ", class.max_nodes)),
        style.metadata("arity:", format_args!(" {}", class.arity))
    )?;
    writeln!(
        out,
        "{}",
        style.metadata(
            "Input domain:",
            format_args!(" all {} Boolean assignments", meta.input_domain_size)
        )
    )?;
    writeln!(
        out,
        "{}",
        style.metadata(
            "Exploration:",
            format_args!(
                " {} expressions visited (cap: {}, truncated: {})",
                meta.generated_count, meta.max_candidates, meta.truncated
            )
        )
    )?;
    writeln!(
        out,
        "{}",
        style.metadata(
            "Guarantee scope:",
            format_args!(" {}", meta.guarantee_scope)
        )
    )
}

fn write_check(
    out: &mut impl Write,
    letter: char,
    name: &str,
    check: &Check<impl Sized>,
    style: TextStyle,
) -> io::Result<()> {
    let bold = style.escape("\x1b[1m");
    let normal = style.escape("\x1b[22m");
    writeln!(
        out,
        "\n{bold}{letter}. {name}: {}{normal}",
        style.status(check.status)
    )?;
    if let Some(reason) = check.reason {
        writeln!(out, "  {reason}")?;
    }
    Ok(())
}

fn no_counterexample(
    out: &mut impl Write,
    status: DiagnosticStatus,
    style: TextStyle,
) -> io::Result<()> {
    let message = match status {
        DiagnosticStatus::Satisfied => "none",
        DiagnosticStatus::Unsupported => "unavailable",
        _ => "none found",
    };
    writeln!(out, "  {} {message}", style.label("Counterexample:"))
}

fn arguments(inputs: &[bool]) -> String {
    inputs
        .iter()
        .map(bool::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

fn summary(
    out: &mut impl Write,
    verified: &[&str],
    not_verified: &[&str],
    scope: &str,
    style: TextStyle,
) -> io::Result<()> {
    writeln!(out)?;
    for (label, checks) in [("Verified:", verified), ("Not verified:", not_verified)] {
        if checks.is_empty() {
            writeln!(out, "{}", style.metadata(label, " none"))?;
        } else {
            writeln!(
                out,
                "{}",
                style.metadata(label, format_args!(" {}", checks.join(", ")))
            )?;
        }
    }
    writeln!(
        out,
        "{}",
        style.metadata("Guarantee scope:", format_args!(" {scope}"))
    )
}
