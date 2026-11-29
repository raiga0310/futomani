//! Serializes completed analyses and skipped runs for CLI consumers.

use std::{
    fmt::Display,
    io::{self, Write},
};

use serde::Serialize;

use crate::analyzer::{
    Analysis, CHECK_NAMES, Check, GUARANTEE_SCOPE, GUARANTEE_SCOPE_INT, GUARANTEE_SCOPE_TYPED,
    Grammar, Metadata, SufficiencyEvidence,
};
use crate::contract::{DiagnosticStatus, summarize_skipped};
use crate::execute::{CandidateAgreement, ExecutionSection, PointOutcome, TestedPoint};
use crate::ir::{Signature, Ty, Value};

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
    metadata: UnsupportedMetadata<'a>,
}

// Keep Analysis intact. A skipped run can lack a signature and has no
// exploration result, so its report uses optional fields for those values.
#[derive(Debug, Serialize)]
struct UnsupportedMetadata<'a> {
    function_name: &'a str,
    signature: Option<String>,
    parameters: Option<Vec<String>>,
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
    grammar: Grammar,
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
        let typed = signature
            .is_some_and(|signature| signature.param_types().iter().any(|ty| !ty.is_bool()));
        let has_int =
            signature.is_some_and(|signature| signature.param_types().iter().any(Ty::is_int));
        Self {
            status: DiagnosticStatus::Unsupported,
            reason,
            metadata: UnsupportedMetadata {
                function_name,
                signature: signature.map(Signature::rust_source),
                parameters: signature.map(|signature| signature.params().to_vec()),
                candidate_class: RequestedClass {
                    grammar: if has_int {
                        Grammar::OrderingPredicates
                    } else if typed {
                        Grammar::PointPredicates
                    } else {
                        Grammar::Boolean
                    },
                    max_nodes,
                    arity,
                },
                input_domain_size: signature.map(|signature| {
                    // A parsed signature's total domain is at most 64,
                    // so every factor fits in usize.
                    signature
                        .param_types()
                        .iter()
                        .map(|ty| usize::try_from(ty.domain_len()).unwrap_or(usize::MAX))
                        .product()
                }),
                max_candidates,
                generated_count: 0,
                truncated: None,
                verified: [],
                not_verified: CHECK_NAMES,
                guarantee_scope: if has_int {
                    GUARANTEE_SCOPE_INT
                } else if typed {
                    GUARANTEE_SCOPE_TYPED
                } else {
                    GUARANTEE_SCOPE
                },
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
                format_args!(" {}", class.grammar.describe())
            )
        )?;
        writeln!(
            out,
            "{}",
            style.metadata("Maximum nodes:", format_args!(" {}", class.max_nodes))
        )?;
        if let (Some(arity), Some(size)) = (class.arity, meta.input_domain_size) {
            let assignments = if class.grammar == Grammar::Boolean {
                "Boolean assignments"
            } else {
                "domain assignments"
            };
            writeln!(
                out,
                "{}{}",
                style.metadata("Arity:", format_args!(" {arity}; ")),
                style.metadata("input domain:", format_args!(" all {size} {assignments}"))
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

/// Render all three checks with available evidence and the candidate guarantee scope.
///
/// # Errors
///
/// Returns the underlying write error if output fails.
pub fn write_text(out: &mut impl Write, analysis: &Analysis) -> io::Result<()> {
    write_styled_text(out, analysis, TextStyle::Plain)
}

/// Renders the sufficiency evidence: a representative with its
/// truth table or output column, or two witnesses with a
/// distinguishing input and a suggested test.
fn write_sufficiency_evidence(
    out: &mut impl Write,
    meta: &Metadata,
    evidence: Option<&SufficiencyEvidence>,
    style: TextStyle,
) -> io::Result<()> {
    match evidence {
        Some(SufficiencyEvidence::Unique(example)) => {
            writeln!(out, "  {} {}", style.label("Representative:"), example.body)?;
            let table_label = if meta.candidate_class.grammar == Grammar::Boolean {
                "Truth table (false-first input order):"
            } else {
                "Truth table (domain order):"
            };
            writeln!(
                out,
                "  {} [{}]",
                style.label(table_label),
                arguments(&example.truth_table)
            )?;
        }
        Some(SufficiencyEvidence::UniqueValued(example)) => {
            writeln!(out, "  {} {}", style.label("Representative:"), example.body)?;
            writeln!(
                out,
                "  {} [{}]",
                style.label("Outputs (domain order):"),
                value_arguments(&example.outputs)
            )?;
        }
        Some(SufficiencyEvidence::Ambiguous(example)) => {
            for (witness, output) in example.witnesses.iter().zip(&example.outputs) {
                writeln!(
                    out,
                    "  {} {witness} → {}",
                    style.label("Witness:"),
                    output.render()
                )?;
            }
            let inputs = value_arguments(&example.inputs);
            writeln!(out, "  {} ({inputs})", style.label("Distinguishing input:"))?;
            writeln!(out, "  {}", style.label("Suggested additional test:"))?;
            writeln!(
                out,
                "  assert_eq!({}({inputs}), /* expected: your call */);",
                meta.function_name
            )?;
            writeln!(out, "  {}", example.expected_value_guidance)?;
        }
        None => {}
    }
    Ok(())
}
/// Render all three checks with the selected text style.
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

    let [consistency, realisability, sufficiency, conformance] = CHECK_NAMES;
    write_check(out, "A1", consistency, &analysis.consistency, style)?;
    let evidence = &analysis.consistency.evidence;
    writeln!(
        out,
        "  {} {}",
        style.label("Duplicate test cases ignored:"),
        evidence.duplicate_count
    )?;
    for conflict in &evidence.contradictions {
        let excluded = if conflict.excluded_values.is_empty() {
            String::new()
        } else {
            format!(
                "; also excluded: {}",
                value_arguments(&conflict.excluded_values)
            )
        };
        writeln!(
            out,
            "  {} ({}) requires both {}{}",
            style.label("Conflicting input:"),
            value_arguments(&conflict.inputs),
            value_arguments(&conflict.expected_values),
            excluded
        )?;
    }
    for inputs in &evidence.outside_domain {
        writeln!(
            out,
            "  {} ({})",
            style.label("Outside the precondition domain:"),
            value_arguments(inputs)
        )?;
    }

    write_check(out, "A2", realisability, &analysis.realisability, style)?;

    write_check(out, "B", sufficiency, &analysis.sufficiency, style)?;
    write_sufficiency_evidence(out, meta, analysis.sufficiency.evidence.as_ref(), style)?;

    write_check(
        out,
        "C",
        conformance,
        &analysis.implementation_conformance,
        style,
    )?;
    if let Some(failure) = &analysis.implementation_conformance.evidence {
        writeln!(
            out,
            "  {} ({})",
            style.label("First failing test input:"),
            value_arguments(&failure.inputs)
        )?;
        let expected_label = if failure.negative {
            "excluded output:"
        } else {
            "expected output:"
        };
        writeln!(
            out,
            "  {} {}; {} {}",
            style.label("Implementation output:"),
            failure.implementation_output.render(),
            style.label(expected_label),
            failure.expected.render()
        )?;
    }

    if let Some(execution) = &analysis.execution {
        write_execution_section(out, execution, style)?;
    }

    summary(
        out,
        &meta.verified,
        &meta.not_verified,
        meta.guarantee_scope,
        style,
    )
}

/// Renders the opt-in execution section: per-point agreement with
/// the readable tests, any additionally sampled untested points
/// labelled as concrete samples, and agreement with the unique
/// candidate when the sufficiency check pinned one. The section
/// is additional evidence; it never restates the static checks.
fn write_execution_section(
    out: &mut impl Write,
    execution: &ExecutionSection,
    style: TextStyle,
) -> io::Result<()> {
    let bold = style.escape("\x1b[1m");
    let normal = style.escape("\x1b[22m");
    match execution {
        ExecutionSection::Unavailable { reason } => {
            writeln!(out, "\n{bold}Execution (opt-in): unavailable{normal}")?;
            writeln!(out, "  {reason}")?;
        }
        ExecutionSection::Ran(results) => {
            writeln!(
                out,
                "\n{bold}Execution (opt-in): {}{normal}",
                results.path.describe()
            )?;
            if results.tested.is_empty() {
                writeln!(
                    out,
                    "  {} none (the suite has no readable test cases)",
                    style.label("Tested points:")
                )?;
            } else {
                writeln!(
                    out,
                    "  {} {} of {} agree with the readable tests",
                    style.label("Tested points:"),
                    results.tested_agreeing(),
                    results.tested.len()
                )?;
                for point in &results.tested {
                    write_tested_disagreement(out, point, style)?;
                }
            }
            if !results.samples.is_empty() {
                writeln!(
                    out,
                    "  {}",
                    style.label(
                        "Sampled untested points (concrete points; each output is measured at that point only):"
                    )
                )?;
                for point in &results.samples {
                    writeln!(
                        out,
                        "  ({}) {}",
                        value_arguments(&point.inputs),
                        outcome_text(&point.outcome)
                    )?;
                }
            }
            if let Some(note) = &results.samples_note {
                writeln!(out, "  {} {note}", style.label("Sampling note:"))?;
            }
            if let Some(candidate) = &results.candidate {
                write_candidate_agreement(out, candidate, style)?;
            }
        }
    }
    Ok(())
}

/// Renders one tested point that execution disagreed with, or
/// whose call failed; agreeing points are covered by the count.
fn write_tested_disagreement(
    out: &mut impl Write,
    point: &TestedPoint,
    style: TextStyle,
) -> io::Result<()> {
    if point.agrees() {
        return Ok(());
    }
    let inputs = value_arguments(&point.inputs);
    match &point.outcome {
        PointOutcome::Returned { output } => {
            let relation = if point.negative {
                format!("the test excludes {}", point.expected.render())
            } else {
                format!("the test expects {}", point.expected.render())
            };
            writeln!(
                out,
                "  {} ({inputs}) returned {}; {relation}",
                style.label("Disagreement:"),
                output.render()
            )?;
        }
        PointOutcome::Panic { message } => {
            writeln!(
                out,
                "  {} ({inputs}) panicked: {message}",
                style.label("Failure:")
            )?;
        }
        PointOutcome::Timeout { timeout_ms } => {
            writeln!(
                out,
                "  {} ({inputs}) timed out after {timeout_ms} ms",
                style.label("Failure:")
            )?;
        }
    }
    Ok(())
}

/// Renders the comparison against the unique candidate behavior.
fn write_candidate_agreement(
    out: &mut impl Write,
    candidate: &CandidateAgreement,
    style: TextStyle,
) -> io::Result<()> {
    let label = style.label("Unique candidate (check B):");
    if candidate.compared_points == 0 {
        writeln!(
            out,
            "  {label} no sampled point lies in the analysis domain, so nothing could be compared"
        )?;
    } else if candidate.agrees {
        writeln!(
            out,
            "  {label} the measured outputs agree on all {} compared points",
            candidate.compared_points
        )?;
    } else if let Some(disagreement) = &candidate.first_disagreement {
        writeln!(
            out,
            "  {label} disagrees at ({}): candidate {}, measured {}",
            value_arguments(&disagreement.inputs),
            disagreement.candidate_output.render(),
            outcome_text(&disagreement.outcome)
        )?;
    }
    Ok(())
}

/// Renders an outcome inline: the value for a return, or the
/// failure for a panic or timeout.
fn outcome_text(outcome: &PointOutcome) -> String {
    match outcome {
        PointOutcome::Returned { output } => format!("-> {}", output.render()),
        PointOutcome::Panic { message } => format!("panicked: {message}"),
        PointOutcome::Timeout { timeout_ms } => format!("timed out after {timeout_ms} ms"),
    }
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
        style.metadata(
            "Candidate class C_k:",
            format_args!(" {}", class.grammar.describe())
        )
    )?;
    writeln!(
        out,
        "{}{}",
        style.metadata("Maximum nodes:", format_args!(" {}; ", class.max_nodes)),
        style.metadata("arity:", format_args!(" {}", class.arity))
    )?;
    let assignments = if class.grammar == Grammar::Boolean {
        "Boolean assignments"
    } else {
        "domain assignments"
    };
    writeln!(
        out,
        "{}",
        style.metadata(
            "Input domain:",
            format_args!(" all {} {assignments}", meta.input_domain_size)
        )
    )?;
    if !meta.domains.is_empty() {
        let domains = meta
            .domains
            .iter()
            .map(|domain| format!("{} in {}..={}", domain.parameter, domain.min, domain.max))
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            out,
            "{}",
            style.metadata("Precondition domains:", format_args!(" {domains}"))
        )?;
    }
    write_inferred_domains(out, meta, style)?;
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
    if !meta.skipped_tests.is_empty() {
        writeln!(
            out,
            "{}",
            style.metadata(
                "Skipped tests:",
                format_args!(
                    " {} ({})",
                    meta.skipped_tests.len(),
                    summarize_skipped(&meta.skipped_tests)
                )
            )
        )?;
    }
    writeln!(
        out,
        "{}",
        style.metadata("Guarantee scope:", " C_k at the stated node bound")
    )
}

/// The "Inferred domains:" header line: each inferred partition
/// as its rows, with the cut points named when there are any.
fn write_inferred_domains(
    out: &mut impl Write,
    meta: &Metadata,
    style: TextStyle,
) -> io::Result<()> {
    if meta.inferred_domains.is_empty() {
        return Ok(());
    }
    let domains = meta
        .inferred_domains
        .iter()
        .map(|domain| {
            let points = domain
                .points
                .iter()
                .map(i64::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            if domain.cut_points.is_empty() {
                format!("{} in {{{points}}}", domain.parameter)
            } else {
                let cuts = domain
                    .cut_points
                    .iter()
                    .map(i64::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "{} in {{{points}}} (cut points {cuts} split the domain; the remaining values each sample one interval)",
                    domain.parameter
                )
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        out,
        "{}",
        style.metadata("Inferred domains:", format_args!(" {domains}"))
    )
}

fn write_check(
    out: &mut impl Write,
    letter: &str,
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
    if let Some(reason) = &check.reason {
        writeln!(out, "  {reason}")?;
    }
    Ok(())
}

fn arguments(inputs: &[bool]) -> String {
    inputs
        .iter()
        .map(bool::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

fn value_arguments(inputs: &[Value]) -> String {
    inputs
        .iter()
        .map(Value::render)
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
