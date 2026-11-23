//! Serializes completed analyses and skipped runs for CLI consumers.

use std::io::{self, Write};

use serde::Serialize;

use crate::analyzer::{Analysis, CHECK_NAMES, Check, GRAMMAR, GUARANTEE_SCOPE};
use crate::contract::DiagnosticStatus;
use crate::ir::Signature;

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
        let meta = &self.metadata;
        let class = &meta.candidate_class;
        writeln!(out, "Target: {}", meta.function_name)?;
        writeln!(
            out,
            "Signature: {}",
            meta.signature.as_deref().unwrap_or("unavailable")
        )?;
        writeln!(out, "Requested candidate class C_k: {}", class.grammar)?;
        writeln!(out, "Maximum nodes: {}", class.max_nodes)?;
        if let (Some(arity), Some(size)) = (class.arity, meta.input_domain_size) {
            writeln!(
                out,
                "Arity: {arity}; input domain: all {size} Boolean assignments"
            )?;
        } else {
            writeln!(out, "Arity and input domain: unavailable")?;
        }
        writeln!(
            out,
            "Exploration: skipped (candidate cap: {})",
            meta.max_candidates
        )?;
        writeln!(out, "\n{}: {}", self.status, self.reason)?;
        writeln!(out, "Counterexamples: unavailable (analysis skipped)")?;
        summary(
            out,
            &meta.verified,
            &meta.not_verified,
            meta.guarantee_scope,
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
    let meta = &analysis.metadata;
    let class = &meta.candidate_class;
    writeln!(out, "Target: {}", meta.function_name)?;
    writeln!(out, "Signature: {}", meta.signature)?;
    writeln!(out, "Candidate class C_k: {}", class.grammar)?;
    writeln!(
        out,
        "Maximum nodes: {}; arity: {}",
        class.max_nodes, class.arity
    )?;
    writeln!(
        out,
        "Input domain: all {} Boolean assignments",
        meta.input_domain_size
    )?;
    writeln!(
        out,
        "Exploration: {} expressions visited (cap: {}, truncated: {})",
        meta.generated_count, meta.max_candidates, meta.truncated,
    )?;
    writeln!(out, "Guarantee scope: {}", meta.guarantee_scope)?;

    write_check(out, 'A', CHECK_NAMES[0], &analysis.signature_compatibility)?;
    if analysis.signature_compatibility.status == DiagnosticStatus::Satisfied {
        writeln!(
            out,
            "  A candidate matches the specification on every input."
        )?;
    }

    write_check(out, 'B', CHECK_NAMES[1], &analysis.test_consistency)?;
    if analysis.test_consistency.reason.is_none() {
        writeln!(
            out,
            "  Tests compared: {}",
            analysis.test_consistency.evidence.len()
        )?;
    }
    for test in &analysis.test_consistency.evidence {
        writeln!(
            out,
            "  Input ({}): test expects {}, spec returns {}",
            arguments(&test.inputs),
            test.expected,
            test.spec_output
        )?;
    }

    write_check(out, 'C', CHECK_NAMES[2], &analysis.conformance)?;
    if let Some(example) = &analysis.conformance.evidence {
        writeln!(
            out,
            "  Counterexample input: ({})",
            arguments(&example.inputs)
        )?;
        writeln!(
            out,
            "  Implementation output: {}; spec output: {}",
            example.impl_output, example.spec_output
        )?;
    } else {
        no_counterexample(out, analysis.conformance.status)?;
    }

    write_check(out, 'D', CHECK_NAMES[3], &analysis.sufficiency)?;
    if let Some(example) = &analysis.sufficiency.evidence {
        let inputs = arguments(&example.suggested_test.inputs);
        let expected = example.suggested_test.expected;
        writeln!(out, "  Counterexample candidate:")?;
        writeln!(out, "{} {{\n    {}\n}}", meta.signature, example.body)?;
        writeln!(
            out,
            "  Passes all existing tests: {}",
            example.passes_all_tests
        )?;
        writeln!(out, "  Distinguishing input: ({inputs})")?;
        writeln!(
            out,
            "  Candidate output: {}; spec output: {expected}",
            example.candidate_output
        )?;
        writeln!(out, "  Suggested additional test:")?;
        writeln!(
            out,
            "  assert_eq!({}({inputs}), {expected});",
            meta.function_name
        )?;
    } else {
        no_counterexample(out, analysis.sufficiency.status)?;
    }

    summary(
        out,
        &meta.verified,
        &meta.not_verified,
        meta.guarantee_scope,
    )
}

fn write_check(
    out: &mut impl Write,
    letter: char,
    name: &str,
    check: &Check<impl Sized>,
) -> io::Result<()> {
    writeln!(out, "\n{letter}. {name}: {}", check.status)?;
    if let Some(reason) = check.reason {
        writeln!(out, "  {reason}")?;
    }
    Ok(())
}

fn no_counterexample(out: &mut impl Write, status: DiagnosticStatus) -> io::Result<()> {
    let message = match status {
        DiagnosticStatus::Satisfied => "none",
        DiagnosticStatus::Unsupported => "unavailable",
        _ => "none found",
    };
    writeln!(out, "  Counterexample: {message}")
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
) -> io::Result<()> {
    writeln!(out)?;
    for (label, checks) in [("Verified", verified), ("Not verified", not_verified)] {
        if checks.is_empty() {
            writeln!(out, "{label}: none")?;
        } else {
            writeln!(out, "{label}: {}", checks.join(", "))?;
        }
    }
    writeln!(out, "Guarantee scope: {scope}")
}
