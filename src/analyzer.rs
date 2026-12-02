//! Diagnoses test consistency, anchored feasibility, cell determination, and implementation conformance.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use crate::anchored::{self, AnchoredEvidence, Decomposition, ReasonTag, SuiteGate};
use crate::candidate::{CandidateSpace, SpaceSummary, ValuedCandidateSpace};
use crate::contract::{
    DiagnosticStatus, SkippedReason, SkippedTest, TestCase, is_false, summarize_skipped,
};
use crate::depend;
use crate::execute::ExecutionSection;
use crate::ir::{Body, Expr, Signature, Ty, Value, ValueExpr, render_expr, render_value_expr};
use crate::semantics::{assignments, behavior, eval, try_eval_value, value_behavior};

use DiagnosticStatus::{Inconsistent, Satisfied, Unknown, Unsupported, Violated};

/// Outcome and check-specific evidence for one diagnostic condition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Check<T> {
    /// Conclusion reached within the scope of this check.
    pub status: DiagnosticStatus,
    /// Explanation when the status or evidence needs additional context.
    pub reason: Option<String>,
    /// Why an anchored check is unknown. Absent for the other statuses.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason_tag: Option<ReasonTag>,
    /// Check-specific comparisons or witness, when available.
    pub evidence: T,
}

/// Inputs for which the suite requires conflicting outputs.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Contradiction {
    /// Conflicting test arguments in signature order.
    pub inputs: Vec<Value>,
    /// Distinct outputs required for those arguments.
    pub expected_values: Vec<Value>,
    /// Outputs a negative test (`assert_ne!`) excludes for these
    /// arguments that a positive test also requires: the clash
    /// between requiring a value and excluding it. Omitted from
    /// JSON when empty.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub excluded_values: Vec<Value>,
}

/// Constraint counts and any contradictions found before searching candidates.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct ConsistencyEvidence {
    /// Number of repeated input/output pairs ignored during the search.
    pub duplicate_count: usize,
    /// Contradictory inputs in domain order.
    pub contradictions: Vec<Contradiction>,
    /// Tests whose inputs fall outside the precondition domain, in
    /// file order. The function makes no promise there, so these are
    /// reported as a consistency violation and excluded from the other
    /// checks. Omitted from JSON when empty.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub outside_domain: Vec<Vec<Value>>,
}

/// Realisability carries no evidence beyond its status and
/// reason: the candidates that realise the tests, when any do,
/// are sufficiency's evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RealisabilityEvidence;

/// First test case that disagrees with the implementation.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct FailingTest {
    /// Arguments of the failing test.
    pub inputs: Vec<Value>,
    /// Observed implementation output.
    pub implementation_output: Value,
    /// Output required by the test (or excluded by it, when the
    /// test is negative).
    pub expected: Value,
    /// The failing test was a negative expectation (`assert_ne!`):
    /// the implementation failed by producing the excluded value.
    /// Omitted from JSON when false.
    #[serde(skip_serializing_if = "is_false")]
    pub negative: bool,
}

/// The smallest visited expression for a particular truth table.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Representative {
    /// Expression rendered with the target's parameter names.
    pub body: String,
    /// One output for each input in domain order.
    pub truth_table: Vec<bool>,
}

/// Two passing representatives and the first input where their outputs differ.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DistinguishingTest {
    /// The first two passing representatives in enumeration order.
    pub witnesses: [String; 2],
    /// Proposed test arguments in signature order.
    pub inputs: Vec<Value>,
    /// Outputs on the proposed input in witness order.
    pub outputs: [Value; 2],
    /// Why the suggested test leaves the expected value open.
    pub expected_value_guidance: &'static str,
}

/// The smallest visited expression for a particular output column
/// of a valued candidate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ValuedRepresentative {
    /// Expression rendered with the target's parameter names.
    pub body: String,
    /// One output for each input in domain order.
    pub outputs: Vec<Value>,
}

/// Evidence that the passing candidates determine one table or disagree.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SufficiencyEvidence {
    /// A representative for the single passing table.
    Unique(Representative),
    /// A representative for the single passing output column of a
    /// valued candidate class.
    UniqueValued(ValuedRepresentative),
    /// A distinguishing input for two passing tables.
    Ambiguous(DistinguishingTest),
}

/// The grammar of a candidate class, as a closed set so report
/// rendering matches on the grammar instead of comparing its
/// wording.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Grammar {
    /// Boolean parameters only.
    Boolean,
    /// Typed parameters with point predicates against their values.
    PointPredicates,
    /// Integer parameters: point and ordering predicates against
    /// the domains' cut points.
    OrderingPredicates,
    /// A valued return whose `if` conditions use point predicates.
    Valued,
    /// A valued return whose `if` conditions also use ordering
    /// predicates.
    ValuedOrderingPredicates,
}

impl Grammar {
    /// The wording naming this grammar in reports.
    #[must_use]
    pub fn describe(self) -> &'static str {
        match self {
            Self::Boolean => GRAMMAR,
            Self::PointPredicates => GRAMMAR_TYPED,
            Self::OrderingPredicates => GRAMMAR_ORDERING,
            Self::Valued => GRAMMAR_VALUED,
            Self::ValuedOrderingPredicates => GRAMMAR_VALUED_ORDERING,
        }
    }
}

impl Serialize for Grammar {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.describe())
    }
}

/// Grammar and bounds defining the finite class of candidate expressions.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct CandidateClass {
    /// Supported syntax from which candidates are formed.
    pub grammar: Grammar,
    /// Inclusive upper bound on candidate expression size.
    pub max_nodes: usize,
    /// Number of positional parameters available to candidates.
    pub arity: usize,
}

/// An integer parameter's domain, read from the function's
/// precondition guards and echoed so reports state
/// the range every guarantee is relative to.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct DeclaredDomain {
    /// Name of the integer parameter.
    pub parameter: String,
    /// Smallest value in the domain.
    #[serde(serialize_with = "crate::ir::serialize_int")]
    pub min: i128,
    /// Largest value in the domain.
    #[serde(serialize_with = "crate::ir::serialize_int")]
    pub max: i128,
}

/// An integer parameter's inferred domain: the rows the analysis
/// ranges over, echoed so reports state what was inferred and
/// from what. The rows are the cut points — the literals the
/// tests and the body compare against the parameter — plus one
/// representative of each interval between them.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct InferredDomain {
    /// Name of the integer parameter.
    pub parameter: String,
    /// The rows in ascending order: cut points and interval
    /// representatives.
    #[serde(serialize_with = "crate::ir::serialize_ints")]
    pub points: Vec<i128>,
    /// The cut points in ascending order. Omitted from JSON when
    /// there are none (no literal was ever compared against the
    /// parameter).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    #[serde(serialize_with = "crate::ir::serialize_ints")]
    pub cut_points: Vec<i128>,
}

/// Target and exploration details needed to interpret the diagnostic guarantees.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Metadata {
    /// Identifier of the implementation under analysis.
    pub function_name: String,
    /// Rendered target declaration used in reported witnesses.
    ///
    /// For a generic target this is the source declaration, type
    /// parameters included. [`Self::concrete_signature`] is what the
    /// checks ran on.
    pub signature: String,
    /// Signature after type parameters were replaced by types inferred
    /// from the tests. Absent for a non-generic target, and omitted
    /// from JSON in that case so earlier reports are unchanged.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub concrete_signature: Option<String>,
    /// Parameter names in signature order.
    pub parameters: Vec<String>,
    /// Domains of integer parameters, in signature order, as read
    /// from the function's precondition guards.
    /// Empty for signatures without integer parameters, and omitted
    /// from JSON in that case so earlier reports are unchanged.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub domains: Vec<DeclaredDomain>,
    /// Inferred domains of integer parameters, in signature order.
    /// Empty when every integer domain was stated by a precondition
    /// guard, and omitted from JSON in that case so earlier reports
    /// are unchanged.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub inferred_domains: Vec<InferredDomain>,
    /// Tests that mention the target but could not be read as
    /// cases, in source order. The checks ran on the readable
    /// cases only. Empty when every mentioning test was read, and
    /// omitted from JSON in that case so earlier reports are
    /// unchanged.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub skipped_tests: Vec<SkippedTest>,
    /// Grammar, node bound, and arity used during enumeration.
    pub candidate_class: CandidateClass,
    /// Number of input assignments in the target domain.
    pub input_domain_size: usize,
    /// Cap on expressions visited before truth-table deduplication.
    pub max_candidates: usize,
    /// Number of expressions visited before truth-table deduplication.
    pub generated_count: usize,
    /// Whether the cap prevented visiting the whole bounded class.
    pub truncated: bool,
    /// Checks that reached a conclusion, in report order, including those with violations.
    pub verified: Vec<&'static str>,
    /// Inconclusive or unsupported checks, in report order.
    pub not_verified: Vec<&'static str>,
    /// Explanation of the bounds on candidate claims.
    pub guarantee_scope: &'static str,
}

/// The opt-in candidate enumeration. It does not change the anchored verdict.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ClassSufficiency {
    /// Fixed note that this section leaves check B unchanged.
    pub note: &'static str,
    /// Whether some candidate in `C_k` realises the tests.
    pub realisability: Check<RealisabilityEvidence>,
    /// Whether passing candidates determine one behavior in `C_k`.
    pub sufficiency: Check<Option<SufficiencyEvidence>>,
    /// Expressions visited before deduplication.
    pub generated_count: usize,
    /// Whether the candidate cap stopped the enumeration.
    pub truncated: bool,
    /// The `C_k` scope sentence for this section.
    pub guarantee_scope: &'static str,
}

/// Anchored diagnosis, with the candidate checks kept for callers that
/// still pass a candidate space.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Analysis {
    /// Whether the tests contradict each other or assert behavior
    /// outside the precondition domain.
    pub consistency: Check<ConsistencyEvidence>,
    /// Whether the tests contradict a constant cell of the decomposition.
    pub anchored_feasibility: Check<AnchoredEvidence>,
    /// Whether the tests witness every Boolean cell. Absent for valued returns.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub type_determination: Option<Check<AnchoredEvidence>>,
    /// Whether ordering cuts are pinned. Absent for valued returns.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub coordinate_determination: Option<Check<AnchoredEvidence>>,
    /// Whether valued cells and their cuts are determined. Absent for Boolean returns.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub partition_determination: Option<Check<AnchoredEvidence>>,
    /// The decomposition the anchored checks are relative to.
    pub decomposition: Decomposition,
    /// Whether some candidate in the candidate class realises the
    /// in-domain tests. Omitted from reports; use [`ClassSufficiency`]
    /// when the enumeration was requested.
    #[serde(skip)]
    pub realisability: Check<RealisabilityEvidence>,
    /// Whether passing candidates determine one truth table.
    /// Omitted from reports unless [`Analysis::publish_class_sufficiency`]
    /// copies it into [`Analysis::class_sufficiency`].
    #[serde(skip)]
    pub sufficiency: Check<Option<SufficiencyEvidence>>,
    /// Candidate enumeration, present only after
    /// [`Analysis::publish_class_sufficiency`].
    #[serde(skip_serializing_if = "Option::is_none")]
    pub class_sufficiency: Option<ClassSufficiency>,
    /// Whether the implementation body passes the tests.
    pub implementation_conformance: Check<Option<FailingTest>>,
    /// Target signature, candidate scope, and completeness of exploration.
    pub metadata: Metadata,
    /// `C_k` wording for the class-sufficiency section. Not part of the
    /// anchored verdict.
    #[serde(skip)]
    pub class_guarantee_scope: &'static str,
    /// Results of the opt-in execution layer (redesign D24), when
    /// it ran. Execution is a development trace: it never feeds back
    /// into the checks above, and the field is omitted from JSON when
    /// execution did not run.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub execution: Option<ExecutionSection>,
}

impl<T> Check<T> {
    fn new(status: DiagnosticStatus, evidence: T) -> Self {
        Self {
            status,
            reason: None,
            reason_tag: None,
            evidence,
        }
    }

    fn with_reason(status: DiagnosticStatus, evidence: T, reason: impl Into<String>) -> Self {
        Self {
            status,
            reason: Some(reason.into()),
            reason_tag: None,
            evidence,
        }
    }
}

impl Check<AnchoredEvidence> {
    fn from_anchored(raw: anchored::RawCheck) -> Self {
        Self {
            status: raw.status,
            reason: raw.reason,
            reason_tag: raw.reason_tag,
            evidence: AnchoredEvidence {
                lines: raw.lines,
                undetermined: raw.undetermined,
            },
        }
    }
}

impl Analysis {
    /// Copy the candidate checks into the report section. The anchored
    /// verdict is left as it is.
    pub fn publish_class_sufficiency(&mut self) {
        self.class_sufficiency = Some(ClassSufficiency {
            note: CLASS_SUFFICIENCY_NOTE,
            realisability: self.realisability.clone(),
            sufficiency: self.sufficiency.clone(),
            generated_count: self.metadata.generated_count,
            truncated: self.metadata.truncated,
            guarantee_scope: self.class_guarantee_scope,
        });
    }
}

/// Note required in the class-sufficiency heading and JSON.
pub const CLASS_SUFFICIENCY_NOTE: &str = "B の合否は変えない";

/// Scope of the anchored verdict.
pub(crate) const ANCHORED_SCOPE: &str = "Guarantees are relative to the cell decomposition read from the implementation. Refinements and coarsenings of that decomposition are outside the family. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";

/// [`ANCHORED_SCOPE`] plus the exclusion of lengths an unguarded index cannot read.
pub(crate) const ANCHORED_SCOPE_EXCLUDING: &str = concat!(
    "Guarantees are relative to the cell decomposition read from the implementation. Refinements and coarsenings of that decomposition are outside the family. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time. ",
    "Lengths shorter than an unguarded slice index are outside the function domain and are excluded from this decomposition."
);

pub(crate) const ANCHORED_CHECKS: [&str; 5] = [
    "Test Consistency",
    "Anchored feasibility",
    "Type determination",
    "Coordinate determination",
    "Implementation–Test Conformance",
];

pub(crate) const PARTITION_CHECK: &str = "Partition determination";

pub(crate) const GRAMMAR: &str = "Boolean literals, parameters, !, &&, ||, and parentheses";
pub(crate) const GRAMMAR_TYPED: &str =
    "Boolean literals, parameters, parameter == literal predicates, !, &&, ||, and parentheses";
pub(crate) const GRAMMAR_ORDERING: &str = "Boolean literals, parameters, parameter == literal predicates, parameter ordering predicates, !, &&, ||, and parentheses";
pub(crate) const GRAMMAR_VALUED: &str = "Return-type constants and parameters, and if expressions whose conditions are Boolean literals, parameters, parameter == literal predicates, !, &&, ||, and parentheses";
pub(crate) const GRAMMAR_VALUED_ORDERING: &str = "Return-type constants and parameters, and if expressions whose conditions are Boolean literals, parameters, parameter == literal predicates, parameter ordering predicates, !, &&, ||, and parentheses";
pub(crate) const GUARANTEE_SCOPE: &str = "Candidate guarantees are relative to C_k. Sufficiency means the tests determine a unique truth table within C_k. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_TYPED: &str = "Candidate guarantees are relative to C_k. Sufficiency means the tests determine a unique behavior over the input domain within C_k. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_INFERRED: &str = "Candidate guarantees are relative to C_k, to the integer domains stated by the function's precondition, and to the inferred domains. An inferred domain is split by its cut points, the literals the tests and the body compare against the parameter, and the analysis ranges over the cut points and one representative of each interval between them. Every candidate predicate is constant on an interval, so within C_k a representative speaks for its whole interval; the code stated no span, so nothing is claimed about the function itself between cut points. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_INT: &str = "Candidate guarantees are relative to C_k and to the integer domains stated by the function's precondition. Sufficiency means the tests determine a unique behavior over the precondition domain within C_k; behavior outside that domain is unconstrained, and a predicate that holds on the whole domain is indistinguishable from a constant there. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_VALUED_INT: &str = "Candidate guarantees are relative to C_k. Sufficiency means the tests determine unique outputs over the input domain within C_k. The constants available to candidates for an integer return are the values appearing in the tests and the body; a behavior whose outputs use a value appearing nowhere is outside C_k and can leave sufficiency unknown. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_VALUED_INFERRED: &str = "Candidate guarantees are relative to C_k, to the integer domains stated by the function's precondition, and to the inferred domains. An inferred domain is split by its cut points, the literals the tests and the body compare against the parameter, and the analysis ranges over the cut points and one representative of each interval between them. For a valued return those rows are samples: sufficiency speaks about the sampled rows, not about a span. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_VALUED_INT_INFERRED: &str = "Candidate guarantees are relative to C_k, to the integer domains stated by the function's precondition, and to the inferred domains. An inferred domain is split by its cut points, the literals the tests and the body compare against the parameter, and the analysis ranges over the cut points and one representative of each interval between them. For a valued return those rows are samples: sufficiency speaks about the sampled rows, not about a span. The constants available to candidates for an integer return are the values appearing in the tests and the body; a behavior whose outputs use a value appearing nowhere is outside C_k and can leave sufficiency unknown. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
const TRUNCATED: &str = "The candidate exploration limit was reached before enumeration finished.";
const UNREALISABLE: &str = "The tests are mutually consistent, but no expression in C_k realises them. A function outside C_k may still realise them.";
const NO_PASSING: &str =
    "No candidate passes the tests; sufficiency is not meaningful until the tests are realisable.";
const NOT_CHECKED_INCONSISTENT: &str = "Not checked: the tests are inconsistent, so whether a candidate in C_k realises them is not meaningful.";
const NOT_REQUESTED: &str = "Class sufficiency was not requested.";
const NO_READABLE_REALISABILITY: &str =
    "No readable tests: realisability is not checked until at least one test can be read.";
const NO_READABLE_SUFFICIENCY: &str =
    "No readable tests: sufficiency is not meaningful until at least one test can be read.";
const EXPECTED_VALUE_GUIDANCE: &str =
    "You decide the expected value because there is no specification.";

impl Metadata {
    fn new(signature: &Signature, space: &CandidateSpace, skipped: &[SkippedTest]) -> Self {
        Self::build(signature, space.summary(), false, skipped)
    }

    fn new_valued(
        signature: &Signature,
        space: &ValuedCandidateSpace,
        skipped: &[SkippedTest],
    ) -> Self {
        Self::build(signature, space.summary(), true, skipped)
    }

    fn build(
        signature: &Signature,
        space: SpaceSummary,
        valued: bool,
        skipped: &[SkippedTest],
    ) -> Self {
        let all_bool = signature.param_types().iter().all(Ty::is_bool);
        let has_int = signature.param_types().iter().any(Ty::is_int);
        let domains = signature
            .params()
            .iter()
            .zip(signature.param_types())
            .filter_map(|(param, ty)| {
                ty.stated_domain().map(|(min, max)| DeclaredDomain {
                    parameter: param.clone(),
                    min,
                    max,
                })
            })
            .collect();
        let inferred_domains: Vec<InferredDomain> = signature
            .params()
            .iter()
            .zip(signature.param_types())
            .filter_map(|(param, ty)| {
                ty.inferred_domain().map(|(cuts, rows)| InferredDomain {
                    parameter: param.clone(),
                    points: rows.to_vec(),
                    cut_points: cuts.to_vec(),
                })
            })
            .collect();
        let has_inferred = !inferred_domains.is_empty();
        Self {
            function_name: signature.name().to_owned(),
            signature: signature.rust_source(),
            concrete_signature: None,
            parameters: signature.params().to_vec(),
            domains,
            inferred_domains,
            skipped_tests: skipped.to_vec(),
            candidate_class: CandidateClass {
                grammar: if valued {
                    if has_int {
                        Grammar::ValuedOrderingPredicates
                    } else {
                        Grammar::Valued
                    }
                } else if all_bool {
                    Grammar::Boolean
                } else if has_int {
                    Grammar::OrderingPredicates
                } else {
                    Grammar::PointPredicates
                },
                max_nodes: space.max_nodes,
                arity: space.arity,
            },
            input_domain_size: space.domain_size,
            max_candidates: space.max_candidates,
            generated_count: space.generated_count,
            truncated: space.truncated,
            verified: Vec::new(),
            not_verified: Vec::new(),
            guarantee_scope: if valued && signature.return_ty().is_int() {
                if has_inferred {
                    GUARANTEE_SCOPE_VALUED_INT_INFERRED
                } else {
                    GUARANTEE_SCOPE_VALUED_INT
                }
            } else if has_inferred {
                if valued {
                    GUARANTEE_SCOPE_VALUED_INFERRED
                } else {
                    GUARANTEE_SCOPE_INFERRED
                }
            } else if has_int {
                GUARANTEE_SCOPE_INT
            } else if all_bool && !valued {
                GUARANTEE_SCOPE
            } else {
                GUARANTEE_SCOPE_TYPED
            },
        }
    }

    fn record(&mut self, name: &'static str, status: DiagnosticStatus) {
        match status {
            Satisfied | Violated | Inconsistent => self.verified.push(name),
            Unknown | Unsupported => self.not_verified.push(name),
        }
    }
}

/// Diagnose a suite against a signature, an optional supported body, and a candidate space.
///
/// Supply the frontend reason in `body` when the implementation cannot be lowered.
/// Tests must use the signature's arity. Candidate representatives arrive by increasing size.
///
/// `skipped` holds the tests that mention the target but could not
/// be read; the checks run on `tests` alone. When no test could be
/// read but some were skipped, consistency and sufficiency report
/// that instead of the verdicts a genuinely empty suite earns
/// (redesign D28).
///
/// Consistency is judged from the tests alone, without enumerating
/// the domain, so it is reported even when the domain's rows
/// exceed the candidate cap; realisability and sufficiency are
/// Unsupported in that case.
///
/// # Panics
///
/// Panics if the candidate space or any test has a different arity from the
/// signature, or if the body references a variable outside that signature.
#[must_use]
pub fn analyze(
    signature: &Signature,
    body: Result<&Body, &str>,
    tests: &[TestCase],
    skipped: &[SkippedTest],
    space: &CandidateSpace,
) -> Analysis {
    assert_eq!(
        space.arity,
        signature.arity(),
        "candidate space arity must match implementation arity"
    );
    let prepared = prepare_suite(signature, body, tests, skipped);
    let unreadable = prepared.unreadable;
    let (tests, outside_domain) = partition_tests(signature, &prepared.tests);
    let skipped = &prepared.skipped;
    let (expectations, evidence) = expectations_and_evidence(signature, &tests, outside_domain);
    let rows = if space.over_cap() {
        Vec::new()
    } else {
        domain_rows(signature)
    };
    let (consistency, realisability, sufficiency) = if unreadable {
        (
            Check::with_reason(Unknown, evidence, no_readable_reason(signature, skipped)),
            Check::with_reason(Unknown, RealisabilityEvidence, NO_READABLE_REALISABILITY),
            Check::with_reason(Unknown, None, NO_READABLE_SUFFICIENCY),
        )
    } else if !evidence.contradictions.is_empty() {
        (
            Check::with_reason(Inconsistent, evidence, "Tests require conflicting outputs."),
            Check::with_reason(Unknown, RealisabilityEvidence, NOT_CHECKED_INCONSISTENT),
            Check::with_reason(Unknown, None, NO_PASSING),
        )
    } else if let Some(reason) = unclaimed_bound_reason(signature) {
        (
            consistency_verdict(evidence),
            Check::with_reason(Unsupported, RealisabilityEvidence, reason.clone()),
            Check::with_reason(Unsupported, None, reason),
        )
    } else if space.over_cap() {
        let reason = over_cap_reason(space.domain_size());
        (
            consistency_verdict(evidence),
            Check::with_reason(Unsupported, RealisabilityEvidence, reason.clone()),
            Check::with_reason(Unsupported, None, reason),
        )
    } else {
        let (realisability, sufficiency) = check_candidates(signature, space, &expectations, &rows);
        (consistency_verdict(evidence), realisability, sufficiency)
    };
    let domain_size = if space.over_cap() {
        space.domain_size()
    } else {
        rows.len()
    };
    let implementation_conformance = check_implementation(body, &tests);
    let gate = suite_gate(unreadable, &consistency.evidence, signature, skipped);
    finish(
        Metadata::new(signature, space, skipped),
        domain_size,
        signature,
        body,
        &tests,
        gate,
        RecordedChecks {
            consistency,
            realisability,
            sufficiency,
            conformance: implementation_conformance,
        },
    )
}

/// Diagnose a suite against a signature with a non-Boolean return
/// type, an optional supported body, and a valued candidate space.
///
/// The checks mirror [`analyze`], with behaviors compared as
/// output columns of values instead of truth tables.
///
/// # Panics
///
/// Panics under the same conditions as [`analyze`].
#[must_use]
pub fn analyze_valued(
    signature: &Signature,
    body: Result<&Body, &str>,
    tests: &[TestCase],
    skipped: &[SkippedTest],
    space: &ValuedCandidateSpace,
) -> Analysis {
    assert_eq!(
        space.arity,
        signature.arity(),
        "candidate space arity must match implementation arity"
    );
    let prepared = prepare_suite(signature, body, tests, skipped);
    let unreadable = prepared.unreadable;
    let (tests, outside_domain) = partition_tests(signature, &prepared.tests);
    let skipped = &prepared.skipped;
    let (expectations, evidence) = expectations_and_evidence(signature, &tests, outside_domain);
    let rows = if space.over_cap() {
        Vec::new()
    } else {
        domain_rows(signature)
    };
    let (consistency, realisability, sufficiency) = if unreadable {
        (
            Check::with_reason(Unknown, evidence, no_readable_reason(signature, skipped)),
            Check::with_reason(Unknown, RealisabilityEvidence, NO_READABLE_REALISABILITY),
            Check::with_reason(Unknown, None, NO_READABLE_SUFFICIENCY),
        )
    } else if !evidence.contradictions.is_empty() {
        (
            Check::with_reason(Inconsistent, evidence, "Tests require conflicting outputs."),
            Check::with_reason(Unknown, RealisabilityEvidence, NOT_CHECKED_INCONSISTENT),
            Check::with_reason(Unknown, None, NO_PASSING),
        )
    } else if let Some(reason) = unclaimed_bound_reason(signature) {
        (
            consistency_verdict(evidence),
            Check::with_reason(Unsupported, RealisabilityEvidence, reason.clone()),
            Check::with_reason(Unsupported, None, reason),
        )
    } else if space.over_cap() {
        let reason = over_cap_reason(space.domain_size());
        (
            consistency_verdict(evidence),
            Check::with_reason(Unsupported, RealisabilityEvidence, reason.clone()),
            Check::with_reason(Unsupported, None, reason),
        )
    } else {
        let (realisability, sufficiency) =
            check_candidates_valued(signature, space, &expectations, &rows);
        (consistency_verdict(evidence), realisability, sufficiency)
    };
    let domain_size = if space.over_cap() {
        space.domain_size()
    } else {
        rows.len()
    };
    let implementation_conformance = check_implementation_valued(body, &tests);
    let gate = suite_gate(unreadable, &consistency.evidence, signature, skipped);
    finish(
        Metadata::new_valued(signature, space, skipped),
        domain_size,
        signature,
        body,
        &tests,
        gate,
        RecordedChecks {
            consistency,
            realisability,
            sufficiency,
            conformance: implementation_conformance,
        },
    )
}

/// Diagnose without enumerating candidates.
///
/// The candidate fields stay unrequested and are omitted from the
/// report. Pass a space to [`analyze`] or [`analyze_valued`] and then
/// [`Analysis::publish_class_sufficiency`] to add that section.
///
/// # Panics
///
/// Panics if a test arity differs from the signature, under the same
/// conditions as [`analyze`].
#[must_use]
pub fn analyze_primary(
    signature: &Signature,
    body: Result<&Body, &str>,
    tests: &[TestCase],
    skipped: &[SkippedTest],
    max_nodes: usize,
    max_candidates: usize,
) -> Analysis {
    let prepared = prepare_suite(signature, body, tests, skipped);
    let unreadable = prepared.unreadable;
    let (tests, outside_domain) = partition_tests(signature, &prepared.tests);
    let skipped = &prepared.skipped;
    let (_expectations, evidence) = expectations_and_evidence(signature, &tests, outside_domain);
    let (consistency, realisability, sufficiency) = if unreadable {
        (
            Check::with_reason(Unknown, evidence, no_readable_reason(signature, skipped)),
            Check::with_reason(Unknown, RealisabilityEvidence, NOT_REQUESTED),
            Check::with_reason(Unknown, None, NOT_REQUESTED),
        )
    } else if !evidence.contradictions.is_empty() {
        (
            Check::with_reason(Inconsistent, evidence, "Tests require conflicting outputs."),
            Check::with_reason(Unknown, RealisabilityEvidence, NOT_CHECKED_INCONSISTENT),
            Check::with_reason(Unknown, None, NO_PASSING),
        )
    } else {
        (
            consistency_verdict(evidence),
            Check::with_reason(Unknown, RealisabilityEvidence, NOT_REQUESTED),
            Check::with_reason(Unknown, None, NOT_REQUESTED),
        )
    };
    let gate = suite_gate(unreadable, &consistency.evidence, signature, skipped);
    let valued = !signature.return_ty().is_bool();
    let summary = SpaceSummary {
        max_nodes,
        arity: signature.arity(),
        max_candidates,
        domain_size: 0,
        generated_count: 0,
        truncated: false,
    };
    let mut analysis = finish(
        Metadata::build(signature, summary, valued, skipped),
        0,
        signature,
        body,
        &tests,
        gate,
        RecordedChecks {
            consistency,
            realisability,
            sufficiency,
            conformance: if valued {
                check_implementation_valued(body, &tests)
            } else {
                check_implementation(body, &tests)
            },
        },
    );
    if let Some(count) = analysis.decomposition.cell_count {
        analysis.metadata.input_domain_size = count;
    }
    analysis
}

struct PreparedSuite {
    tests: Vec<TestCase>,
    skipped: Vec<SkippedTest>,
    unreadable: bool,
}

/// Drops slices that are shorter than an unguarded index, and treats
/// a suite emptied only by that exclusion as readable.
fn prepare_suite(
    signature: &Signature,
    body: Result<&Body, &str>,
    tests: &[TestCase],
    skipped: &[SkippedTest],
) -> PreparedSuite {
    let floors = body.ok().and_then(|body| {
        depend::index_plans(signature, body)
            .ok()
            .map(|plans| depend::domain_floors(&plans))
    });
    let (tests, short) = match &floors {
        Some(floors) => depend::without_short_slices(floors, tests),
        None => (tests.to_vec(), Vec::new()),
    };
    let mut skipped = skipped.to_vec();
    skipped.extend(short);
    let unreadable = tests.is_empty()
        && skipped
            .iter()
            .any(|skip| skip.reason != SkippedReason::SliceTooShort);
    PreparedSuite {
        tests,
        skipped,
        unreadable,
    }
}

fn excludes_short_slices(signature: &Signature, body: Result<&Body, &str>) -> bool {
    body.ok()
        .and_then(|body| depend::index_plans(signature, body).ok())
        .is_some_and(|plans| !depend::domain_floors(&plans).is_empty())
}

fn suite_gate(
    unreadable: bool,
    evidence: &ConsistencyEvidence,
    signature: &Signature,
    skipped: &[SkippedTest],
) -> SuiteGate {
    if unreadable {
        SuiteGate::Unreadable {
            reason: no_readable_reason(signature, skipped),
        }
    } else if !evidence.contradictions.is_empty() {
        SuiteGate::Inconsistent
    } else {
        SuiteGate::Ready
    }
}

/// Redesign D28: tests mention the target, but none could be read,
/// so the suite is not empty — it is unreadable. Consistency stays
/// Unknown and says so, rather than reporting the verdict a
/// genuinely empty suite earns.
fn no_readable_reason(signature: &Signature, skipped: &[SkippedTest]) -> String {
    format!(
        "No readable tests: all {} test(s) mentioning `{}` were skipped ({}).",
        skipped.len(),
        signature.name(),
        summarize_skipped(skipped)
    )
}

/// A parameter whose type claims no upper bound and that no guard
/// or literal bounded. Candidate checks must not treat its empty
/// row set as a vacuously satisfied domain.
fn unclaimed_bound_reason(signature: &Signature) -> Option<String> {
    signature
        .params()
        .iter()
        .zip(signature.param_types())
        .find_map(|(name, ty)| {
            ty.unclaimed_type_name()
                .map(|type_name| crate::ir::unclaimed_bound_reason(name, type_name))
        })
}

/// Why realisability and sufficiency cannot run: the domain's
/// rows exceed the cap the candidate checks range over.
fn over_cap_reason(domain_size: usize) -> String {
    format!(
        "The input domain has {domain_size} rows, more than the maximum of 64 the candidate checks range over."
    )
}

/// The consistency verdict on the evidence alone: revised D8
/// makes a test outside the precondition domain a violation of
/// the suite — the function makes no promise there — while the
/// remaining checks proceed on the in-domain tests.
fn consistency_verdict(evidence: ConsistencyEvidence) -> Check<ConsistencyEvidence> {
    if evidence.outside_domain.is_empty() {
        Check::new(Satisfied, evidence)
    } else {
        Check::with_reason(
            Violated,
            evidence,
            "Some tests assert behavior outside the function's precondition domain; the function makes no promise there.",
        )
    }
}

/// Partitions the suite by the analysis domain without enumerating
/// it: a test is in-domain when every input belongs to its
/// parameter's domain and the precondition read from the body's
/// guards (when there is one) holds on the inputs. Returns the
/// in-domain tests and the inputs of the tests left outside.
///
/// Membership replaces row enumeration so consistency can be
/// judged even when the domain's rows exceed the candidate cap.
fn partition_tests(signature: &Signature, tests: &[TestCase]) -> (Vec<TestCase>, Vec<Vec<Value>>) {
    let in_domain = |test: &TestCase| {
        signature
            .param_types()
            .iter()
            .zip(&test.inputs)
            .all(|(ty, value)| ty.contains_value(value))
            && signature
                .precondition()
                .is_none_or(|precondition| eval(precondition, &test.inputs))
    };
    let outside_domain: Vec<Vec<Value>> = tests
        .iter()
        .filter(|test| !in_domain(test))
        .map(|test| test.inputs.clone())
        .collect();
    let tests: Vec<TestCase> = tests
        .iter()
        .filter(|test| in_domain(test))
        .cloned()
        .collect();
    (tests, outside_domain)
}

/// What the in-domain tests require per input: the required value
/// of positive tests, and the values negative tests exclude. An
/// input with several required values, or one that is both required
/// and excluded, is a contradiction; it is reported as evidence and
/// never reaches the candidate checks, so `required` keeps one
/// value per input.
struct Expectations<'a> {
    required: BTreeMap<&'a [Value], Value>,
    excluded: BTreeMap<&'a [Value], BTreeSet<Value>>,
}

/// Groups the in-domain tests into expectations per input, counting
/// duplicates and collecting contradictions as consistency evidence.
/// A duplicate is an exact repeat: same inputs, same value, same
/// polarity. A positive and a negative case for one value are not
/// duplicates — they contradict each other.
fn expectations_and_evidence<'a>(
    signature: &Signature,
    tests: &'a [TestCase],
    outside_domain: Vec<Vec<Value>>,
) -> (Expectations<'a>, ConsistencyEvidence) {
    let mut required_sets = BTreeMap::<&[Value], BTreeSet<Value>>::new();
    let mut excluded = BTreeMap::<&[Value], BTreeSet<Value>>::new();
    let mut seen = BTreeSet::<(&[Value], &Value, bool)>::new();
    let duplicate_count = tests
        .iter()
        .filter(|test| {
            assert_eq!(
                test.inputs.len(),
                signature.arity(),
                "test inputs must match implementation arity"
            );
            if !seen.insert((&test.inputs, &test.expected, test.negative)) {
                return true;
            }
            let set = if test.negative {
                excluded.entry(&test.inputs).or_default()
            } else {
                required_sets.entry(&test.inputs).or_default()
            };
            set.insert(test.expected.clone());
            false
        })
        .count();
    let contradictions: Vec<_> = required_sets
        .iter()
        .filter_map(|(&input, values)| {
            let clash: Vec<Value> = excluded.get(input).map_or(Vec::new(), |excluded| {
                values.intersection(excluded).cloned().collect()
            });
            (values.len() > 1 || !clash.is_empty()).then(|| Contradiction {
                inputs: input.to_vec(),
                expected_values: values.iter().cloned().collect(),
                excluded_values: clash,
            })
        })
        .collect();
    let expectations = Expectations {
        required: required_sets
            .into_iter()
            .filter_map(|(input, values)| values.into_iter().next().map(|value| (input, value)))
            .collect(),
        excluded,
    };
    let evidence = ConsistencyEvidence {
        duplicate_count,
        contradictions,
        outside_domain,
    };
    (expectations, evidence)
}

/// The checks [`finish`] records without rebuilding them.
struct RecordedChecks {
    consistency: Check<ConsistencyEvidence>,
    realisability: Check<RealisabilityEvidence>,
    sufficiency: Check<Option<SufficiencyEvidence>>,
    conformance: Check<Option<FailingTest>>,
}

/// Records the anchored check outcomes on the metadata and assembles
/// the analysis. Candidate statuses stay on the struct for callers
/// that passed a space, and are not part of the verdict list.
fn finish(
    mut metadata: Metadata,
    domain_size: usize,
    signature: &Signature,
    body: Result<&Body, &str>,
    tests: &[TestCase],
    gate: SuiteGate,
    checks: RecordedChecks,
) -> Analysis {
    let RecordedChecks {
        consistency,
        realisability,
        sufficiency,
        conformance: implementation_conformance,
    } = checks;
    metadata.input_domain_size = domain_size;
    let class_guarantee_scope = metadata.guarantee_scope;
    metadata.guarantee_scope = if excludes_short_slices(signature, body) {
        ANCHORED_SCOPE_EXCLUDING
    } else {
        ANCHORED_SCOPE
    };
    let diagnosis = anchored::diagnose(signature, body, tests, gate);
    let anchored_feasibility = Check::from_anchored(diagnosis.feasibility);
    let type_determination = diagnosis.type_determination.map(Check::from_anchored);
    let coordinate_determination = diagnosis.coordinate_determination.map(Check::from_anchored);
    let partition_determination = diagnosis.partition_determination.map(Check::from_anchored);
    metadata.record("Test Consistency", consistency.status);
    metadata.record("Anchored feasibility", anchored_feasibility.status);
    if let Some(check) = &type_determination {
        metadata.record("Type determination", check.status);
    }
    if let Some(check) = &coordinate_determination {
        metadata.record("Coordinate determination", check.status);
    }
    if let Some(check) = &partition_determination {
        metadata.record(PARTITION_CHECK, check.status);
    }
    metadata.record(
        "Implementation–Test Conformance",
        implementation_conformance.status,
    );
    Analysis {
        consistency,
        anchored_feasibility,
        type_determination,
        coordinate_determination,
        partition_determination,
        decomposition: diagnosis.decomposition,
        realisability,
        sufficiency,
        class_sufficiency: None,
        implementation_conformance,
        metadata,
        class_guarantee_scope,
        execution: None,
    }
}

fn check_implementation(
    body: Result<&Body, &str>,
    tests: &[TestCase],
) -> Check<Option<FailingTest>> {
    let body = match body {
        Ok(Body::Bool(body)) => body,
        Ok(Body::Valued(_)) => {
            return Check::with_reason(
                Unsupported,
                None,
                "the implementation body is not a Boolean expression",
            );
        }
        Err(reason) => return Check::with_reason(Unsupported, None, reason),
    };
    let failure = tests.iter().find_map(|test| {
        let implementation_output = Value::Bool(eval(body, &test.inputs));
        let failed = if test.negative {
            implementation_output == test.expected
        } else {
            implementation_output != test.expected
        };
        failed.then(|| FailingTest {
            inputs: test.inputs.clone(),
            implementation_output,
            expected: test.expected.clone(),
            negative: test.negative,
        })
    });
    let status = if failure.is_some() {
        Violated
    } else {
        Satisfied
    };
    Check::new(status, failure)
}

fn check_implementation_valued(
    body: Result<&Body, &str>,
    tests: &[TestCase],
) -> Check<Option<FailingTest>> {
    let body = match body {
        Ok(Body::Valued(body)) => body,
        Ok(Body::Bool(_)) => {
            return Check::with_reason(
                Unsupported,
                None,
                "the implementation body is not a value expression",
            );
        }
        Err(reason) => return Check::with_reason(Unsupported, None, reason),
    };
    for test in tests {
        let implementation_output = match try_eval_value(body, &test.inputs) {
            Ok(output) => output,
            Err(reason) => return Check::with_reason(Unsupported, None, reason),
        };
        let failed = if test.negative {
            implementation_output == test.expected
        } else {
            implementation_output != test.expected
        };
        if failed {
            return Check::new(
                Violated,
                Some(FailingTest {
                    inputs: test.inputs.clone(),
                    implementation_output,
                    expected: test.expected.clone(),
                    negative: test.negative,
                }),
            );
        }
    }
    Check::new(Satisfied, None)
}

/// Enumerates the analysis domain: every assignment of the parameter
/// types, filtered by the signature's precondition when one was read
/// from the body's guards.
fn domain_rows(signature: &Signature) -> Vec<Vec<Value>> {
    let rows = assignments(signature.param_types());
    match signature.precondition() {
        Some(precondition) => rows
            .into_iter()
            .filter(|row| eval(precondition, row))
            .collect(),
        None => rows,
    }
}

/// The domain rows the tests constrain, split by polarity.
struct ConstraintRows<'a> {
    /// Rows with a required value: row index and the value.
    required: Vec<(usize, &'a Value)>,
    /// Rows with excluded values: row index and the excluded set.
    excluded: Vec<(usize, &'a BTreeSet<Value>)>,
}

/// Maps the per-input expectations onto domain rows.
fn constraint_rows<'a>(
    expectations: &'a Expectations<'_>,
    domain: &[Vec<Value>],
) -> ConstraintRows<'a> {
    let required = domain
        .iter()
        .zip(0..)
        .filter_map(|(input, row)| {
            expectations
                .required
                .get(input.as_slice())
                .map(|expected| (row, expected))
        })
        .collect();
    let excluded = domain
        .iter()
        .zip(0..)
        .filter_map(|(input, row)| {
            expectations
                .excluded
                .get(input.as_slice())
                .map(|excluded| (row, excluded))
        })
        .collect();
    ConstraintRows { required, excluded }
}

fn check_candidates(
    signature: &Signature,
    space: &CandidateSpace,
    expectations: &Expectations<'_>,
    domain: &[Vec<Value>],
) -> (
    Check<RealisabilityEvidence>,
    Check<Option<SufficiencyEvidence>>,
) {
    let rows = constraint_rows(expectations, domain);
    // Candidates are deduplicated again on this domain: generation
    // dedupes on the full type domain, and two candidates that differ
    // only outside the precondition domain are the same behavior here.
    let mut passing: Vec<(&Expr, Vec<bool>)> = Vec::new();
    for candidate in space.candidates() {
        let table = behavior(candidate, domain);
        let passes = rows.required.iter().all(|(row, expected)| {
            table
                .get(*row)
                .is_some_and(|actual| Value::Bool(*actual) == **expected)
        }) && rows.excluded.iter().all(|(row, excluded)| {
            table
                .get(*row)
                .is_some_and(|actual| !excluded.contains(&Value::Bool(*actual)))
        });
        if passes && !passing.iter().any(|(_, held)| *held == table) {
            passing.push((candidate, table));
        }
    }
    let mut passing = passing.into_iter();
    let Some((first, first_table)) = passing.next() else {
        return if space.truncated() {
            (
                Check::with_reason(Unknown, RealisabilityEvidence, TRUNCATED),
                Check::with_reason(Unknown, None, TRUNCATED),
            )
        } else {
            (
                Check::with_reason(Violated, RealisabilityEvidence, UNREALISABLE),
                Check::with_reason(Unknown, None, NO_PASSING),
            )
        };
    };

    // CandidateSpace already keeps exactly one smallest representative per visited table.
    let sufficiency = if let Some((second, second_table)) = passing.next() {
        let example = domain
            .iter()
            .cloned()
            .zip(first_table.into_iter().zip(second_table))
            .find_map(|(inputs, (left, right))| {
                (left != right).then(|| {
                    SufficiencyEvidence::Ambiguous(DistinguishingTest {
                        witnesses: [
                            render_expr(first, signature.params()),
                            render_expr(second, signature.params()),
                        ],
                        inputs,
                        outputs: [Value::Bool(left), Value::Bool(right)],
                        expected_value_guidance: EXPECTED_VALUE_GUIDANCE,
                    })
                })
            })
            .expect("distinct candidate tables must differ on a domain input");
        Check::new(Violated, Some(example))
    } else if space.truncated() {
        Check::with_reason(Unknown, None, TRUNCATED)
    } else {
        Check::new(
            Satisfied,
            Some(SufficiencyEvidence::Unique(Representative {
                body: render_expr(first, signature.params()),
                truth_table: first_table,
            })),
        )
    };
    (Check::new(Satisfied, RealisabilityEvidence), sufficiency)
}

/// The valued counterpart of [`check_candidates`]: behaviors are
/// output columns of values, compared against the same expectations.
fn check_candidates_valued(
    signature: &Signature,
    space: &ValuedCandidateSpace,
    expectations: &Expectations<'_>,
    domain: &[Vec<Value>],
) -> (
    Check<RealisabilityEvidence>,
    Check<Option<SufficiencyEvidence>>,
) {
    let rows = constraint_rows(expectations, domain);
    // Candidates are deduplicated again on this domain, as in the
    // Boolean check: generation dedupes on the full type domain.
    let mut passing: Vec<(&ValueExpr, Vec<Value>)> = Vec::new();
    for candidate in space.candidates() {
        let outputs = value_behavior(candidate, domain);
        let passes = rows
            .required
            .iter()
            .all(|(row, expected)| outputs.get(*row) == Some(*expected))
            && rows.excluded.iter().all(|(row, excluded)| {
                outputs
                    .get(*row)
                    .is_some_and(|actual| !excluded.contains(actual))
            });
        if passes && !passing.iter().any(|(_, held)| *held == outputs) {
            passing.push((candidate, outputs));
        }
    }
    let mut passing = passing.into_iter();
    let Some((first, first_outputs)) = passing.next() else {
        return if space.truncated() {
            (
                Check::with_reason(Unknown, RealisabilityEvidence, TRUNCATED),
                Check::with_reason(Unknown, None, TRUNCATED),
            )
        } else {
            (
                Check::with_reason(Violated, RealisabilityEvidence, UNREALISABLE),
                Check::with_reason(Unknown, None, NO_PASSING),
            )
        };
    };

    let sufficiency = if let Some((second, second_outputs)) = passing.next() {
        let example = domain
            .iter()
            .cloned()
            .zip(first_outputs.into_iter().zip(second_outputs))
            .find_map(|(inputs, (left, right))| {
                (left != right).then(|| {
                    SufficiencyEvidence::Ambiguous(DistinguishingTest {
                        witnesses: [
                            render_value_expr(first, signature.params()),
                            render_value_expr(second, signature.params()),
                        ],
                        inputs,
                        outputs: [left, right],
                        expected_value_guidance: EXPECTED_VALUE_GUIDANCE,
                    })
                })
            })
            .expect("distinct candidate outputs must differ on a domain input");
        Check::new(Violated, Some(example))
    } else if space.truncated() {
        Check::with_reason(Unknown, None, TRUNCATED)
    } else {
        Check::new(
            Satisfied,
            Some(SufficiencyEvidence::UniqueValued(ValuedRepresentative {
                body: render_value_expr(first, signature.params()),
                outputs: first_outputs,
            })),
        )
    };
    (Check::new(Satisfied, RealisabilityEvidence), sufficiency)
}
