//! Diagnoses test soundness, test sufficiency, and implementation conformance.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use crate::candidate::{CandidateSpace, SpaceSummary, ValuedCandidateSpace};
use crate::contract::{DiagnosticStatus, TestCase};
use crate::ir::{
    Body, Expr, IntDomain, Signature, Ty, Value, ValueExpr, render_expr, render_value_expr,
};
use crate::semantics::{assignments, behavior, eval, eval_value, value_behavior};

use DiagnosticStatus::{Inconsistent, Satisfied, Unknown, Unsupported, Violated};

/// Outcome and check-specific evidence for one diagnostic condition.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Check<T> {
    /// Conclusion reached within the scope of this check.
    pub status: DiagnosticStatus,
    /// Explanation when the status or evidence needs additional context.
    pub reason: Option<String>,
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
}

/// Constraint counts and any contradictions found before searching candidates.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct SoundnessEvidence {
    /// Number of repeated input/output pairs ignored during the search.
    pub duplicate_count: usize,
    /// Contradictory inputs in domain order.
    pub contradictions: Vec<Contradiction>,
    /// Tests whose inputs fall outside the precondition domain, in
    /// file order. The function makes no promise there, so these are
    /// reported as a soundness violation and excluded from the other
    /// checks. Omitted from JSON when empty.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub outside_domain: Vec<Vec<Value>>,
}

/// First test case that disagrees with the implementation.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct FailingTest {
    /// Arguments of the failing test.
    pub inputs: Vec<Value>,
    /// Observed implementation output.
    pub implementation_output: Value,
    /// Output required by the test.
    pub expected: Value,
}

/// The smallest visited expression for a particular truth table.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Representative {
    /// Expression rendered with the target's parameter names.
    pub body: String,
    /// One output for each input in domain order.
    pub truth_table: Vec<bool>,
}

/// Two passing representatives and the first input where their outputs differ.
#[derive(Debug, PartialEq, Eq, Serialize)]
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
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct ValuedRepresentative {
    /// Expression rendered with the target's parameter names.
    pub body: String,
    /// One output for each input in domain order.
    pub outputs: Vec<Value>,
}

/// Evidence that the passing candidates determine one table or disagree.
#[derive(Debug, PartialEq, Eq, Serialize)]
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

/// Grammar and bounds defining the finite class of candidate expressions.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct CandidateClass {
    /// Supported syntax from which candidates are formed.
    pub grammar: &'static str,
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
    pub min: i64,
    /// Largest value in the domain.
    pub max: i64,
}

/// An integer parameter's inferred domain: the point set the
/// analysis ranges over, echoed so reports state what was inferred
/// and from what. The points are the literals the tests and the
/// body compare against the parameter, plus the representative.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct InferredDomain {
    /// Name of the integer parameter.
    pub parameter: String,
    /// The point set in ascending order, representative included.
    pub points: Vec<i64>,
    /// The point standing for every value equal to no literal,
    /// when one exists.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub representative: Option<i64>,
}

/// Target and exploration details needed to interpret the diagnostic guarantees.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Metadata {
    /// Identifier of the implementation under analysis.
    pub function_name: String,
    /// Rendered target declaration used in reported witnesses.
    pub signature: String,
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

/// Three diagnostic outcomes together with the scope of the analysis.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Analysis {
    /// Whether the tests are consistent and realizable within the candidate class.
    pub soundness: Check<SoundnessEvidence>,
    /// Whether passing candidates determine one truth table.
    pub sufficiency: Check<Option<SufficiencyEvidence>>,
    /// Whether the implementation body passes the tests.
    pub implementation_conformance: Check<Option<FailingTest>>,
    /// Target signature, candidate scope, and completeness of exploration.
    pub metadata: Metadata,
}

impl<T> Check<T> {
    fn new(status: DiagnosticStatus, evidence: T) -> Self {
        Self {
            status,
            reason: None,
            evidence,
        }
    }

    fn with_reason(status: DiagnosticStatus, evidence: T, reason: impl Into<String>) -> Self {
        Self {
            status,
            reason: Some(reason.into()),
            evidence,
        }
    }
}

pub(crate) const GRAMMAR: &str = "Boolean literals, parameters, !, &&, ||, and parentheses";
pub(crate) const GRAMMAR_TYPED: &str =
    "Boolean literals, parameters, parameter == literal predicates, !, &&, ||, and parentheses";
pub(crate) const GRAMMAR_VALUED: &str = "Return-type constants and parameters, and if expressions whose conditions are Boolean literals, parameters, parameter == literal predicates, !, &&, ||, and parentheses";
pub(crate) const GUARANTEE_SCOPE: &str = "Candidate guarantees are relative to C_k. Sufficiency means the tests determine a unique truth table within C_k. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_TYPED: &str = "Candidate guarantees are relative to C_k. Sufficiency means the tests determine a unique behavior over the input domain within C_k. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_INFERRED: &str = "Candidate guarantees are relative to C_k, to the integer domains stated by the function's precondition, and to the inferred point sets. An inferred point set holds the literals the tests and the body compare against the parameter, plus one representative value; within C_k a value equal to no literal is indistinguishable from the representative, so sufficiency over an inferred set speaks about those points, not about a span the code never stated. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_INT: &str = "Candidate guarantees are relative to C_k and to the integer domains stated by the function's precondition. Sufficiency means the tests determine a unique behavior over the precondition domain within C_k; behavior outside that domain is unconstrained, and a predicate that holds on the whole domain is indistinguishable from a constant there. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_VALUED_INT: &str = "Candidate guarantees are relative to C_k. Sufficiency means the tests determine unique outputs over the input domain within C_k. The constants available to candidates for an integer return are the values appearing in the tests and the body; a behavior whose outputs use a value appearing nowhere is outside C_k and can leave sufficiency unknown. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const GUARANTEE_SCOPE_VALUED_INT_INFERRED: &str = "Candidate guarantees are relative to C_k, to the integer domains stated by the function's precondition, and to the inferred point sets. An inferred point set holds the literals the tests and the body compare against the parameter, plus one representative value; within C_k a value equal to no literal is indistinguishable from the representative, so sufficiency over an inferred set speaks about those points, not about a span the code never stated. The constants available to candidates for an integer return are the values appearing in the tests and the body; a behavior whose outputs use a value appearing nowhere is outside C_k and can leave sufficiency unknown. There is no specification to establish whether that behavior matches the author's intent. The human supplies intent one test at a time.";
pub(crate) const CHECK_NAMES: [&str; 3] = [
    "Test Soundness",
    "Test Sufficiency",
    "Implementation–Test Conformance",
];

const TRUNCATED: &str = "The candidate exploration limit was reached before enumeration finished.";
const NO_PASSING: &str =
    "No candidate passes the tests; sufficiency is not meaningful until the tests are realisable.";
const EXPECTED_VALUE_GUIDANCE: &str =
    "You decide the expected value because there is no specification.";

impl Metadata {
    fn new(signature: &Signature, space: &CandidateSpace) -> Self {
        Self::build(signature, space.summary(), false)
    }

    fn new_valued(signature: &Signature, space: &ValuedCandidateSpace) -> Self {
        Self::build(signature, space.summary(), true)
    }

    fn build(signature: &Signature, space: SpaceSummary, valued: bool) -> Self {
        let all_bool = signature
            .param_types()
            .iter()
            .all(|ty| matches!(ty, Ty::Bool));
        let has_int = signature
            .param_types()
            .iter()
            .any(|ty| matches!(ty, Ty::Int { .. }));
        let domains = signature
            .params()
            .iter()
            .zip(signature.param_types())
            .filter_map(|(param, ty)| match ty {
                Ty::Int {
                    domain: IntDomain::Stated { min, max },
                    ..
                } => Some(DeclaredDomain {
                    parameter: param.clone(),
                    min: *min,
                    max: *max,
                }),
                _ => None,
            })
            .collect();
        let inferred_domains: Vec<InferredDomain> = signature
            .params()
            .iter()
            .zip(signature.param_types())
            .filter_map(|(param, ty)| match ty {
                Ty::Int {
                    domain:
                        IntDomain::Inferred {
                            points,
                            representative,
                        },
                    ..
                } => Some(InferredDomain {
                    parameter: param.clone(),
                    points: points.clone(),
                    representative: *representative,
                }),
                _ => None,
            })
            .collect();
        let has_inferred = !inferred_domains.is_empty();
        Self {
            function_name: signature.name().to_owned(),
            signature: signature.rust_source(),
            parameters: signature.params().to_vec(),
            domains,
            inferred_domains,
            candidate_class: CandidateClass {
                grammar: if valued {
                    GRAMMAR_VALUED
                } else if all_bool {
                    GRAMMAR
                } else {
                    GRAMMAR_TYPED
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
            guarantee_scope: if valued && matches!(signature.return_ty(), Ty::Int { .. }) {
                if has_inferred {
                    GUARANTEE_SCOPE_VALUED_INT_INFERRED
                } else {
                    GUARANTEE_SCOPE_VALUED_INT
                }
            } else if has_inferred {
                GUARANTEE_SCOPE_INFERRED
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
/// # Panics
///
/// Panics if the candidate space or any test has a different arity from the
/// signature, or if the body references a variable outside that signature.
#[must_use]
pub fn analyze(
    signature: &Signature,
    body: Result<&Body, &str>,
    tests: &[TestCase],
    space: &CandidateSpace,
) -> Analysis {
    assert_eq!(
        space.arity,
        signature.arity(),
        "candidate space arity must match implementation arity"
    );
    let (rows, tests, outside_domain) = prepare(signature, tests);
    let (expectations, evidence) = expectations_and_evidence(signature, &tests, outside_domain);
    let (soundness, sufficiency) = if evidence.contradictions.is_empty() {
        check_candidates(signature, space, &expectations, evidence, &rows)
    } else {
        (
            Check::with_reason(Inconsistent, evidence, "Tests require conflicting outputs."),
            Check::with_reason(Unknown, None, NO_PASSING),
        )
    };
    let soundness = apply_outside_domain(soundness);
    let implementation_conformance = check_implementation(body, &tests);
    finish(
        Metadata::new(signature, space),
        rows.len(),
        soundness,
        sufficiency,
        implementation_conformance,
    )
}

/// Diagnose a suite against a signature with a non-Boolean return
/// type, an optional supported body, and a valued candidate space.
///
/// The three checks mirror [`analyze`], with behaviors compared as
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
    space: &ValuedCandidateSpace,
) -> Analysis {
    assert_eq!(
        space.arity,
        signature.arity(),
        "candidate space arity must match implementation arity"
    );
    let (rows, tests, outside_domain) = prepare(signature, tests);
    let (expectations, evidence) = expectations_and_evidence(signature, &tests, outside_domain);
    let (soundness, sufficiency) = if evidence.contradictions.is_empty() {
        check_candidates_valued(signature, space, &expectations, evidence, &rows)
    } else {
        (
            Check::with_reason(Inconsistent, evidence, "Tests require conflicting outputs."),
            Check::with_reason(Unknown, None, NO_PASSING),
        )
    };
    let soundness = apply_outside_domain(soundness);
    let implementation_conformance = check_implementation_valued(body, &tests);
    finish(
        Metadata::new_valued(signature, space),
        rows.len(),
        soundness,
        sufficiency,
        implementation_conformance,
    )
}

/// Partitions the suite by the analysis domain: the rows satisfying
/// the precondition read from the body's guards (all type rows when
/// there is none). Returns the rows, the in-domain tests, and the
/// inputs of the tests left outside.
fn prepare(
    signature: &Signature,
    tests: &[TestCase],
) -> (Vec<Vec<Value>>, Vec<TestCase>, Vec<Vec<Value>>) {
    let rows = domain_rows(signature);
    let in_domain = |test: &TestCase| rows.iter().any(|row| row == &test.inputs);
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
    (rows, tests, outside_domain)
}

/// Groups the in-domain tests into expectations per input, counting
/// duplicates and collecting contradictions as soundness evidence.
fn expectations_and_evidence<'a>(
    signature: &Signature,
    tests: &'a [TestCase],
    outside_domain: Vec<Vec<Value>>,
) -> (BTreeMap<&'a [Value], BTreeSet<Value>>, SoundnessEvidence) {
    let mut expectations = BTreeMap::<&[Value], BTreeSet<Value>>::new();
    let duplicate_count = tests
        .iter()
        .filter(|test| {
            assert_eq!(
                test.inputs.len(),
                signature.arity(),
                "test inputs must match implementation arity"
            );
            !expectations
                .entry(&test.inputs)
                .or_default()
                .insert(test.expected.clone())
        })
        .count();
    let contradictions: Vec<_> = expectations
        .iter()
        .filter(|(_, values)| values.len() > 1)
        .map(|(&input, values)| Contradiction {
            inputs: input.to_vec(),
            expected_values: values.iter().cloned().collect(),
        })
        .collect();
    let evidence = SoundnessEvidence {
        duplicate_count,
        contradictions,
        outside_domain,
    };
    (expectations, evidence)
}

/// Revised D8: a test outside the precondition domain asserts
/// behavior the function never promised. That is a soundness
/// violation of the suite, reported with the tests as evidence;
/// the remaining checks proceed on the in-domain tests.
fn apply_outside_domain(soundness: Check<SoundnessEvidence>) -> Check<SoundnessEvidence> {
    if !soundness.evidence.outside_domain.is_empty() && soundness.status == Satisfied {
        Check::with_reason(
            Violated,
            soundness.evidence,
            "Some tests assert behavior outside the function's precondition domain; the function makes no promise there.",
        )
    } else {
        soundness
    }
}

/// Records the check outcomes on the metadata and assembles the
/// analysis.
fn finish(
    mut metadata: Metadata,
    domain_size: usize,
    soundness: Check<SoundnessEvidence>,
    sufficiency: Check<Option<SufficiencyEvidence>>,
    implementation_conformance: Check<Option<FailingTest>>,
) -> Analysis {
    metadata.input_domain_size = domain_size;
    for (name, status) in CHECK_NAMES.into_iter().zip([
        soundness.status,
        sufficiency.status,
        implementation_conformance.status,
    ]) {
        metadata.record(name, status);
    }
    Analysis {
        soundness,
        sufficiency,
        implementation_conformance,
        metadata,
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
        let implementation_output = eval(body, &test.inputs);
        (Value::Bool(implementation_output) != test.expected).then(|| FailingTest {
            inputs: test.inputs.clone(),
            implementation_output: Value::Bool(implementation_output),
            expected: test.expected.clone(),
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
    let failure = tests.iter().find_map(|test| {
        let implementation_output = eval_value(body, &test.inputs);
        (implementation_output != test.expected).then(|| FailingTest {
            inputs: test.inputs.clone(),
            implementation_output,
            expected: test.expected.clone(),
        })
    });
    let status = if failure.is_some() {
        Violated
    } else {
        Satisfied
    };
    Check::new(status, failure)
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

fn check_candidates(
    signature: &Signature,
    space: &CandidateSpace,
    expectations: &BTreeMap<&[Value], BTreeSet<Value>>,
    evidence: SoundnessEvidence,
    domain: &[Vec<Value>],
) -> (Check<SoundnessEvidence>, Check<Option<SufficiencyEvidence>>) {
    let expected_rows: Vec<_> = domain
        .iter()
        .zip(0..)
        .filter_map(|(input, row)| {
            expectations
                .get(input.as_slice())?
                .first()
                .map(|expected| (row, expected.clone()))
        })
        .collect();
    // Candidates are deduplicated again on this domain: generation
    // dedupes on the full type domain, and two candidates that differ
    // only outside the precondition domain are the same behavior here.
    let mut passing: Vec<(&Expr, Vec<bool>)> = Vec::new();
    for candidate in space.candidates() {
        let table = behavior(candidate, domain);
        let passes = expected_rows.iter().all(|(row, expected)| {
            table
                .get(*row)
                .is_some_and(|actual| Value::Bool(*actual) == *expected)
        });
        if passes && !passing.iter().any(|(_, held)| *held == table) {
            passing.push((candidate, table));
        }
    }
    let mut passing = passing.into_iter();
    let Some((first, first_table)) = passing.next() else {
        return if space.truncated() {
            (
                Check::with_reason(Unknown, evidence, TRUNCATED),
                Check::with_reason(Unknown, None, TRUNCATED),
            )
        } else {
            (
                Check::with_reason(
                    Violated,
                    evidence,
                    "The tests are mutually consistent, but no expression in C_k realises them. A function outside C_k may still realise them.",
                ),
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
    (Check::new(Satisfied, evidence), sufficiency)
}

/// The valued counterpart of [`check_candidates`]: behaviors are
/// output columns of values, compared against the same expectations.
fn check_candidates_valued(
    signature: &Signature,
    space: &ValuedCandidateSpace,
    expectations: &BTreeMap<&[Value], BTreeSet<Value>>,
    evidence: SoundnessEvidence,
    domain: &[Vec<Value>],
) -> (Check<SoundnessEvidence>, Check<Option<SufficiencyEvidence>>) {
    let expected_rows: Vec<_> = domain
        .iter()
        .zip(0..)
        .filter_map(|(input, row)| {
            expectations
                .get(input.as_slice())?
                .first()
                .map(|expected| (row, expected.clone()))
        })
        .collect();
    // Candidates are deduplicated again on this domain, as in the
    // Boolean check: generation dedupes on the full type domain.
    let mut passing: Vec<(&ValueExpr, Vec<Value>)> = Vec::new();
    for candidate in space.candidates() {
        let outputs = value_behavior(candidate, domain);
        let passes = expected_rows
            .iter()
            .all(|(row, expected)| outputs.get(*row) == Some(expected));
        if passes && !passing.iter().any(|(_, held)| *held == outputs) {
            passing.push((candidate, outputs));
        }
    }
    let mut passing = passing.into_iter();
    let Some((first, first_outputs)) = passing.next() else {
        return if space.truncated() {
            (
                Check::with_reason(Unknown, evidence, TRUNCATED),
                Check::with_reason(Unknown, None, TRUNCATED),
            )
        } else {
            (
                Check::with_reason(
                    Violated,
                    evidence,
                    "The tests are mutually consistent, but no expression in C_k realises them. A function outside C_k may still realise them.",
                ),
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
    (Check::new(Satisfied, evidence), sufficiency)
}
