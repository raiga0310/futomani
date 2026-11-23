//! Checks the implementation, reference specification, and tests and records diagnostic evidence.

use serde::Serialize;

use crate::candidate::CandidateSpace;
use crate::contract::{DiagnosticStatus, Specification, TestCase};
use crate::ir::{Expr, Function, Signature, render_expr};
use crate::semantics::{eval, inputs, truth_table};

use DiagnosticStatus::{Inconsistent, Satisfied, Unknown, Unsupported, Violated};

/// Outcome and check-specific evidence for one diagnostic condition.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Check<T> {
    /// Conclusion reached within the scope of this check.
    pub status: DiagnosticStatus,
    /// Explanation when the status or evidence needs additional context.
    pub reason: Option<&'static str>,
    /// Check-specific comparisons or witness, when available.
    pub evidence: T,
}

/// Expected and specified outputs for a single test case.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct TestComparison {
    /// Test arguments in target signature order.
    pub inputs: Vec<bool>,
    /// Output required by the test.
    pub expected: bool,
    /// Reference output for the test arguments.
    pub spec_output: bool,
}

/// First assignment in domain order where the implementation and specification differ.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct ConformanceCounterexample {
    /// Distinguishing arguments in target signature order.
    pub inputs: Vec<bool>,
    /// Implementation result on the distinguishing assignment.
    pub impl_output: bool,
    /// Reference result on the same input, different from the implementation result.
    pub spec_output: bool,
}

/// First visited candidate that passes the suite while disagreeing with the specification.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct SufficiencyCounterexample {
    /// Expression AST for the witness in enumeration order.
    pub candidate: Expr,
    /// Witness expression rendered with the target parameter names.
    pub body: String,
    /// True for a witness produced by the analyzer because it satisfies every existing test.
    pub passes_all_tests: bool,
    /// Witness result on the input selected for the additional test.
    pub candidate_output: bool,
    /// First differing assignment in domain order, with the expected result taken from the specification.
    pub suggested_test: TestCase,
}

/// Grammar and bounds defining the finite class of candidate expressions.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct CandidateClass {
    /// Supported syntax from which candidates are formed.
    pub grammar: &'static str,
    /// Inclusive upper bound on candidate expression size.
    pub max_nodes: usize,
    /// Number of positional Boolean parameters available to candidates.
    pub arity: usize,
}

/// Target and exploration details needed to interpret the diagnostic guarantees.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Metadata {
    /// Identifier of the implementation under analysis.
    pub function_name: String,
    /// Rendered target declaration used in reported witnesses.
    pub signature: String,
    /// Grammar, node bound, and arity used during enumeration.
    pub candidate_class: CandidateClass,
    /// Number of Boolean assignments at the target arity.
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

/// Four diagnostic outcomes together with the scope of the analysis.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Analysis {
    /// Whether the signatures agree and a candidate realizes the specification.
    pub signature_compatibility: Check<()>,
    /// Whether all test expectations agree with the specification, with comparisons in suite order.
    pub test_consistency: Check<Vec<TestComparison>>,
    /// Whether the implementation agrees with the specification over the whole domain.
    pub conformance: Check<Option<ConformanceCounterexample>>,
    /// Whether every candidate passing the suite also agrees with the specification.
    pub sufficiency: Check<Option<SufficiencyCounterexample>>,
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

    fn with_reason(status: DiagnosticStatus, evidence: T, reason: &'static str) -> Self {
        Self {
            status,
            reason: Some(reason),
            evidence,
        }
    }
}

pub(crate) const GRAMMAR: &str = "Boolean literals, parameters, !, &&, ||, and parentheses";
pub(crate) const GUARANTEE_SCOPE: &str = "Candidate guarantees are relative to C_k, the Boolean expression class at the stated node bound, and do not extend to all Rust programs.";
pub(crate) const CHECK_NAMES: [&str; 4] = [
    "Signature–Specification Compatibility",
    "Test–Specification Consistency",
    "Implementation–Specification Conformance",
    "Test Sufficiency",
];

const ARITY_MISMATCH: &str = "Implementation and specification have different parameter counts.";
const TRUNCATED: &str = "The candidate exploration limit was reached before enumeration finished.";

impl Metadata {
    fn new(signature: &Signature, space: &CandidateSpace) -> Self {
        Self {
            function_name: signature.name().to_owned(),
            signature: signature.rust_source(),
            candidate_class: CandidateClass {
                grammar: GRAMMAR,
                max_nodes: space.max_nodes,
                arity: space.arity,
            },
            input_domain_size: 1 << space.arity,
            max_candidates: space.max_candidates,
            generated_count: space.generated_count(),
            truncated: space.truncated(),
            verified: Vec::new(),
            not_verified: Vec::new(),
            guarantee_scope: GUARANTEE_SCOPE,
        }
    }

    fn record(&mut self, name: &'static str, status: DiagnosticStatus) {
        match status {
            Satisfied | Violated | Inconsistent => self.verified.push(name),
            Unknown | Unsupported => self.not_verified.push(name),
        }
    }
}

/// Analyze parsed inputs. The suite and candidate space must target the implementation.
/// Parameters correspond by position. An arity mismatch makes all three relational
/// checks unsupported because the test inputs and the spec have different domains.
///
/// # Panics
///
/// Panics if the candidate space and implementation have different arities.
/// An evaluated variable or test row outside its input domain also panics.
#[must_use]
pub fn analyze(
    implementation: &Function,
    specification: &Specification,
    tests: &[TestCase],
    space: &CandidateSpace,
) -> Analysis {
    let signature = &implementation.signature;
    let arity = signature.arity();
    assert_eq!(
        space.arity, arity,
        "candidate space arity must match implementation arity"
    );
    let metadata = Metadata::new(signature, space);
    let mut analysis = if specification.signature.arity() == arity {
        let domain: Vec<_> = inputs(arity).collect();
        let spec = truth_table(&specification.body, arity);
        let (signature_compatibility, sufficiency) =
            check_candidates(signature, tests, space, &domain, &spec);
        let implementation = truth_table(&implementation.body, arity);
        let mismatch = first_difference(&domain, &implementation, &spec).map(
            |(inputs, impl_output, spec_output)| ConformanceCounterexample {
                inputs: inputs.to_vec(),
                impl_output,
                spec_output,
            },
        );
        Analysis {
            signature_compatibility,
            test_consistency: check_tests(tests, specification),
            conformance: Check::new(
                if mismatch.is_some() {
                    Violated
                } else {
                    Satisfied
                },
                mismatch,
            ),
            sufficiency,
            metadata,
        }
    } else {
        Analysis {
            signature_compatibility: Check::with_reason(Violated, (), ARITY_MISMATCH),
            test_consistency: Check::with_reason(Unsupported, Vec::new(), ARITY_MISMATCH),
            conformance: Check::with_reason(Unsupported, None, ARITY_MISMATCH),
            sufficiency: Check::with_reason(Unsupported, None, ARITY_MISMATCH),
            metadata,
        }
    };
    for (name, status) in CHECK_NAMES.into_iter().zip([
        analysis.signature_compatibility.status,
        analysis.test_consistency.status,
        analysis.conformance.status,
        analysis.sufficiency.status,
    ]) {
        analysis.metadata.record(name, status);
    }
    analysis
}

fn first_difference<'domain>(
    domain: &'domain [Vec<bool>],
    left: &[bool],
    right: &[bool],
) -> Option<(&'domain [bool], bool, bool)> {
    domain
        .iter()
        .zip(left.iter().copied().zip(right.iter().copied()))
        .find_map(|(inputs, (left, right))| {
            (left != right).then_some((inputs.as_slice(), left, right))
        })
}

fn check_tests(tests: &[TestCase], specification: &Specification) -> Check<Vec<TestComparison>> {
    let comparisons: Vec<_> = tests
        .iter()
        .map(|test| TestComparison {
            inputs: test.inputs.clone(),
            expected: test.expected,
            spec_output: eval(&specification.body, &test.inputs),
        })
        .collect();
    let status = if comparisons
        .iter()
        .any(|test| test.expected != test.spec_output)
    {
        Inconsistent
    } else {
        Satisfied
    };
    Check::new(status, comparisons)
}

fn check_candidates(
    signature: &Signature,
    tests: &[TestCase],
    space: &CandidateSpace,
    domain: &[Vec<bool>],
    spec: &[bool],
) -> (Check<()>, Check<Option<SufficiencyCounterexample>>) {
    let test_rows: Vec<_> = tests
        .iter()
        .map(|test| {
            let index = test
                .inputs
                .iter()
                .fold(0, |row, &value| (row << 1) | usize::from(value));
            (index, test.expected)
        })
        .collect();
    let mut compatible = false;
    let mut witness = None;
    for candidate in space.candidates() {
        let table = truth_table(candidate, signature.arity());
        if let Some((inputs, candidate_output, spec_output)) =
            first_difference(domain, &table, spec)
        {
            if witness.is_none()
                && test_rows.iter().all(|&(row, expected)| {
                    let Some(&actual) = table.get(row) else {
                        panic!(
                            "test row {row} must be below truth table length {}",
                            table.len()
                        );
                    };
                    actual == expected
                })
            {
                witness = Some(SufficiencyCounterexample {
                    candidate: candidate.clone(),
                    body: render_expr(candidate, signature.params()),
                    passes_all_tests: true,
                    candidate_output,
                    suggested_test: TestCase {
                        inputs: inputs.to_vec(),
                        expected: spec_output,
                    },
                });
            }
        } else {
            compatible = true;
        }
        if compatible && witness.is_some() {
            break;
        }
    }

    // A witness settles an existential claim even when the search was capped.
    let compatibility = if compatible {
        Check::new(Satisfied, ())
    } else if space.truncated() {
        Check::with_reason(Unknown, (), TRUNCATED)
    } else {
        Check::with_reason(
            Violated,
            (),
            "No candidate in C_k matches the specification at the stated node bound.",
        )
    };
    let sufficiency = if witness.is_some() {
        Check::new(Violated, witness)
    } else if space.truncated() {
        Check::with_reason(Unknown, None, TRUNCATED)
    } else {
        Check::new(Satisfied, None)
    };
    (compatibility, sufficiency)
}
