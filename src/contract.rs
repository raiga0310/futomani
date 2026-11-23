//! Reference functions, concrete test constraints, and outcomes shared by the diagnostic checks.

use serde::Serialize;

use std::fmt;

use crate::ir::Function;

/// Reference Boolean function whose output defines the expected result at each input.
pub type Specification = Function;
/// Concrete test constraints in source order.
pub type TestSuite = Vec<TestCase>;

/// One required output at a particular Boolean assignment.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct TestCase {
    /// Argument values in target signature order.
    pub inputs: Vec<bool>,
    /// Result the test requires at this assignment.
    pub expected: bool,
}

/// Outcome of evaluating one diagnostic condition.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum DiagnosticStatus {
    /// The condition holds within the scope of the check.
    Satisfied,
    /// The condition fails within the scope of the check.
    Violated,
    /// The exploration cap was reached before the check could reach a conclusion.
    Unknown,
    /// The input or relationship required by the check is outside the analysis scope.
    Unsupported,
    /// At least one test expectation disagrees with the specification.
    Inconsistent,
}

impl fmt::Display for DiagnosticStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Satisfied => "Satisfied",
            Self::Violated => "Violated",
            Self::Unknown => "Unknown",
            Self::Unsupported => "Unsupported",
            Self::Inconsistent => "Inconsistent",
        })
    }
}
