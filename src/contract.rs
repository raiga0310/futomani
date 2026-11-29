//! Concrete test constraints, and outcomes shared by the diagnostic checks.

use serde::Serialize;

use std::fmt;

use crate::ir::Value;

/// Concrete test constraints in source order.
pub type TestSuite = Vec<TestCase>;

/// One required output at a particular input assignment.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TestCase {
    /// Argument values in target signature order.
    pub inputs: Vec<Value>,
    /// Result the test requires at this assignment.
    pub expected: Value,
}

/// Outcome of evaluating one diagnostic condition.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum DiagnosticStatus {
    /// The condition holds within the scope of the check.
    Satisfied,
    /// The condition fails within the scope of the check.
    Violated,
    /// Available evidence does not settle the condition.
    Unknown,
    /// The input or relationship required by the check is outside the analysis scope.
    Unsupported,
    /// Tests require different outputs for the same input.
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
