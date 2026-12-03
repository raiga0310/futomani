//! Concrete test constraints, and outcomes shared by the diagnostic checks.

use serde::Serialize;

use std::fmt;

use crate::ir::Value;

/// Concrete test constraints in source order.
pub type TestSuite = Vec<TestCase>;

/// One required output at a particular input assignment.
///
/// A case is positive by default: the implementation must produce
/// [`TestCase::expected`]. A negative case, read from `assert_ne!`,
/// requires the opposite: the implementation must not produce it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TestCase {
    /// Argument values in target signature order.
    pub inputs: Vec<Value>,
    /// Result the test requires (or excludes, when negative) at
    /// this assignment.
    pub expected: Value,
    /// Whether this case excludes its expected value instead of
    /// requiring it. Omitted from JSON when false, so positive
    /// cases serialize exactly as before.
    #[serde(skip_serializing_if = "is_false")]
    pub negative: bool,
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde's skip_serializing_if passes the field by reference"
)]
pub(crate) fn is_false(value: &bool) -> bool {
    !*value
}

/// Why a test that mentions the target could not be read as a case.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SkippedReason {
    /// The test is produced by a macro (`macro_rules!`, an item-level
    /// invocation, or an attribute framework such as `rstest`), so
    /// its assertions never appear as plain statements.
    MacroGenerated,
    /// The assertion calls the target, but an argument or the
    /// expected value is not a literal the reader can resolve: an
    /// unknown name, a non-literal table row, a computed
    /// expression, or a `while` / adapter loop. Literal `let`
    /// bindings and literal `for` tables are resolved before this
    /// reason applies.
    NonLiteralArguments,
    /// The target is involved in a shape the reader does not model:
    /// a nested call, a call with the wrong number of arguments, an
    /// assertion macro other than the supported ones, or a helper
    /// whose body is not a single assertion.
    UnsupportedAssertion,
    /// The test is marked `#[should_panic]`: it asserts a panic,
    /// not an output value.
    ShouldPanic,
    /// The test is property-style (it takes parameters, as with
    /// `quickcheck`), so it names a family of inputs, not one case.
    PropertyTest,
    /// The assertion's arguments could not be parsed as expressions.
    Unparseable,
    /// A struct literal uses `..` update syntax. The base value is
    /// not applied; the case is skipped and the other cases are read.
    StructUpdate,
    /// The slice is shorter than an index the body reads with no
    /// length guard, so the input is outside the function's domain.
    SliceTooShort,
    /// The argument or expected value is NaN or another non-finite
    /// float. Those values are not points on the equality lattice.
    NotAFloatPoint,
}

impl SkippedReason {
    /// Short human-readable label used in report summaries.
    #[must_use]
    pub fn label(self) -> &'static str {
        match self {
            Self::MacroGenerated => "macro-generated",
            Self::NonLiteralArguments => "non-literal arguments",
            Self::UnsupportedAssertion => "unsupported assertion form",
            Self::ShouldPanic => "expected panic",
            Self::PropertyTest => "property-style test",
            Self::Unparseable => "unparseable assertion",
            Self::StructUpdate => "struct update syntax",
            Self::SliceTooShort => "slice too short for the index",
            Self::NotAFloatPoint => "not a finite float point",
        }
    }
}

/// A test that mentions the target but could not be read as a case.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SkippedTest {
    /// Why the test was skipped.
    pub reason: SkippedReason,
    /// Name of the enclosing `#[test]` function, when the skipped
    /// item came from one. Omitted from JSON when absent.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test: Option<String>,
}

/// The outcome of reading one tests source: the cases that could be
/// read, and the tests mentioning the target that could not. Reading
/// is partial by design (redesign D25a): a source that mixes readable
/// and unreadable tests yields both lists instead of failing.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct ParsedTests {
    /// Cases read from the source, in source order.
    pub cases: TestSuite,
    /// Tests mentioning the target that could not be read, in
    /// source order.
    pub skipped: Vec<SkippedTest>,
}

/// Counts skipped tests by reason, in a fixed order, as a compact
/// summary such as `2 macro-generated, 1 non-literal arguments`.
#[must_use]
pub fn summarize_skipped(skipped: &[SkippedTest]) -> String {
    const ORDER: [SkippedReason; 9] = [
        SkippedReason::MacroGenerated,
        SkippedReason::NonLiteralArguments,
        SkippedReason::UnsupportedAssertion,
        SkippedReason::ShouldPanic,
        SkippedReason::PropertyTest,
        SkippedReason::Unparseable,
        SkippedReason::StructUpdate,
        SkippedReason::SliceTooShort,
        SkippedReason::NotAFloatPoint,
    ];
    ORDER
        .into_iter()
        .filter_map(|reason| {
            let count = skipped.iter().filter(|skip| skip.reason == reason).count();
            (count > 0).then(|| format!("{count} {}", reason.label()))
        })
        .collect::<Vec<_>>()
        .join(", ")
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
