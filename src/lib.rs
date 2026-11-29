//! Diagnoses tests against a Rust function signature and its implementation.
//!
//! Parameters may be `bool`, `Option<bool>`, an enum declared in the
//! same file, or an integer type whose domain is stated by a
//! precondition guard in the function body or inferred from the
//! literals the tests and the body compare against it. The return
//! type may be `bool`, `Option<bool>`, a declared enum, or an
//! integer type; for an integer return, candidates draw their
//! constants from the tests and the body.
//! Consistency asks whether the tests contradict each other or assert behavior outside the
//! function's precondition domain; realisability asks whether a candidate in `C_k` passes the
//! tests. Sufficiency asks whether the passing candidates determine one behavior over the input
//! domain within `C_k`. The conformance check evaluates the implementation on the test inputs.
//! Tests are the only source of expected outputs.
//!
//! Test reading is partial. `assert_eq!` and `assert_ne!` with the call on
//! either side, `assert!` around a call, `use` aliases, and single-assertion
//! helper functions are read as cases — a negative case excludes its value
//! instead of requiring it — while a test that mentions the target in any
//! other shape is reported as skipped, with a reason, rather than failing
//! the run. Tests come from the `--tests` file and from the implementation
//! file's own `#[cfg(test)]` modules, combined.
//!
//! The [frontend] lowers source into [ir] expressions and [contract] test cases.
//! [semantics] evaluates expressions and [candidate] enumerates the bounded class.
//! [analyzer] builds diagnoses and evidence, and [report] formats them as text or JSON.
//!
//! Execution is a separate, opt-in layer: [execute] runs the real function in a
//! generated harness on the readable tests' inputs (and, on request, on untested
//! points of a stated domain) and reports the measured outputs as an additional
//! section. It never runs unless explicitly requested, and it never changes the
//! static checks.

pub mod analyzer;
pub mod candidate;
pub mod contract;
pub mod execute;
pub mod frontend;
pub mod ir;
pub mod report;
pub mod semantics;
