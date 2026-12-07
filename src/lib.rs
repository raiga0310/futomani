//! Diagnoses tests against a Rust function by the cell decomposition its
//! implementation already draws.
//!
//! The implementation's own predicates split its input domain into
//! cells. futomani reads the tests as labeled points in that domain and
//! reports five checks: whether the tests contradict each other
//! (consistency), whether they contradict a cell whose behavior the
//! decomposition already fixes (anchored feasibility), whether every
//! cell is witnessed and every cut pinned (determination, split by
//! return kind), and whether the implementation passes its own tests
//! (conformance). A check the tool cannot settle is reported as
//! unknown with a reason tag instead of a guess.
//!
//! No specification, annotations, or test harness are needed: the
//! input is the implementation source and the test source. The
//! supported signature and body shapes are deliberately narrow —
//! mostly small functions over scalars, enums and structs declared in
//! the same file (or elsewhere in the crate, in project mode), tuples,
//! slices, and `Vec` — and anything outside
//! them is rejected or skipped with a reason rather than silently
//! misread. The README lists the exact supported shapes.
//!
//! The [frontend] lowers source into [ir] expressions and [contract]
//! test cases. [semantics] evaluates expressions, [anchored] builds
//! the cell decomposition, and [candidate] enumerates the bounded
//! class behind `--class-sufficiency`. [analyzer] builds diagnoses
//! and evidence, and [report] formats them as text or JSON.
//!
//! Execution is a separate, opt-in development trace: [execute] runs
//! the real function in a generated harness on the readable tests'
//! inputs. It never runs unless explicitly requested, and it is not
//! part of the verdict.

pub mod analyzer;
pub mod anchored;
pub mod candidate;
pub mod contract;
mod dbm;
mod depend;
pub mod execute;
pub mod frontend;
mod inline;
pub mod ir;
mod modules;
pub mod project;
pub mod report;
pub mod semantics;
mod slice;
pub mod state;
