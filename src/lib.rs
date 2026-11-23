//! Diagnoses relationships among Boolean Rust implementations, reference specifications, and tests.
//!
//! The analyzer compares the implementation and specification on every Boolean assignment and
//! checks each test expectation against the specification. It also looks for a candidate that
//! matches the specification and a candidate that passes the tests but disagrees with it.
//! Candidate guarantees are limited to `C_k`, the supported expressions up to `k` nodes at the
//! target arity. A cap can leave candidate checks inconclusive.
//!
//! The [frontend] lowers source into [ir] expressions and [contract] test cases.
//! [semantics] evaluates expressions and [candidate] enumerates the bounded class.
//! [analyzer] builds diagnoses and evidence, and [report] formats them as text or JSON.

pub mod analyzer;
pub mod candidate;
pub mod contract;
pub mod frontend;
pub mod ir;
pub mod report;
pub mod semantics;
