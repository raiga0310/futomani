//! Diagnoses tests against a Rust function by the cell decomposition its
//! implementation already draws.
//!
//! Parameters may be `bool`, `Option<bool>`, `Option` of an integer,
//! `Option<Option<integer>>`, a finite `Option` of `bool`, `()`, a
//! same-file enum, or `Option` of those (at most three layers),
//! `Result<T, E>` whose payloads are `bool`, an integer, `Option<bool>`,
//! a declared enum, or `()`, an enum declared in the
//! same file (attributes such as `#[derive]` are allowed), an integer
//! type, `&str`, `String`, `char`, `f32`, `f64`, a named-field struct declared in the same file, a
//! tuple of scalars (tuples may nest), a shared reference `&T`, or a
//! fixed-length array `[T; N]` with `N` from 1 to 4 whose elements are
//! `bool`, an integer, or an enum, or a shared slice `&[T]` whose
//! element is `bool` or an integer in that range. `Vec<T>` and
//! `&Vec<T>` are that same sequence: the body is read through the
//! slice projections, and the signature, a suggested call, and the
//! execution harness keep `Vec` / `vec!` or `&Vec` / `&vec!`. A struct, tuple, or
//! array argument expands into one axis per field path (`p.x`, `p.0`,
//! `p[0]`) before the checks run; a shared reference is peeled so the
//! axis is the referent. A slice stays one declared argument. The body
//! is read only through the projections it observes: `len` compared
//! with a non-negative integer literal (including `is_empty`),
//! `is_sorted`, `contains` of a literal, `iter().all` / `iter().any`
//! of a per-element predicate, `contains` of another parameter
//! when that comparison is the whole body, and a literal index
//! `xs[i]` compared with a literal (at most four such indices). The
//! index axis is named `xs[i]` and is live only on length cells that
//! contain `i`. A variable index, a comparison of two slice elements,
//! and any other scan of the slice are extraction limits; the
//! signature is still read. The
//! signature line keeps the declaration. `&str` stays a string axis.
//! `&mut`, a nested reference, and a tuple pattern in a parameter are
//! unsupported, as are an array, a reference, a slice, or a `Vec` in
//! return position, except `&str` and `&'static str`, which are a
//! string return. A tuple of two to four elements may be returned
//! when each element is an integer, `bool`, `char`, or `&str`; it is
//! carried by the same record shape as a struct return, and the
//! report asks which tuple sits on which cell. An element the
//! allowlist rejects drops the whole return, and the reason names
//! that element's position. A same-file named-field struct may be
//! returned whole when every field is `bool`, `Option<bool>`, a
//! declared enum, an integer, or `char`; any other field rejects the
//! whole return, and the reason names that field. Tuple structs and
//! unit structs are unsupported. A generic struct may declare type parameters. Lifetime
//! parameters, const generics, and a lifetime in a where clause are
//! rejected. An integer domain is
//! stated by a precondition guard or left as the type's range, split by
//! the comparisons in the body. Supported integer types are `i8`–`i64`,
//! `isize`, `u8`–`u64`, and `usize`. `usize` has no claimed maximum, so
//! its top interval stays open and a domain comes from a precondition
//! or from literals. `u128` and `i128` are rejected because the
//! successor of a cut at their maximum does not fit in the `i128`
//! carrier. A struct field's integer domain is inferred from those
//! comparisons and the tests. `&str` and `String` are compared only
//! with string literals, on one string axis. Any other observation of
//! a `String` (`len`, `starts_with`, `chars`) is an extraction limit.
//! `f32` and `f64` use that same equality lattice: finite float
//! literals named by `==` or `!=`, plus one "other" region. `-0.0`
//! and `0.0` are one point. NaN and infinities are not points, and
//! ordering, arithmetic, casts, and method calls on a float are
//! extraction limits. `char` is lowered onto the integer axis by code point. Equality is
//! a degenerate interval on that same axis, and an interval that holds
//! no Unicode scalar is dropped. The return type may be `bool`,
//! `Option<bool>`, a declared enum, an integer type, `char`,
//! `String`, `&str` (including `&'static str`), `f32`, `f64`, a same-file named-field struct of those value types, or
//! a tuple of two to four scalars. `String` is a valued return on
//! the same point lattice as a `&str` argument. An `f32` or `f64`
//! return is a finite literal or the float argument of the same
//! width. A record does not
//! add input axes.
//!
//! A type parameter on the target is instantiated from the tests before
//! those checks run: a turbofish, else a type ascription on the
//! argument, else the argument's literal shape. An unsuffixed integer
//! defaults to `i32`, or to `i64` when one of the literals is outside
//! `i32`. Unsigned types are used only when a suffix, ascription, or
//! turbofish names one. The calls must agree. The report keeps the generic declaration
//! and states the concrete signature that was diagnosed. Monomorphization
//! runs before a struct parameter is expanded into field paths, so a
//! generic function may take a non-generic struct or a struct applied
//! to a type argument. Instantiating a type parameter itself as a
//! same-file named-field struct is that same expansion: the concrete
//! argument is flattened into field paths, and a field the allowlist
//! rejects fails the signature with that field's name.
//!
//! The default verdict has five checks. Consistency asks whether the
//! tests contradict each other or leave the precondition domain.
//! Anchored feasibility asks whether those tests contradict a cell whose
//! behavior the decomposition already fixes. For a Boolean return, type
//! determination asks whether every cell is witnessed, and coordinate
//! determination asks whether each cut is pinned by the adjacent cells.
//! For any other return, partition determination asks which shape sits
//! on which cell and whether the cuts are pinned; the value a
//! non-constant shape takes at an untested point is outside that check.
//! A record return asks which record sits on which cell; the value a
//! non-constant field takes at an untested point is outside that check.
//! A tuple return asks which tuple sits on which cell; the value a
//! non-constant element takes at an untested point is outside that check.
//! Conformance evaluates the implementation on the test inputs. Tests
//! are the only source of expected outputs. An unknown check carries a
//! reason tag: `抽出の限界` when a predicate could not be read, or
//! `読めたが未決定` when the decomposition was read but the tests do
//! not settle it.
//!
//! Candidate enumeration stays available behind `--class-sufficiency`.
//! That section is named クラス十分性 and states that it does not change
//! check B. It is not part of the default verdict.
//!
//! Test reading is partial. `assert_eq!` and `assert_ne!` with the call on
//! either side, `assert!` around a call, `use` aliases, and single-assertion
//! helper functions are read as cases — a negative case excludes its value
//! instead of requiring it. A `let` bound to a literal, a literal tuple, or
//! a call of the target, and a `for` loop over a literal table (an array,
//! `vec!`, `.iter()` / `.into_iter()` of those, or a `let` of such a table),
//! are evaluated statically and read as cases. A test that mentions the
//! target in any other shape — including macro-generated tests, `while`
//! loops, and iterator adapters — is reported as skipped, with a reason,
//! rather than failing the run. Tests come from the `--tests` file and from
//! the implementation file's own `#[cfg(test)]` modules, combined.
//!
//! The [frontend] lowers source into [ir] expressions and [contract] test cases.
//! [semantics] evaluates expressions, [anchored] builds the cell decomposition,
//! and [candidate] enumerates the bounded class when that section is requested.
//! [analyzer] builds diagnoses and evidence, and [report] formats them as text or JSON.
//!
//! Execution is a separate, opt-in development trace: [execute] runs the real
//! function in a generated harness on the readable tests' inputs (and, on
//! request, on untested points of a stated domain). It never runs unless
//! explicitly requested, and it is not part of the verdict.

pub mod analyzer;
pub mod anchored;
pub mod candidate;
pub mod contract;
mod depend;
pub mod execute;
pub mod frontend;
pub mod ir;
pub mod report;
pub mod semantics;
mod slice;
