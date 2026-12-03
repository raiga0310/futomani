# futomani

<img src="assets/futomani-icon.svg" width="96" alt="futomani icon: a tortoiseshell plate cracked into cells">

futomani diagnoses tests for a small Rust function from the cell
decomposition its implementation already draws. Parameters may be `bool`,
`Option<bool>`, `Option` of an integer, `Option<Option<integer>>`, a
finite `Option` of `bool`, `()`, a same-file enum, or `Option` of those
(at most three layers), `Result<T, E>` whose payloads are
`bool`, an integer, `Option<bool>`, a declared enum, or `()`, an enum
declared in the same file, an integer type,
`&str`, `String`, `char`, `f32`, `f64`, a named-field struct declared in the same file, a tuple of
those scalars, a shared reference `&T`, a fixed-length array
`[T; N]` of `bool`, an integer, or an enum (`N` from 1 to 4), or a
shared slice `&[T]` of `bool` or an integer. `Vec<T>` and `&Vec<T>`
use those same projections; a suggestion is spelled `vec!` or `&vec!`,
and the signature line keeps the declaration. A struct, tuple, or
array argument is expanded into one axis per field path (`p.x`,
`p.0`, `p[0]`); a shared reference is peeled, and `&str` stays a
string axis. A slice stays one declared argument. Only the
projections the body observes become axes: length (`len` against a
literal, and `is_empty`), `is_sorted`, `contains` of a literal,
`iter().all` / `iter().any` of a per-element predicate,
`contains` of another parameter when that comparison is the whole
body, and a literal index compared with a literal (`xs[0] > 0`, at
most four indices). The index axis is named `xs[0]` and lives only
on length cells that contain that index. A variable index, a
comparison of two slice elements, `windows`, `first`, `last`,
`filter`, `map`, and any other scan of the slice are extraction
limits. The signature line
keeps the declaration. `&str` and `String` are compared only with
string literals, on one string axis. Any other observation of a
`String` is an extraction limit. `f32` and `f64` use that same
equality lattice: a finite float literal compared with `==` or `!=`
names a point, and every other finite value shares one "other"
region. `-0.0` and `0.0` are one point. NaN and infinities are not
points. Ordering, arithmetic, casts, and method calls on a float are
extraction limits. `char` is lowered onto the integer
axis by code point; equality is a degenerate interval, and an interval
with no Unicode scalar is dropped. The return type may be `bool`,
`Option<bool>`, an enum declared in the same file, an integer
type, `char`, `String`, `&str` (including `&'static str`), `f32`,
`f64`, a same-file named-field struct whose fields are
those value types, or a tuple of two to four scalars (an integer,
`bool`, `char`, or `&str`). An `f32` or `f64` return is a finite
literal or the argument of that same width. A record does not add input axes. A slice, a
`Vec`, an array, or a reference other than `&str` is not a return type. The absence of a
specification is intentional. Tests are the only statement of intended
behavior. The implementation supplies the predicates that cut the input
space into cells, and the tool asks what those tests fix about that
decomposition.

Refinements and coarsenings of the decomposition are outside the family.
There is no separate specification to establish whether the behavior matches
the author's intent. The human supplies that intent one test at a time.

## The checks

| Check | Question | Evidence |
| --- | --- | --- |
| A1. Test Consistency | Do the tests contradict each other, or assert behavior outside the precondition domain? | Conflicting expectations for the same input make the suite **Inconsistent**. Identical cases count once. A test outside the domain is a violation and is excluded from the later checks. |
| A2. Anchored feasibility | Do the tests contradict a cell whose behavior the decomposition already fixes? | Boolean cells, and valued cells whose leaf is a constant, must agree on one value. A conflict is **Violated** and names the cell. The cause may be the tests or an intent finer than this decomposition. |
| B1. Type determination | For a Boolean return, do the tests witness every cell? | An unwitnessed cell, or another labeling of the cells that still passes every test, is **Violated**. Suggestions are inputs only. |
| B2. Coordinate determination | For a Boolean return, is each cut pinned by the tests in the two adjacent cells? | Undetermined points in the open interval between those tests are **Violated**. The report counts them and suggests a few inputs nearest the boundary. |
| Partition determination | For any other return, which shape sits on which cell, and are the cuts pinned? | The same questions as B1 and B2, with their own verdict. The value a non-constant shape takes at an untested point is outside this check, even when the verdict is **Satisfied**. |
| C. Implementation–Test Conformance | Does the implementation pass its own tests? | **Satisfied** if every in-domain case passes. A **Violated** report shows the first failure in file order. A body the evaluator cannot run makes only this check **Unsupported**. |

B1 and B2 are printed for a Boolean return. Partition determination is
printed instead for any other return. They do not share a verdict. A
struct return asks which record sits on which cell, and a tuple return
asks which tuple sits on which cell. A `String` return uses the same
sentence as any other valued return.

**Unknown** is a third verdict. It carries a reason tag, in the text and in
JSON (`reason_tag`): `抽出の限界` (`extraction_limit`) when a predicate
could not be read, and `読めたが未決定` (`undetermined`) when the
decomposition was read but the tests do not settle the check. A check that
was skipped because an earlier check failed is **Unknown**, not
**Satisfied**. The summary lists every check that reached a verdict under
Verified, and every Unknown or Unsupported check under Not verified.

A signature the frontend cannot lower, or a source that does not parse,
produces an **Unsupported** report for the run. Individual tests the
frontend cannot read are reported as skipped, with a reason; the checks run
on the readable ones. A suite that mentions the target but yields no
readable test stays **Unknown** on A2 and B, rather than taking the verdict
a genuinely empty suite would earn. A genuinely empty suite leaves every
cell unwitnessed, so B1 (or partition determination) is **Violated**.

## Usage

```sh
cargo run -- analyze \
  --implementation examples/eligible/implementation.rs \
  --tests examples/eligible/tests.rs \
  --function eligible
```

The implementation is `is_adult`, so the four Boolean pairs are the cells.
The tests witness `(true, true)` and `(false, true)`. The other two cells
are unwitnessed, so type determination is **Violated** and the report
suggests `eligible(false, false)` and `eligible(true, false)`. It does not
suggest an expected value. Coordinate determination is **Satisfied**: a
Boolean axis has no cut to slide. Conformance is **Satisfied**.

```sh
cargo run -- analyze \
  --implementation examples/xor/implementation.rs \
  --tests examples/xor/tests.rs \
  --function xor --max-nodes 5
```

The four XOR tests witness every cell and match the implementation, so the
anchored checks are **Satisfied**. `--max-nodes` does not change that
verdict.

```sh
cargo run -- analyze \
  --implementation examples/option/implementation.rs \
  --tests examples/option/tests.rs \
  --function is_ready
```

`is_ready` takes `Option<bool>`. Its three tests witness every variant, so
type determination is **Satisfied**.

```sh
cargo run -- analyze \
  --implementation examples/enum/implementation.rs \
  --tests examples/enum/tests.rs \
  --function is_red
```

`is_red` takes a `Color` enum declared in the implementation file. Its
three tests witness every variant, so type determination is **Satisfied**.

```sh
cargo run -- analyze \
  --implementation examples/bounded/implementation.rs \
  --tests examples/bounded/tests.rs \
  --function is_zero
```

`is_zero` takes an `i32` whose domain is the precondition
`assert!((0..=3).contains(&n))`. The body `n == 0` splits that domain into
`{0}` and `1..=3`. The four tests witness both cells and pin the cut, so
type and coordinate determination are **Satisfied**. A test naming a value
outside the domain is a consistency violation, and the remaining checks
proceed on the in-domain tests.

### Class sufficiency (opt-in)

`--class-sufficiency` adds a separate section, クラス十分性. The heading
states that the section does not change check B (`B の合否は変えない`).
The section repeats the older question: whether some expression of at most
`--max-nodes` nodes (default 7) realises the tests, and whether every such
expression agrees on the sampled input rows. `--max-candidates` (default
100,000) caps that enumeration only. Truncation is reported in the section
and does not mark the default verdict as truncated.

```sh
cargo run -- analyze \
  --implementation examples/xor/implementation.rs \
  --tests examples/xor/tests.rs \
  --function xor --max-nodes 5 --class-sufficiency
```

At five nodes no candidate realises XOR, so the section's realisability is
**Violated** and its sufficiency is **Unknown**. The anchored checks above
it stay **Satisfied**.

### Development trace (opt-in)

`--execute` runs the real function in a generated harness and appends a
development trace (開発用トレース). The trace is not part of the verdict:
it is omitted from Verified and Not verified, and it does not change the
checks. Nothing is executed unless the flag is given.

```sh
cargo run -- analyze \
  --implementation examples/eligible/implementation.rs \
  --tests examples/eligible/tests.rs \
  --function eligible --execute
```

By default the harness includes the implementation file, which suits
implementations that compile on their own. With `--manifest-path <path to
the target crate's Cargo.toml>`, the harness instead depends on that crate
by path and calls the public function, inheriting the crate's toolchain,
edition and features through cargo; the target crate is never modified.
Each point runs in its own process under `--execute-timeout-ms` (default
5000): a panic or a timeout is recorded as a failure row for that point,
never as a crash of the tool. `--execute-sample-stated` additionally runs
untested points of stated domains and reports their outputs as concrete
samples. Inferred domains are not sampled.

## Output

`--format text` is the default. `--format json` emits the checks with their
statuses, reasons, reason tags, and evidence, plus the decomposition and
the target metadata. Text output supports `--color auto|always|never`. In
`auto` mode, ANSI styling is used for terminals when `NO_COLOR` is absent.
`always` forces styling for text, and JSON is always plain.

When a fixed cell model was built, `decomposition` also carries `axes` and
`cells`. An axis names its parameter and the segment labels the text joins
into a cell description. A cell gives those segment indices, whether a test
witnesses it, the behavior notation (`true`, `false`, or the valued shape;
`null` when the shape is not determined), and the call from that cell's
`Suggested input:` line (`null` when that cell has no suggestion).
Coordinate determination adds `undetermined` to its evidence: for each
parameter, the inclusive ranges named in the boundary lines, with `null` at
an open end. Both are omitted when that model or that check was not
produced. The text report is unchanged.

## What the decomposition contains

Each parameter is an axis, and a cell is one choice from every axis.

- `bool`, `Option<bool>`, and an enum contribute one cell per value, even
  when the body never mentions the parameter.
- An integer axis is split at the flip points of the body's ordering and
  equality comparisons. Open ends of the type range stay open (`age < 18`);
  a stated precondition closes them. `usize` has no claimed maximum, so
  its top interval stays open (`n >= 100`) and the report never states a
  maximum for the type.
- A remainder predicate (`%` or `rem_euclid`) groups residues by the
  pattern of remainders. The period is the least common multiple of the
  moduli. Ordering and remainder on the same parameter keep a cell only
  when some integer in the interval has that residue.
- `&str` contributes one point cell per string the body compares against,
  plus an "other" cell. Only equality with a literal is read.
- `Option` of an integer, and `Result`, are a dependent sum. The tag
  is one axis (`age = None`, `age = Some(_)`, `r = Ok(_)`, `r = Err(())`
  when the error is `()`, otherwise `r = Err(_)`). A payload comparison
  adds an axis only inside the tag the body reads, and the cell text
  joins the two (`age = Some(_), age < 18`). A tag-only read
  (`is_some`, `is_ok`, a pattern that ignores the payload) does not
  add a payload axis. An unused parameter stays one cell. `Option<bool>`
  stays the three-point axis it already had.
- A literal slice index compared with a literal is an axis named
  `xs[0]`, present only on the length cells that contain that index,
  always together with a length axis. At most four literal indices
  are read. Lengths shorter than an unguarded index are outside the
  function domain and are excluded from the decomposition; a test in
  that region is skipped because the slice is too short for the index.

When an axis is live only inside another axis's guard, the 4096-cell cap
counts inhabited cells. A product above that cap, or a remainder period
above 1,000,000, is
**Unknown** with the tag `読めたが未決定`. The report does not substitute
a coarser decomposition. A body that branches on a comparison between two
parameters, a call, a loop, or an unsupported statement is **Unknown** with
the tag `抽出の限界`.

A `match` is read when the scrutinee is a parameter, the remainder of a
parameter (`%` or `rem_euclid`), or a tuple of those. A literal pattern is
an equality predicate, a range pattern (`13..=19`, `13..20`, `..=19`,
`13..`) is an ordering predicate, and a wildcard or a binding is the
remaining side. Each element of a tuple pattern is its own predicate. A
guard is an ordinary predicate; a binding of the parameter itself is read
as that parameter. The first arm whose predicate holds supplies the cell's
leaf, the same way an `if` / `else` chain does. A `bool`, `Option<bool>`,
or enum parameter may be matched by its values, on the finite axis that
parameter already has. An `Option` of an integer or a `Result` is matched
as a tag, and a payload binding is a predicate only inside that tag.
A pattern, guard, or scrutinee that cannot be read,
or a match that does not cover the scrutinee, is the same extraction
limit: A2 and B stay **Unknown**, and the tool does not invent a coarser
split. An integer or remainder match is covered when some arm is a
wildcard or a binding. A finite parameter is also covered when its arms
name every value.

## Grammar and limits

The frontend accepts a plain function with one to four named parameters of
type `bool`, `Option<bool>`, `Option` of an integer, `Result<T, E>` with
payloads `bool`, an integer, `Option<bool>`, a declared enum, or `()`,
an enum declared in the implementation file,
an integer type (`i8`–`i64`, `isize`, `u8`–`u64`, `usize`), `&str`, or a named-field
struct declared in the same file. A struct parameter expands into one
analysis axis per field path (`p.x`, and `w.inner.x` when a field is
itself a struct). Those axes may number more than four; the declared
argument count is what the one-to-four limit counts. The signature line
stays the declaration. A field may be any parameter type above, including
another struct. An integer field's domain is inferred from the body's
comparisons and the tests. Tuple structs and unit structs are unsupported.
A generic struct may declare type parameters; those arguments are
substituted before its fields expand. Lifetime parameters, const
generics, and a lifetime in a where clause are rejected. A generic
function may mix a struct with a type parameter. A type parameter
instantiated as a same-file named-field struct expands into field
paths after monomorphization, and a field that cannot be expanded
rejects the signature by that field's name. An enum or struct
declaration may carry attributes and a visibility. An enum may not
have generics, discriminants, or a payload, and it has one to eight
unit variants. A return may be `bool`, `Option<bool>`, a declared enum,
an integer, `char`, `String`, a same-file named-field struct of those
value types, or a tuple of two to four scalars (an integer, `bool`,
`char`, or `&str`). `&str` is not a return type.

A type parameter is instantiated from the tests before the checks run.
A turbofish takes priority over a type ascription on the argument, which
takes priority over the argument's literal shape. An unsuffixed integer
is `i32`, or `i64` when any unsuffixed literal for that parameter is
outside `i32`. Unsigned types are used only when a suffix, ascription,
or turbofish names one. `u128` and `i128` are not accepted: the
successor of a cut at their maximum does not fit in the `i128` carrier.
`usize` is accepted, and its upper bound is not claimed. The calls must agree on a single instantiation.
The report shows the generic declaration and the concrete signature that
was diagnosed. Lifetime parameters, const generics, and a `where` clause
that mentions a lifetime stay unsupported.

An integer parameter's domain is read from the `assert!` and
`debug_assert!` statements at the head of the body. Their conditions may
bound parameters with comparisons and range containment joined by `&&`.
The domain is the set of inputs satisfying the precondition, intersected
with each type's range. A guard whose shape the frontend cannot read makes
the run **Unsupported**.

A Boolean body may use literals, parameters, `!`, `&&`, `||`, parentheses,
ordering comparisons, equality, remainder predicates, `if` / `else`, and
`match` as described above. A non-Boolean body is a literal, a parameter,
an arithmetic expression (`+`, `-`, `*`, `/`, `%`, unary `-`), an `if` /
`else if` / `else` chain over those, or the same `match`. Either kind of body
may also use sequential plain-name `let` bindings whose right-hand sides use
the same expression grammar; the bindings are substituted into the final
expression. A terminal `return` expression is accepted in that position.
Conformance evaluates arithmetic at the test points. Mutable or destructuring
bindings, reassignment, loops, calls, and other statements stay unsupported.

Tests use literal inputs (`true`, `false`, `None`, `Some(bool)`,
`Enum::Variant`, integer literals, string literals) and literal expected
values. The reader accepts `assert_eq!` and `assert_ne!` with the target
call on either side, `assert!` around a (possibly negated) call, and
trailing message arguments. A negative case excludes its value instead of
requiring it. Calls through a `use ... as ...` alias count as calls to the
target, and a helper function whose body is a single such assertion is
inlined once at its call sites.

Inside one test function the reader keeps a `let` environment. A binding
to a literal, to a literal tuple (`let (n, expected) = (27, true)`), or to
a call of the target whose arguments themselves resolve, may appear in a
later assertion. A call argument may be the negation of a bound integer
(`-n`). A `for` loop is expanded one row at a time when its iterable is an
array literal, a `vec!` literal, either of those followed by `.iter()` or
`.into_iter()`, or a `let` binding of such a table. The loop variable may
be a single name or a tuple pattern, optionally behind `&`. A row that is
not a literal is skipped with a reason; the other rows are still read.

Tests are read from the `--tests` file and from `#[cfg(test)]` modules in
the implementation file, combined. A test that mentions the target in any
other shape is skipped with its reason. Macro-generated tests
(`macro_rules!`, `rstest`, and similar), `while` loops, iterator adapters
such as `map` and `filter`, and names defined outside the test function
stay skipped.

The class-sufficiency section, when requested, still enumerates `C_k`:
expressions of at most `k` nodes over the named parameters, Boolean
literals, `!`, `&&`, and `||`, plus `param == literal` for a non-Boolean
parameter. Its guarantees are relative to that class and to the sampled
rows, not to the cells. An "Inferred domains" line in the header names
those sampled rows. The anchored cells cover the intervals between the
body's own cuts, over the type range or the stated precondition.
