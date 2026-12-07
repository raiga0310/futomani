# futomani

<img src="assets/futomani-icon.svg" width="96" alt="futomani icon: a tortoiseshell plate cracked into cells">

futomani diagnoses tests for a small Rust function from the cell
decomposition its implementation already draws — no specification,
annotations, or test harness required. The implementation's own
predicates cut the input space into cells, and the tests are read as
labeled points in that space. futomani reports which cells no test
witnesses, which cell boundaries the tests leave unpinned, and
whether the tests contradict each other or the implementation, and
it suggests the inputs that would settle the open cells. It never
suggests an expected value: tests are the only statement of intended
behavior, and the human supplies that intent one test at a time.

The supported shapes are deliberately narrow — small functions over
scalars, same-file enums and structs, tuples, slices, and `Vec`,
with bodies and tests in a restricted grammar. [Grammar and
limits](#grammar-and-limits) lists exactly what is read; anything
outside it is rejected or skipped with a reason rather than silently
misread.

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

With no file options, the tool scans the whole Cargo project: the
target function or state type and its tests are resolved across the
project's sources, including unit tests in `#[cfg(test)]` modules
and integration tests under `tests/`. A standard single-package
layout is read directly; anything else (workspaces, custom target
paths) is resolved through `cargo metadata`.
Installed under the name `cargo-futomani`, it runs as a cargo
subcommand:

```sh
cargo futomani analyze --function insert
```

The exit status is 0 whenever a report is produced — even when a
check is **Violated** — and 2 only when the run itself fails
(unreadable input, an unsupported signature, and the like).
For CI, pass `--fail-on violated` so a Violated check exits 1.
`--fail-on unknown` also exits 1 when any check is Unknown.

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

```
Target: eligible
Signature: fn eligible(is_adult: bool, has_consent: bool) -> bool
Decomposition: 4 cells (extraction complete)
Guarantee scope: the implementation's cell decomposition

A1. Test Consistency: Satisfied
  Duplicate test cases ignored: 0

A2. Anchored feasibility: Satisfied

B1. Type determination: Violated
  Unwitnessed cell: is_adult = false, has_consent = false
  Suggested input: eligible(false, false)
  Unwitnessed cell: is_adult = true, has_consent = false
  Suggested input: eligible(true, false)

B2. Coordinate determination: Satisfied

C. Implementation–Test Conformance: Satisfied
```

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

### Method diagnosis for a stateful store (opt-in)

The target can also be a method of a stateful type instead of a free
function: a struct with at most one `HashMap` or `BTreeMap` field, at
least one field, and methods over that state. Keys are integers,
`String`, or `&str`. Values are integers or `String`. Scalar fields
(an integer, `bool`, `char`, or string) may stand alone or sit beside
the map. A field the body does not read is ignored. A field the body
reads becomes a feature: the cells are the cuts that field's
predicates draw, and a scalar guard that does not consult the map
does not multiply the key cells on that side. Map features (whether
a key is present, and `len`) appear only when the type has a map.
Two or more map fields stay outside the vocabulary, and so does a
struct with no fields. When no free function has the target name, the
type is discovered from the implementation file; `--type` is needed
only when several state types in the file have a readable method of
that name.

```sh
cargo run -- analyze \
  --implementation examples/kv/implementation.rs \
  --tests examples/kv/tests.rs \
  --function insert
```

Tests are read as traces from the constructor. A `for _ in 0..N`
loop whose body is only calls on that receiver is unrolled, at most
64 times. A larger `N` is unrolled up to that cap, and the report
says the loop was truncated. A loop that binds a variable, a range
that is not an integer literal `0..N`, a body that is not a straight
line of calls, and any `while` or `loop`, are not read; the trace is
skipped with a reason. Every call to the target method is a sample
carrying the concrete pre-state
its setup built, its arguments, and its asserted return and
post-state observations. Exhaustiveness is judged over the features
the implementation distinguishes — for a key argument, whether the
key is present and, when the stored value can flow into the outcome,
whether it equals the value argument — with one representative trace
per cell, never an enumeration of the state space. Method bodies are
read in a small vocabulary of map operations (`insert`, `get`,
`remove`, `contains_key`, `len`, `is_empty`, `clear`) and branches
over their observations. `--execute` and `--class-sufficiency` do not
apply to method diagnosis.

### Associated functions

An associated function with no receiver, in a non-generic inherent
impl, is diagnosed on the same pipeline as a free function. This
works in file mode and in project mode. Discovery order is a free
function, then a readable state method, then the associated function.
`Self` in the signature and the body is read as the impl's self type
when that type is a struct or enum declared in the same file. A
signature that mentions `Self` while the type is declared elsewhere
is unsupported; a signature that does not mention `Self` is still
diagnosed. Trait impls and generic impl blocks are not read this way.
A method that takes `&self` is a separate target, described below.
A method that takes `&mut self` or `self` by value is not. When
several types define the name, pass `--type` to choose. `--type` also
selects an associated function when the name is not a state method of
that type.

A test call counts when it is a path call whose last segment is the
function name (`Type::name(...)` or `name(...)`). A method call
(`value.name(...)`) does not.

### Methods that take `&self`

An `&self` method on a struct or enum that is not a state type is
diagnosed on the same pipeline as a free function, in file mode and
in project mode. `self` is the leading argument. A struct expands
into its fields, so `self.x` is the field axis `self.x`. An enum is
a variant axis, so `match self` is read like a match on any other
argument. Discovery order is a free function, then a readable state
method, then an associated function, then the `&self` method. When
several types define the name, pass `--type` to choose.

A test call counts when it is `receiver.name(...)` and the receiver
is a struct literal, a call of an associated function whose body is
that struct literal, or an enum variant. Several calls on one
receiver are separate samples, because `&self` does not change it.
Assigning a new value to the receiver variable starts a new sample.
A receiver this reader cannot rebuild, such as another function's
return, is reported as a skipped test. A condition that mentions the
call but is not the call itself, such as `r.contains(0) && r.contains(1)`,
is an unsupported assertion. `&mut self` and `self` taken by value
stay outside this diagnosis, and the unavailable reason names that
boundary. A struct with a `HashMap` or `BTreeMap` field stays on the
state route. A comparison between two parameters, including a field
of `self` and another argument, is still an extraction limit: the
comparison vocabulary only relates an integer parameter to an integer
literal.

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
  equality comparisons. An unstated top stays open in the label
  (`age < 18`, `n >= 100`); a stated precondition closes it. `usize` and
  `isize` are the 64-bit ranges `0..=u64::MAX` and `i64::MIN..=i64::MAX`.
  A domain with no cut names both ends, including that maximum.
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
parameters, a loop, or an unsupported statement is **Unknown** with the tag
`抽出の限界`. A free-function call is inlined one level when the helper is
defined in the same file, or in the same crate in project mode, is not
recursive, and its body is one expression or at most eight statements
without a loop or a method call. A call that is not inlined stays that
extraction limit. The reason names recursion, the statement count, or a
call left inside the expanded helper when that is why.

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

✓ supported · **Limited** = read only in the noted shapes · ✗ not supported.

### Parameters

| Type | Support | Notes |
| --- | --- | --- |
| `bool` | ✓ | |
| Integers `i8`–`i64`, `isize`, `u8`–`u64`, `usize` | ✓ | Domain from a precondition guard or the type's range, cut by the body's comparisons. `usize` and `isize` use 64-bit ranges. `u128` and `i128` are ✗ |
| `f32`, `f64` | Limited | Equality only: points are the finite literals the body names with `==` or `!=`, plus one "other" region. Ordering, arithmetic, casts, and method calls are extraction limits |
| `char` | ✓ | Lowered onto the integer axis by code point |
| `&str`, `String` | Limited | Compared only with string literals. Any other observation (`len`, `starts_with`, `chars`, …) is an extraction limit |
| `Option<bool>`, `Option<integer>` | ✓ | |
| `Option` of an enum, `()`, or `bool` | ✓ | Finite payloads; nesting up to three layers |
| `Result<T, E>` | ✓ | Payloads are `bool`, an integer, `Option<bool>`, a declared enum, or `()` |
| Enum declared in the same file | ✓ | One to 64 variants. A unit variant may carry an integer-literal discriminant; the value is not an axis. A tuple variant has one to four fields. A field is an integer, `bool`, `char`, `&str`, `String`, a declared enum or struct one level down, or `Box` of one of those. `Box` is transparent and is not stored. A field is an axis only inside that variant, and only when the body reads it. A declared enum payload is that enum's variant axis under the outer variant. A declared struct payload is one axis per field the body reads. A string field uses the string lattice: the body's comparison literals, plus one other cell. Comparing two fields of the same variant splits equal from not equal. A payload that names a type already being lowered is rejected with a reason that names the recursive type. Struct variants, `f64`, five or more fields, module paths, type aliases, declared payloads nested more than one level, non-literal discriminants, and generics are ✗ |
| Named-field struct declared in the same file | ✓ | Expands to one axis per field path. Tuple structs and unit structs are ✗ |
| Tuple of scalars | ✓ | Tuples may nest |
| `&T` | ✓ | Peeled to the referent. `&mut` and nested references are ✗ |
| `[T; N]` | ✓ | `N` from 1 to 4; elements are `bool`, an integer, or an enum |
| `&[T]`, `Vec<T>`, `&Vec<T>` | Limited | Only the projections the body reads become axes: `len` (and `is_empty`) against a literal, `is_sorted`, `contains` of a literal, `iter().all` / `iter().any` of a per-element predicate, and a literal index against a literal (at most four indices). Any other scan is an extraction limit |
| Type parameter | ✓ | Instantiated from the tests (see below). Lifetime parameters and const generics are ✗ |

### Returns

| Type | Support | Notes |
| --- | --- | --- |
| `bool`, `Option<bool>`, a declared enum, an integer, `char` | ✓ | |
| `String`, `&str` (including `&'static str`) | ✓ | A point lattice, as for string parameters |
| `f32`, `f64` | Limited | A finite literal, or the float argument of the same width |
| Named-field struct | ✓ | Every field one of the value types above |
| Tuple of two to four scalars | ✓ | Elements are an integer, `bool`, `char`, or `&str` |
| `Vec` of integers or `bool` | Limited | The body must build it as a `vec!` literal, a parameter of the same type, or an `if` / `match` of those; loop and iterator bodies stay unread. Elements stay an integer or `bool` when the `Vec` is an `Option` or `Result` payload |
| `Option<T>` | ✓ | `T` is `bool`, an integer, `char`, a declared enum, `&str`, `String`, a `Vec` of an integer or `bool`, or an `Option` or `Result` of those. A field of a returned struct stays `Option<bool>` |
| `Result<T, E>` | ✓ | `T` and `E` are the same set as an `Option` payload. `Ok` and `Err` are read in the body and as expected values |
| A slice, an array, or another reference | ✗ | |

### Bodies and tests

| Shape | Support | Notes |
| --- | --- | --- |
| Boolean body: literals, parameters, `!`, `&&`, `\|\|`, comparisons, equality, remainder predicates, `if` / `else`, `match` | ✓ | |
| Valued body: a literal, a parameter, arithmetic (`+`, `-`, `*`, `/`, `%`, unary `-`), `Some` / `None` / `Ok` / `Err`, an `if` chain, or `match` | ✓ | |
| Sequential plain `let` bindings before the tail expression (or a final `return`) | ✓ | Read by substitution, up to 256 nodes. `let mut`, destructuring, reassignment, and loops are ✗ |
| One-level inlining of a small pure free function | ✓ | Same file, or same crate in project mode. The helper is not recursive and its body is one expression or at most eight statements, with no loop or method call. A nested call stays an extraction limit |
| Pure scalar method calls on an integer parameter: `abs`, `min`, `max`, `clamp`, `signum`, `pow` (literal exponent ≤ 4), `is_multiple_of`, `is_positive`, `is_negative`, and `Option` / `Result` tag tests (`is_some`, `is_none`, `is_ok`, `is_err`) | Limited | Lowered onto the shapes above, so they work as a whole body, in comparisons, and in equality. Arguments are literals; a method on two parameters, or any other method call, is ✗ |
| `assert_eq!` / `assert_ne!` with the call on either side, `assert!` around a call | ✓ | Trailing message arguments allowed; a negative case excludes its value instead of requiring it |
| Test `let` bindings and `for` loops over literal tables | ✓ | Evaluated statically and read as cases |
| Single-assertion helper functions, `use ... as ...` aliases | ✓ | A helper is inlined once at its call sites |
| `#[cfg(test)]` modules in the implementation file | ✓ | Combined with the `--tests` file |
| Macro-generated tests, `while` loops, iterator adapters | Skipped | Reported as skipped with a reason, never as a failure |


The frontend accepts a plain function, an associated function with no
receiver in a non-generic inherent impl, or an `&self` method on a
same-file struct or enum that is not a state type, with zero to four
named parameters besides the receiver. `self` is lowered as an owned
leading parameter of that type. A function with no parameters is a
one-point domain. `Self` in an associated function or an `&self`
method is read as the self type before the signature and the body are
lowered. A struct parameter expands into one analysis axis per
field path (`p.x`, and `p.inner.x` when a field is itself a struct);
those axes may number more than four — the declared argument count
is what the zero-to-four limit counts — and the signature line stays
the declaration. A field may be any parameter type in the table,
including another struct. An integer field's domain is inferred
from the body's comparisons and the tests. A generic struct may
declare type parameters; those arguments are substituted before its
fields expand. A generic function may mix a struct with a type
parameter. A type parameter instantiated as a same-file named-field
struct expands into field paths after monomorphization, and a field
that cannot be expanded rejects the signature by that field's name.
An enum or struct declaration may carry attributes and a visibility.
A declaration is lowered only when the diagnosis references it: the
signature, a variant path, a struct literal, or a type path in the
body, a type name in a test literal, or a field type of a struct that
is itself being lowered. An unreferenced declaration is ignored. A
referenced declaration that cannot be lowered fails with that
declaration's own reason. Two declarations of one name are reported
only when that name is referenced.

A type parameter is instantiated from the tests before the checks run.
A turbofish takes priority over a type ascription on the argument, which
takes priority over the argument's literal shape. An unsuffixed integer
is `i32`, or `i64` when any unsuffixed literal for that parameter is
outside `i32`. Unsigned types are used only when a suffix, ascription,
or turbofish names one. `u128` and `i128` are not accepted: the
successor of a cut at their maximum does not fit in the `i128` carrier.
`usize` and `isize` are accepted and modeled as 64-bit ranges (`0..=u64::MAX` and `i64::MIN..=i64::MAX`). The calls must agree on a single instantiation.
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
bindings, reassignment, loops, and other statements stay unsupported. A call
of a small pure free function in the same file, or the same crate in project
mode, is inlined one level before that reading. A call that is not inlined
stays unsupported.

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

## License

MIT — see [LICENSE](LICENSE).
