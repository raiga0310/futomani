# Changelog

All notable changes to futomani are recorded here. Dates are commit dates.
Versions before the rename were released as `contract-lens`; the crate,
the CLI, and the repository are now `futomani`.

## 0.61.0 — 2026-12-11

- A struct with a `HashMap` or `BTreeMap` field is no longer hidden
  from method discovery. The skip assumed the state route keeps
  such types, but when the state route declined one (a `Vec` field,
  no constructor, an unreadable body), its methods vanished from
  every route and the report claimed the project has no such
  function. Route order already gives the state route first claim,
  so an `&self` method on a declined map-state type is now a
  method-route candidate, and an `&mut self` or by-value method
  reaches the honest receiver-boundary reason.

## 0.60.1 — 2026-12-07

- Fixed a project-mode regression from 0.60.0: a name defined on
  several types was refused as ambiguous even when only one of the
  candidates could be lowered. Candidate types (associated
  functions and `&self` methods, in file mode and project mode) are
  now narrowed to those that lower against the tests first; the
  ambiguity error remains when more than one candidate lowers, and
  still names every candidate when none does.

## 0.60.0 — 2026-12-07

- Methods in generic and lifetime-parameterized impl blocks are
  discovered as targets. Before lowering, the impl's type is
  specialized from the tests: type parameters take the concrete
  types the tests use, and a parameter the tests do not determine
  is refused with the same reason a free function gets. Trait
  bounds are not evaluated. Lifetimes that only borrow are erased.
  Const parameters, lifetime bounds, and where clauses that mention
  lifetimes are refused with their own reasons.
- The state route specializes a generic state type the same way
  before reading it, so a `Store<K>` whose tests pin `K` is a state
  type. `parse_state_implementation` now takes the tests source for
  this. A test binding with a type ascription
  (`let s: Store<i64> = Store::new()`) is read as a constructor
  binding.
- Discovery reversing a Phase 36 pin is deliberate: a generic impl
  is now a target, and only fails later, with a reason that names
  the method's own shape, when its parameters stay undetermined.

## 0.59.0 — 2026-12-07

- A state method whose return is a shape of scalar fields and arguments
  is judged by that shape. The shape is the field itself, the field
  plus or minus a literal, the field plus an argument, or other
  arithmetic in the anchor value vocabulary. Samples in one cell may
  return different numbers when their pre-states differ. A1 stays
  Satisfied when each asserted return matches the shape. A return that
  is not a shape is distinguished by the concrete pre-state of the
  scalar fields it depends on, instead of being called inconsistent
  inside one cell. A map operation is not a shape, so a map
  contradiction stays A1 Violated.
- A Boolean comparison returned from a state method is still a feature
  cut. When that comparison reads a field after an update of
  `field ± literal`, the cut is rewritten onto the pre-state so the
  cell agrees with simulation. `count += 1; count >= 10` is the cell
  `count >= 9`. A bare Boolean field stays on the existing field cut.
- A post-observation is consistent when each expected value matches
  the observer method's return shape on the state the target left.
- The repeated-setup proposal may call the target itself when no other
  zero-argument mutator reaches the cell. An existing `incr` × 10
  proposal is unchanged.
- A type whose fields all fit the component vocabulary, and that has a
  constructor, stays on the state route when its `&mut self` or
  by-value method cannot be read. The report names the state parser's
  reason. A type with no constructor, no fields, or a field outside
  that vocabulary keeps the previous boundary.
- `counter-incr` / `Counter::incr` is 1 cell, 3 samples, 1 trace.
  Every check is Satisfied. The returns 1, 2, and 3 are not an A1
  violation.
- `gate-bump-unwitnessed` / `Gate::bump` is 2 cells, 3 samples,
  1 trace. The unwitnessed cell is `count >= 9`, so Partition is
  Violated. The proposal is
  `construct `Gate::new()`, then call `bump()` × 9 so that count >= 9; then call bump(..) and observe its return value and the fields of Gate afterwards`.
  A1, A2, and C are Satisfied. The source compares against 10 after
  the increment, so the pre-state witness is × 9. × 10 is not claimed.
- `accumulator` / `Acc::add` is 1 cell, 3 samples, 2 traces. Every
  check is Satisfied. Two `add(1)` calls that return 1 then 2 are
  also Satisfied.
- `Named::renames` is a spec change. One trace asserts both 0 and 1,
  which Phase 46 recorded as A1 Violated. The return is the field, so
  both match the pre-state and A1 is Satisfied. The Phase 46 test
  does not pin that status. State pins from Phases 28–55 were not
  moved.

## 0.58.0 — 2026-12-07

- A panic whose condition is a vocabulary atom is a cell result,
  `panics`. The sources are integer division and remainder whose
  divisor can be 0, `unwrap` and `expect` of a vocabulary `Option` or
  `Result`, an index into an array whose length is static, the macros
  `panic!`, `todo!`, `unimplemented!`, and `unreachable!`, and a
  partial `assert!` on a valued return. The panicking cell's label is
  `panics`. Overflow is not a panic source, and neither is
  `i32::MIN / -1`. A literal divisor does not add a cell.
- `#[should_panic]` on a valued target is a witness when the test is a
  direct call with literal arguments. A Boolean target still skips
  that test. A witness counts only when it claims the cell's kind of
  result. A value test in a panic cell, or a panic witness in a value
  cell, is A1 Violated:
  `Some tests disagree with the cell's panic result: …`. An
  unwitnessed panic cell's suggestion is `#[should_panic] {call};`.
- A closed `(lo..=hi).contains` assert stays a stated domain.
  `debug_assert!`, and every assert on a Boolean return, stay
  preconditions. A Boolean body's `panic!` is an extraction limit that
  names the panic: a Boolean body has no panics result. A slice index
  and a divisor that is not a parameter or a literal stay extraction
  limits, and the message names the unsplit panic. When the panic
  split can be read and the other branch cannot, the panic cell stays
  and the report says `N cells (extraction incomplete)`.
- `unwrap-panic` / `expect_some` is 2 cells, `x = None` → `panics` and
  `x = Some(_)` → `x.unwrap()`, both witnessed. Every check is
  Satisfied. `index-oob` / `second` is 3 cells, `i == 0` → `a[0]`,
  `i == 1` → `a[1]`, `i >= 2` → `panics`, all witnessed. Every check
  is Satisfied. The cuts sit on adjacent tests. `no-panic` / `f` is
  2 cells, `None` → `0` and `Some` → `v`. There is no panic cell.
  Every check is Satisfied.
- `div-zero` / `idiv` is 3 cells: `b < 0` and `b >= 1` are `(a / b)`,
  and `b == 0` is `panics`. The panic cell is witnessed. `b < 0` is
  not, so Partition is Violated (`Unwitnessed cell: a (any), b < 0`,
  suggested `idiv(0, -1)`). That negative region is the same split as
  `b == 0` on a Boolean return tested only at 0 and 2. The Boolean
  case also reports one undetermined point at the cut `b == 1`. `idiv`
  does not: the value cell holds two different quotients, and the
  existing cleanliness rule does not judge a cut of that cell. A1, A2,
  and C are Satisfied. Every check Satisfied is not claimed.
- `assert-branch` / `guarded` (`assert!(x > 0); x`) is 2 cells. The
  panic cell is `x < 1` (the integers `x <= 0`) and the value cell is
  `x`. Both are witnessed. Partition is Violated:
  `Boundary at 1 on x: 2 undetermined points {1, 2}.` Suggested
  `guarded(1), guarded(2)`, which are value points, not
  `#[should_panic]`. The same sentence is what `x > 0` on a Boolean
  return produces for tests at -2, 0, and 3. A1, A2, and C are
  Satisfied. Every check Satisfied is not claimed.
- State diagnosis does not split `map.get(key).unwrap()`. Its result
  model is separate, and no Phase 55 fixture covers it. State pins
  were not moved. `Option<String>` and `Option<char>` are still
  rejected by the type gate before a panic split.

## 0.57.0 — 2026-12-07

- A state type may have several `HashMap` or `BTreeMap` fields. Each
  map is its own component, with the same features as before (key
  presence, stored value, length). Cells are the product of the
  features the body actually consults. An unread map does not multiply
  the cells. A type with exactly one map is unchanged, including its
  cell labels (`key absent`, `key present`, and the value and length
  wordings). A cell that consults more than one map prefixes each
  feature with the field name.
- The product is not built when it would exceed 4096 cells and the type
  has more than one map. The four checks are Unknown with
  `the cell product exceeds 4096, so the cells were not built`.
  That cap is applied only when there is more than one map, so a single
  map keeps its previous cell set. An undeclared `len` or `is_empty`
  in a trace is the map's length only when the type has exactly one map.
- `two-maps` / `Db::get_user` consults only `users`. 2 cells, 4 samples,
  1 trace. Every check is Satisfied. Notes are empty. The report does
  not mention `scores`. Inserting into `scores` does not change the
  `users` cells. A Satisfied partition does not print the cell labels;
  both presence situations are in the trace, and conformance is
  Satisfied.
- A same-crate struct field is a map component when its methods match
  the map vocabulary by signature shape: insert takes `&mut self`, a
  key, and a value, and returns `()` or `Option` of the value; get
  takes `&self` and a key and returns `Option` of the value; remove
  and length are optional. Names are not consulted. A similarly named
  method with a different shape is not a map operation. A type that
  does not match is still rejected by the shared parser:
  `expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter`.
- A custom collection is simulated as an abstract map. Insert keeps the
  first value for a key, and get returns that value. Length is a
  feature only when every declared `len` is
  `self.<HashMap or BTreeMap field>.len()`. Otherwise length is not a
  feature and the report carries a note, printed as `Note: …` after
  the truncation lines. JSON omits an empty note list. If the target
  body reads that length, the four checks are Unknown with the note.
  A mismatched `len` the target does not read stays a note, and the
  checks can still be Satisfied.
- `custom-collection` / `Store::get` (`MultiMap` backed by
  `Vec<(i64, String)>`) is 2 cells and 4 samples. Every check is
  Satisfied. The second `put` of key 1 still returns `"a"`. The note is
  `` `m` is an abstract map; `MultiMap::len` counts entries of `entries`, not distinct keys, so length is not a feature ``.
  `get` does not call `len`.
- `custom-not-map` / `Holder::bump` rejects `Counter` with that shared
  parser sentence, both when `Holder` is named and when the type is
  discovered.
- A map key that mentions another field is not distinguished.
  `Db::get_current` (`users.get(&self.current)`) has 0 cells. All four
  checks are Unknown with
  `` the key of `users` depends on field `current`, which the component features do not distinguish ``.
- Phase 40's `two-maps-out` used to be rejected because the type has
  2 map fields. It now parses. `insert` reads only `a`, so the cells
  are the same 3 as a single-map insert. The one sample witnesses only
  the absent cell, so Partition is Violated: unwitnessed
  `key present, storing the value argument` and
  `key present, storing a different value`. The report does not contain
  `2 map fields`. This is the scope change. The other Phase 28–50 state
  pins did not move.
- Equivalence of post-states (a canonical component tuple, hashed, so
  equivalent trace prefixes fold) is not in this release.

## 0.56.0 — 2026-12-07

- An integer axis, including a field or an enum payload, is closed to
  its type's `[MIN, MAX]`. Unsigned types start at 0. `usize` is
  `0..=u64::MAX` and `isize` is `i64::MIN..=i64::MAX`. That 64-bit width
  is a model choice: the carrier is `i128`, and a 32-bit target is not
  modeled separately. A domain with no cut names both ends. A comparison
  that stops short of the end still prints an open label (`n >= 100`).
  `u128` and `i128` stay unsupported.
- Source `+`, `-`, `*`, and unary `-` that can leave the operand type
  inside a cell are reported as a note. The cell's mathematical result
  does not change, and the cell is not split. `inc` (`x + 1` on `i32`)
  stays 1 cell. Partition is Satisfied. The note is
  ``x (any): `(x + 1)` can overflow in this range``.
- `wrapping_`, `checked_`, and `saturating_` `add`, `sub`, and `mul`
  with one literal argument are lowered. A factor that needs more than
  64 affine pieces is an extraction limit naming the count and the limit.
  `bump` (`u8::wrapping_add(1)`) is 2 cells, `(x + 1)` and `(x + -255)`,
  and every check is Satisfied. The wrap is not an overflow note.
- `inc_checked` (`i32::checked_add(1)`) splits `Some((x + 1))` from
  `None` at `i32::MAX`. Tests at `0` and `i32::MAX` leave Partition
  Violated: `2147483646` points between them are unwitnessed. A test at
  `i32::MAX - 1` makes that check Satisfied. The fixture's "every check
  Satisfied" is not claimed.
- `is_max` (`x == i32::MAX`), with tests at `MAX` and `MAX - 1`, is 2
  cells and every check is Satisfied. `is_zero` (`x == 0` on `usize`)
  is 2 cells and every check is Satisfied. The type end is the boundary
  the body's comparison already draws; points outside the type are not
  required.

## 0.55.0 — 2026-12-07

- A free-function call in a Boolean or valued body is inlined one level
  when the helper is defined in the same file, or in the same crate in
  project mode, is not recursive, and its body is one expression or at
  most eight statements. A loop, a method call, assignment, or another
  unsupported form refuses that helper. A call inside the helper does
  not: depth 1 leaves it as an extraction limit. Arguments replace
  parameters. A binding that would capture an argument is renamed.
- After an inline, `(param + c)` or `(param - c)` compared with an
  integer literal is read as the parameter compared with the shifted
  literal. The operator is unchanged. The shift is mathematical `i128`
  arithmetic, not wrapping. A handwritten `x + 1 > 10` is unchanged.
  `const - param` and a sum of parameters are not folded. Overflow at
  the ends of the integer type stays for Phase 53.
- `can_drink` (`is_adult(age) && age < 65`) is 3 cells. The reported
  cuts are 17, 18, 64, and 65. Tests at 17, 18, 64, and 65 witness
  both boundaries. Every check is Satisfied.
- `f` (`base(x) > 10`, with `base` equal to `x + 1`) is read as
  `x > 9`. 2 cells. Cuts are 0, 9, and 10. Every check is Satisfied.
- `pass` does not inline `score`: the body has 20 statements, above
  the limit of 8. Extraction is incomplete. A1 is Satisfied. A2, B1,
  and B2 are Unknown with
  ``helper `score` was not inlined: its body has 20 statements, above the limit of 8``.
  C is Unsupported with that sentence and no `抽出の限界` prefix.
- `quick` does not inline `steps`:
  ``helper `steps` was not inlined: it is recursive``.
  The same statuses as `pass`.
- `f` → `g` → `h` inlines `g` only. The remaining call is
  ``function call `h` remains after one level of helper inlining``.
  The same statuses as `pass`.
- A call the crate does not define keeps
  `expected a parameter, Boolean literal, !, &&, ||, parentheses, or a match expression`.
  A private function in another module is
  ``function `name` was not inlined: it is not visible from this module``.
  `use util::is_adult` and `util::is_adult` both inline in project mode.
- Summary synthesis is deferred. State-diagnosis traces and method
  calls are unchanged. Without `--fail-on`, exit code stays 0.
  `--fail-on violated` is 0 on the three limits above.
  `--fail-on unknown` is 1.

## 0.54.0 — 2026-12-07

- Integer parameters compared with each other (`<`, `<=`, `==`, `!=`,
  `>=`, `>`) are difference constraints. Axes that occur together form
  one cluster. A cluster is feasible when its difference-bound matrix
  has no negative cycle. Each pair is split three ways (`left < right`,
  `left == right`, `left > right`), including the boundary, whatever
  operator the source wrote. A representative prefers 0 inside the
  feasible range. Axes outside a cluster stay on the existing
  factorization. A literal cut on a clustered parameter stays inside
  the cluster. A sign change is a cell, not a B2 gap.
- `Range::contains` (`v >= self.lo && v <= self.hi`) is 9 cells, not
  3 regions. `lo` and `hi` are independent, so `v < lo` and `v > hi`
  is feasible when `lo > hi`. The fixture witnesses 5 cells. B1 is
  Violated. B2 is Satisfied. A1, A2, and C are Satisfied. The same
  body as `fn contains(lo, hi, v)` matches on cell count and statuses.
  The phase 44 `ctor-self` pin moves on purpose to this measurement.
- `a < b` is 3 cells. Tests on all three relations leave every check
  Satisfied. Without the equality test, B1 is Violated and the
  suggestion is `between(0, 0)`.
- `a < b && a > 0` is 6 cells. The literal cut renders as `a < 1`.
  Unwitnessed cells suggest `g(0, 0)` and `g(0, -1)`. B1 is Violated
  and B2 is Satisfied.
- A sum of integer parameters (`a + b > 10`) is an extraction limit
  whose reason is
  `a sum of integer parameters is outside difference constraints`.
  Comparisons between bool, char, or string parameters use
  `comparisons between bool, char, or string parameters are outside difference constraints`.
  Option/Result parameter comparisons, `a.min(b)`, length comparisons,
  slice indices, and subtraction stay on their previous wording.
  A variable index (`p[i] > 0`) stays
  `expected an integer parameter compared against an integer literal`.
  A fixed array element compared with another element (`p[0] < p[1]`)
  is a relation. Expanded struct fields in `fits`
  (`p.x <= s.w && p.y <= s.h`) are two clusters and 9 cells.
- The cell-product cap stays the existing undetermined message
  `the cell product exceeds 4096, so the cells were not built`.
  The count `3^pairs × interval counts` is checked before enumeration.
  There is no partial truncated decomposition. State diagnosis does
  not gain field-vs-field relations. A remainder on a clustered
  parameter, and a parameter absorbed into a slice relation that is
  also compared with another parameter, are extraction limits.

## 0.53.0 — 2026-12-07

- A state trace may unroll `for _ in 0..N` when `N` is an integer
  literal and the body is only method calls on the receiver. The cap
  is 64 iterations. A larger `N` is unrolled up to the cap, and the
  text report says
  `Truncated: {test}: for _ in 0..{N} unrolled 64 of {N} iterations (truncated)`.
  JSON carries the same notes in `truncated_loops` (omitted when
  empty). Exactly 64 is not truncated. `while` and `loop` stay
  skipped with
  `a loop is not read as a trace; the setup has to be a straight line of calls`.
- A `for` that binds a variable is skipped with
  `the loop variable {name} is used, so the loop is not unrolled`.
  A range that is not an integer literal `0..N` is skipped with
  `the loop range is not an integer literal 0..N, so the loop is not unrolled`.
  A body that is not a straight line of calls on the store, including
  a branch, is skipped with
  `the loop body is not a straight line of calls on the store, so the loop is not unrolled`.
  A `let` that is not a discarded call still rejects the trace with
  `a let binding is not a discarded call on the store`, unless a later
  loop reports its own reason first. The binding is not substituted.
- The phase 45 `counter` pin moves on purpose. `for _ in 0..10` is
  read. The diagnosis is 2 cells, 2 samples, 2 traces, and every
  check is Satisfied. One sample is `count == 2` returning `false`;
  the other is `count == 10` returning `true`. Nothing is truncated.
- `counter-unwitnessed` still has no loop, so `count >= 10` stays
  unwitnessed and partition stays Violated. The proposal is now
  `construct Counter::new(), then call incr() × 10 so that count >= 10; then call reset_if_high(..) and observe its return value and the fields of Counter afterwards`.
  `new()` sets `count` to 0, so constructor arguments cannot reach
  the threshold. Repeating the zero-argument `incr()` ten times can.
  That compressed form is used only when a zero-argument method,
  started from a parameterless constructor, enters the cell within
  64 calls. A repetition that needs arguments stays
  `reach a state where ...`.
- `loop-over-cap` (`for _ in 0..100`) unrolls 64 iterations. The
  pre-state is `count == 64` and `reset_if_high` returns `true`.
  The following `incr() == 1` agrees with the store. There are 2
  cells and 1 sample, so `count < 10` is unwitnessed and partition
  is Violated. A1, A2, and C are Satisfied. Exit 0. The fixture
  never calls `reset_if_high` from below the threshold, so both
  cells are not witnessed. The low cell's proposal is
  `Counter::new()`, not a repeated call.
- `loop-var-used`, `loop-nonliteral`, and `loop-branch-body` are
  skipped with the three reasons above. Each has 0 traces.

## 0.52.0 — 2026-12-07

- A lowering failure of a declaration copied from another file
  degrades only the demand that needed it. The failure is the
  target's own reason only when the target's signature (an argument,
  the return type, or `self`) names that type. A body name or a
  sample name is skipped, the same miss a name absent from the file
  was before cross-file lookup. A body that then reads the unlowered
  name is an extraction limit. A failure of a declaration in the
  same file still surfaces. A cfg failure, an ambiguous module, and
  a duplicate name are not lowering failures and still surface.
- The demand that pulled `JsonValue` was a test sample. Project mode
  joins every file whose text contains the target name and demands
  the type names those test functions write, resolved in the
  implementation module. tinyjson `src/parser.rs` has
  `use crate::JsonValue`. Tests in `tests/parser.rs` write
  `JsonValue`. That enum does not lower (`Vec` and `f64` payloads),
  and the error used to make `line` Unsupported. The alias
  `JsonParseResult` is not in the module index and does not pull
  `JsonValue`. Renaming the field `line` changes neither the sample
  set nor the `use`. Renaming the method changes which files the
  substring selects. Deleting the `use` leaves the name unresolved.
- The prepared phase 49 fixture's tests never mention `Bad`, so
  `line_of` was already diagnosable on v0.51.0. The regression lock
  is a scratch crate whose implementation file still has
  `use crate::bad::Bad` and whose test writes `Bad::One(1)`.
- Fixture `line_of` is `fn line_of(self: Err) -> i32`, 1 cell,
  extraction complete, domain `self.line in {0, 1, 2, 8, 9}`, every
  check Satisfied. File mode on `src/errors.rs` and `tests/api.rs`
  says the same thing. The scratch sample does too. None of them
  contain the tuple-payload sentence.
- `is_many` is unavailable. The reason is the tuple-payload sentence
  `a tuple payload must be an integer, bool, char, &str, or String`,
  and the label names `bad.rs`. `first` is unavailable with the same
  sentence and names `errors.rs`. It does not say
  `instantiated type is outside the supported subset`. Both exit 0.
- `sees` (`fn sees(n: i32) -> bool`, body matches `Bad`) keeps that
  signature. Decomposition is extraction incomplete, reported as
  抽出の限界, because the unlowered scrutinee is
  `match scrutinee must be a parameter, a remainder of a parameter, or a tuple of those`.
  The report does not contain the payload sentence and does not say
  `Signature: unavailable`.
- Phase 48 expectations are unchanged. `is_word` stays 2 cells with
  every check Satisfied. `is_a` stays
  `cfg leaves `gated::Tok` indeterminate`.
- tinyjson `line` is no longer the payload Unsupported. It is
  `fn line(self: JsonParseError) -> usize`, extraction incomplete.
  A1 and C are Satisfied. A2 and partition are Unknown:
  `parameter `self.line` is `usize`, whose upper bound this tool does not claim, and no precondition or literal bounds it`.
  Exit 0. That `usize` bound predates this change. `message` is
  `fn message(self: JsonGenerateError) -> &str`, extraction
  incomplete. A1 is Satisfied. A2 and partition are Unknown, and C
  is Unsupported, because `self.msg.as_str()` is
  `expected a literal, a parameter of the return type, arithmetic, an if expression, or a match expression in the function body`.
  Exit 0. Neither report is every check Satisfied.

## 0.51.0 — 2026-12-07

- Project mode resolves declarations across the crate. The crate
  root's `mod` tree maps a module path to `foo.rs`, `foo/mod.rs`,
  or the file named by `#[path]`. A visited set and a depth cap of
  64 stop cycles. Both `foo.rs` and `foo/mod.rs` fail instead of
  picking one. A declaration is parsed only when a name asks for
  it. `use` and `pub use` chains settle by iterating unresolved
  imports, also capped at 64. A name that does not resolve keeps
  the allowlist sentence. A name removed by `#[cfg]`, or hidden by
  a predicate this tool cannot evaluate, is
  `cfg leaves `{path}` indeterminate`. File mode stays inside the
  given file. Macros, proc-macros, external crates, and
  build-script output stay out of scope.
- The phase 48 `is_word` tests both `Tok::Word` and `Tok::Eof`, so
  it is not the phase 42 shape. The report is
  `fn is_word(t: Tok) -> bool`, 2 cells, every check Satisfied.
  The same function and tests in one file say the same thing. A
  cross-file copy of the phase 42 shape (`Word`, `Num`, `Eof`,
  tests of Word and Num only) is 3 cells, B1 Violated, with
  `Unwitnessed cell: t = Tok::Eof` and
  `Suggested input: is_word(Tok::Eof)`.
- `is_origin` is `fn is_origin(p: Point) -> bool`, 9 cells. A1, A2,
  and C are Satisfied. B1 is Violated and B2 is Satisfied. The
  inferred domains are `p.x in {-1, 0, 1, 2}` and
  `p.y in {-1, 0, 1, 2}`. Six cells stay unwitnessed, the same
  lattice as the phase 44 method form and as the same function in
  one file. `is_word_reexported` follows `pub use` to
  `fn is_word_reexported(t: Tok) -> bool`, 2 cells, every check
  Satisfied, including when the function file has no local `use`.
- `classify_missing` is unavailable with the allowlist sentence
  and does not say `cfg leaves`. `is_a` on a feature-gated module
  is unavailable with `cfg leaves `gated::Tok` indeterminate`.
  Both still exit 0.

## 0.50.0 — 2026-12-07

- `--fail-on violated` exits 1 when any of A1, A2, B1, B2, partition
  determination, or C is Violated, including the matching state
  checks. `--fail-on unknown` also exits 1 when one of those checks
  is Unknown. Without the flag a report still exits 0, and a run
  that fails before a report still exits 2. Text and JSON are
  unchanged, in file mode and in project mode. For CI, pass
  `--fail-on violated`.
- Unsupported and Inconsistent do not by themselves select exit 1.
  A report with no verdict checks (an unsupported target, a state
  diagnosis that is unavailable) stays 0 under either level. Class
  sufficiency and the development trace are outside the gate.
- `shout` is every check Satisfied, so the flag, `violated`, and
  `unknown` all exit 0. `is_word` is B1 Violated: exit 0 by default,
  exit 1 with either level. `Range::contains` is Unknown on A2, B1,
  and B2, and C is Unsupported: exit 0 by default and with
  `violated`, exit 1 with `unknown`. `Counter::reset_if_high` is
  partition Violated, so `--fail-on violated` exits 1.

## 0.49.0 — 2026-12-07

- An `&self` method of a state type with no map falls back to the
  `&self` route when the state read finds zero traces and that route
  can lower the method, read the tests, and close the domains. A map
  field, an `&mut self` method, a by-value receiver, and a state read
  that found at least one trace stay on the state route. If the
  `&self` route cannot diagnose, the state report is kept.
- `Err::line_of` is that fallback. The tests build the receiver as a
  struct literal, so no trace is read. The report is
  `fn line_of(self: Err) -> i32`, one cell, extraction complete.
  Every check is Satisfied. `--type Err` and project mode say the
  same thing. `Named::set_name` stays
  `Target: Named::set_name (method)` with 2 state cells and 3 samples
  from 1 trace. Every check is Satisfied. `Named::renames` also stays
  on the state route (1 cell, 3 samples from 1 trace). That trace
  asserts both 0 and 1, so A1 is Violated. `Counter::bump` (`&mut self`,
  a struct-literal receiver, zero traces) stays
  `Target: Counter::bump (method)` and A2 says no traces were read.
- A lifetime parameter is accepted when every use annotates a borrow
  of an in-vocabulary type, and the borrow is read as that value.
  An argument `&'a T` or `&'a mut T` becomes `&T`. A returned `&'a str`
  stays `&str`. A returned `&'a T` other than `str` becomes `T`.
  `&'static str` is already that string axis. A slice `&'a [T]`, a
  lifetime bound, a where-clause lifetime, and a const generic stay
  unsupported. A declared type that itself has a lifetime parameter
  keeps that type's reason.
- `shout` is `fn shout(s: &str) -> &str`, two cells, every check
  Satisfied. `is_num` is `fn is_num(t: &Tok) -> bool`, two cells,
  every check Satisfied. `len_of` is unavailable:
  `lifetime parameters are unsupported; `Wrap` has a lifetime parameter`.
- A returned struct field may be `String`, `&str`, `Vec` of an integer
  or `bool`, or a declared enum, the same vocabulary the argument side
  already used for those shapes. `Vec<String>` is still rejected.
- `make_err` is `fn make_err(code: i32) -> Err`, three cells. A1, A2,
  and C are Satisfied. Partition determination is Violated:
  `Boundary at 0 on code: 1 undetermined point {-1}` and
  `Boundary at 1 on code: 2 undetermined points {1, 2}`. The same
  three tests against an `i32` field leave the same two gaps. The
  `String` field is read; the unpinned cut is the existing integer
  boundary check.

## 0.48.0 — 2026-12-07

- A state type has at most one `HashMap` or `BTreeMap` field and at
  least one field. Scalar fields (an integer, `bool`, `char`, or
  string) may stand alone. A struct with no fields is not a state
  type. A type that still has a map keeps the Phase 40 cells. Key
  presence and `len` appear only when the type has a map. Discovery
  order is unchanged: the state route stays ahead of an `&self` method.
- `Gate::flip` is two cells, `open` and `!open`. The body has no
  predicate. The return depends on the pre-state of `open`, so the
  two Boolean values are the cells. This split is only for a type
  with no map. Three flips from `Gate::closed()` witness both cells.
  Every check is Satisfied.
- `Named::set_name` compares `self.name` with the `name` argument.
  The cells are `name == parameter `name`` and
  `name != parameter `name``. Three calls witness both.
  `renames()` observes the post-state `count` as 0 and then 1.
  `count` is not itself a cell. Every check is Satisfied.
  Ordering a field against an argument is still not read, so
  `Range::contains` stays on the `&self` route.
- `Counter::reset_if_high` cuts `count` at 10: `count < 10` and
  `count >= 10`. The fixture's `for _ in 0..10` is not a trace.
  It is skipped as
  `at_threshold: a loop is not read as a trace; the setup has to be a straight line of calls`.
  The straight-line test witnesses `count < 10` (pre-state `count == 2`,
  return `false`) and checks the following `incr() == 3`.
  `count >= 10` is unwitnessed, so partition determination is Violated.
  A1, A2, and C are Satisfied. The unwitnessed cell and the proposal
  are the same as `counter-unwitnessed`. The proposal is
  `reach a state where count >= 10; then call reset_if_high(..) and observe its return value and the fields of Counter afterwards`.
  `Counter::new()` sets `count` to 0, so no constructor argument
  reaches the high cell.
- The same `Counter` with ten straight-line `incr()` calls witnesses
  both cells. The high cell's pre-state is `count == 10`, the reset
  returns `true`, and the following `incr()` returns 1. Every check
  is Satisfied. Asserting `incr() == 99` there makes A2 Violated and
  names the actual return 1.
- `Marker::ping` is unavailable:
  `a type with no fields is not a state type; `Marker` has no fields`.
  That sentence replaces the `&mut self` boundary for a fieldless
  type. Phase 44's `Gate::flip`, which has a field and no constructor,
  still reports the `&mut self` boundary.

## 0.47.0 — 2026-12-07

- An `&self` method on a same-file struct or enum that is not a state
  type is a diagnosis target. `self` is the leading argument. A struct
  expands into field axes. An enum is a variant axis. Discovery order
  is a free function, a readable state method, an associated function,
  then the `&self` method. `--type` chooses the type, in file mode and
  in project mode.
- `Point::is_origin` is the 9 cells of `self.x == 0 && self.y == 0`.
  The tests witness `(0, 0)`, `(1, 0)`, and `(0, 1)`. Six cells are
  unwitnessed: five that involve a negative field, and
  `(self.x >= 1, self.y >= 1)`. B1 is Violated. B2 is Satisfied.
  The same six cells are unwitnessed for
  `fn is_origin(x: i32, y: i32) -> bool { x == 0 && y == 0 }`.
- `Range::contains` reads a constructor receiver (`Range::new(0, 10)`)
  and the argument `v`. The body compares `v` with `self.lo` and
  `self.hi`. That comparison is an extraction limit
  (`expected an integer parameter compared against an integer literal`).
  The same limit is reported for
  `fn contains(lo: i32, hi: i32, v: i32) -> bool { v >= lo && v <= hi }`.
- `Shape::is_dot` is two variant cells. Every check is Satisfied.
  `Counter::add` (`self.base + x`) is one cell. Every check is Satisfied.
- A struct with a `HashMap` or `BTreeMap` field stays on the state
  route. `Db::get` is still reported as `Target: Db::get (method)`.
- `&mut self` and `self` by value stay outside this diagnosis, and the
  unavailable reason names that boundary. A receiver this reader cannot
  rebuild is a skipped test.

## 0.46.0 — 2026-12-07

- A tuple field may be a declared enum or a declared struct one level
  down, or `Box` of a field this phase already accepts. `Box` is not
  stored. The field keeps the inner type, and a body may dereference it.
  A suggestion therefore has no `Box::new`.
- A declared enum payload is that enum's variant axis under the outer
  variant. `is_a` is three cells (`Wrap` of `Kind::A`, `Wrap` of
  `Kind::B`, `Empty`). `Empty` is unwitnessed, so B1 is Violated.
  A2, B2, and C are Satisfied.
- A nested pattern such as `Ev::One(Tok::Num(n))` is readable.
  `is_positive` is four cells. `Empty` is unwitnessed (B1 Violated).
  `n > 0` still cuts at 1, and the tests witness `-1` and `1`, so the
  boundary point `0` is undetermined (B2 Violated). The suggestion is
  `is_positive(Ev::One(Tok::Num(0)))`. The same point is undetermined
  for `fn is_positive(n: i32) -> bool { n > 0 }`.
- A declared struct payload expands to the fields the body reads.
  `is_origin` reads `p.x == 0 && p.y == 0`. Integer equality is three
  intervals, so the product is 9 cells plus `Empty`, 10 in all. The
  tests witness `(0, 0)`, `(1, 0)`, and `(0, 1)`. Seven cells are
  unwitnessed: five that involve a negative field, `(x >= 1, y >= 1)`,
  and `Empty`. B1 is Violated. B2 is Satisfied. The same six integer
  cells are unwitnessed for `fn is_origin(x: i32, y: i32)`.
- `is_zero` on `Box<i32>` is the three intervals of `n == 0` plus
  `Empty`. Unwitnessed are `e.Num < 0` (suggestion `is_zero(Ev::Num(-1))`)
  and `Empty`. The same negative cell is unwitnessed for
  `fn is_zero(n: i32) -> bool { n == 0 }`.
- A payload that names a type already being lowered is rejected with
  `` recursive payload type `Expr` ``. A declared payload nested more
  than one level is rejected with
  `` declared payload type `Mid` is nested more than one level ``.
  Neither reason is the generic tuple-payload sentence. `f64`, five or
  more fields, struct variants, module paths, and type aliases stay
  unsupported with their existing reasons.

## 0.45.0 — 2026-12-07

- A tuple variant may carry one to four fields. Each field is an
  integer, `bool`, `char`, `&str`, or `String`. A field the body binds
  and reads is an axis under that variant. A single field keeps the
  name `{param}.{variant}`. Further fields are `{param}.{variant}.{index}`.
- A string field uses the existing string lattice: one cell per literal
  the body compares against, plus one other cell. Test strings that are
  not body literals fall in the other cell. `is_fast` witnesses `Run`
  against `"fast"`, `Run` against every other string, and `Stop`, so
  every check is Satisfied.
- Two fields compared with each other (`a == b`) split equal from not
  equal, under the same variant guard. `is_balanced` is four cells.
  `Empty` is unwitnessed, so B1 is Violated. A2, B2, and C are Satisfied.
- `is_home` (`n == 0 && s == "home"`) is not all Satisfied. Equality on
  an integer is three intervals, and a string comparison is two cells.
  The tests leave `n < 0` with either string, and `n >= 1` with a string
  other than `"home"`, unwitnessed. B1 is Violated. B2 is Satisfied.
  The same three cells are unwitnessed for `fn is_home(n: i32, s: String)`.
  `Empty` itself is witnessed.
- A returned enum uses the same value. `make` returns `Ev::Pair(x, x)`
  or `Ev::Empty`, and `label` returns `Cmd::Run("fast")` or `Cmd::Stop`.
  Both are fully determined.
- Five or more fields, `f64`, a nested enum, and struct variants stay
  unsupported, each with its own reason.

## 0.44.0 — 2026-12-06

- Enum variants that no equality atom names share one behavior
  evaluation. Witnesses stay per variant, so a witnessed member does
  not cover the others. The unwitnessed report keeps one line per
  class: a single cell keeps the old wording, and a larger class names
  its first cell, the count, and every label in the class. A named
  variant the tests miss stays on its own line. `is_operator` over the
  47-variant `Token` enum is still 47 cells. The body is evaluated 3
  times while building those cells, instead of once per cell. A1, A2,
  B2, and C stay Satisfied. B1 stays Violated.
- `--class-sufficiency` records the expression size a candidate cap
  cuts. Sizes that finished are a completed subspace. When the only
  passing candidate is in that subspace, sufficiency stays Unknown and
  the report keeps the representative, naming the demoted size. A cut
  inside the first size still drops the representative. Two visited
  passers are still Violated. Enumeration order is unchanged, so the
  pinned witness strings and visited counts stay put. Splitting the
  search by fixing atoms was not done, because that reorder would move
  those pins. The valued generator still demotes its whole space.
- File-mode stress, best of 15: a 47-variant enum 2.36 ms, four cut
  integers with 40 tests 3.79 ms, and 24 string-key traces 3.01 ms.
  None exceeds 100 ms, so this version does not add parallelism.

## 0.43.0 — 2026-12-06

- Method diagnosis accepts string keys and string values on the one
  `HashMap` or `BTreeMap`. Keys are integers, `String`, or `&str`.
  Values are integers or `String`. Present-same and present-different
  compare the stored value with the value argument. The key domain is
  the literals the traces pass.
- A state struct may also carry scalar fields (integer, `bool`,
  `char`, or string). A field the body does not read is not a cell.
  A field the body reads is a feature: the cells are the cuts that
  field's predicates draw, factored per field, so a scalar guard that
  does not consult the map does not multiply the key cells on that
  side. `capacity == 0` on an unsigned field is one cell; the key
  axis lives only on `capacity > 0`.
- Constructors may take arguments. `Db::with_capacity(2)` supplies
  the initial scalar values when the trace passes concrete arguments.
  Direct assignment of a scalar is simulated when the right-hand side
  is a literal, a parameter, the field's current value, or integer
  arithmetic over those, including `+=` and `-=`. Assigning a map
  observation (`self.capacity = self.map.len()`) is rejected. Loops,
  the entry API, and two or more map fields stay out of scope.
- A trace may call `len` or `is_empty` when the implementation does
  not declare them; those calls observe the map. A declared method is
  simulated instead. A scalar predicate nested inside a map condition
  is not its own axis yet.

## 0.42.0 — 2026-12-06

- An enum declared in the same file may have one to 64 variants. A unit
  variant may carry an integer-literal discriminant, including a
  negative; the value is not stored and is not an axis. A variant may
  carry one tuple field of an integer, `bool`, or `char`. That payload
  is an axis only inside the variant, and only when the body binds it.
  Tests read `Tok::Num(3)`, and a match arm `Tok::Num(n) => n > 0`
  splits that payload. `&str` and `String` payloads, struct variants,
  nested payloads, multi-field tuples, non-literal discriminants, and
  generics stay unsupported.
- A function with zero parameters, free or associated, is a target.
  Its domain is one point. With no witnessing test that point is
  unwitnessed, the same as any other unwitnessed cell. The accepted
  range is zero to four declared parameters.

## 0.41.0 — 2026-12-06

- `Option` returns now take a payload that is `bool`, an integer, `char`,
  an enum declared in the same file, `&str`, `String`, a `Vec` of an
  integer or `bool`, or an `Option` or `Result` of those. `Result<T, E>`
  returns are accepted on the same set. The body reads `Some` / `None` /
  `Ok` / `Err`, `if` / `match`, and passthrough; tests read the same
  constructors as expected values. Conformance uses the existing value
  variants. The partition check is unchanged, so a boundary the tests do
  not pin is still violated. `Vec` elements, fields of a returned struct,
  tuple elements, and parameter `Option` / `Result` allowlists are
  unchanged (`Option` fields stay `Option<bool>`).

## 0.40.0 — 2026-12-06

- An enum or struct is lowered only when the diagnosis references it:
  the target's signature, a variant path, a struct literal, or a type
  path in the body, a type name inside a test literal, or the field
  type of a struct that is itself being lowered. An unreferenced
  declaration no longer makes the file unavailable. A referenced
  declaration that cannot be lowered still fails with that
  declaration's own reason. Duplicate type names are reported only
  when the name is referenced, with the same wording as before. This
  applies to free functions, associated functions, and project mode.

## 0.39.0 — 2026-12-06

- Associated functions with no receiver, inside a non-generic inherent
  impl whose self type is a single path segment, are diagnosed on the
  same pipeline as free functions (signature, body, and checks A1, A2,
  B, and C). `Self` in the signature and the body is read as that self
  type when the type is a struct or enum declared in the same file. A
  signature that mentions `Self` while the type lives in another file
  stays unsupported; a signature that does not mention `Self` is
  diagnosed anyway. Trait impls, generic impl blocks, and methods that
  take `self` stay out, as do functions with no parameters (the
  one-to-four parameter rule is unchanged).
- Discovery order, in file mode and project mode, is a free function,
  then a readable state method, then the associated function. When
  several types define the name, the error asks for `--type`. `--type`
  also selects an associated function when the named type is not a
  readable state method. Several files defining the same function still
  ask for file mode.
- An `impl` block no longer makes a free function in the same file
  unavailable. Impl items are skipped by the free-function scan, the
  way `use` items are.

## 0.38.0 — 2026-12-04

- Remainder-class suggestions are anchored at zero and state the
  family: the suggested member of an unwitnessed remainder cell is
  now the member closest to zero, and the line adds the class's
  arithmetic progression (`is_leap_year(0) (year = 400k for any
  integer k)`), with the range of `k` when a truncating class
  holds on one sign only (`4k + 1 (k >= 0)`). This also fixes two
  soundness bugs in class representatives: a truncating class
  could be suggested a member of the wrong sign class (the
  suggested input did not fall in its own cell), and a class with
  no member inside a cut interval built an empty cell whose
  suggestion pointed into a different cell; such cells are no
  longer built.
- The benchmark gate now also runs in CI: a dedicated workflow job
  benchmarks the base commit and the current commit back to back on
  the same runner and fails on a regression (best-of-N, +30% + 1 ms),
  since the committed baseline's absolute timings only hold on the
  machine that recorded them.
- Project mode is much faster. A standard single-package layout is
  now read directly, without spawning `cargo metadata` (any other
  shape — workspaces, custom target paths, disabled autodiscovery —
  still goes through `cargo metadata`), and the readers share
  parses: state-type discovery parses each file once instead of
  once per struct, the free-function scan runs once per project,
  and a file's tests and module-embedded tests are read over one
  parse. Median end-to-end times on this machine: the benchmark
  fixture 16.3 ms → 2.6 ms, a generated 400-file project
  19.2 ms → 6.3 ms.
- A benchmark gate in the harness: `scripts/check.sh` now runs
  `benches/perf.rs` and fails when a scenario's best time regresses
  past the recorded baseline (`benches/baseline.json`, +30% + 1 ms),
  so a version cut cannot silently get slower. The stage is skipped
  in CI (timings are machine-specific); regenerate the baseline
  after a deliberate improvement with `FUTOMANI_BENCH_UPDATE=1`.
- Performance: project mode now parses only the files that mention
  the target name (a file that never mentions it can neither define
  it nor test it). On TheAlgorithms/Rust (421 files) a diagnosis
  drops from seconds to ~0.05 s; a 400-file generated project from
  ~100 ms to ~20 ms. `cargo bench` runs the end-to-end scenarios in
  `benches/perf.rs`.
- Inert attributes on the target function and on enum variants —
  documentation comments above all, plus lint levels, `must_use`,
  `inline`, and `track_caller` — are now read past instead of making
  the signature unavailable. Attributes that can change meaning
  (`cfg`, `cfg_attr`, procedural attributes) are still rejected.
- Project mode: with no `--implementation` / `--tests`, the whole
  Cargo project is scanned (`cargo metadata`), and the target and
  its tests are resolved across all sources — unit tests inside
  `#[cfg(test)]` modules and integration tests included. The binary
  also answers to the cargo-subcommand form (`cargo futomani ...`)
  when installed as `cargo-futomani`. `--execute` is not available
  in project mode yet. State traces are now also read from tests
  nested in modules.
- Method diagnosis no longer needs `--type` in the common case: when
  no free function has the target name, the state type is discovered
  from the implementation file, and `--type` remains only as the
  disambiguator when several state types offer the method.
- Method diagnosis for a stateful store (`--type`): a struct with a
  single `HashMap` / `BTreeMap` field (integer keys and values) can be
  diagnosed one method at a time. Tests are read as straight-line
  traces from the constructor; exhaustiveness is judged over state
  features (key presence, and the stored value's relation to the value
  argument when it can flow into the outcome) with representative
  traces, and the body is simulated over the concrete pre-states the
  setups build.
- `Vec` returns of integers or `bool` are now diagnosed: the body is
  read when it builds the vector as a `vec!` literal, returns a
  parameter of the same type, or branches over those with `if` /
  `match`; other bodies stay extraction limits, with test consistency
  still checked. Comparison literals inside tuple, struct, array, and
  `vec!` literals now seed inferred domains, so a point predicate in
  an element position parses like the same predicate elsewhere.

## 0.31.0 — 2026-12-03

- Bodies now read pure scalar method calls on integer parameters:
  `abs`, `min`, `max`, `clamp`, and `signum` lower to `if` shapes over
  the receiver, `pow` with a literal exponent up to 4 expands to
  multiplications, and `is_multiple_of`, `is_positive`, and
  `is_negative` lower to the remainder and comparison predicates.
  Method arguments are literals; a method on two parameters stays an
  extraction limit (Phase 26).

- Renamed the crate from `contract-lens` to `futomani` (`9438b08`),
  after the `futomani` (太占) bone-crack divination used to plan the
  opening of the Heavenly Rock Cave. The name fits the tool: diagnose
  from what is already there, then say which test to add next.
- Licensed under MIT and added the Cargo metadata (description,
  license, repository, keywords, categories) for publication. The
  repository is published on GitHub; crates.io is undecided and
  `publish = false` stays until it is decided.
- Trimmed the doc comments to one-sentence summaries in the
  RFC 505/1574 style, keeping only caller-relevant `# Panics` /
  `# Errors` sections (`d935f3c`). No code changed.
- Added the futomani icon (`assets/futomani-icon.svg`, `d9174db`):
  a tortoiseshell-framed plate, white inside, cracked into cells with
  witness points. The icon is also the Playground favicon.

## 0.30.0 — 2026-12-03

- Phase 25: read sequential plain-name `let` bindings in bodies by
  substitution into the final expression (up to 256 nodes). `let mut`,
  loops, and early returns stay extraction limits. (`a7e800e`)

## 0.29.0 — 2026-12-03

- Phase 24: cap overflowing domain products in skipped reports with a
  checked fold, so the CLI no longer panics on those inputs.
  (`82992be`)

## 0.28.0 — 2026-12-03

- Phase 23: accept `use` items, module docs (`//!`), lint attributes,
  and shebangs at the top of implementation files instead of rejecting
  the whole file. (`56c8ea9`)

## 0.27.0 — 2026-12-03

- Phase 22: accept `f32` and `f64` equality lattices. A finite float
  literal compared with `==` or `!=` names a point; `-0.0` and `0.0`
  are one point; NaN and infinities are not points. Ordering,
  arithmetic, casts, and method calls on floats stay extraction
  limits. (`c8abdbd`)

## 0.26.0 — 2026-12-03

- Phase 21: expand a type parameter instantiated as a same-file
  named-field struct, by connecting monomorphization to struct
  expansion. (`42ae85c`)

## 0.25.0 — 2026-12-03

- Phase 20: read tuple and `String` returns on the existing shapes;
  an argument passed through (`s.to_string()`) reduces to point
  determination. (`c21613a`)

## 0.24.0 — 2026-12-03

- Phase 19: read `Vec<T>` and `&Vec<T>` arguments through the slice
  projections, with no new axis; suggestions are spelled `vec!`.
  (`ed61004`)

## 0.23.0 — 2026-12-03

- Phase 18: struct returns and generics combined with structs.
  (`1a17ed8`)

## 0.22.0 — 2026-12-03

- Phase 17: `char`, `String` equality, and nested `Option`
  (two-stage dependent-sum composition). (`005235d`)

## 0.21.0 — 2026-12-03

- Phase 16: dependent sums via one axis-guard mechanism, shared by
  `Option<integer>`, `Result` payloads, and literal slice indices.
  (`6841fa7`)

## 0.20.0 — 2026-12-02

- Phase 15: read slice arguments through length, order, and
  quantifier projections, with purity conditions. (`d327b26`)

## 0.19.0 — 2026-12-02

- Phase 14: expand tuple, reference, and fixed-array arguments.
  (`4dff75b`)

## 0.18.0 — 2026-12-02

- Phase 13: accept `u64` and `usize` on the integer axis (carrier
  widened to `i128`; `usize` claims no maximum). (`056e9fe`)

## 0.17.0 — 2026-12-02

- Phase 12: structured cell evidence in the JSON report.
  (`7a6e69f`)

## 0.16.0 — 2026-12-02

- Phase 11: expand struct arguments into field-path axes.
  (`b0feebf`)

## 0.15.0 — 2026-12-02

- Phase 10: monomorphize generic functions from their tests.
  (`19b49ee`)

## 0.14.0 — 2026-12-02

- Phase 9: static evaluation of `let` bindings and literal
  `for`-tables in tests. (`42dca91`)

## 0.13.1 — 2026-12-02

- Phase 8b: `match`-expression bodies in the anchored engine.
  (`c796289`)

## 0.13.0 — 2026-12-02

- Phase 8: anchored cell-decomposition diagnostics. (`053b01b`)

## 0.12.0 — 2026-11-29

- Phase 7: opt-in execution-based conformance in a generated
  harness (`--execute`). (`5ccacd3`)

## 0.11.0 — 2026-11-29

- Phase 6: split A into consistency / realizability; interval
  semantics for integers. (`aecadf5`)

## 0.10.0 — 2026-11-29

- Phase 5: the test frontend reads real-world tests partially.
  (`b6e8ce6`)

## 0.9.0 — 2026-11-29

- Move per-form knowledge onto `Ty` as descriptor queries.
  (`3bc248a`)

## 0.8.0 — 2026-11-29

- Widen return types and add `if` to the candidate grammar
  (Phase 4b). (`da481a2`)

## 0.7.0 — 2026-11-29

- Infer integer domains from literals in play (Phase 4c).
  (`9e0d305`)

## 0.6.0 — 2026-11-29

- Read integer domains from precondition guards (Phase 4a).
  (`0a095d7`)

## 0.5.0 — 2026-11-29

- Phase 3 of type expansion: integer parameters with declared
  domains. (`9855601`)

## 0.4.0 — 2026-11-29

- Phase 2 of type expansion: user-defined enum parameters.
  (`e30cfdb`)

## 0.3.0 — 2026-11-29

- Phase 1 of type expansion: `Option<bool>` parameters.
  (`4037020`)

## 0.2.0 — 2026-11-23

- Removed the specification; diagnose signature plus tests only.
  (`969ae09`)
- Pre-parse nesting depth cap of 256 (deeper input is
  `Unsupported`). (`a1bc66c`)
- Golden report snapshots and candidate-space regression pins.
  (`fcd3ee6`)
- Phase 0 of type expansion: carry a `Ty` descriptor on
  `Signature`. (`abbd625`)

## 0.1.0 — 2026-11-23

- Initial commit: diagnostic CLI with a static harness
  (`fmt` / `clippy -D warnings` / `test` / `rustdoc -D warnings` /
  `cargo-audit` / `cargo-deny` / `cargo-machete`, plus
  `cargo-semver-checks`). (`fbee895`, `c5d6b28`)
- Styled text output (`--color auto|always|never`). (`5f2a1ba`)
