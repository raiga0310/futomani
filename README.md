# contract-lens

contract-lens diagnoses tests for a small Rust function using its signature
and a bounded class of candidate expressions. Parameters may be `bool`,
`Option<bool>`, an enum declared in the same file, or an integer type whose
domain is stated by a precondition guard in the function body or inferred
from the literals in play. The return type may be `bool`, `Option<bool>`, an enum declared in the same file, or an integer type. The absence of a specification
is intentional. Tests are the only statement of intended behavior, and the
tool measures what those tests require and distinguish. The implementation
body is evaluated separately against the tests.

## The three checks

| Check | Question | Evidence |
| --- | --- | --- |
| A. Test Soundness | Are the tests consistent, and can an expression in `C_k` pass them all? | Conflicting expectations for the same input make the suite **Inconsistent**. Identical cases count once. At least one passing candidate makes it **Satisfied**. If a complete search finds none, it is **Violated** at the stated bound. |
| B. Test Sufficiency | Do all passing candidates in `C_k` determine one behavior over the input domain? | A complete search with one passing behavior is **Satisfied** and reports its smallest representative. Two passing behaviors make this check **Violated** and supply two witnesses and the first input where they disagree. You decide the expected output for that input. |
| C. Implementation–Test Conformance | Does the supplied implementation pass its own tests? | **Satisfied** if every case passes. A **Violated** report shows the first failure in file order. An unsupported body makes only this check **Unsupported**. |

A capped search leaves candidate checks **Unknown** when the visited
candidates do not settle the result. One passing table proves soundness and two
prove insufficiency even when the search is truncated. Sufficiency is
**Unknown** when no candidate passes. A signature the frontend cannot
lower, or a source that does not parse at all, produces an **Unsupported**
report for the run. Individual tests the frontend cannot read are
reported as skipped, with a reason; the checks run on the readable ones.

## Usage

```sh
cargo run -- analyze \
  --implementation examples/eligible/implementation.rs \
  --tests examples/eligible/tests.rs \
  --function eligible --max-nodes 7
```

The eligible tests are sound and the implementation passes them. They leave
`eligible(true, false)` open because `is_adult` and
`is_adult && has_consent` both pass the existing suite and disagree there.

```sh
cargo run -- analyze \
  --implementation examples/xor/implementation.rs \
  --tests examples/xor/tests.rs \
  --function xor --max-nodes 5 --format json
```

The XOR implementation passes all four cases. No candidate of at most five nodes
passes them, so soundness is **Violated** and sufficiency is **Unknown**.

```sh
cargo run -- analyze \
  --implementation examples/option/implementation.rs \
  --tests examples/option/tests.rs \
  --function is_ready --max-nodes 7
```

The `is_ready` example takes an `Option<bool>` parameter. Its three tests
cover the whole domain, so sufficiency is **Satisfied** with the
representative `(x == Some(true))`.

```sh
cargo run -- analyze \
  --implementation examples/enum/implementation.rs \
  --tests examples/enum/tests.rs \
  --function is_red --max-nodes 7
```

The `is_red` example takes a `Color` enum declared in the implementation
file. Its three tests cover the whole domain, so sufficiency is
**Satisfied** with the representative `(c == Color::Red)`.

```sh
cargo run -- analyze \
  --implementation examples/bounded/implementation.rs \
  --tests examples/bounded/tests.rs \
  --function is_zero
```

The `is_zero` example takes an `i32` parameter whose domain is stated by a
precondition guard in its body, `assert!((0..=3).contains(&n))`. Its four
tests cover that domain, so sufficiency is **Satisfied** with the
representative `(n == 0)`. A test naming a value outside the domain is
reported as a soundness violation rather than being silently dropped, and
the remaining checks proceed on the in-domain tests.

`--max-nodes` defaults to 7. `--max-candidates` defaults to 100,000 and caps
the number of expressions visited before truth-table deduplication.

### Executing the implementation (opt-in)

Static conformance only reaches bodies in the supported grammar. With
`--execute`, the real function is also run in a generated harness and the
measured outputs are reported as an additional section: agreement with the
readable tests on their inputs, and — when the sufficiency check pinned a
unique candidate — agreement with that candidate. Nothing is executed
unless the flag is given, and the static checks are unchanged either way.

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
samples; inferred domains are never sampled, because their rows are
interval representatives rather than points the code stated.

## Output

`--format text` is the default. `--format json` emits the three checks with
their statuses, reasons and evidence, plus target and exploration metadata.
Text output supports `--color auto|always|never`. In `auto` mode, ANSI styling
is used for terminals when `NO_COLOR` is absent. `always` forces styling for
text, and JSON is always plain.

## Guarantee scope and limitations

`C_k` consists of expressions of at most `k` nodes over the named parameters,
Boolean literals, `!`, `&&` and `||`. Parentheses group expressions. For a
non-Boolean parameter, candidates may also use point predicates
`param == literal` (such as `param == None`, `param == Some(bool)`, or
`param == Color::Red`); a predicate counts as three nodes (parameter,
literal, and the equality itself). Signatures whose parameters are all
`bool` use exactly the original candidate class.

The frontend accepts plain functions with one to four named parameters of
type `bool`, `Option<bool>`, an enum declared in the implementation file,
or an integer type (`i8`–`i64`, `isize`, `u8`–`u32`), and a return type
of `bool`, `Option<bool>`, a declared enum, or an integer type, with at
most 64 input assignments in total. An enum declaration must
be plain: no attributes, visibility, generics, or discriminants, and one
to eight unit variants. An integer parameter's domain is read from the
function's own precondition: the `assert!` and `debug_assert!` statements
at the head of the body, whose conditions may bound parameters with
comparisons and range containment joined by `&&`. The domain is the set of
inputs satisfying the precondition, intersected with each type's own
range. A guard whose shape the frontend cannot read makes the run
**Unsupported** with the reason stated. An integer parameter no guard
bounds gets an inferred domain instead: the point set of literals the
tests and the body compare against the parameter, plus one
representative value standing for every value equal to no literal.
Within the candidate grammar those other values are indistinguishable
from the representative, so the set is complete for soundness and
sufficiency, but the report marks the domain as inferred and scopes
its guarantees to the point set rather than to a span the code never
stated. Stating the domain with a guard remains available whenever
the stronger, span-wide guarantee is wanted. A guard that bounds an
integer parameter on one side only composes with inference: the
bound stays as a precondition condition filtering the domain rows,
and the parameter takes an inferred point set.

For a non-`bool` return type the candidate class changes shape:
candidates are constants and parameters of the return type, combined
by `if` expressions whose conditions use the Boolean candidate
grammar, and behaviors are compared as output columns rather than
truth tables. `Option<bool>` and enum returns draw their constants
from the type itself. An integer return has no stated domain, so its
candidates draw constants from the values appearing in the tests and
the body; the report's guarantee scope says so, and a behavior whose
outputs use a value appearing nowhere is outside the class. The
implementation body for such a function is a literal, a parameter of
the return type, or an `if` / `else if` / `else` chain over those;
a `match` body leaves conformance Unsupported while soundness and
sufficiency still run.
Conformance evaluates a single tail expression in that grammar, plus `==`
and `!=` between a non-Boolean parameter and a literal of its domain.
Tests use literal inputs (`true`, `false`, `None`, `Some(bool)`,
`Enum::Variant`, integer literals) and literal expected values. The
reader accepts `assert_eq!` and `assert_ne!` with the target call on
either side, `assert!` around a (possibly negated) call, and trailing
message arguments; a negative case excludes its value instead of
requiring it, so it eliminates candidates and can contradict a positive
case for the same value. Calls through a `use ... as ...` alias count
as calls to the target, and a helper function whose body is a single
such assertion is inlined once at its call sites. Tests are read from
the `--tests` file and from `#[cfg(test)]` modules in the
implementation file, combined. A test that mentions the target in any
other shape — a variable or table entry instead of a literal, a macro
generating the test, a `#[should_panic]` or property-style test — is
not read; the report counts it as skipped with its reason, and when no
test could be read at all, soundness and sufficiency say so instead of
reporting the verdicts a genuinely empty suite would earn. The tool
interprets those expressions directly from source.

Soundness and sufficiency are relative to `C_k`. A function outside `C_k` may
realise a consistent suite. A unique passing behavior within `C_k` says
nothing about whether it captures the author's intent. The human supplies
that intent one test at a time.
