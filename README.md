# contract-lens

contract-lens diagnoses tests for a Boolean Rust function using its signature
and a bounded class of candidate expressions. The absence of a specification
is intentional. Tests are the only statement of intended behavior, and the
tool measures what those tests require and distinguish. The implementation
body is evaluated separately against the tests.

## The three checks

| Check | Question | Evidence |
| --- | --- | --- |
| A. Test Soundness | Are the tests consistent, and can an expression in `C_k` pass them all? | Conflicting expectations for the same input make the suite **Inconsistent**. Identical cases count once. At least one passing candidate makes it **Satisfied**. If a complete search finds none, it is **Violated** at the stated bound. |
| B. Test Sufficiency | Do all passing candidates in `C_k` determine one truth table? | A complete search with one passing table is **Satisfied** and reports its smallest representative. Two passing tables make this check **Violated** and supply two witnesses and the first input where they disagree. You decide the expected output for that input. |
| C. Implementation–Test Conformance | Does the supplied implementation pass its own tests? | **Satisfied** if every case passes. A **Violated** report shows the first failure in file order. An unsupported body makes only this check **Unsupported**. |

A capped search leaves candidate checks **Unknown** when the visited
candidates do not settle the result. One passing table proves soundness and two
prove insufficiency even when the search is truncated. Sufficiency is
**Unknown** when no candidate passes. A signature or tests file that the
frontend cannot parse produces an **Unsupported** report for the run.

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

`--max-nodes` defaults to 7. `--max-candidates` defaults to 100,000 and caps
the number of expressions visited before truth-table deduplication.

## Output

`--format text` is the default. `--format json` emits the three checks with
their statuses, reasons and evidence, plus target and exploration metadata.
Text output supports `--color auto|always|never`. In `auto` mode, ANSI styling
is used for terminals when `NO_COLOR` is absent. `always` forces styling for
text, and JSON is always plain.

## Guarantee scope and limitations

`C_k` consists of expressions of at most `k` nodes over the named parameters,
Boolean literals, `!`, `&&` and `||`. Parentheses group expressions.
The frontend accepts plain functions with one to four named `bool` parameters
and a `bool` return type. Conformance evaluates a single tail expression in
that grammar. Tests use literal Boolean inputs and outputs in
`assert_eq!(target(...), expected)` inside `#[test]` functions. The tool
interprets those expressions directly from source.

Soundness and sufficiency are relative to `C_k`. A function outside `C_k` may
realise a consistent suite. A unique passing truth table within `C_k` says
nothing about whether it captures the author's intent. The human supplies
that intent one test at a time.
