//! Regression pins for the default candidate exploration.
//!
//! At the defaults (`--max-nodes 7`, `--max-candidates 100_000`) every
//! signature the frontend accepts must finish exploration: `truncated`
//! stays false and the visited counts below are exact. These numbers
//! are the load-bearing evidence for the design discussions about the
//! candidate class, so a grammar, leaf-set, or enumeration-order change
//! has to update them deliberately rather than drift past unnoticed.

use contract_lens::{candidate::generate, semantics::truth_table};

/// (arity, expressions visited, distinct truth tables retained)
const DEFAULT_SPACE: &[(usize, usize, usize)] = &[
    (1, 8_427, 4),
    (2, 22_140, 14),
    (3, 47_785, 96),
    (4, 90_690, 366),
];

#[test]
fn default_exploration_completes_with_pinned_counts() {
    for &(arity, visited, tables) in DEFAULT_SPACE {
        let space = generate(arity, 7, 100_000);
        assert!(!space.truncated(), "arity {arity} must not truncate");
        assert_eq!(space.generated_count(), visited, "arity {arity} visited");
        assert_eq!(space.candidates().len(), tables, "arity {arity} tables");
    }
}

#[test]
fn two_argument_space_has_no_xor_or_xnor_table() {
    // 14 of the 16 possible tables: XOR and XNOR need nine nodes, so
    // they stay outside C_7. This is why the xor example is Violated.
    let space = generate(2, 7, 100_000);
    for table in [[false, true, true, false], [true, false, false, true]] {
        assert!(
            space
                .candidates()
                .iter()
                .all(|candidate| truth_table(candidate, 2) != table),
            "table {table:?} must stay outside the default space"
        );
    }
}
