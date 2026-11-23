//! Enumerates bounded Boolean expressions and retains the first representative of each truth table.

use std::collections::HashSet;

use crate::ir::Expr;
use crate::semantics::inputs;

/// Visited portion of the bounded expression class at a fixed arity.
#[derive(Debug, PartialEq, Eq)]
pub struct CandidateSpace {
    pub(crate) arity: usize,
    pub(crate) max_nodes: usize,
    pub(crate) max_candidates: usize,
    candidates: Vec<Expr>,
    truncated: bool,
    generated_count: usize,
}

impl CandidateSpace {
    /// Returns the earliest expression for each visited truth table, in enumeration order.
    #[must_use]
    pub fn candidates(&self) -> &[Expr] {
        &self.candidates
    }

    /// Returns whether the cap left at least one expression unvisited.
    #[must_use]
    pub fn truncated(&self) -> bool {
        self.truncated
    }

    /// Counts visited expressions before truth-table deduplication.
    #[must_use]
    pub fn generated_count(&self) -> usize {
        self.generated_count
    }
}

#[derive(Clone, Copy)]
enum Node {
    Lit(bool),
    Var(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
}

struct Entry {
    node: Node,
    table: u16,
}

/// Enumerate by increasing node count for arity 1 through 4. At size one,
/// visit false, true, then variables in parameter order. At larger sizes,
/// visit negations in operand order, then binary expressions by increasing
/// left operand size, left operand order, and right operand order, visiting
/// AND before OR for each pair. Operand order is the original structural order.
/// The limit counts expressions before truth-table deduplication.
///
/// # Panics
///
/// Panics if arity is outside 1 through 4.
#[expect(
    clippy::indexing_slicing,
    reason = "Completed layers append entries and offset boundaries together. Operand sizes reference completed layers, whose ranges contain only initialized entries."
)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "The arity guard bounds the mask width to 2–16. Layer partitions subtract only positive sizes from a larger size, and the count increments only below the cap."
)]
pub fn generate(arity: usize, max_nodes: usize, max_candidates: usize) -> CandidateSpace {
    fn to_expr(node: Node, entries: &[Entry]) -> Expr {
        let child = |index: usize| Box::new(to_expr(entries[index].node, entries));
        match node {
            Node::Lit(value) => Expr::Lit(value),
            Node::Var(index) => Expr::Var(index),
            Node::Not(index) => Expr::Not(child(index)),
            Node::And(left, right) => Expr::And(child(left), child(right)),
            Node::Or(left, right) => Expr::Or(child(left), child(right)),
        }
    }

    assert!(
        (1..=4).contains(&arity),
        "arity must be 1 through 4, got {arity}"
    );
    let mut space = CandidateSpace {
        arity,
        max_nodes,
        max_candidates,
        candidates: Vec::new(),
        truncated: false,
        generated_count: 0,
    };
    let mut entries = Vec::<Entry>::new();
    let mut offsets = vec![0];
    let mut seen = HashSet::new();
    let mask = u16::MAX >> (16 - (1 << arity));
    let leaves = [Node::Lit(false), Node::Lit(true)]
        .into_iter()
        .chain((0..arity).map(Node::Var));

    for size in 1..=max_nodes {
        let mut layer = Vec::new();
        let nodes: Box<dyn Iterator<Item = Node>> = if size == 1 {
            Box::new(leaves.clone())
        } else {
            let indices = |size| offsets[size - 1]..offsets[size];
            let unary = indices(size - 1).map(Node::Not);
            let binary = (1..size - 1).flat_map(move |left_size| {
                let right = indices(size - 1 - left_size);
                indices(left_size).flat_map(move |left| {
                    right
                        .clone()
                        .flat_map(move |right| [Node::And(left, right), Node::Or(left, right)])
                })
            });
            Box::new(unary.chain(binary))
        };
        for node in nodes {
            if space.generated_count == max_candidates {
                space.truncated = true;
                return space;
            }
            let table = match node {
                Node::Lit(false) => 0,
                Node::Lit(true) => mask,
                Node::Var(index) => inputs(arity).enumerate().fold(0, |table, (row, input)| {
                    let Some(&value) = input.get(index) else {
                        panic!("variable index {index} must be below arity {arity}");
                    };
                    table | (u16::from(value) << row)
                }),
                Node::Not(index) => !entries[index].table & mask,
                Node::And(left, right) => entries[left].table & entries[right].table,
                Node::Or(left, right) => entries[left].table | entries[right].table,
            };
            if seen.insert(table) {
                space.candidates.push(to_expr(node, &entries));
            }
            // Duplicate tables still occupy their structural position and count toward the cap.
            layer.push(Entry { node, table });
            space.generated_count += 1;
        }
        entries.extend(layer);
        offsets.push(entries.len());
    }
    space
}
