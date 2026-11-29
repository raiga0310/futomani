//! Enumerates bounded Boolean expressions and retains the first representative of each truth table.

use std::collections::HashSet;

use crate::ir::{Expr, Ty, Value};
use crate::semantics::{assignments, inputs};

/// Visited portion of the bounded expression class at a fixed arity.
#[derive(Debug, PartialEq, Eq)]
pub struct CandidateSpace {
    pub(crate) arity: usize,
    pub(crate) max_nodes: usize,
    pub(crate) max_candidates: usize,
    pub(crate) domain_size: usize,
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

    /// Returns the number of input assignments in the explored domain.
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.domain_size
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
        domain_size: 1 << arity,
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

#[derive(Clone)]
enum TypedNode {
    Lit(bool),
    Var(usize),
    Pred(usize, Value),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
}

struct TypedEntry {
    node: TypedNode,
    table: u64,
}

#[expect(
    clippy::indexing_slicing,
    reason = "Operand indices reference completed layers, whose entries are all initialized, as in generate."
)]
fn typed_to_expr(node: &TypedNode, entries: &[TypedEntry]) -> Expr {
    let child = |index: usize| Box::new(typed_to_expr(&entries[index].node, entries));
    match node {
        TypedNode::Lit(value) => Expr::Lit(*value),
        TypedNode::Var(index) => Expr::Var(*index),
        TypedNode::Pred(index, value) => Expr::Is(*index, value.clone()),
        TypedNode::Not(index) => Expr::Not(child(*index)),
        TypedNode::And(left, right) => Expr::And(child(*left), child(*right)),
        TypedNode::Or(left, right) => Expr::Or(child(*left), child(*right)),
    }
}

fn typed_row_table(rows: &[Vec<Value>], index: usize, expected: &Value) -> u64 {
    rows.iter().enumerate().fold(0, |table, (row, input)| {
        let Some(value) = input.get(index) else {
            panic!("variable index {index} must be below parameter count");
        };
        table | (u64::from(value == expected) << row)
    })
}

#[expect(
    clippy::indexing_slicing,
    reason = "Operand indices reference completed layers, whose entries are all initialized, as in generate."
)]
fn typed_table(node: &TypedNode, entries: &[TypedEntry], rows: &[Vec<Value>], mask: u64) -> u64 {
    match node {
        TypedNode::Lit(false) => 0,
        TypedNode::Lit(true) => mask,
        TypedNode::Var(index) => typed_row_table(rows, *index, &Value::Bool(true)),
        TypedNode::Pred(index, value) => typed_row_table(rows, *index, value),
        TypedNode::Not(index) => !entries[*index].table & mask,
        TypedNode::And(left, right) => entries[*left].table & entries[*right].table,
        TypedNode::Or(left, right) => entries[*left].table | entries[*right].table,
    }
}

fn typed_leaves(types: &[Ty]) -> Vec<TypedNode> {
    [TypedNode::Lit(false), TypedNode::Lit(true)]
        .into_iter()
        .chain(types.iter().enumerate().filter_map(|(index, ty)| match ty {
            Ty::Bool => Some(TypedNode::Var(index)),
            Ty::Option(_) | Ty::Enum { .. } | Ty::Int { .. } => None,
        }))
        .collect()
}

fn typed_predicates(types: &[Ty]) -> Vec<TypedNode> {
    types
        .iter()
        .enumerate()
        .flat_map(|(index, ty)| match ty {
            Ty::Bool => Vec::new(),
            Ty::Option(_) | Ty::Enum { .. } | Ty::Int { .. } => ty
                .values()
                .into_iter()
                .map(|value| TypedNode::Pred(index, value))
                .collect(),
        })
        .collect()
}

/// Enumerate bounded Boolean expressions over typed parameters, for
/// signatures that are not all-Boolean. The domain is the cartesian
/// product of the parameter types' values (at most 64 rows), and each
/// expression's behavior is a bitset over those rows.
///
/// Size-one leaves are the Boolean literals and the Boolean parameters.
/// A point predicate `param == literal` counts as three nodes and is
/// visited at size three, before negations and binary expressions of
/// that size. Otherwise the visiting order mirrors [`generate`]: by
/// increasing node count, negations in operand order, then binary
/// expressions by increasing left operand size, left operand order,
/// and right operand order, visiting AND before OR for each pair. The
/// limit counts expressions before behavior deduplication.
///
/// # Panics
///
/// Panics if the parameter count is outside 1 through 4 or the domain
/// has more than 64 rows. The frontend rejects both beforehand.
#[expect(
    clippy::indexing_slicing,
    reason = "Completed layers append entries and offset boundaries together, as in generate. Operand sizes reference completed layers, whose ranges contain only initialized entries."
)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "The guards bound rows to at most 64, so shifts stay below the u64 width. Layer partitions subtract only positive sizes from a larger size, and the count increments only below the cap."
)]
pub fn generate_typed(types: &[Ty], max_nodes: usize, max_candidates: usize) -> CandidateSpace {
    assert!(
        (1..=4).contains(&types.len()),
        "parameter count must be 1 through 4, got {}",
        types.len()
    );
    let rows = assignments(types);
    assert!(
        rows.len() <= 64,
        "domain must have at most 64 rows, got {}",
        rows.len()
    );
    let mask = if rows.len() == 64 {
        u64::MAX
    } else {
        (1_u64 << rows.len()) - 1
    };
    let mut space = CandidateSpace {
        arity: types.len(),
        max_nodes,
        max_candidates,
        domain_size: rows.len(),
        candidates: Vec::new(),
        truncated: false,
        generated_count: 0,
    };
    let leaves = typed_leaves(types);
    let predicates = typed_predicates(types);
    let mut entries = Vec::<TypedEntry>::new();
    let mut offsets = vec![0];
    let mut seen = HashSet::new();

    for size in 1..=max_nodes {
        let mut layer = Vec::new();
        let nodes: Box<dyn Iterator<Item = TypedNode>> = if size == 1 {
            Box::new(leaves.clone().into_iter())
        } else {
            let indices = |size| offsets[size - 1]..offsets[size];
            let atoms: Box<dyn Iterator<Item = TypedNode>> = if size == 3 {
                Box::new(predicates.clone().into_iter())
            } else {
                Box::new(std::iter::empty())
            };
            let unary = indices(size - 1).map(TypedNode::Not);
            let binary = (1..size - 1).flat_map(move |left_size| {
                let right = indices(size - 1 - left_size);
                indices(left_size).flat_map(move |left| {
                    right.clone().flat_map(move |right| {
                        [TypedNode::And(left, right), TypedNode::Or(left, right)]
                    })
                })
            });
            Box::new(atoms.chain(unary).chain(binary))
        };
        for node in nodes {
            if space.generated_count == max_candidates {
                space.truncated = true;
                return space;
            }
            let table = typed_table(&node, &entries, &rows, mask);
            if seen.insert(table) {
                space.candidates.push(typed_to_expr(&node, &entries));
            }
            // Duplicate tables still occupy their structural position and count toward the cap.
            layer.push(TypedEntry { node, table });
            space.generated_count += 1;
        }
        entries.extend(layer);
        offsets.push(entries.len());
    }
    space
}
