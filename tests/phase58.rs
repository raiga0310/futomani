//! Phase 58: a map-state type the state route declines is still
//! discovered (D75).
//!
//! `method_refs` and `out_of_scope_receivers` used to skip every
//! struct with a `HashMap` or `BTreeMap` field, on the theory that
//! the state route keeps it. When the state route declined the type
//! (a `Vec` field here), the method vanished from every route and
//! the report said the project has no such function. Route order
//! already gives the state route first claim, so the skip only hid
//! methods: a `Scanner`-shaped `&mut` method now reaches the honest
//! receiver boundary, and a `Heap`-shaped `&self` method is a
//! method-route candidate.

use futomani::frontend::{method_types, receiver_out_of_scope};

const SCANNER: &str = "\
use std::collections::HashMap;

pub struct Scanner {
    keywords: HashMap<String, i64>,
    tokens: Vec<String>,
    current: usize,
}

impl Scanner {
    pub fn add_token(&mut self, kind: i64) {
        self.current += 1;
    }
}
";

const HEAP: &str = "\
use std::collections::HashMap;

pub struct Heap {
    objects: HashMap<i64, String>,
    roots: Vec<i64>,
    next_id: i64,
}

impl Heap {
    pub fn children(&self, id: i64) -> i64 {
        self.next_id
    }
}
";

#[test]
fn a_map_state_mut_method_reaches_the_receiver_boundary() {
    let reason = receiver_out_of_scope(SCANNER, "add_token", None)
        .expect("the &mut method is discovered, not hidden");
    assert!(reason.contains("Scanner::add_token"), "{reason}");
    assert!(reason.contains("&mut self"), "{reason}");
}

#[test]
fn a_map_state_shared_method_is_a_method_candidate() {
    assert_eq!(method_types(HEAP, "children"), ["Heap"]);
    assert_eq!(receiver_out_of_scope(HEAP, "children", None), None);
}
