//! Sequential `let` bindings in implementation bodies.

use std::fs;

use contract_lens::frontend::parse_implementation;

fn wishlist(case: &str, file: &str) -> String {
    let path = format!("../.scratch/phase25-wishlist/{case}/{file}");
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {path}: {error}"))
}

#[test]
fn sequential_lets_and_terminal_return_are_read() {
    for (case, function) in [
        ("letrate", "rate"),
        ("letteen", "is_teen"),
        ("letchain", "clamp_label"),
        ("letreturn", "sign"),
    ] {
        let implementation = parse_implementation(&wishlist(case, "impl.rs"), function)
            .unwrap_or_else(|error| panic!("parse {case}: {error}"));
        assert!(
            implementation.body.is_ok(),
            "{case}: {:?}",
            implementation.body
        );
    }
}

#[test]
fn unsupported_statements_remain_extraction_limits() {
    for (case, function) in [("letmut", "bump"), ("letloop", "sum_to")] {
        let implementation = parse_implementation(&wishlist(case, "impl.rs"), function)
            .unwrap_or_else(|error| panic!("parse {case}: {error}"));
        let error = implementation
            .body
            .expect_err("unsupported statements must remain extraction limits")
            .to_string();
        assert!(
            error.contains("expected a single tail expression in the function body"),
            "{case}: {error}"
        );
    }
}
