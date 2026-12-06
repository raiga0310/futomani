//! Phase 41: isomorphic variant merging and size subspaces (D57).
//!
//! Variants no atom names share one behavior evaluation. Witnesses stay
//! per variant, so the unwitnessed report is one equivalence class plus
//! any named variant the tests still miss. A candidate cap demotes only
//! the expression size it cuts; finished sizes keep their representative.

use std::fs;

use futomani::{
    analyzer::{Analysis, SufficiencyEvidence, analyze, analyze_primary},
    candidate::generate,
    contract::DiagnosticStatus::{Satisfied, Unknown, Violated},
    frontend::{parse_embedded_tests, parse_implementation, parse_tests},
};

struct Run {
    analysis: Analysis,
}

fn wishlist(file: &str) -> String {
    let path = format!("tests/fixtures/phase41-wishlist/undistinguished-variants/{file}");
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {path}: {error}"))
}

fn diagnose() -> Run {
    let source = wishlist("impl.rs");
    let tests = wishlist("tests.rs");
    let mut implementation = parse_implementation(&source, "is_operator")
        .unwrap_or_else(|error| panic!("parse: {error}"));
    let mut parsed = parse_tests(&tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("tests: {error}"));
    if let Ok(embedded) = parse_embedded_tests(&source, &implementation.signature) {
        parsed.cases.extend(embedded.cases);
        parsed.skipped.extend(embedded.skipped);
    }
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains: {error}"));
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    );
    Run { analysis }
}

fn evidence_lines(run: &Run) -> Vec<String> {
    run.analysis
        .type_determination
        .as_ref()
        .map(|check| check.evidence.lines.clone())
        .unwrap_or_default()
}

#[test]
fn undistinguished_variants_share_one_unwitnessed_class() {
    let run = diagnose();
    let lines = evidence_lines(&run);
    let text = lines.join("\n");
    assert!(run.analysis.decomposition.complete, "{text}");
    assert_eq!(run.analysis.decomposition.cell_count, Some(47), "{text}");
    assert_eq!(run.analysis.consistency.status, Satisfied, "{text}");
    assert_eq!(
        run.analysis.anchored_feasibility.status, Satisfied,
        "{text}"
    );
    assert_eq!(
        run.analysis
            .type_determination
            .as_ref()
            .map(|check| check.status),
        Some(Violated),
        "{text}"
    );
    assert_eq!(
        run.analysis
            .coordinate_determination
            .as_ref()
            .map(|check| check.status),
        Some(Satisfied),
        "{text}"
    );
    assert_eq!(
        run.analysis.implementation_conformance.status, Satisfied,
        "{text}"
    );

    let axes = run.analysis.decomposition.axes.as_ref().expect("axes");
    let segments = &axes.first().expect("the variant axis").segments;
    let cells = run.analysis.decomposition.cells.as_ref().expect("cells");
    assert_eq!(segments.len(), 47);
    assert_eq!(cells.len(), 47);
    let witnessed: Vec<_> = cells
        .iter()
        .zip(segments)
        .filter(|(cell, _)| cell.witnessed)
        .map(|(_, segment)| segment.label.as_str())
        .collect();
    assert_eq!(
        witnessed,
        ["t = Token::Comma", "t = Token::Minus"],
        "only the two tested variants are witnessed"
    );

    let unnamed_unwitnessed: Vec<_> = cells
        .iter()
        .zip(segments)
        .filter(|(cell, segment)| {
            !cell.witnessed
                && !segment.label.ends_with("Token::Minus")
                && !segment.label.ends_with("Token::Plus")
        })
        .map(|(_, segment)| segment.label.as_str())
        .collect();
    assert_eq!(unnamed_unwitnessed.len(), 44);

    let grouped: Vec<_> = lines
        .iter()
        .filter(|line| line.contains("equivalent variants"))
        .collect();
    assert_eq!(grouped.len(), 1, "{text}");
    let group = grouped[0];
    assert!(
        group.starts_with("Unwitnessed cell: t = Token::LeftParen "),
        "{group}"
    );
    assert!(group.contains("44 equivalent variants"), "{group}");
    for label in &unnamed_unwitnessed {
        assert!(group.contains(*label), "missing {label} in {group}");
    }
    for excluded in ["Token::Comma", "Token::Minus", "Token::Plus"] {
        assert!(!group.contains(excluded), "{excluded} in {group}");
    }
    assert!(
        lines
            .iter()
            .any(|line| line == "Unwitnessed cell: t = Token::Plus")
    );
    assert!(
        lines
            .iter()
            .any(|line| line == "Suggested input: is_operator(Token::Plus)")
    );
    assert!(
        lines
            .iter()
            .any(|line| line == "Suggested input: is_operator(Token::LeftParen)")
    );
    assert_eq!(
        lines
            .iter()
            .filter(|line| line.starts_with("Unwitnessed cell:"))
            .count(),
        2,
        "{text}"
    );
}

fn inspect(source: &str, tests: &str, nodes: usize, cap: usize) -> Analysis {
    let mut implementation = parse_implementation(source, "f").unwrap();
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    implementation.finalize_domains(&parsed.cases).unwrap();
    let space = generate(implementation.signature.arity(), nodes, cap);
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        &space,
    )
}

#[test]
fn a_finished_size_keeps_its_representative_when_a_later_size_is_cut() {
    let result = inspect(
        "fn f(a: bool) -> bool { a }",
        "#[test] fn cases() { assert_eq!(f(true), true); assert_eq!(f(false), false); }",
        2,
        3,
    );
    assert!(result.metadata.truncated);
    assert_eq!(result.realisability.status, Satisfied);
    assert_eq!(result.sufficiency.status, Unknown);
    let Some(SufficiencyEvidence::Unique(example)) = &result.sufficiency.evidence else {
        panic!(
            "the finished size's representative should stay, got {:?}",
            result.sufficiency
        );
    };
    assert_eq!(example.body, "a");
    let reason = result
        .sufficiency
        .reason
        .as_deref()
        .expect("the open size is named");
    assert!(reason.contains("Size 2"), "{reason}");
    assert!(reason.contains("demoted"), "{reason}");
}

#[test]
fn a_cut_inside_the_first_size_still_drops_the_representative() {
    let result = inspect(
        "fn f(a: bool) -> bool { a }",
        "#[test] fn cases() { assert_eq!(f(true), true); }",
        2,
        2,
    );
    assert!(result.metadata.truncated);
    assert_eq!(result.realisability.status, Satisfied);
    assert_eq!(result.sufficiency.status, Unknown);
    assert!(result.sufficiency.evidence.is_none());
    assert_eq!(
        result.sufficiency.reason.as_deref(),
        Some("The candidate exploration limit was reached before enumeration finished.")
    );
}
