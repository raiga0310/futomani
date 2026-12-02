//! Anchored verdicts for the Phase 8 acceptance cases.
//!
//! The leap-year, discount, and status sources are the wishlist files
//! under `../.scratch/phase8-wishlist`. The teen and senior cases are
//! written here.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use contract_lens::{
    analyzer::{Analysis, Check, analyze_primary},
    anchored::{AnchoredEvidence, ReasonTag},
    contract::DiagnosticStatus::{Satisfied, Unknown, Violated},
    frontend::{parse_implementation, parse_tests},
    ir::Value,
    report::write_text,
};

fn wishlist(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase8-wishlist")
        .join(name);
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {}: {error}", path.display()))
}

fn wishlist_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase8-wishlist")
        .join(name)
}

fn diagnose(source: &str, tests: &str, target: &str) -> Analysis {
    let mut implementation = parse_implementation(source, target)
        .unwrap_or_else(|error| panic!("parse {target}: {error}"));
    let parsed = parse_tests(tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("parse tests for {target}: {error}"));
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains for {target}: {error}"));
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    )
}

fn report(analysis: &Analysis) -> String {
    let mut out = Vec::new();
    write_text(&mut out, analysis).unwrap();
    String::from_utf8(out).unwrap()
}

fn evidence(check: &contract_lens::analyzer::Check<AnchoredEvidence>) -> String {
    check.evidence.lines.join("\n")
}

fn require<'a>(
    check: Option<&'a Check<AnchoredEvidence>>,
    name: &str,
) -> &'a Check<AnchoredEvidence> {
    check.unwrap_or_else(|| panic!("{name} must be present"))
}

#[test]
fn leap_year_cells_are_fully_determined() {
    let result = diagnose(
        &wishlist("leap_impl.rs"),
        &wishlist("leap_tests.rs"),
        "is_leap_year",
    );
    assert!(result.decomposition.complete);
    assert_eq!(result.decomposition.cell_count, Some(4));
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(result.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(result.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(result.partition_determination.is_none());
    assert_eq!(result.implementation_conformance.status, Satisfied);

    let text = cli(
        &wishlist_path("leap_impl.rs"),
        &wishlist_path("leap_tests.rs"),
        "is_leap_year",
        &[],
    );
    assert!(
        text.contains("A2. Anchored feasibility: Satisfied"),
        "{text}"
    );
    assert!(text.contains("B1. Type determination: Satisfied"), "{text}");
    assert!(
        text.contains("B2. Coordinate determination: Satisfied"),
        "{text}"
    );
    assert!(
        text.contains("C. Implementation–Test Conformance: Satisfied"),
        "{text}"
    );
}

#[test]
fn discount_rate_reports_unwitnessed_cells_and_the_slack_at_65() {
    let source = wishlist("discount_impl.rs");
    assert!(
        source.contains("#[derive"),
        "the wishlist implementation must keep its derive"
    );
    let result = diagnose(&source, &wishlist("discount_tests.rs"), "discount_rate");
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert!(result.type_determination.is_none());
    assert_eq!(result.decomposition.cell_count, Some(9));
    let partition = require(result.partition_determination.as_ref(), "partition");
    assert_eq!(partition.status, Violated);
    let lines = evidence(partition);
    assert!(lines.contains("Tier::Pro"), "{lines}");
    assert!(lines.contains("age < 18"), "{lines}");
    assert!(lines.contains("Tier::Premium"), "{lines}");
    assert!(lines.contains("age >= 65"), "{lines}");
    assert!(lines.contains("discount_rate(17, Tier::Pro)"), "{lines}");
    assert!(
        lines.contains("discount_rate(65, Tier::Premium)"),
        "{lines}"
    );
    assert!(
        lines.contains("Boundary at 65 on age: 1 undetermined point {65}."),
        "{lines}"
    );
    assert!(lines.contains("discount_rate(65, Tier::Free)"), "{lines}");
    assert!(
        lines.contains("Boundary at 18 on age: 19 undetermined points."),
        "{lines}"
    );
    assert!(lines.contains("discount_rate(18, Tier::Free)"), "{lines}");
    assert!(lines.contains("discount_rate(17, Tier::Free)"), "{lines}");
    assert!(lines.contains("discount_rate(19, Tier::Free)"), "{lines}");
    assert!(
        lines.contains("outside this check"),
        "the partition scope must stay visible: {lines}"
    );
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn badge_leaves_the_other_string_unwitnessed() {
    let result = diagnose(
        &wishlist("status_impl.rs"),
        &wishlist("status_tests.rs"),
        "badge",
    );
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert_eq!(result.decomposition.cell_count, Some(3));
    let partition = require(result.partition_determination.as_ref(), "partition");
    assert_eq!(partition.status, Violated);
    let lines = evidence(partition);
    assert!(
        lines.contains("status is neither \"paid\" nor \"pending\""),
        "{lines}"
    );
    assert!(lines.contains("badge(\"other\")"), "{lines}");
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

const TEEN: &str = "fn is_teen(age: i64) -> bool { age >= 13 && age <= 19 }";

#[test]
fn teen_without_boundary_tests_leaves_thirteen_and_the_upper_pair() {
    let tests = "#[test] fn cases() {
        assert_eq!(is_teen(14), true);
        assert_eq!(is_teen(15), true);
        assert_eq!(is_teen(16), true);
        assert_eq!(is_teen(17), true);
        assert_eq!(is_teen(18), true);
        assert_eq!(is_teen(10), false);
        assert_eq!(is_teen(11), false);
        assert_eq!(is_teen(12), false);
        assert_eq!(is_teen(21), false);
        assert_eq!(is_teen(25), false);
    }";
    let result = diagnose(TEEN, tests, "is_teen");
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(result.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    let coordinate = require(result.coordinate_determination.as_ref(), "B2");
    assert_eq!(coordinate.status, Violated);
    let lines = evidence(coordinate);
    assert!(lines.contains("{13}"), "{lines}");
    assert!(lines.contains("{19, 20}"), "{lines}");
    assert!(lines.contains("is_teen(13)"), "{lines}");
    assert!(lines.contains("is_teen(19)"), "{lines}");
    assert!(lines.contains("is_teen(20)"), "{lines}");
    assert_eq!(result.implementation_conformance.status, Satisfied);
    let text = report(&result);
    assert!(
        text.contains("B2. Coordinate determination: Violated"),
        "{text}"
    );
}

#[test]
fn teen_conflict_inside_one_cell_fails_anchored_feasibility() {
    let tests = "#[test] fn cases() {
        assert_eq!(is_teen(14), true);
        assert_eq!(is_teen(15), false);
    }";
    let result = diagnose(TEEN, tests, "is_teen");
    assert_eq!(result.consistency.status, Satisfied);
    assert_eq!(result.anchored_feasibility.status, Violated);
    let lines = evidence(&result.anchored_feasibility);
    assert!(lines.contains("incompatible values"), "{lines}");
    assert!(lines.contains("13 <= age <= 19"), "{lines}");
    let type_check = require(result.type_determination.as_ref(), "B1");
    let coordinate = require(result.coordinate_determination.as_ref(), "B2");
    assert_eq!(type_check.status, Unknown);
    assert_eq!(coordinate.status, Unknown);
    assert_eq!(type_check.reason_tag, Some(ReasonTag::Undetermined));
    assert_eq!(coordinate.reason_tag, Some(ReasonTag::Undetermined));
    assert!(
        type_check
            .reason
            .as_deref()
            .is_some_and(|reason| reason.contains("読めたが未決定")),
        "{:?}",
        type_check.reason
    );
    assert_eq!(result.implementation_conformance.status, Violated);
    let failure = result
        .implementation_conformance
        .evidence
        .as_ref()
        .expect("15 disagrees with the body");
    assert_eq!(failure.inputs, [Value::Int(15)]);
}

#[test]
fn senior_with_only_the_false_side_tested_is_not_determined() {
    let result = diagnose(
        "fn is_senior(age: i64) -> bool { age >= 65 }",
        "#[test] fn cases() {
            assert_eq!(is_senior(30), false);
            assert_eq!(is_senior(40), false);
        }",
        "is_senior",
    );
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    let type_check = require(result.type_determination.as_ref(), "B1");
    assert_eq!(type_check.status, Violated);
    let lines = evidence(type_check);
    assert!(lines.contains("age >= 65"), "{lines}");
    assert!(lines.contains("is_senior(65)"), "{lines}");
    assert_eq!(
        require(result.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn examples_keep_sensible_anchored_verdicts() {
    let eligible = diagnose(
        include_str!("../examples/eligible/implementation.rs"),
        include_str!("../examples/eligible/tests.rs"),
        "eligible",
    );
    assert_eq!(eligible.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(eligible.type_determination.as_ref(), "eligible B1").status,
        Violated
    );
    assert_eq!(
        require(eligible.coordinate_determination.as_ref(), "eligible B2").status,
        Satisfied
    );
    assert_eq!(eligible.implementation_conformance.status, Satisfied);
    assert_eq!(eligible.metadata.input_domain_size, 4);

    let xor = diagnose(
        include_str!("../examples/xor/implementation.rs"),
        include_str!("../examples/xor/tests.rs"),
        "xor",
    );
    assert_eq!(xor.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(xor.type_determination.as_ref(), "xor B1").status,
        Satisfied
    );
    assert_eq!(
        require(xor.coordinate_determination.as_ref(), "xor B2").status,
        Satisfied
    );
    assert_eq!(xor.implementation_conformance.status, Satisfied);

    for (source, tests, name) in [
        (
            include_str!("../examples/option/implementation.rs"),
            include_str!("../examples/option/tests.rs"),
            "is_ready",
        ),
        (
            include_str!("../examples/enum/implementation.rs"),
            include_str!("../examples/enum/tests.rs"),
            "is_red",
        ),
        (
            include_str!("../examples/bounded/implementation.rs"),
            include_str!("../examples/bounded/tests.rs"),
            "is_zero",
        ),
    ] {
        let result = diagnose(source, tests, name);
        assert_eq!(result.anchored_feasibility.status, Satisfied, "{name}");
        assert_eq!(
            require(result.type_determination.as_ref(), name).status,
            Satisfied,
            "{name}"
        );
        assert_eq!(
            require(result.coordinate_determination.as_ref(), name).status,
            Satisfied,
            "{name}"
        );
        assert_eq!(
            result.implementation_conformance.status, Satisfied,
            "{name}"
        );
    }
}

#[test]
fn class_sufficiency_does_not_change_the_anchored_verdict() {
    let implementation =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/xor/implementation.rs");
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/xor/tests.rs");
    let plain = cli(&implementation, &tests, "xor", &["--max-nodes", "5"]);
    assert!(
        plain.contains("B1. Type determination: Satisfied"),
        "{plain}"
    );
    assert!(!plain.contains("クラス十分性"), "{plain}");
    assert!(!plain.contains("Test Realisability"), "{plain}");

    let flagged = cli(
        &implementation,
        &tests,
        "xor",
        &[
            "--max-nodes",
            "5",
            "--class-sufficiency",
            "--format",
            "json",
        ],
    );
    let report: serde_json::Value = serde_json::from_str(&flagged).unwrap();
    assert_eq!(report["type_determination"]["status"], "Satisfied");
    assert_eq!(report["coordinate_determination"]["status"], "Satisfied");
    assert_eq!(report["class_sufficiency"]["note"], "B の合否は変えない");
    assert_eq!(
        report["class_sufficiency"]["realisability"]["status"],
        "Violated"
    );
    assert_eq!(report["metadata"]["truncated"], false);
    assert!(
        report["class_sufficiency"]["guarantee_scope"]
            .as_str()
            .unwrap()
            .contains("relative to C_k")
    );
}

#[test]
fn leap_year_match_matches_the_expression() {
    let expression = diagnose(
        &wishlist("leap_impl.rs"),
        &wishlist("leap_tests.rs"),
        "is_leap_year",
    );
    let matched = diagnose(
        &wishlist("leap_match_impl.rs"),
        &wishlist("leap_tests.rs"),
        "is_leap_year",
    );
    assert!(matched.decomposition.complete);
    assert_eq!(
        matched.decomposition.cell_count,
        expression.decomposition.cell_count
    );
    assert_eq!(matched.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(matched.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(matched.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert_eq!(matched.implementation_conformance.status, Satisfied);
    assert_eq!(
        matched.anchored_feasibility.status,
        expression.anchored_feasibility.status
    );
    assert_eq!(
        require(matched.type_determination.as_ref(), "match B1").status,
        require(expression.type_determination.as_ref(), "expr B1").status
    );
    assert_eq!(
        require(matched.coordinate_determination.as_ref(), "match B2").status,
        require(expression.coordinate_determination.as_ref(), "expr B2").status
    );
}

#[test]
fn teen_range_pattern_leaves_the_same_slack() {
    let tests = wishlist("teen_tests.rs");
    let expression = diagnose(TEEN, &tests, "is_teen");
    let matched = diagnose(&wishlist("teen_match_impl.rs"), &tests, "is_teen");
    assert!(matched.decomposition.complete);
    assert_eq!(
        matched.decomposition.cell_count,
        expression.decomposition.cell_count
    );
    assert_eq!(matched.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(matched.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    let coordinate = require(matched.coordinate_determination.as_ref(), "B2");
    assert_eq!(coordinate.status, Violated);
    let lines = evidence(coordinate);
    let expression_lines = evidence(require(
        expression.coordinate_determination.as_ref(),
        "expression B2",
    ));
    assert!(lines.contains("{13}"), "{lines}");
    assert!(lines.contains("{19, 20}"), "{lines}");
    assert!(lines.contains("is_teen(13)"), "{lines}");
    assert!(lines.contains("is_teen(19)"), "{lines}");
    assert!(lines.contains("is_teen(20)"), "{lines}");
    assert_eq!(lines, expression_lines);
    assert_eq!(matched.implementation_conformance.status, Satisfied);
}

#[test]
fn unreadable_match_scrutinee_is_an_extraction_limit() {
    let result = diagnose(
        "fn f(n: i64) -> bool { match n + 1 { 0 => true, _ => false } }",
        "#[test] fn cases() { assert_eq!(f(0), true); }",
        "f",
    );
    assert!(!result.decomposition.complete);
    assert_eq!(result.anchored_feasibility.status, Unknown);
    assert_eq!(
        result.anchored_feasibility.reason_tag,
        Some(ReasonTag::ExtractionLimit)
    );
    assert!(
        result
            .anchored_feasibility
            .reason
            .as_deref()
            .is_some_and(|reason| reason.contains("scrutinee")),
        "{:?}",
        result.anchored_feasibility.reason
    );
    assert_eq!(
        require(result.type_determination.as_ref(), "B1").status,
        Unknown
    );
}

#[test]
fn unreadable_match_pattern_is_an_extraction_limit() {
    let result = diagnose(
        "fn f(n: i64) -> bool { match n { [0] => true, _ => false } }",
        "#[test] fn cases() { assert_eq!(f(0), true); }",
        "f",
    );
    assert!(!result.decomposition.complete);
    assert_eq!(result.anchored_feasibility.status, Unknown);
    assert_eq!(
        result.anchored_feasibility.reason_tag,
        Some(ReasonTag::ExtractionLimit)
    );
    assert!(
        result
            .anchored_feasibility
            .reason
            .as_deref()
            .is_some_and(|reason| reason.contains("match pattern")),
        "{:?}",
        result.anchored_feasibility.reason
    );
}

#[test]
fn bool_match_covers_the_finite_axis() {
    let result = diagnose(
        "fn neg(a: bool) -> bool { match a { true => false, false => true } }",
        "#[test] fn cases() {
            assert_eq!(neg(true), false);
            assert_eq!(neg(false), true);
        }",
        "neg",
    );
    assert!(result.decomposition.complete);
    assert_eq!(result.decomposition.cell_count, Some(2));
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(result.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(
        require(result.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn enum_match_covers_every_variant() {
    let source = "enum Color { Red, Green, Blue }
        fn is_red(c: Color) -> bool {
            match c { Red => true, Green => false, Blue => false }
        }";
    let tests = "#[test] fn cases() {
        assert_eq!(is_red(Color::Red), true);
        assert_eq!(is_red(Color::Green), false);
        assert_eq!(is_red(Color::Blue), false);
    }";
    let result = diagnose(source, tests, "is_red");
    assert!(result.decomposition.complete);
    assert_eq!(result.decomposition.cell_count, Some(3));
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(result.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn non_exhaustive_enum_match_is_an_extraction_limit() {
    let result = diagnose(
        "enum Color { Red, Green, Blue }
         fn is_red(c: Color) -> bool {
             match c { Color::Red => true, Color::Green => false }
         }",
        "#[test] fn cases() { assert_eq!(is_red(Color::Red), true); }",
        "is_red",
    );
    assert!(!result.decomposition.complete);
    assert_eq!(result.anchored_feasibility.status, Unknown);
    assert_eq!(
        result.anchored_feasibility.reason_tag,
        Some(ReasonTag::ExtractionLimit)
    );
    assert!(
        result
            .anchored_feasibility
            .reason
            .as_deref()
            .is_some_and(|reason| reason.contains("do not cover")),
        "{:?}",
        result.anchored_feasibility.reason
    );
}

#[test]
fn option_some_wildcard_selects_both_some_cells() {
    let result = diagnose(
        "fn is_some(x: Option<bool>) -> bool {
            match x { Some(_) => true, None => false }
         }",
        "#[test] fn cases() {
            assert_eq!(is_some(None), false);
            assert_eq!(is_some(Some(false)), true);
            assert_eq!(is_some(Some(true)), true);
        }",
        "is_some",
    );
    assert!(result.decomposition.complete);
    assert_eq!(result.decomposition.cell_count, Some(3));
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(result.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn binding_guard_is_an_ordinary_predicate() {
    let result = diagnose(
        "fn positive_even(n: i64) -> bool {
            match n {
                x if x > 0 && x % 2 == 0 => true,
                _ => false,
            }
         }",
        "#[test] fn cases() {
            assert_eq!(positive_even(2), true);
            assert_eq!(positive_even(4), true);
            assert_eq!(positive_even(1), false);
            assert_eq!(positive_even(-1), false);
            assert_eq!(positive_even(-2), false);
        }",
        "positive_even",
    );
    assert!(result.decomposition.complete);
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Satisfied);
    assert_eq!(
        require(result.type_determination.as_ref(), "B1").status,
        Satisfied
    );
}

#[test]
fn string_literal_pattern_uses_the_string_axis() {
    let result = diagnose(
        "fn paid(status: &str) -> bool {
            match status { \"paid\" => true, _ => false }
         }",
        "#[test] fn cases() {
            assert_eq!(paid(\"paid\"), true);
            assert_eq!(paid(\"pending\"), false);
        }",
        "paid",
    );
    assert!(result.decomposition.complete);
    assert_eq!(result.decomposition.cell_count, Some(2));
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert_eq!(
        require(result.type_determination.as_ref(), "B1").status,
        Satisfied
    );
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

#[test]
fn literal_pattern_on_an_inferred_integer_is_read() {
    let result = diagnose(
        "fn is_zero(n: i64) -> bool { match n { 0 => true, _ => false } }",
        "#[test] fn cases() {
            assert_eq!(is_zero(0), true);
            assert_eq!(is_zero(1), false);
        }",
        "is_zero",
    );
    assert!(result.decomposition.complete);
    assert_eq!(result.anchored_feasibility.status, Satisfied);
    assert_eq!(result.implementation_conformance.status, Satisfied);
}

fn cli(implementation: &Path, tests: &Path, function: &str, extra: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_contract-lens"))
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--tests")
        .arg(tests)
        .arg("--function")
        .arg(function)
        .args(extra)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "status: {:?}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}
