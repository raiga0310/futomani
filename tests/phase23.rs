//! Top-level `use` items, shebangs, module docs, and lint attributes.
//!
//! The five acceptance pairs live under `tests/fixtures/phase23-wishlist`.
//! A `use` item is ignored and does not resolve a type name. Inner
//! documentation and `allow` / `warn` / `deny` / `forbid` are ignored.
//! Any other inner attribute keeps the historical file-attribute reason.
//! `const`, `static`, `trait`, and `mod` stay rejected. An `impl`
//! block is skipped, like a `use` item: Phase 36 reads associated
//! functions from it, and a free function beside an impl still parses.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use futomani::{
    analyzer::{Analysis, Check, analyze_primary},
    anchored::{AnchoredEvidence, ReasonTag},
    contract::{
        DiagnosticStatus::{self, Satisfied, Unknown, Unsupported},
        SkippedTest, TestCase,
    },
    frontend::{
        FrontendError, ParsedImplementation, parse_function, parse_implementation, parse_tests,
    },
};

const FILE_ATTRIBUTE: &str = "file attributes and shebangs are unsupported";

const TEEN_IMPL: &str = "fn is_teen(age: i64) -> bool {\n    age >= 13 && age <= 19\n}\n";

const TEEN_TESTS: &str = "\
#[test]
fn teen_cases() {
    assert!(!is_teen(12));
    assert!(is_teen(13));
    assert!(is_teen(19));
    assert!(!is_teen(20));
}
";

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase23-wishlist")
        .join(case)
        .join(file)
}

fn wishlist(case: &str, file: &str) -> String {
    let path = wishlist_path(case, file);
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {}: {error}", path.display()))
}

struct Run {
    analysis: Analysis,
    source: String,
    text: String,
    cases: Vec<TestCase>,
    skipped: Vec<SkippedTest>,
    body_error: Option<String>,
}

fn acceptance(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    diagnose_sources(&source, &tests, function, Some(case))
}

fn diagnose_sources(source: &str, tests: &str, function: &str, case: Option<&str>) -> Run {
    let mut implementation = parse_implementation(source, function)
        .unwrap_or_else(|error| panic!("parse {function}: {error}"));
    let parsed = parse_tests(tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("parse tests for {function}: {error}"));
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains for {function}: {error}"));
    let analysis = diagnose_parsed(&implementation, &parsed.cases, &parsed.skipped);
    let text = case.map_or_else(String::new, |case| {
        cli(
            &wishlist_path(case, "impl.rs"),
            &wishlist_path(case, "tests.rs"),
            function,
        )
    });
    Run {
        analysis,
        source: implementation.signature.rust_source(),
        text,
        cases: parsed.cases,
        skipped: parsed.skipped,
        body_error: implementation.body.err().map(|error| error.to_string()),
    }
}

fn diagnose_parsed(
    implementation: &ParsedImplementation,
    cases: &[TestCase],
    skipped: &[SkippedTest],
) -> Analysis {
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        cases,
        skipped,
        7,
        100_000,
    )
}

fn cli(implementation: &Path, tests: &Path, function: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--tests")
        .arg(tests)
        .arg("--function")
        .arg(function)
        .args(["--color", "never"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "status: {:?}\nstderr: {}\nstdout: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn file_attribute(source: &str) -> bool {
    match parse_implementation(source, "is_teen") {
        Err(FrontendError::Unsupported(reason)) => reason == FILE_ATTRIBUTE,
        other => panic!("expected the file-attribute reason, got {other:?}"),
    }
}

fn anchored_status(check: Option<&Check<AnchoredEvidence>>) -> Option<DiagnosticStatus> {
    check.map(|check| check.status)
}

fn same_teen_verdict(case: &str) {
    let bare = diagnose_sources(TEEN_IMPL, TEEN_TESTS, "is_teen", None);
    let run = acceptance(case, "is_teen");
    assert_eq!(run.source, bare.source, "{case}");
    assert_eq!(run.source, "fn is_teen(age: i64) -> bool");
    assert_eq!(run.cases, bare.cases, "{case}");
    assert!(run.skipped.is_empty(), "{case}: {:?}", run.skipped);
    assert_eq!(run.cases.len(), 4, "{case}");
    assert!(run.body_error.is_none(), "{case}: {:?}", run.body_error);
    assert_eq!(
        run.analysis.consistency.status, bare.analysis.consistency.status,
        "{case}"
    );
    assert_eq!(
        run.analysis.anchored_feasibility.status, bare.analysis.anchored_feasibility.status,
        "{case}"
    );
    assert_eq!(
        anchored_status(run.analysis.type_determination.as_ref()),
        anchored_status(bare.analysis.type_determination.as_ref()),
        "{case}"
    );
    assert_eq!(
        anchored_status(run.analysis.coordinate_determination.as_ref()),
        anchored_status(bare.analysis.coordinate_determination.as_ref()),
        "{case}"
    );
    assert_eq!(
        run.analysis.implementation_conformance.status,
        bare.analysis.implementation_conformance.status,
        "{case}"
    );
    assert_eq!(
        run.analysis.decomposition, bare.analysis.decomposition,
        "{case}"
    );
    assert!(run.analysis.decomposition.complete, "{case}");
    assert_eq!(run.analysis.consistency.status, Satisfied, "{case}");
    assert_eq!(
        run.analysis.anchored_feasibility.status, Satisfied,
        "{case}"
    );
    assert_eq!(
        anchored_status(run.analysis.type_determination.as_ref()),
        Some(Satisfied),
        "{case}"
    );
    assert_eq!(
        anchored_status(run.analysis.coordinate_determination.as_ref()),
        Some(Satisfied),
        "{case}"
    );
    assert_eq!(
        run.analysis.implementation_conformance.status, Satisfied,
        "{case}"
    );
    assert!(
        run.text.contains("Signature: fn is_teen(age: i64) -> bool"),
        "{case}: {}",
        run.text
    );
    assert!(
        run.text.contains("A1. Test Consistency:"),
        "{case}: {}",
        run.text
    );
    assert!(!run.text.contains(FILE_ATTRIBUTE), "{case}: {}", run.text);
}

#[test]
fn module_docs_and_an_unused_import_reach_a_verdict() {
    same_teen_verdict("u_doc");
}

#[test]
fn module_docs_on_the_tests_file_are_read() {
    same_teen_verdict("u_tests_doc");
}

#[test]
fn an_allow_attribute_reaches_a_verdict() {
    same_teen_verdict("u_allow");
}

#[test]
fn a_feature_attribute_keeps_the_historical_reason() {
    let source = wishlist("u_feature", "impl.rs");
    assert!(file_attribute(&source));
    let error = parse_function(&source).unwrap_err().to_string();
    assert_eq!(error, format!("Unsupported: {FILE_ATTRIBUTE}"));
    let bare = parse_function(TEEN_IMPL).unwrap();
    let tests_error = parse_tests(&source, &bare.signature)
        .unwrap_err()
        .to_string();
    assert_eq!(tests_error, format!("Unsupported: {FILE_ATTRIBUTE}"));
    let text = cli(
        &wishlist_path("u_feature", "impl.rs"),
        &wishlist_path("u_feature", "tests.rs"),
        "is_teen",
    );
    assert!(text.contains(FILE_ATTRIBUTE), "{text}");
    assert!(text.contains("Signature: unavailable"), "{text}");
    assert!(!text.contains("A1. Test Consistency:"), "{text}");
}

#[test]
fn binary_coded_decimal_passes_the_module_doc_and_keeps_its_signature() {
    let run = acceptance("u_bcd", "binary_coded_decimal");
    assert_eq!(run.source, "fn binary_coded_decimal(number: i32) -> String");
    let body_error = run.body_error.expect("the body stays an extraction limit");
    assert!(
        body_error.contains("expected a literal, a parameter of the return type, arithmetic, an if expression, or a match expression in the function body"),
        "{body_error}"
    );
    assert!(!body_error.contains(FILE_ATTRIBUTE), "{body_error}");
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Unknown);
    assert_eq!(
        run.analysis.anchored_feasibility.reason_tag,
        Some(ReasonTag::ExtractionLimit)
    );
    let partition = run
        .analysis
        .partition_determination
        .as_ref()
        .expect("a String return uses partition determination");
    assert_eq!(partition.status, Unknown);
    assert_eq!(partition.reason_tag, Some(ReasonTag::ExtractionLimit));
    assert_eq!(run.analysis.implementation_conformance.status, Unsupported);
    assert!(run.skipped.is_empty(), "{:?}", run.skipped);
    assert_eq!(run.cases.len(), 25, "{:?}", run.cases);
    assert!(
        run.text
            .contains("Signature: fn binary_coded_decimal(number: i32) -> String"),
        "{}",
        run.text
    );
    assert!(run.text.contains("A1. Test Consistency:"), "{}", run.text);
    assert!(!run.text.contains(FILE_ATTRIBUTE), "{}", run.text);
    assert!(!run.text.contains("Signature: unavailable"), "{}", run.text);
}

#[test]
fn shebang_inner_docs_and_lint_levels_are_ignored() {
    let source = "\
#!/usr/bin/env rust-script
//! Line documentation.
/*! Block documentation. */
#![doc = \"name-value documentation\"]
#![allow(dead_code)]
#![warn(unused)]
#![deny(unused_imports)]
#![forbid(unsafe_code)]
use std::cmp::Ordering;
pub use std::fmt::Write;

fn is_teen(age: i64) -> bool {
    age >= 13 && age <= 19
}
";
    let function = parse_function(source).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        function.signature.rust_source(),
        "fn is_teen(age: i64) -> bool"
    );
    let parsed = parse_implementation(source, "is_teen").unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        parsed.signature.rust_source(),
        "fn is_teen(age: i64) -> bool"
    );
    assert!(parsed.body.is_ok());
}

#[test]
fn other_inner_attributes_keep_the_historical_reason() {
    for source in [
        "#![feature(never_type)]\nfn is_teen(age: i64) -> bool { true }\n",
        "#![doc(hidden)]\nfn is_teen(age: i64) -> bool { true }\n",
        "#![expect(dead_code)]\nfn is_teen(age: i64) -> bool { true }\n",
        "#![cfg_attr(test, allow(dead_code))]\nfn is_teen(age: i64) -> bool { true }\n",
        "#![recursion_limit = \"256\"]\nfn is_teen(age: i64) -> bool { true }\n",
        "#![allow]\nfn is_teen(age: i64) -> bool { true }\n",
        "#!/usr/bin/env rust-script\n#![feature(never_type)]\nfn is_teen(age: i64) -> bool { true }\n",
    ] {
        assert!(file_attribute(source), "{source}");
    }
}

#[test]
fn a_use_item_does_not_resolve_a_type_name() {
    let aliased = "\
use crate::Color as Shade;

enum Color { Red, Blue }

fn is_red(c: Shade) -> bool {
    matches!(c, Color::Red)
}
";
    let plain = "\
enum Color { Red, Blue }

fn is_red(c: Shade) -> bool {
    matches!(c, Color::Red)
}
";
    let with_use = parse_implementation(aliased, "is_red")
        .unwrap_err()
        .to_string();
    let without = parse_implementation(plain, "is_red")
        .unwrap_err()
        .to_string();
    assert_eq!(with_use, without);
    assert!(
        with_use.contains(
            "expected an unannotated bool, Option<bool>, &str, declared enum, or integer parameter"
        ),
        "{with_use}"
    );

    let local = "\
use std::cmp::Ordering;

enum Color { Red, Blue }

fn is_red(c: Color) -> bool {
    matches!(c, Color::Red)
}
";
    let parsed = parse_implementation(local, "is_red").unwrap_or_else(|error| panic!("{error}"));
    assert!(parsed.body.is_ok(), "{:?}", parsed.body);
}

#[test]
fn other_top_level_items_stay_rejected() {
    let reason = "expected only top-level functions, enum declarations, and struct declarations";
    for source in [
        "const N: i64 = 1;\nfn f(a: bool) -> bool { a }\n",
        "static N: i64 = 1;\nfn f(a: bool) -> bool { a }\n",
        "trait T {}\nfn f(a: bool) -> bool { a }\n",
        "mod m {}\nfn f(a: bool) -> bool { a }\n",
    ] {
        let error = parse_implementation(source, "f").unwrap_err().to_string();
        assert!(error.contains(reason), "{source}: {error}");
    }
    let single = "\
use std::cmp::Ordering;
const N: i64 = 1;
fn f(a: bool) -> bool { a }
";
    let error = parse_function(single).unwrap_err().to_string();
    assert!(
        error.contains("expected a file containing exactly one function"),
        "{error}"
    );
    let two = "\
use std::cmp::Ordering;
fn f(a: bool) -> bool { a }
fn g(a: bool) -> bool { a }
";
    let error = parse_function(two).unwrap_err().to_string();
    assert!(
        error.contains("expected a file containing exactly one function"),
        "{error}"
    );
}

#[test]
fn impl_blocks_are_skipped_like_use_items() {
    // Phase 36 reverses the earlier pin on purpose. An impl is not a
    // free function, and it must not make the free function beside it
    // unavailable.
    for source in [
        "impl Drop for () {}\nfn f(a: bool) -> bool { a }\n",
        "use std::cmp::Ordering;\nimpl Drop for () {}\nfn f(a: bool) -> bool { a }\n",
        "struct S { v: bool }\nimpl S { fn g(a: bool) -> bool { a } }\nfn f(a: bool) -> bool { a }\n",
    ] {
        let parsed =
            parse_implementation(source, "f").unwrap_or_else(|error| panic!("{source}: {error}"));
        assert!(parsed.body.is_ok(), "{source}: {:?}", parsed.body);
    }
}

#[test]
fn inert_attributes_on_the_function_are_ignored() {
    // A doc comment is an attribute in Rust syntax, and real code
    // carries one on most public functions; it cannot change what
    // the function computes, so it is read past.
    let source = "/// Function documentation.\n#[must_use]\nfn f(a: bool) -> bool { a }\n";
    let parsed = parse_function(source).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(parsed.signature.name(), "f");
}

#[test]
fn a_meaningful_attribute_on_the_function_stays_unsupported() {
    let source = "#[cfg(test)]\nfn f(a: bool) -> bool { a }\n";
    let error = parse_function(source).unwrap_err().to_string();
    assert!(
        error.contains("attributes on Boolean functions are unsupported"),
        "{error}"
    );
}
