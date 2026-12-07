//! Struct returns, and generics composed with structs.
//!
//! The six acceptance pairs live under `tests/fixtures/phase18-wishlist`.
//! A record is one return value: its fields are not input axes.
//! A generic function is monomorphized before a struct parameter is
//! expanded, including when the type parameter itself becomes a struct.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use futomani::{
    analyzer::{Analysis, analyze_primary},
    contract::{
        DiagnosticStatus::{Satisfied, Violated},
        SkippedReason,
    },
    frontend::{
        FrontendError, parse_implementation, parse_instantiated, parse_tests, return_constants,
    },
    ir::Value,
};
use serde_json::{Value as Json, json};

fn wishlist_path(case: &str, file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase18-wishlist")
        .join(case)
        .join(file)
}

fn wishlist(case: &str, file: &str) -> String {
    let path = wishlist_path(case, file);
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("read {}: {error}", path.display()))
}

struct Run {
    analysis: Analysis,
    params: Vec<String>,
    source: String,
    text: String,
    json: Json,
}

fn acceptance(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    let mut implementation = parse_implementation(&source, function)
        .unwrap_or_else(|error| panic!("parse {function}: {error}"));
    finish(case, function, &mut implementation, &tests)
}

fn acceptance_generic(case: &str, function: &str) -> Run {
    let source = wishlist(case, "impl.rs");
    let tests = wishlist(case, "tests.rs");
    let instantiated = parse_instantiated(&source, &tests, function)
        .unwrap_or_else(|error| panic!("instantiate {function}: {error}"));
    let mut implementation = instantiated.implementation;
    let mut run = finish(case, function, &mut implementation, &tests);
    let concrete = instantiated
        .instantiation
        .expect("a generic target reports its concrete signature")
        .concrete_signature;
    assert!(
        run.text
            .contains(&format!("Concrete signature: {concrete}")),
        "{}",
        run.text
    );
    assert_eq!(run.json["metadata"]["concrete_signature"], concrete);
    run.source = concrete;
    run
}

fn finish(
    case: &str,
    function: &str,
    implementation: &mut futomani::frontend::ParsedImplementation,
    tests: &str,
) -> Run {
    let parsed = parse_tests(tests, &implementation.signature)
        .unwrap_or_else(|error| panic!("parse tests for {function}: {error}"));
    implementation
        .finalize_domains(&parsed.cases)
        .unwrap_or_else(|error| panic!("domains for {function}: {error}"));
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    );
    let text = cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--color", "never"],
    );
    let json = serde_json::from_str(&cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--format", "json", "--color", "never"],
    ))
    .unwrap_or_else(|error| panic!("json for {function}: {error}"));
    assert!(
        !text.contains("クラス十分性"),
        "the default verdict does not enumerate candidates\n{text}"
    );
    Run {
        analysis,
        params: implementation.signature.params().to_vec(),
        source: implementation.signature.rust_source(),
        text,
        json,
    }
}

fn cli(implementation: &Path, tests: &Path, function: &str, extra: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_futomani"))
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
        "status: {:?}\nstderr: {}\nstdout: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn labels(run: &Run) -> Vec<String> {
    run.json["decomposition"]["cells"]
        .as_array()
        .unwrap_or_else(|| panic!("cells missing: {}", run.json))
        .iter()
        .map(|cell| {
            cell["label"]
                .as_str()
                .unwrap_or_else(|| panic!("label missing: {cell}"))
                .to_owned()
        })
        .collect()
}

fn segments(run: &Run) -> Vec<String> {
    run.json["decomposition"]["axes"]
        .as_array()
        .unwrap_or_else(|| panic!("axes missing: {}", run.json))
        .iter()
        .flat_map(|axis| {
            axis["segments"]
                .as_array()
                .unwrap_or_else(|| panic!("segments missing: {axis}"))
                .iter()
                .map(|segment| {
                    segment["label"]
                        .as_str()
                        .unwrap_or_else(|| panic!("segment label missing: {segment}"))
                        .to_owned()
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

fn witnessed(run: &Run) -> Vec<bool> {
    run.json["decomposition"]["cells"]
        .as_array()
        .unwrap_or_else(|| panic!("cells missing"))
        .iter()
        .map(|cell| cell["witnessed"].as_bool().expect("witnessed"))
        .collect()
}

fn partition_lines(run: &Run) -> String {
    run.analysis
        .partition_determination
        .as_ref()
        .expect("partition determination")
        .evidence
        .lines
        .join("\n")
}

const RECORD_SCOPE: &str = "This check decides which record sits on which cell and whether boundary positions are pinned. The value a non-constant field takes at an untested point is outside this check.";

#[test]
fn bounds_witnesses_both_records_and_leaves_the_cut_unpinned() {
    let run = acceptance("bounds", "bounds");
    assert_eq!(run.params, ["x".to_owned()]);
    assert_eq!(run.source, "fn bounds(x: i32) -> Pair");
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Satisfied);
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
    assert!(run.analysis.type_determination.is_none());
    assert_eq!(
        run.analysis
            .partition_determination
            .as_ref()
            .expect("partition")
            .status,
        Violated
    );
    // `x < 0` is printed `x < 0`. That cell is the integers `x <= -1`.
    assert_eq!(segments(&run), ["x < 0".to_owned(), "x >= 0".to_owned()]);
    assert_eq!(
        labels(&run),
        [
            "Pair { lo: x, hi: 0 }".to_owned(),
            "Pair { lo: 0, hi: x }".to_owned(),
        ]
    );
    assert_eq!(witnessed(&run), [true, true]);
    let lines = partition_lines(&run);
    assert!(
        lines.contains("Boundary at 0 on x: 7 undetermined points {-4, -3, -2, -1, 0, 1, 2}."),
        "{lines}"
    );
    assert!(lines.contains(RECORD_SCOPE), "{lines}");
    assert!(run.text.contains(RECORD_SCOPE), "{}", run.text);
    assert!(!lines.contains("Unwitnessed"), "{lines}");

    let source = wishlist("bounds", "impl.rs");
    let tests = wishlist("bounds", "tests.rs");
    let mut implementation = parse_implementation(&source, "bounds").unwrap();
    let parsed = parse_tests(&tests, &implementation.signature).unwrap();
    implementation.finalize_domains(&parsed.cases).unwrap();
    let constants = return_constants(
        &implementation.signature,
        &parsed.cases,
        &implementation.body,
    );
    assert!(
        constants
            .iter()
            .all(|value| matches!(value, Value::Record { .. })),
        "field integers are not return constants: {constants:?}"
    );
    assert_eq!(constants.len(), 2, "{constants:?}");
}

#[test]
fn bounds_one_leaves_the_negative_record_unwitnessed() {
    let run = acceptance("bounds-one", "bounds");
    assert_eq!(
        run.analysis
            .partition_determination
            .as_ref()
            .expect("partition")
            .status,
        Violated
    );
    assert_eq!(witnessed(&run), [false, true]);
    let lines = partition_lines(&run);
    assert!(lines.contains("Unwitnessed cell: x < 0"), "{lines}");
    assert!(lines.contains(RECORD_SCOPE), "{lines}");
    assert_eq!(run.analysis.anchored_feasibility.status, Satisfied);
}

#[test]
fn wrap_leaves_the_non_positive_field_unwitnessed() {
    let run = acceptance("wrap", "positive");
    assert_eq!(run.params, ["w.value".to_owned()]);
    assert_eq!(run.source, "fn positive(w: Wrap<i32>) -> bool");
    assert!(run.analysis.partition_determination.is_none());
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Satisfied);
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
    let b1 = run.analysis.type_determination.as_ref().expect("B1");
    assert_eq!(b1.status, Violated);
    let lines = b1.evidence.lines.join("\n");
    // `w.value > 0` cuts at 1, so the unwitnessed cell is `w.value <= 0`.
    assert!(lines.contains("Unwitnessed cell: w.value < 1"), "{lines}");
}

#[test]
fn wrap_generic_is_satisfied_at_the_concrete_signature() {
    let run = acceptance_generic("wrap-generic", "positive");
    assert_eq!(run.source, "fn positive(w: Wrap<i32>) -> bool");
    assert_eq!(run.params, ["w.value".to_owned()]);
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Satisfied);
    assert_eq!(
        run.analysis.type_determination.as_ref().expect("B1").status,
        Satisfied
    );
    assert_eq!(
        run.analysis
            .coordinate_determination
            .as_ref()
            .expect("B2")
            .status,
        Satisfied
    );
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
    assert!(run.analysis.partition_determination.is_none());
}

#[test]
fn check_mixed_reads_the_concrete_signature() {
    let run = acceptance_generic("check-mixed", "check");
    assert_eq!(run.source, "fn check(p: Point, x: i32) -> bool");
    assert_eq!(
        run.params,
        ["p.x".to_owned(), "p.y".to_owned(), "x".to_owned()]
    );
    assert_eq!(run.analysis.consistency.status, Satisfied);
    assert_eq!(run.analysis.anchored_feasibility.status, Satisfied);
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
    // `x == 0` is three intervals. The tests sit on 0 and 1, so `x < 0`
    // stays unwitnessed. That is the existing equality lattice.
    let b1 = run.analysis.type_determination.as_ref().expect("B1");
    assert_eq!(b1.status, Violated);
    let lines = b1.evidence.lines.join("\n");
    assert!(
        lines.contains("Unwitnessed") && lines.contains("x < 0"),
        "{lines}"
    );
}

#[test]
fn mixed_instantiations_stay_unsupported() {
    let source = wishlist("mixed-inst", "impl.rs");
    let tests = wishlist("mixed-inst", "tests.rs");
    let reason = match parse_instantiated(&source, &tests, "positive") {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(_) => panic!("i32 and i64 must not share one instantiation"),
        Err(error) => panic!("{error}"),
    };
    assert!(
        reason.contains("type parameter `T` has multiple instantiations")
            && reason.contains("i32")
            && reason.contains("i64"),
        "{reason}"
    );
    let text = cli(
        &wishlist_path("mixed-inst", "impl.rs"),
        &wishlist_path("mixed-inst", "tests.rs"),
        "positive",
        &["--color", "never", "--execute"],
    );
    assert!(
        text.contains(&reason) || text.contains("multiple instantiations"),
        "{text}"
    );
}

#[test]
fn a_field_access_assertion_is_skipped_as_an_unsupported_form() {
    let source = r"
        struct Pair { lo: i32, hi: i32 }
        fn bounds(x: i32) -> Pair {
            if x < 0 { Pair { lo: x, hi: 0 } } else { Pair { lo: 0, hi: x } }
        }
    ";
    let tests = r"
        #[test]
        fn field() { assert_eq!(bounds(-5).lo, -5); }
    ";
    let implementation = parse_implementation(source, "bounds").unwrap();
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    assert!(parsed.cases.is_empty(), "{:?}", parsed.cases);
    assert_eq!(parsed.skipped.len(), 1);
    assert_eq!(
        parsed.skipped.first().map(|skipped| skipped.reason),
        Some(SkippedReason::UnsupportedAssertion)
    );
}

#[test]
fn an_unsupported_field_rejects_the_whole_record() {
    let nested = match parse_implementation(
        "struct Inner { n: i32 }\nstruct Outer { inner: Inner, lo: i32 }\nfn f(x: i32) -> Outer { Outer { inner: Inner { n: x }, lo: 0 } }\n",
        "f",
    ) {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(_) => panic!("a nested struct field is not a record field"),
        Err(error) => panic!("{error}"),
    };
    assert!(
        nested.contains("field `inner`") && nested.contains("Outer"),
        "{nested}"
    );
    let text = match parse_implementation(
        "struct Pair { lo: i32, hi: &i32 }\nfn bounds(x: i32) -> Pair { Pair { lo: x, hi: &x } }\n",
        "bounds",
    ) {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(_) => panic!("a reference field is not a value-return field"),
        Err(error) => panic!("{error}"),
    };
    assert!(
        text.contains("field `hi`") && text.contains("Pair"),
        "{text}"
    );
    assert!(
        text.contains("reference return types are unsupported"),
        "{text}"
    );
}

#[test]
fn a_struct_literal_instantiates_a_type_parameter() {
    let source = "struct Point { x: i32 }\nfn same<T>(value: T) -> bool { true }\n";
    let tests = "#[test]\nfn t() { assert!(same(Point { x: 1 })); }\n";
    let parsed =
        parse_instantiated(source, tests, "same").unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        parsed.implementation.signature.params(),
        ["value.x".to_owned()]
    );
    let instantiation = parsed
        .instantiation
        .expect("the generic declaration is reported beside the concrete signature");
    assert_eq!(
        instantiation.concrete_signature,
        "fn same(value: Point) -> bool"
    );
    assert!(parsed.implementation.body.is_ok());
}

#[test]
fn generic_struct_arity_and_rejected_parameters_are_named() {
    let missing = match parse_implementation(
        "struct Wrap<T> { value: T }\nfn f(w: Wrap) -> bool { true }\n",
        "f",
    ) {
        Err(FrontendError::Unsupported(reason)) => reason,
        other => panic!("{other:?}"),
    };
    assert!(
        missing.contains("struct `Wrap` requires 1 type argument"),
        "{missing}"
    );
    let extra = match parse_implementation(
        "struct Point { x: i32 }\nfn f(p: Point<i32>) -> bool { true }\n",
        "f",
    ) {
        Err(FrontendError::Unsupported(reason)) => reason,
        other => panic!("{other:?}"),
    };
    assert!(
        extra.contains("struct `Point` does not take type arguments"),
        "{extra}"
    );
    let lifetime = match parse_implementation(
        "struct Wrap<'a> { value: i32 }\nfn f(w: Wrap) -> bool { true }\n",
        "f",
    ) {
        Err(FrontendError::Unsupported(reason)) => reason,
        other => panic!("{other:?}"),
    };
    assert!(
        lifetime.contains("lifetime parameters are unsupported"),
        "{lifetime}"
    );
    let konst = match parse_implementation(
        "struct Wrap<const N: usize> { value: i32 }\nfn f(w: Wrap<1>) -> bool { true }\n",
        "f",
    ) {
        Err(FrontendError::Unsupported(reason)) => reason,
        other => panic!("{other:?}"),
    };
    assert!(konst.contains("const generics are unsupported"), "{konst}");
    let bound = parse_implementation(
        "struct Wrap<T: Clone> { value: T }\nfn f(w: Wrap<i32>) -> bool { w.value > 0 }\n",
        "f",
    )
    .unwrap_or_else(|error| panic!("a trait bound is ignored: {error}"));
    assert_eq!(bound.signature.rust_source(), "fn f(w: Wrap<i32>) -> bool");
}

#[test]
fn two_constant_records_in_one_cell_conflict() {
    let source =
        "struct Pair { lo: i32, hi: i32 }\nfn fixed(x: i32) -> Pair { Pair { lo: 0, hi: 0 } }\n";
    let tests = r"
        #[test]
        fn a() { assert_eq!(fixed(1), Pair { lo: 0, hi: 0 }); }
        #[test]
        fn b() { assert_eq!(fixed(2), Pair { lo: 1, hi: 1 }); }
    ";
    let mut implementation = parse_implementation(source, "fixed").unwrap();
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    assert_eq!(parsed.cases.len(), 2, "{:?}", parsed.skipped);
    implementation.finalize_domains(&parsed.cases).unwrap();
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    );
    assert_eq!(analysis.anchored_feasibility.status, Violated);
}

#[test]
fn scalar_value_fields_and_a_generic_struct_return_lower() {
    let source = r"
        enum Bit { Off, On }
        struct Pack { bit: Bit, ok: Option<bool>, ch: char, n: i32 }
        fn pack(x: i32) -> Pack {
            if x < 0 { Pack { bit: Bit::Off, ok: None, ch: 'a', n: x } }
            else { Pack { bit: Bit::On, ok: Some(true), ch: 'b', n: 0 } }
        }
    ";
    let tests = r"
        #[test]
        fn negative() {
            assert_eq!(pack(-1), Pack { n: -1, ch: 'a', ok: None, bit: Bit::Off });
        }
        #[test]
        fn positive() {
            assert_eq!(pack(2), Pack { bit: Bit::On, ok: Some(true), ch: 'b', n: 0 });
        }
    ";
    let mut implementation = parse_implementation(source, "pack").unwrap();
    assert_eq!(
        implementation.signature.rust_source(),
        "fn pack(x: i32) -> Pack"
    );
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    assert_eq!(parsed.cases.len(), 2, "{:?}", parsed.skipped);
    implementation.finalize_domains(&parsed.cases).unwrap();
    assert!(implementation.body.is_ok());

    let wrapped = parse_implementation(
        "struct Wrap<T> { value: T }\nfn one(x: i32) -> Wrap<i32> { Wrap { value: x } }\n",
        "one",
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        wrapped.signature.rust_source(),
        "fn one(x: i32) -> Wrap<i32>"
    );
    assert!(wrapped.body.is_ok(), "{:?}", wrapped.body);
}

#[test]
fn class_sufficiency_on_a_record_return_does_not_panic() {
    let text = cli(
        &wishlist_path("bounds", "impl.rs"),
        &wishlist_path("bounds", "tests.rs"),
        "bounds",
        &["--color", "never", "--class-sufficiency"],
    );
    assert!(text.contains("クラス十分性"), "{text}");
    assert!(text.contains("Partition determination: Violated"), "{text}");
}

#[test]
fn execute_runs_a_struct_return_and_leaves_struct_arguments() {
    let bounds = execute_json("bounds", "bounds");
    let tested = bounds["execution"]["ran"]["tested"]
        .as_array()
        .expect("ran");
    assert_eq!(tested.len(), 2, "{bounds}");
    assert_eq!(tested[0]["inputs"][0], json!(-5));
    assert_eq!(tested[0]["outcome"]["kind"], "returned");
    assert_eq!(tested[0]["outcome"]["output"], "Pair { lo: -5, hi: 0 }");
    assert_eq!(tested[1]["inputs"][0], json!(3));
    assert_eq!(tested[1]["outcome"]["output"], "Pair { lo: 0, hi: 3 }");

    let wrap = execute_json("wrap", "positive");
    let reason = wrap["execution"]["unavailable"]["reason"]
        .as_str()
        .expect("unavailable");
    assert!(
        reason.contains("struct arguments are expanded into field paths for diagnosis; the harness cannot rebuild the struct value"),
        "{reason}"
    );

    for (case, function) in [("wrap-generic", "positive"), ("check-mixed", "check")] {
        let report = execute_json(case, function);
        let reason = report["execution"]["unavailable"]["reason"]
            .as_str()
            .unwrap_or_else(|| panic!("{case}: {report}"));
        assert!(reason.contains("is generic"), "{case}: {reason}");
    }
}

fn execute_json(case: &str, function: &str) -> Json {
    let json = cli(
        &wishlist_path(case, "impl.rs"),
        &wishlist_path(case, "tests.rs"),
        function,
        &["--format", "json", "--color", "never", "--execute"],
    );
    serde_json::from_str(&json)
        .unwrap_or_else(|error| panic!("json for {function}: {error}\n{json}"))
}
