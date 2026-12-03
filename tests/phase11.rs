//! Struct arguments expanded into field-path axes.
//!
//! The six acceptance pairs live under `../.scratch/phase11-wishlist`.
//! A struct parameter is flattened before the checks run. The signature
//! line keeps the declaration, and a test literal flattens into the
//! same field order.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use contract_lens::{
    analyzer::{Analysis, Check, analyze_primary},
    anchored::AnchoredEvidence,
    contract::{
        DiagnosticStatus::{Satisfied, Violated},
        SkippedReason, TestCase,
    },
    execute::{self, ExecutionSection},
    frontend::{FrontendError, parse_implementation, parse_instantiated, parse_tests},
    ir::{IntDomain, Ty, Value},
};

fn wishlist(name: &str) -> String {
    fs::read_to_string(wishlist_path(name))
        .unwrap_or_else(|error| panic!("read {}: {error}", wishlist_path(name).display()))
}

fn wishlist_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch/phase11-wishlist")
        .join(name)
}

struct Run {
    analysis: Analysis,
    cases: Vec<TestCase>,
    skipped: Vec<contract_lens::contract::SkippedTest>,
    params: Vec<String>,
    text: String,
}

fn acceptance(impl_name: &str, tests_name: &str, function: &str) -> Run {
    let source = wishlist(impl_name);
    let tests = wishlist(tests_name);
    let mut implementation = parse_implementation(&source, function)
        .unwrap_or_else(|error| panic!("parse {function}: {error}"));
    let parsed = parse_tests(&tests, &implementation.signature)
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
        &wishlist_path(impl_name),
        &wishlist_path(tests_name),
        function,
        &["--color", "never"],
    );
    Run {
        analysis,
        cases: parsed.cases,
        skipped: parsed.skipped,
        params: implementation.signature.params().to_vec(),
        text,
    }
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
        "status: {:?}\nstderr: {}\nstdout: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn evidence(check: &Check<AnchoredEvidence>) -> String {
    check.evidence.lines.join("\n")
}

fn require<'a>(
    check: Option<&'a Check<AnchoredEvidence>>,
    name: &str,
) -> &'a Check<AnchoredEvidence> {
    check.unwrap_or_else(|| panic!("{name} must be present"))
}

fn bool_checks(run: &Run, name: &str) {
    assert!(run.analysis.decomposition.complete, "{name}");
    assert!(run.analysis.partition_determination.is_none(), "{name}");
    assert_eq!(run.analysis.consistency.status, Satisfied, "{name}");
    assert_eq!(
        run.analysis.anchored_feasibility.status, Satisfied,
        "{name}"
    );
    assert_eq!(
        run.analysis.implementation_conformance.status, Satisfied,
        "{name}"
    );
}

fn unsupported(source: &str, target: &str) -> String {
    match parse_implementation(source, target) {
        Err(FrontendError::Unsupported(reason)) => reason,
        Ok(_) => panic!("{target} should be unsupported"),
        Err(error) => panic!("{target}: {error}"),
    }
}

fn inputs_of(cases: &[TestCase]) -> Vec<(Vec<Value>, bool)> {
    cases
        .iter()
        .map(|case| (case.inputs.clone(), case.expected == Value::Bool(true)))
        .collect()
}

#[test]
fn in_box_witnesses_the_edges_and_leaves_the_corners() {
    let run = acceptance("in_box_impl.rs", "in_box_tests.rs", "in_box");
    assert_eq!(run.params, ["p.x".to_owned(), "p.y".to_owned()]);
    assert_eq!(run.analysis.decomposition.cell_count, Some(9));
    assert_eq!(run.skipped, []);
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Int(0), Value::Int(0)], true),
            (vec![Value::Int(10), Value::Int(10)], true),
            (vec![Value::Int(5), Value::Int(5)], true),
            (vec![Value::Int(-1), Value::Int(5)], false),
            (vec![Value::Int(11), Value::Int(5)], false),
            (vec![Value::Int(5), Value::Int(-1)], false),
            (vec![Value::Int(5), Value::Int(11)], false),
        ]
    );
    bool_checks(&run, "in_box");
    let b1 = require(run.analysis.type_determination.as_ref(), "B1");
    assert_eq!(b1.status, Violated);
    let b1_text = evidence(b1);
    for cell in [
        "p.x < 0, p.y < 0",
        "p.x < 0, p.y >= 11",
        "p.x >= 11, p.y < 0",
        "p.x >= 11, p.y >= 11",
    ] {
        assert!(b1_text.contains(cell), "{b1_text}");
    }
    assert!(b1_text.contains("in_box(p.x: -1, p.y: -1)"), "{b1_text}");
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(
        run.text.contains("Signature: fn in_box(p: Point) -> bool"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("B1. Type determination: Violated"),
        "{}",
        run.text
    );
    assert!(
        run.text.contains("B2. Coordinate determination: Satisfied"),
        "{}",
        run.text
    );
    assert!(run.text.contains("Decomposition: 9 cells"), "{}", run.text);
}

#[test]
fn in_box_missing_reports_the_unwitnessed_x_side() {
    let run = acceptance(
        "in_box_missing_impl.rs",
        "in_box_missing_tests.rs",
        "in_box",
    );
    assert_eq!(run.cases.len(), 5);
    assert_eq!(run.skipped, []);
    assert_eq!(run.analysis.decomposition.cell_count, Some(9));
    bool_checks(&run, "missing");
    let b1 = evidence(require(run.analysis.type_determination.as_ref(), "B1"));
    assert!(
        b1.contains("Unwitnessed cell: p.x >= 11, 0 <= p.y <= 10"),
        "{b1}"
    );
    assert!(b1.contains("in_box(p.x: 11, p.y: 0)"), "{b1}");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(
        run.text
            .contains("Unwitnessed cell: p.x >= 11, 0 <= p.y <= 10"),
        "{}",
        run.text
    );
}

#[test]
fn nested_struct_flattens_to_field_paths() {
    let run = acceptance("nested_impl.rs", "nested_tests.rs", "active_in_range");
    assert_eq!(
        run.params,
        [
            "w.inner.x".to_owned(),
            "w.inner.y".to_owned(),
            "w.active".to_owned()
        ]
    );
    assert_eq!(run.cases.len(), 5);
    assert_eq!(run.analysis.decomposition.cell_count, Some(6));
    assert_eq!(
        run.cases[0].inputs,
        vec![Value::Int(0), Value::Int(3), Value::Bool(true)]
    );
    assert_eq!(
        run.cases[4].inputs,
        vec![Value::Int(5), Value::Int(3), Value::Bool(false)]
    );
    bool_checks(&run, "nested");
    let b1 = evidence(require(run.analysis.type_determination.as_ref(), "B1"));
    assert!(
        b1.contains("w.inner.x < 0, w.inner.y (any), w.active = false"),
        "{b1}"
    );
    assert!(
        b1.contains("w.inner.x >= 11, w.inner.y (any), w.active = false"),
        "{b1}"
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(
        run.text
            .contains("Signature: fn active_in_range(w: Wrapper) -> bool"),
        "{}",
        run.text
    );
}

#[test]
fn struct_update_syntax_skips_only_that_case() {
    let run = acceptance("update_syntax_impl.rs", "update_syntax_tests.rs", "in_box");
    assert_eq!(run.cases.len(), 3);
    assert_eq!(run.skipped.len(), 1);
    assert_eq!(run.skipped[0].reason, SkippedReason::StructUpdate);
    assert_eq!(run.skipped[0].test.as_deref(), Some("box_with_update"));
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Int(0), Value::Int(0)], true),
            (vec![Value::Int(10), Value::Int(10)], true),
            (vec![Value::Int(-1), Value::Int(5)], false),
        ]
    );
    assert!(run.analysis.decomposition.complete);
    assert_eq!(run.analysis.implementation_conformance.status, Satisfied);
    assert!(
        run.text
            .contains("Skipped tests: 1 (1 struct update syntax)"),
        "{}",
        run.text
    );
    let json = cli(
        &wishlist_path("update_syntax_impl.rs"),
        &wishlist_path("update_syntax_tests.rs"),
        "in_box",
        &["--format", "json", "--color", "never"],
    );
    assert!(json.contains("struct_update"), "{json}");
}

#[test]
fn enum_field_leaves_the_basic_young_cell() {
    let run = acceptance("enum_field_impl.rs", "enum_field_tests.rs", "senior_pro");
    assert_eq!(run.params, ["c.tier".to_owned(), "c.age".to_owned()]);
    assert_eq!(run.analysis.decomposition.cell_count, Some(4));
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (
                vec![Value::Variant("Tier::Pro".to_owned()), Value::Int(65)],
                true
            ),
            (
                vec![Value::Variant("Tier::Pro".to_owned()), Value::Int(80)],
                true
            ),
            (
                vec![Value::Variant("Tier::Pro".to_owned()), Value::Int(64)],
                false
            ),
            (
                vec![Value::Variant("Tier::Basic".to_owned()), Value::Int(80)],
                false
            ),
        ]
    );
    bool_checks(&run, "senior");
    let b1 = evidence(require(run.analysis.type_determination.as_ref(), "B1"));
    assert!(
        b1.contains("Unwitnessed cell: c.tier = Tier::Basic, c.age < 65"),
        "{b1}"
    );
    assert!(
        b1.contains("senior_pro(c.tier: Tier::Basic, c.age: 64)"),
        "{b1}"
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Satisfied
    );
    assert!(
        run.text
            .contains("Signature: fn senior_pro(c: Cell) -> bool"),
        "{}",
        run.text
    );
}

#[test]
fn let_bound_struct_literals_are_read() {
    let run = acceptance("let_bound_impl.rs", "let_bound_tests.rs", "in_box");
    assert_eq!(run.skipped, []);
    assert_eq!(
        inputs_of(&run.cases),
        vec![
            (vec![Value::Int(3), Value::Int(4)], true),
            (vec![Value::Int(10), Value::Int(10)], true),
            (vec![Value::Int(20), Value::Int(4)], false),
        ]
    );
    bool_checks(&run, "let");
    assert_eq!(
        require(run.analysis.type_determination.as_ref(), "B1").status,
        Violated
    );
    assert_eq!(
        require(run.analysis.coordinate_determination.as_ref(), "B2").status,
        Violated
    );
    let b2 = evidence(require(
        run.analysis.coordinate_determination.as_ref(),
        "B2",
    ));
    assert!(b2.contains("Boundary at 11 on p.x"), "{b2}");
    assert!(run.text.contains("in_box(p.x: 11, p.y: 0)"), "{}", run.text);
}

#[test]
fn execute_and_class_sufficiency_do_not_panic_on_a_struct() {
    let text = cli(
        &wishlist_path("in_box_impl.rs"),
        &wishlist_path("in_box_tests.rs"),
        "in_box",
        &["--color", "never", "--execute", "--class-sufficiency"],
    );
    assert!(text.contains("B1. Type determination: Violated"), "{text}");
    assert!(text.contains("クラス十分性"), "{text}");
    assert!(
        text.contains("struct arguments are expanded into field paths"),
        "{text}"
    );
    let source = wishlist("in_box_impl.rs");
    let implementation = parse_implementation(&source, "in_box").unwrap();
    let section = execute::run(
        &implementation.signature,
        &source,
        Path::new("in_box_impl.rs"),
        &[],
        None,
        &execute::ExecutionOptions::default(),
    );
    assert!(matches!(section, ExecutionSection::Unavailable { .. }));
}

#[test]
fn field_shorthand_and_declaration_order() {
    let source = r"
        struct Point { x: i32, y: i32 }
        fn in_box(p: Point) -> bool {
            p.x >= 0 && p.x <= 10 && p.y >= 0 && p.y <= 10
        }
    ";
    let tests = r"
        #[test]
        fn shorthand() {
            let x = 1;
            let y = 2;
            assert!(in_box(Point { x, y }));
            assert!(!in_box(Point { y: 4, x: -1 }));
        }
    ";
    let implementation = parse_implementation(source, "in_box").unwrap();
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    assert_eq!(parsed.skipped, []);
    assert_eq!(
        inputs_of(&parsed.cases),
        vec![
            (vec![Value::Int(1), Value::Int(2)], true),
            (vec![Value::Int(-1), Value::Int(4)], false),
        ]
    );
}

#[test]
fn nested_shorthand_and_nested_update() {
    let source = r"
        struct Point { x: i32, y: i32 }
        struct Wrapper { inner: Point, active: bool }
        fn active_in_range(w: Wrapper) -> bool {
            w.active && w.inner.x >= 0 && w.inner.x <= 10
        }
    ";
    let tests = r"
        #[test]
        fn nested() {
            let x = 0;
            let y = 3;
            let active = true;
            let base = Point { x: 5, y: 5 };
            assert!(active_in_range(Wrapper { inner: Point { x, y }, active }));
            assert!(!active_in_range(Wrapper { inner: Point { x: 11, ..base }, active: false }));
        }
    ";
    let implementation = parse_implementation(source, "active_in_range").unwrap();
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    assert_eq!(parsed.cases.len(), 1);
    assert_eq!(
        parsed.cases[0].inputs,
        vec![Value::Int(0), Value::Int(3), Value::Bool(true)]
    );
    assert_eq!(parsed.skipped.len(), 1);
    assert_eq!(parsed.skipped[0].reason, SkippedReason::StructUpdate);
}

#[test]
fn string_and_option_fields_are_axes() {
    let source = r#"
        struct Card { name: &str, flag: Option<bool> }
        fn shown(c: Card) -> bool {
            c.name == "ok" && c.flag == Some(true)
        }
    "#;
    let tests = r#"
        #[test]
        fn cards() {
            assert!(shown(Card { flag: Some(true), name: "ok" }));
            assert!(!shown(Card { name: "no", flag: Some(true) }));
            assert!(!shown(Card { name: "ok", flag: None }));
            assert!(!shown(Card { name: "ok", flag: Some(false) }));
        }
    "#;
    let mut implementation = parse_implementation(source, "shown").unwrap();
    assert_eq!(
        implementation.signature.rust_source(),
        "fn shown(c: Card) -> bool"
    );
    assert_eq!(
        implementation.signature.params(),
        ["c.name".to_owned(), "c.flag".to_owned()].as_slice()
    );
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    implementation.finalize_domains(&parsed.cases).unwrap();
    assert_eq!(parsed.skipped, []);
    assert_eq!(parsed.cases.len(), 4);
    assert_eq!(
        parsed.cases[2].inputs,
        vec![Value::Str("ok".to_owned()), Value::Option(None)]
    );
    let body = implementation.body.as_ref().map_err(ToString::to_string);
    let analysis = analyze_primary(
        &implementation.signature,
        body.as_ref().map_err(String::as_str).copied(),
        &parsed.cases,
        &parsed.skipped,
        7,
        100_000,
    );
    assert!(analysis.decomposition.complete);
    assert_eq!(analysis.implementation_conformance.status, Satisfied);
}

#[test]
fn a_field_guard_does_not_state_an_integer_domain() {
    let source = r"
        struct Point { x: i32, y: i32 }
        fn in_box(p: Point) -> bool {
            assert!(p.x >= 0 && p.x <= 10);
            p.y == 0
        }
    ";
    let tests = r"
        #[test]
        fn t() { assert!(in_box(Point { x: 1, y: 0 })); }
    ";
    let mut implementation = parse_implementation(source, "in_box").unwrap();
    assert!(implementation.signature.precondition().is_some());
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
    implementation.finalize_domains(&parsed.cases).unwrap();
    for ty in implementation.signature.param_types() {
        let Ty::Int { domain, .. } = ty else {
            panic!("expected an integer field");
        };
        assert!(matches!(domain, IntDomain::Inferred { .. }));
    }
}

#[test]
fn five_bool_fields_expand_past_four_axes() {
    let source = r"
        struct Flags { a: bool, b: bool, c: bool, d: bool, e: bool }
        fn any_on(f: Flags) -> bool { f.a || f.b || f.c || f.d || f.e }
    ";
    let tests = r"
        #[test]
        fn one() {
            assert!(any_on(Flags { a: true, b: false, c: false, d: false, e: false }));
        }
    ";
    let mut implementation = parse_implementation(source, "any_on").unwrap();
    assert_eq!(implementation.signature.params().len(), 5);
    assert_eq!(
        implementation.signature.rust_source(),
        "fn any_on(f: Flags) -> bool"
    );
    let parsed = parse_tests(tests, &implementation.signature).unwrap();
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
    assert_eq!(analysis.decomposition.cell_count, Some(32));
    assert_eq!(analysis.implementation_conformance.status, Satisfied);
}

#[test]
fn tuple_unit_and_recursive_structs_stay_unsupported() {
    let tuple = unsupported(
        "struct Pair(i32, i32);\nfn f(p: Pair) -> bool { true }\n",
        "f",
    );
    assert!(tuple.contains("tuple structs are unsupported"), "{tuple}");
    let unit = unsupported("struct Marker;\nfn f(m: Marker) -> bool { true }\n", "f");
    assert!(unit.contains("unit structs are unsupported"), "{unit}");
    let recursive = unsupported(
        "struct Node { next: Node }\nfn f(n: Node) -> bool { true }\n",
        "f",
    );
    assert!(
        recursive.contains("struct `Node` recurses through its fields"),
        "{recursive}"
    );
}

#[test]
fn a_generic_struct_argument_and_a_struct_return_parse() {
    let wrapped = parse_implementation(
        "struct Wrap<T> { value: T }\nfn f(w: Wrap<bool>) -> bool { w.value }\n",
        "f",
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(wrapped.signature.params(), ["w.value".to_owned()]);
    assert_eq!(
        wrapped.signature.rust_source(),
        "fn f(w: Wrap<bool>) -> bool"
    );
    assert!(wrapped.body.is_ok(), "{:?}", wrapped.body);

    let returned = parse_implementation(
        "struct Point { x: i32 }\nfn id(n: i32) -> Point { Point { x: n } }\n",
        "id",
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(returned.signature.params(), ["n".to_owned()]);
    assert_eq!(returned.signature.rust_source(), "fn id(n: i32) -> Point");
    assert!(returned.body.is_ok(), "{:?}", returned.body);
}

#[test]
fn a_generic_function_expands_a_struct_after_monomorphization() {
    let source = "struct Point { x: i32 }\nfn f<T>(p: Point) -> bool { p.x == 0 }\n";
    let tests = "#[test]\nfn t() { assert!(f::<i32>(Point { x: 0 })); }\n";
    let parsed = parse_instantiated(source, tests, "f").unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(parsed.implementation.signature.params(), ["p.x".to_owned()]);
    assert_eq!(
        parsed.implementation.signature.rust_source(),
        "fn f(p: Point) -> bool"
    );
    let instantiation = parsed
        .instantiation
        .expect("the generic declaration is reported beside the concrete signature");
    assert_eq!(instantiation.generic_signature, "fn f<T>(p: Point) -> bool");
    assert_eq!(instantiation.concrete_signature, "fn f(p: Point) -> bool");
    assert!(parsed.implementation.body.is_ok());
}

#[test]
fn instantiating_a_type_parameter_as_a_struct_expands_its_fields() {
    let source = "struct Point { x: i32 }\nfn same<T>(value: T) -> bool { true }\n";
    let tests = "#[test]\nfn t() { assert!(same::<Point>(Point { x: 1 })); }\n";
    let parsed =
        parse_instantiated(source, tests, "same").unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        parsed.implementation.signature.params(),
        ["value.x".to_owned()]
    );
    assert_eq!(
        parsed.implementation.signature.rust_source(),
        "fn same(value: Point) -> bool"
    );
    let instantiation = parsed
        .instantiation
        .expect("the generic declaration is reported beside the concrete signature");
    assert_eq!(
        instantiation.generic_signature,
        "fn same<T>(value: T) -> bool"
    );
    assert_eq!(
        instantiation.concrete_signature,
        "fn same(value: Point) -> bool"
    );
    assert!(parsed.implementation.body.is_ok());
}
