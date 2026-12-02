//! Structured cell evidence on the JSON report.
//!
//! The five acceptance cases read `--format json` from the CLI. Suggestion
//! calls and undetermined ranges are the same strings and ends the text
//! already prints.

use std::{
    path::{Path, PathBuf},
    process::Command,
};

use serde_json::{Value, json};

fn wishlist(dir: &str, name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../.scratch")
        .join(dir)
        .join(name)
}

fn reports(dir: &str, implementation: &str, tests: &str, function: &str) -> (Value, String) {
    let implementation = wishlist(dir, implementation);
    let tests = wishlist(dir, tests);
    let json = run(&implementation, &tests, function, "json");
    let text = run(&implementation, &tests, function, "text");
    let report: Value = serde_json::from_str(&json)
        .unwrap_or_else(|error| panic!("json for {function}: {error}\n{json}"));
    (report, text)
}

fn run(implementation: &Path, tests: &Path, function: &str, format: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_contract-lens"))
        .arg("analyze")
        .arg("--implementation")
        .arg(implementation)
        .arg("--tests")
        .arg(tests)
        .arg("--function")
        .arg(function)
        .args(["--format", format, "--color", "never"])
        .output()
        .unwrap_or_else(|error| panic!("run {function}: {error}"));
    assert!(
        output.status.success(),
        "{function} {format}: {:?}\nstderr: {}\nstdout: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8(output.stdout).unwrap()
}

/// Calls on `Suggested input:` lines that follow an unwitnessed cell.
///
/// Boundary suggestions are separate lines and are not paired this way.
fn cell_suggestions(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut pending = false;
    for line in text.lines() {
        let line = line.trim();
        if line.starts_with("Unwitnessed cell:") {
            pending = true;
            continue;
        }
        if pending {
            let call = line
                .strip_prefix("Suggested input:")
                .unwrap_or_else(|| panic!("unwitnessed cell without a suggestion:\n{text}"));
            found.push(call.trim().to_owned());
            pending = false;
        }
    }
    found
}

fn cells_of(report: &Value) -> &Vec<Value> {
    report["decomposition"]["cells"].as_array().expect("cells")
}

fn json_suggestions(report: &Value) -> Vec<String> {
    cells_of(report)
        .iter()
        .filter_map(|cell| cell["suggestion"].as_str().map(str::to_owned))
        .collect()
}

#[test]
fn in_box_axes_and_cell_suggestions_match_the_text() {
    let (report, text) = reports(
        "phase11-wishlist",
        "in_box_impl.rs",
        "in_box_tests.rs",
        "in_box",
    );
    let axes = report["decomposition"]["axes"].as_array().expect("axes");
    assert_eq!(axes.len(), 2);
    assert_eq!(axes[0]["parameter"], "p.x");
    assert_eq!(axes[1]["parameter"], "p.y");
    for axis in axes {
        let segments = axis["segments"].as_array().expect("segments");
        assert_eq!(segments.len(), 3);
        assert!(segments.iter().all(|segment| {
            segment
                .as_object()
                .is_some_and(|object| object.len() == 1 && object.contains_key("label"))
        }));
    }
    assert_eq!(
        axes[0]["segments"],
        json!([
            { "label": "p.x < 0" },
            { "label": "0 <= p.x <= 10" },
            { "label": "p.x >= 11" }
        ])
    );
    assert_eq!(
        axes[1]["segments"],
        json!([
            { "label": "p.y < 0" },
            { "label": "0 <= p.y <= 10" },
            { "label": "p.y >= 11" }
        ])
    );

    let cells = cells_of(&report);
    assert_eq!(cells.len(), 9);
    let witnessed = cells
        .iter()
        .filter(|cell| cell["witnessed"] == true)
        .count();
    // The seven calls land in the interior and the four edge-centers.
    assert_eq!(witnessed, 5, "{cells:?}");
    assert_eq!(json_suggestions(&report), cell_suggestions(&text), "{text}");
    assert_eq!(json_suggestions(&report).len(), 4);
    assert!(
        text.contains("Suggested input: in_box(p.x: -1, p.y: -1)"),
        "{text}"
    );
    let corner = cells
        .iter()
        .find(|cell| cell["segments"] == json!([0, 0]))
        .expect("corner cell");
    assert_eq!(corner["witnessed"], false);
    assert_eq!(corner["label"], "false");
    assert_eq!(corner["suggestion"], "in_box(p.x: -1, p.y: -1)");
    let interior = cells
        .iter()
        .find(|cell| cell["segments"] == json!([1, 1]))
        .expect("interior cell");
    assert_eq!(interior["witnessed"], true);
    assert_eq!(interior["label"], "true");
    assert!(interior["suggestion"].is_null());
}

#[test]
fn discount_cells_label_each_rate_and_keep_the_partition_verdict() {
    let (report, text) = reports(
        "phase8-wishlist",
        "discount_impl.rs",
        "discount_tests.rs",
        "discount_rate",
    );
    assert_eq!(report["partition_determination"]["status"], "Violated");
    assert!(report.get("coordinate_determination").is_none());
    let axes = report["decomposition"]["axes"].as_array().expect("axes");
    assert_eq!(axes[0]["parameter"], "age");
    assert_eq!(axes[1]["parameter"], "tier");
    assert!(
        axes[1]["segments"]
            .as_array()
            .expect("tier segments")
            .iter()
            .any(|segment| segment["label"] == "tier = Tier::Pro")
    );
    let labels: Vec<&str> = cells_of(&report)
        .iter()
        .map(|cell| cell["label"].as_str().expect("rate"))
        .collect();
    assert_eq!(labels, ["0", "0", "20", "10", "10", "20", "15", "15", "20"]);
    assert_eq!(json_suggestions(&report), cell_suggestions(&text));
    assert!(text.contains("Partition determination: Violated"), "{text}");
    assert!(
        text.contains("Boundary at 65 on age: 1 undetermined point {65}."),
        "{text}"
    );
}

#[test]
fn teen_reports_the_unpinned_age_ranges() {
    let (report, text) = reports(
        "phase12-wishlist",
        "teen_impl.rs",
        "teen_tests.rs",
        "is_teen",
    );
    assert_eq!(
        report["coordinate_determination"]["evidence"]["undetermined"],
        json!([
            {
                "parameter": "age",
                "ranges": [
                    { "from": 13, "to": 13 },
                    { "from": 19, "to": 20 }
                ]
            }
        ])
    );
    assert!(
        text.contains("Boundary at 13 on age: 1 undetermined point {13}."),
        "{text}"
    );
    assert!(
        text.contains("Boundary at 20 on age: 2 undetermined points {19, 20}."),
        "{text}"
    );
}

#[test]
fn leap_cells_are_witnessed_and_have_no_undetermined_ranges() {
    let (report, _text) = reports(
        "phase8-wishlist",
        "leap_impl.rs",
        "leap_tests.rs",
        "is_leap_year",
    );
    let cells = cells_of(&report);
    assert_eq!(cells.len(), 4);
    assert!(cells.iter().all(|cell| cell["witnessed"] == true));
    assert!(cells.iter().all(|cell| cell["suggestion"].is_null()));
    let undetermined = &report["coordinate_determination"]["evidence"]["undetermined"];
    assert!(
        undetermined.is_null() || undetermined.as_array().is_some_and(Vec::is_empty),
        "{undetermined}"
    );
}

#[test]
fn badge_other_segment_suggestion_matches_the_text() {
    let (report, text) = reports(
        "phase8-wishlist",
        "status_impl.rs",
        "status_tests.rs",
        "badge",
    );
    let axes = report["decomposition"]["axes"].as_array().expect("axes");
    assert_eq!(axes.len(), 1);
    assert_eq!(axes[0]["parameter"], "status");
    let segments = axes[0]["segments"].as_array().expect("segments");
    assert_eq!(
        segments.last().expect("other segment")["label"],
        "status is neither \"paid\" nor \"pending\""
    );
    let suggestions = json_suggestions(&report);
    assert_eq!(suggestions, cell_suggestions(&text));
    assert_eq!(suggestions, ["badge(\"other\")"]);
    let other = cells_of(&report)
        .iter()
        .find(|cell| cell["suggestion"] == "badge(\"other\")")
        .expect("other cell");
    assert_eq!(other["witnessed"], false);
    assert_eq!(other["label"], "0");
}
