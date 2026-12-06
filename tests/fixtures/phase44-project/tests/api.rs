use phase44_project::Point;

#[test]
fn origin_cases() {
    assert!(Point { x: 0, y: 0 }.is_origin());
    assert!(!Point { x: 1, y: 0 }.is_origin());
    assert!(!Point { x: 0, y: 1 }.is_origin());
}
