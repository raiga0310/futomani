#[test]
fn gfirst_cases() {
    assert!(in_first(Point { x: 0, y: 0 }));
    assert!(!in_first(Point { x: -1, y: 3 }));
}
