#[test]
fn box_complete() {
    assert!(in_box(Point { x: 0, y: 0 }));
    assert!(in_box(Point { x: 10, y: 10 }));
    assert!(in_box(Point { x: 5, y: 5 }));
    assert!(!in_box(Point { x: -1, y: 5 }));
    assert!(!in_box(Point { x: 11, y: 5 }));
    assert!(!in_box(Point { x: 5, y: -1 }));
    assert!(!in_box(Point { x: 5, y: 11 }));
}
