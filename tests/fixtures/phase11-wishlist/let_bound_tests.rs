#[test]
fn box_let_bound() {
    let inside = Point { x: 3, y: 4 };
    let corner = Point { x: 10, y: 10 };
    let outside = Point { x: 20, y: 4 };
    assert!(in_box(inside));
    assert!(in_box(corner));
    assert!(!in_box(outside));
}
