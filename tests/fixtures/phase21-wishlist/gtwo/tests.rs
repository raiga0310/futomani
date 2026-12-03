#[test]
fn gtwo_cases() {
    assert_eq!(first_x(Point { x: 1, y: 2 }), 1);
    assert_eq!(first_x(Size { w: 3, h: 4 }), 3);
}
