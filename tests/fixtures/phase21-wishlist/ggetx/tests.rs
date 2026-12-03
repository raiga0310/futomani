#[test]
fn ggetx_cases() {
    assert_eq!(get_x(Point { x: 3, y: 4 }), 3);
    assert_eq!(get_x(Point { x: -2, y: 0 }), -2);
}
