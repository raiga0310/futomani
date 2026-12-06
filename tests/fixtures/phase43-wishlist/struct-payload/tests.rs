#[test]
fn origin_cases() {
    assert!(is_origin(Ev::At(Point { x: 0, y: 0 })));
    assert!(!is_origin(Ev::At(Point { x: 1, y: 0 })));
    assert!(!is_origin(Ev::At(Point { x: 0, y: 1 })));
}
