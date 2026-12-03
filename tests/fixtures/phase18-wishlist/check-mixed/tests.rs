#[test]
fn check_mixed_cases() {
    assert!(check(Point { x: 1, y: 0 }, 0i32));
    assert!(!check(Point { x: 0, y: 0 }, 0i32));
    assert!(!check(Point { x: 1, y: 0 }, 1i32));
    assert!(!check(Point { x: 0, y: 0 }, 1i32));
}
