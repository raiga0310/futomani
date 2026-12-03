#[test]
fn nested_cases() {
    assert!(active_in_range(Wrapper { inner: Point { x: 0, y: 3 }, active: true }));
    assert!(active_in_range(Wrapper { inner: Point { x: 10, y: 3 }, active: true }));
    assert!(!active_in_range(Wrapper { inner: Point { x: -1, y: 3 }, active: true }));
    assert!(!active_in_range(Wrapper { inner: Point { x: 11, y: 3 }, active: true }));
    assert!(!active_in_range(Wrapper { inner: Point { x: 5, y: 3 }, active: false }));
}
