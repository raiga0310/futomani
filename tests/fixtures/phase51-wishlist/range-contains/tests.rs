#[test]
fn contains_cases() {
    let r = Range::new(0, 10);
    assert!(r.contains(0));
    assert!(r.contains(10));
    assert!(r.contains(5));
    assert!(!r.contains(-1));
    assert!(!r.contains(11));
}
