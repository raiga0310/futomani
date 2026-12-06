#[test]
fn short_cases() {
    assert!(is_short(3));
    assert!(!is_short(10));
    assert!(!is_short(25));
}
