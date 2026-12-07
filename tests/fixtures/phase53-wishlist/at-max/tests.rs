#[test]
fn max_cases() {
    assert!(is_max(i32::MAX));
    assert!(!is_max(0));
    assert!(!is_max(i32::MAX - 1));
}
