#[test]
fn high_cases() {
    assert!(!is_high(0));
    assert!(is_high(u64::MAX));
}
