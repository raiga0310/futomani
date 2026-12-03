#[test]
fn high_pinned_cases() {
    assert!(!is_high((1 << 63) - 1));
    assert!(is_high(1 << 63));
}
