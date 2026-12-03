#[test]
fn has_mixed_cases() {
    assert!(has_positive(&[1], 1));
    assert!(!has_positive(&[1], -1));
}
