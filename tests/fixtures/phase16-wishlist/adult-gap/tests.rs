#[test]
fn adult_gap_cases() {
    assert!(!is_adult(Some(0)));
    assert!(is_adult(Some(100)));
}
