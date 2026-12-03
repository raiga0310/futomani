#[test]
fn allpos_gap_cases() {
    assert!(all_positive(&[5]));
    assert!(!all_positive(&[-3]));
}
