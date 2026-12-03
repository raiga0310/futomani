#[test]
fn first_gap_cases() {
    assert!(!first_positive(&[]));
    assert!(!first_positive(&[-5]));
    assert!(first_positive(&[8]));
}
