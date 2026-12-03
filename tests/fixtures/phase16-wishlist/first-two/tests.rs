#[test]
fn first_two_cases() {
    assert!(!both_positive(&[]));
    assert!(both_positive(&[1, 1]));
    assert!(!both_positive(&[0, 1]));
    assert!(!both_positive(&[1, 0]));
}
