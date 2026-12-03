#[test]
fn first_cases() {
    assert!(!first_positive(&[]));
    assert!(!first_positive(&[0]));
    assert!(first_positive(&[1]));
}
