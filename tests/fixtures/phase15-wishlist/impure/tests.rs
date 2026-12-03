#[test]
fn impure_cases() {
    assert!(first_positive(&[1]));
    assert!(!first_positive(&[]));
}
