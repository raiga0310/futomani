#[test]
fn vfirst_cases() {
    assert!(!first_positive(vec![]));
    assert!(!first_positive(vec![0]));
    assert!(first_positive(vec![1]));
}
