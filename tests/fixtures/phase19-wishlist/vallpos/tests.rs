#[test]
fn vallpos_cases() {
    assert!(all_positive(vec![]));
    assert!(all_positive(vec![1, 2]));
    assert!(!all_positive(vec![0, 5]));
}
