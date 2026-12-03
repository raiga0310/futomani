#[test]
fn allpos_cases() {
    assert!(all_positive(&[]));
    assert!(all_positive(&[1, 2]));
    assert!(!all_positive(&[0, 5]));
}
