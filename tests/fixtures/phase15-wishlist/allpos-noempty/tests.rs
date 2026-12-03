#[test]
fn allpos_noempty_cases() {
    assert!(all_positive(&[1]));
    assert!(!all_positive(&[0]));
}
