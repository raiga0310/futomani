#[test]
fn both_full_cases() {
    assert!(both((1, true)));
    assert!(!both((0, true)));
    assert!(!both((1, false)));
    assert!(!both((0, false)));
}
