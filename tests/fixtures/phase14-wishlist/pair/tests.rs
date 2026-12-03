#[test]
fn pair_cases() {
    assert!(ordered([1, 9]));
    assert!(!ordered([-1, 9]));
    assert!(!ordered([1, 10]));
}
