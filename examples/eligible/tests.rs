#[test]
fn eligible_tests() {
    assert_eq!(eligible(true, true), true);
    assert_eq!(eligible(false, true), false);
}
