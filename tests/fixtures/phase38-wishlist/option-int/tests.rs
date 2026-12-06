#[test]
fn checked_cases() {
    assert_eq!(checked(1), Some(1));
    assert_eq!(checked(0), None);
    assert_eq!(checked(-3), None);
}
