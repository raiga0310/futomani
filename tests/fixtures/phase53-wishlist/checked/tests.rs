#[test]
fn checked_cases() {
    assert_eq!(inc_checked(0), Some(1));
    assert_eq!(inc_checked(i32::MAX), None);
}
