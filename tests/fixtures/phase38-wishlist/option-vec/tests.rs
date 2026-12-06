#[test]
fn wrap_cases() {
    assert_eq!(wrap(2), Some(vec![2]));
    assert_eq!(wrap(0), None);
    assert_eq!(wrap(-1), None);
}
