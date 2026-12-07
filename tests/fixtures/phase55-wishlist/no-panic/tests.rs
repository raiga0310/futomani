#[test]
fn f_cases() {
    assert_eq!(f(Some(3)), 3);
    assert_eq!(f(None), 0);
}
