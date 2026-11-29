#[test]
fn cases() {
    assert_eq!(is_teen(10), false);
    assert_eq!(is_teen(13), true);
    assert_eq!(is_teen(19), true);
    assert_eq!(is_teen(20), false);
}
