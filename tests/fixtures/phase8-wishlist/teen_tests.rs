#[test]
fn teen_tests() {
    assert_eq!(is_teen(14), true);
    assert_eq!(is_teen(15), true);
    assert_eq!(is_teen(16), true);
    assert_eq!(is_teen(17), true);
    assert_eq!(is_teen(18), true);
    assert_eq!(is_teen(10), false);
    assert_eq!(is_teen(11), false);
    assert_eq!(is_teen(12), false);
    assert_eq!(is_teen(21), false);
    assert_eq!(is_teen(25), false);
}
