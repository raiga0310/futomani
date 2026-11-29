#[test]
fn is_ready_tests() {
    assert_eq!(is_ready(None), false);
    assert_eq!(is_ready(Some(false)), false);
    assert_eq!(is_ready(Some(true)), true);
}
