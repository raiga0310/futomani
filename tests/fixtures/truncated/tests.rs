#[test]
fn cases() {
    assert_eq!(both(false, false), false);
    assert_eq!(both(false, true), false);
    assert_eq!(both(true, false), false);
    assert_eq!(both(true, true), true);
}
