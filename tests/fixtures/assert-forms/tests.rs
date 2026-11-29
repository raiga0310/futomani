#[test]
fn cases() {
    assert!(f(true));
    assert!(!f(false));
    assert_ne!(f(true), false);
    assert_eq!(f(false), false, "identity");
}
