#[test]
fn teen_suffixed() {
    assert!(!is_teen_g(12u8));
    assert!(is_teen_g(13u8));
    assert!(is_teen_g(19u8));
    assert!(!is_teen_g(20u8));
}
