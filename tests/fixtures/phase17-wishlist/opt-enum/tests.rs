#[test]
fn opt_enum_cases() {
    assert!(!is_pro(None));
    assert!(!is_pro(Some(Tier::Free)));
    assert!(is_pro(Some(Tier::Pro)));
}
