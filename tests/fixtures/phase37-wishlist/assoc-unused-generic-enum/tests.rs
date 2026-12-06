#[test]
fn accepts_cases() {
    assert!(Config::accepts(1));
    assert!(!Config::accepts(0));
    assert!(!Config::accepts(-2));
}
