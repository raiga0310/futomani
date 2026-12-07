#[test]
fn drink_cases() {
    assert!(!can_drink(17));
    assert!(can_drink(18));
    assert!(can_drink(64));
    assert!(!can_drink(65));
}
