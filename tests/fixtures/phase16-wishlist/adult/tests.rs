#[test]
fn adult_cases() {
    assert!(!is_adult(None));
    assert!(!is_adult(Some(17)));
    assert!(is_adult(Some(18)));
}
