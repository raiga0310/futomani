#[test]
fn label_cases() {
    assert_eq!(label(1), Some("pos".to_string()));
    assert_eq!(label(0), None);
    assert_eq!(label(-2), None);
}
