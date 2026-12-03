#[test]
fn has_cases() {
    assert!(has(&[1], 1));
    assert!(!has(&[1], 2));
}
