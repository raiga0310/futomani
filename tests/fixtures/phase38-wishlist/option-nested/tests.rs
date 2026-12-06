#[test]
fn deep_cases() {
    assert_eq!(deep(1), Some(Some(1)));
    assert_eq!(deep(0), None);
    assert_eq!(deep(-1), None);
}
