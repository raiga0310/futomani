#[test]
fn nested_int_cases() {
    assert!(!deep_positive(None));
    assert!(!deep_positive(Some(None)));
    assert!(!deep_positive(Some(Some(0))));
    assert!(deep_positive(Some(Some(1))));
}
