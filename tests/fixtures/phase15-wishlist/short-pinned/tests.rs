#[test]
fn short_pinned_cases() {
    assert!(short(&[0; 9]));
    assert!(!short(&[0; 10]));
}
