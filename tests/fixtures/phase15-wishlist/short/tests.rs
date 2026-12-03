#[test]
fn short_cases() {
    assert!(short(&[]));
    assert!(!short(&[0; 100]));
}
