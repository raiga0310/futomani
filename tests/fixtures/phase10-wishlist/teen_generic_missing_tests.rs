#[test]
fn teen_missing_boundaries() {
    assert!(!is_teen_g(10));
    assert!(is_teen_g(15));
    assert!(!is_teen_g(25));
}
