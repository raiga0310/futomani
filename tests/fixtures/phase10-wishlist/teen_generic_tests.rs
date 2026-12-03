#[test]
fn teen_complete() {
    assert!(!is_teen_g(12));
    assert!(is_teen_g(13));
    assert!(is_teen_g(16));
    assert!(is_teen_g(19));
    assert!(!is_teen_g(20));
}
