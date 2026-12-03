#[test]
fn teen_neighbors() {
    assert!(!is_teen(12));
    assert!(is_teen(14));
    assert!(is_teen(18));
    assert!(!is_teen(21));
}
