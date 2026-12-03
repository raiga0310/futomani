#[test]
fn neg_cases() {
    assert!(neg(&-1));
    assert!(!neg(&0));
}
