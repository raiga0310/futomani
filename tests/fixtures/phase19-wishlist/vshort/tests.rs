#[test]
fn vshort_cases() {
    assert!(short(vec![]));
    assert!(!short(vec![0; 100]));
}
