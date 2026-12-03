#[test]
fn result_ok_cases() {
    assert!(!ok_positive(Err(())));
    assert!(!ok_positive(Ok(0)));
    assert!(ok_positive(Ok(1)));
}
