#[test]
fn result_tag_cases() {
    assert!(is_ok(Ok(999)));
    assert!(!is_ok(Err(false)));
}
