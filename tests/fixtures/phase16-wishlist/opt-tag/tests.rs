#[test]
fn opt_tag_cases() {
    assert!(!present(None));
    assert!(present(Some(5)));
}
