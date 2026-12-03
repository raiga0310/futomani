#[test]
fn ready_full_cases() {
    assert!(ready(Some(Some(true))));
    assert!(!ready(Some(Some(false))));
    assert!(!ready(Some(None)));
    assert!(!ready(None));
}
