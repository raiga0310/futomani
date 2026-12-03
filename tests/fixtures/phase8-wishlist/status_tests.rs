#[test]
fn badge_tests() {
    assert_eq!(badge("paid"), 1);
    assert_eq!(badge("pending"), 2);
}
