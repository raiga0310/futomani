#[test]
fn top_tier() {
    assert!(is_top(Tier::Pro));
    assert!(!is_top(Tier::Basic));
}
