#[test]
fn default_cases() {
    assert!(Color::is_default(Color::Red));
    assert!(!Color::is_default(Color::Green));
}
