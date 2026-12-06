#[test]
fn other_cases() {
    assert_eq!(Color::other(Color::Red), Color::Green);
    assert_eq!(Color::other(Color::Green), Color::Blue);
    assert_eq!(Color::other(Color::Blue), Color::Blue);
}
