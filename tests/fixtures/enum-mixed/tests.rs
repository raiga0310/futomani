#[test]
fn cases() {
    assert_eq!(ready(Color::Red, true), true);
    assert_eq!(ready(Color::Red, false), false);
    assert_eq!(ready(Color::Green, true), false);
}
