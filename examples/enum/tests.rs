#[test]
fn is_red_tests() {
    assert_eq!(is_red(Color::Red), true);
    assert_eq!(is_red(Color::Green), false);
    assert_eq!(is_red(Color::Blue), false);
}
