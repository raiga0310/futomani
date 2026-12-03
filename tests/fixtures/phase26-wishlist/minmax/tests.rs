#[test]
fn min_cases() {
    assert_eq!(capped(-3), -3);
    assert_eq!(capped(5), 5);
    assert_eq!(capped(42), 10);
}
