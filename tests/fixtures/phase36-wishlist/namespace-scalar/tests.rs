#[test]
fn level_cases() {
    assert_eq!(Config::level(-5), -1);
    assert_eq!(Config::level(0), 0);
    assert_eq!(Config::level(42), 1);
}
