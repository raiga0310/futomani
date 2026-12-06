use phase36_project::Limits;

#[test]
fn classify_cases() {
    assert_eq!(Limits::classify(-2), -1);
    assert_eq!(Limits::classify(0), 0);
    assert_eq!(Limits::classify(9), 1);
}
