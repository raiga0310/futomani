#[test]
fn make_cases() {
    assert_eq!(make(1), Ev::Pair(1, 1));
    assert_eq!(make(0), Ev::Empty);
    assert_eq!(make(-1), Ev::Empty);
}
