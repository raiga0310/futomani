#[test]
fn a_cases() {
    assert!(is_a(Ev::Wrap(Kind::A)));
    assert!(!is_a(Ev::Wrap(Kind::B)));
}
