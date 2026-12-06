#[test]
fn a_cases() {
    assert!(is_a(Ev::Wrap(Box::new(Kind::A))));
    assert!(!is_a(Ev::Wrap(Box::new(Kind::B))));
}
