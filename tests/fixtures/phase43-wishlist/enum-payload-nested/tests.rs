#[test]
fn positive_cases() {
    assert!(is_positive(Ev::One(Tok::Num(1))));
    assert!(!is_positive(Ev::One(Tok::Num(-1))));
    assert!(!is_positive(Ev::One(Tok::Word)));
}
