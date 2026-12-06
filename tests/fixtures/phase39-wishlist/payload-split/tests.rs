#[test]
fn positive_num_cases() {
    assert!(is_positive_num(Tok::Num(1)));
    assert!(!is_positive_num(Tok::Num(-1)));
    assert!(!is_positive_num(Tok::Word));
}
