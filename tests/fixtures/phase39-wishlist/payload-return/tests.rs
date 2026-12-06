#[test]
fn make_cases() {
    assert_eq!(make(1), Tok::Num(1));
    assert_eq!(make(0), Tok::Word);
    assert_eq!(make(-2), Tok::Word);
}
