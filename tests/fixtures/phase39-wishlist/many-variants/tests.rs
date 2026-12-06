#[test]
fn operator_cases() {
    assert!(is_operator(Token::Minus));
    assert!(is_operator(Token::Star));
    assert!(!is_operator(Token::Comma));
    assert!(!is_operator(Token::Eof));
}
