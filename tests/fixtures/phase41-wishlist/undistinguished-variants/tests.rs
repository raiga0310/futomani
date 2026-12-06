#[test]
fn operator_cases() {
    assert!(is_operator(Token::Minus));
    assert!(!is_operator(Token::Comma));
}
