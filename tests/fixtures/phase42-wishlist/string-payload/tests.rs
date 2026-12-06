#[test]
fn word_cases() {
    assert!(is_word(Tok::Word("a".to_string())));
    assert!(!is_word(Tok::Num(1)));
}
