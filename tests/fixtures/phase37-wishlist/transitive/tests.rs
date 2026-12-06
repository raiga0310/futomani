#[test]
fn positive_cases() {
    assert!(is_positive(Wrap { t: Tok::Word, n: 1 }));
    assert!(!is_positive(Wrap { t: Tok::Word, n: 0 }));
}
