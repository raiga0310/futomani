#[test]
fn num_cases() {
    assert!(is_num(Tok::Num(3)));
    assert!(!is_num(Tok::Word));
}
