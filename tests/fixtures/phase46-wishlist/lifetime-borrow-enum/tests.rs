#[test]
fn num_cases() {
    assert!(is_num(&Tok::Num(1)));
    assert!(!is_num(&Tok::Word));
}
