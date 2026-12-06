#[test]
fn ok_only_cases() {
    assert_eq!(parse_sign(1), Ok(1));
    assert_eq!(parse_sign(0), Ok(0));
}
