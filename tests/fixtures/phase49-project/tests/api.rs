use phase49_project::errors::Err;

#[test]
fn line_cases() {
    assert_eq!(Err { msg: "a".to_string(), line: 1 }.line_of(), 1);
    assert_eq!(Err { msg: "b".to_string(), line: 8 }.line_of(), 8);
}
