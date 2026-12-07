#[test]
fn err_cases() {
    assert_eq!(make_err(0), Err { msg: "ok".to_string(), code: 0 });
    assert_eq!(make_err(3), Err { msg: "bad".to_string(), code: 3 });
    assert_eq!(make_err(-2), Err { msg: "bad".to_string(), code: -2 });
}
