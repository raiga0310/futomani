#[test]
fn abs_cases() {
    assert_eq!(abs_or_err(1), Ok(1));
    assert_eq!(abs_or_err(0), Ok(0));
    assert_eq!(abs_or_err(-1), Err(1));
}
