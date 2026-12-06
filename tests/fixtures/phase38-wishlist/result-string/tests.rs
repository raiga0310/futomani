#[test]
fn name_cases() {
    assert_eq!(name_or_code(3), Ok("ok".to_string()));
    assert_eq!(name_or_code(0), Ok("ok".to_string()));
    assert_eq!(name_or_code(-2), Err(-2));
}
