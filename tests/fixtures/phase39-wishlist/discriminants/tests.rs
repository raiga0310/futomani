#[test]
fn ok_cases() {
    assert!(is_ok(Code::Ok));
    assert!(!is_ok(Code::NotFound));
}
