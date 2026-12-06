#[test]
fn code_cases() {
    assert!(Beta::code(-3));
    assert!(!Beta::code(5));
}
