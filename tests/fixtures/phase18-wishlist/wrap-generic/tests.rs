#[test]
fn wrap_generic_cases() {
    assert!(positive(Wrap { value: 1i32 }));
    assert!(!positive(Wrap { value: 0i32 }));
}
