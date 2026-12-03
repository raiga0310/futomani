#[test]
fn mixed_inst_cases() {
    assert!(positive(Wrap { value: 1i32 }));
    assert!(positive(Wrap { value: 1i64 }));
}
