#[test]
fn label_cases() {
    assert_eq!(label(1), Cmd::Run("fast".to_string()));
    assert_eq!(label(0), Cmd::Stop);
    assert_eq!(label(-1), Cmd::Stop);
}
