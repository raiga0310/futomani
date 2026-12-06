#[test]
fn fast_cases() {
    assert!(is_fast(Cmd::Run("fast".to_string())));
    assert!(!is_fast(Cmd::Run("slow".to_string())));
    assert!(!is_fast(Cmd::Stop));
}
