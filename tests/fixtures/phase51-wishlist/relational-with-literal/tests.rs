#[test]
fn g_cases() {
    assert!(g(1, 2));
    assert!(!g(0, 1));
    assert!(!g(2, 1));
    assert!(!g(1, 1));
}
