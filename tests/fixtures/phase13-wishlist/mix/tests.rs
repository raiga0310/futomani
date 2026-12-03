#[test]
fn gate_cases() {
    assert!(gate(5, true));
    assert!(!gate(0, true));
    assert!(!gate(5, false));
}
