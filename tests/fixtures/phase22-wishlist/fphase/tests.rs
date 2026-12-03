#[test]
fn fphase_cases() {
    assert_eq!(phase(0.0), "ice");
    assert_eq!(phase(100.0), "steam");
}
