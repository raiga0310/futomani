#[test]
fn letchain_cases() {
    assert_eq!(clamp_label(-5), 0);
    assert_eq!(clamp_label(50), 50);
    assert_eq!(clamp_label(500), 100);
}
