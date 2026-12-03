#[test]
fn big_cases() {
    assert!(!big(0));
    assert!(big(10_000));
}
