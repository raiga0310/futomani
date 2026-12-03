#[test]
fn letrate_cases() {
    assert_eq!(rate(70), 15);
    assert_eq!(rate(30), 10);
    assert_eq!(rate(10), 0);
}
