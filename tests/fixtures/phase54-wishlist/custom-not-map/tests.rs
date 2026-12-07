#[test]
fn bump_cases() {
    let mut h = Holder::new();
    assert_eq!(h.bump(), 1);
    assert_eq!(h.bump(), 2);
}
