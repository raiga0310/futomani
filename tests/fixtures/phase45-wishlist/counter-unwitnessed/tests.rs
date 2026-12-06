#[test]
fn below_threshold_only() {
    let mut c = Counter::new();
    assert_eq!(c.incr(), 1);
    assert!(!c.reset_if_high());
}
