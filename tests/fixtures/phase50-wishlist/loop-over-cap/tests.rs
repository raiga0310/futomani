#[test]
fn far_past_threshold() {
    let mut c = Counter::new();
    for _ in 0..100 {
        c.incr();
    }
    assert!(c.reset_if_high());
    assert_eq!(c.incr(), 1);
}
