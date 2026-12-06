#[test]
fn below_threshold() {
    let mut c = Counter::new();
    assert_eq!(c.incr(), 1);
    assert_eq!(c.incr(), 2);
    assert!(!c.reset_if_high());
    assert_eq!(c.incr(), 3);
}

#[test]
fn at_threshold() {
    let mut c = Counter::new();
    for _ in 0..10 {
        c.incr();
    }
    assert!(c.reset_if_high());
    assert_eq!(c.incr(), 1);
}
