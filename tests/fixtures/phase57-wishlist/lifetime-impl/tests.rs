#[test]
fn incr_cases() {
    let mut c = Counter::new("hits");
    assert_eq!(c.incr(), 1);
    assert_eq!(c.incr(), 2);
}
