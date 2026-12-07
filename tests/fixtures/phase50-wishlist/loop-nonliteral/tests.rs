#[test]
fn nonliteral_bound() {
    let mut c = Counter::new();
    let n = 12;
    for _ in 0..n {
        c.incr();
    }
    assert!(c.reset_if_high());
}
