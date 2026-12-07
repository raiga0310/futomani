#[test]
fn branch_in_body() {
    let mut c = Counter::new();
    for _ in 0..12 {
        if c.incr() >= 1 {
        }
    }
    assert!(c.reset_if_high());
}
