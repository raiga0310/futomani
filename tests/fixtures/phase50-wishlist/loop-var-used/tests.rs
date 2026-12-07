#[test]
fn var_used_as_argument() {
    let mut c = Counter::new();
    for i in 1..4 {
        c.add(i);
    }
    assert!(!c.reset_if_high());
}
