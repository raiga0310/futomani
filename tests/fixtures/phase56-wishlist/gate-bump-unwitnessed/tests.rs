#[test]
fn bump_cases() {
    let mut g = Gate::new();
    assert!(!g.bump());
    assert!(!g.bump());
    assert!(!g.bump());
}
