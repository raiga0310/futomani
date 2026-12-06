#[test]
fn flip_cases() {
    let mut g = Gate::closed();
    assert!(g.flip());
    assert!(!g.flip());
    assert!(g.flip());
}
