#[test]
fn flip_cases() {
    let mut g = Gate { open: false };
    assert!(g.flip());
    assert!(!g.flip());
}
