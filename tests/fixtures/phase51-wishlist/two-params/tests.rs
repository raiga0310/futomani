#[test]
fn between_cases() {
    assert!(between(1, 2));
    assert!(!between(2, 1));
    assert!(!between(2, 2));
}
