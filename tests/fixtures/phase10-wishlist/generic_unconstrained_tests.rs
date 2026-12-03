#[test]
fn either_none() {
    assert!(either(true, None));
    assert!(!either(false, None));
}
