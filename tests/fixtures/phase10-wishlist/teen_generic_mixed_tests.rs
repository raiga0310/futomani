#[test]
fn teen_mixed() {
    assert!(is_teen_g(15));
    assert!(is_teen_g::<i64>(15));
}
