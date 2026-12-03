#[test]
fn teen_turbofish() {
    assert!(!is_teen_g::<i64>(12));
    assert!(is_teen_g::<i64>(13));
    assert!(is_teen_g::<i64>(19));
    assert!(!is_teen_g::<i64>(20));
}
