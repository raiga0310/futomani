#[test]
fn get_cases() {
    let mut s: Store<i64> = Store::new();
    assert_eq!(s.get(1), None);
    s.put(1, "a".to_string());
    assert_eq!(s.get(1), Some("a".to_string()));
    assert_eq!(s.get(2), None);
}
