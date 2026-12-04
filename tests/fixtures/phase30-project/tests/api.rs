#[test]
fn insert_via_api() {
    let mut db = Db::new();
    assert_eq!(db.insert(2, 20), None);
    assert_eq!(db.len(), 1);
}

#[test]
fn classify_cases() {
    assert!(classify(1));
    assert!(!classify(-1));
}
