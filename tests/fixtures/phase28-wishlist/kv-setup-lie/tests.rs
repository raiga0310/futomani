#[test]
fn setup_claims_an_absent_key() {
    let mut db = Db::new();
    db.insert(1, 10);
    assert!(db.contains_key(2));
    assert_eq!(db.get(1), Some(10));
}
