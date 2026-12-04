#[test]
fn t() {
    let mut db = Db::new();
    assert_eq!(db.insert("a".to_string(), 10), None);
}
