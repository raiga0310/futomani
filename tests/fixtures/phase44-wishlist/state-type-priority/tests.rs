#[test]
fn get_cases() {
    let mut db = Db::new();
    assert_eq!(db.get(1), None);
    db.insert(1, 10);
    assert_eq!(db.get(1), Some(10));
    assert_eq!(db.get(2), None);
}
