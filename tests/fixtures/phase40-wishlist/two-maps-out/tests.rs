#[test]
fn t() {
    let mut db = Db::new();
    assert_eq!(db.insert(1, 10), None);
}
