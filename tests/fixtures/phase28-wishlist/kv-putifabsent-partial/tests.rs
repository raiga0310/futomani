#[test]
fn puts_when_absent() {
    let mut db = Db::new();
    assert_eq!(db.put_if_absent(1, 10), true);
    assert_eq!(db.get(1), Some(10));
}
