#[test]
fn puts_when_absent() {
    let mut db = Db::new();
    assert_eq!(db.put_if_absent(1, 10), true);
    assert_eq!(db.get(1), Some(10));
}

#[test]
fn refuses_when_present() {
    let mut db = Db::new();
    db.insert(1, 10);
    assert_eq!(db.put_if_absent(1, 20), false);
    assert_eq!(db.get(1), Some(10));
}
