#[test]
fn get_present() {
    let mut db = Db::new();
    db.insert(1, 10);
    db.insert(2, 20);
    assert_eq!(db.get(1), Some(10));
    assert_eq!(db.get(2), Some(20));
}

#[test]
fn get_absent() {
    let mut db = Db::new();
    db.insert(1, 10);
    assert_eq!(db.get(9), None);
    assert_eq!(db.get(1), Some(10));
}
