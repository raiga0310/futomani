#[test]
fn remove_present() {
    let mut db = Db::new();
    db.insert(1, 10);
    db.insert(2, 20);
    assert_eq!(db.remove(1), Some(10));
    assert_eq!(db.get(1), None);
    assert_eq!(db.len(), 1);
}

#[test]
fn remove_absent() {
    let mut db = Db::new();
    db.insert(1, 10);
    assert_eq!(db.remove(9), None);
    assert_eq!(db.len(), 1);
}
