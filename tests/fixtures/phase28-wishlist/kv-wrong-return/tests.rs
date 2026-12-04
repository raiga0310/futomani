#[test]
fn wrong_old_value() {
    let mut db = Db::new();
    db.insert(1, 10);
    assert_eq!(db.insert(1, 20), Some(99));
}

#[test]
fn wrong_post_state() {
    let mut db = Db::new();
    assert_eq!(db.insert(3, 30), None);
    assert_eq!(db.len(), 5);
}
