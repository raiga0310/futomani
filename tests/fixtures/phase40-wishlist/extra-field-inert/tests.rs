#[test]
fn insert_into_empty() {
    let mut db = Db::new();
    assert_eq!(db.insert(1, 10), None);
    assert_eq!(db.get(1), Some(10));
    assert_eq!(db.len(), 1);
}

#[test]
fn insert_replaces_other_value() {
    let mut db = Db::new();
    db.insert(1, 10);
    assert_eq!(db.insert(1, 20), Some(10));
    assert_eq!(db.get(1), Some(20));
    assert_eq!(db.len(), 1);
}

#[test]
fn insert_same_value() {
    let mut db = Db::new();
    db.insert(1, 10);
    assert_eq!(db.insert(1, 10), Some(10));
    assert_eq!(db.get(1), Some(10));
}

#[test]
fn insert_second_key() {
    let mut db = Db::new();
    db.insert(1, 10);
    assert_eq!(db.insert(2, 30), None);
    assert_eq!(db.len(), 2);
}
