#[test]
fn insert_into_empty() {
    let mut db = Db::new();
    assert_eq!(db.insert("a".to_string(), 10), None);
    assert_eq!(db.get("a".to_string()), Some(10));
    assert_eq!(db.len(), 1);
}

#[test]
fn insert_replaces_other_value() {
    let mut db = Db::new();
    db.insert("a".to_string(), 10);
    assert_eq!(db.insert("a".to_string(), 20), Some(10));
    assert_eq!(db.get("a".to_string()), Some(20));
}

#[test]
fn insert_same_value() {
    let mut db = Db::new();
    db.insert("a".to_string(), 10);
    assert_eq!(db.insert("a".to_string(), 10), Some(10));
    assert_eq!(db.get("a".to_string()), Some(10));
}

#[test]
fn insert_second_key() {
    let mut db = Db::new();
    db.insert("a".to_string(), 10);
    assert_eq!(db.insert("b".to_string(), 30), None);
    assert_eq!(db.len(), 2);
}
