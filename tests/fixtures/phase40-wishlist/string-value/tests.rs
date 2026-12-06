#[test]
fn insert_into_empty() {
    let mut db = Db::new();
    assert_eq!(db.insert(1, "x".to_string()), None);
    assert_eq!(db.get(1), Some("x".to_string()));
}

#[test]
fn insert_replaces_other_value() {
    let mut db = Db::new();
    db.insert(1, "x".to_string());
    assert_eq!(db.insert(1, "y".to_string()), Some("x".to_string()));
    assert_eq!(db.get(1), Some("y".to_string()));
}

#[test]
fn insert_same_value() {
    let mut db = Db::new();
    db.insert(1, "x".to_string());
    assert_eq!(db.insert(1, "x".to_string()), Some("x".to_string()));
}
