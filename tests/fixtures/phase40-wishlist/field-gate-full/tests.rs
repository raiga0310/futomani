#[test]
fn refused_when_capacity_zero() {
    let mut db = Db::with_capacity(0);
    assert_eq!(db.insert(1, 10), None);
    assert_eq!(db.get(1), None);
}

#[test]
fn insert_into_empty() {
    let mut db = Db::with_capacity(2);
    assert_eq!(db.insert(1, 10), None);
    assert_eq!(db.get(1), Some(10));
}

#[test]
fn insert_replaces_other_value() {
    let mut db = Db::with_capacity(2);
    db.insert(1, 10);
    assert_eq!(db.insert(1, 20), Some(10));
}

#[test]
fn insert_same_value() {
    let mut db = Db::with_capacity(2);
    db.insert(1, 10);
    assert_eq!(db.insert(1, 10), Some(10));
}
