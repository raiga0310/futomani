#[test]
fn first_story() {
    let mut db = Db::new();
    assert_eq!(db.insert(1, 10), None);
}

#[test]
fn second_story() {
    let mut db = Db::new();
    assert_eq!(db.insert(1, 10), Some(10));
}
