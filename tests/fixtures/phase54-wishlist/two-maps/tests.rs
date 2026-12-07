#[test]
fn user_cases() {
    let mut db = Db::new();
    assert_eq!(db.get_user(1), None);
    db.insert_user(1, "a".to_string());
    db.insert_score(1, 50);
    assert_eq!(db.get_user(1), Some("a".to_string()));
    assert_eq!(db.get_user(2), None);
    db.insert_score(2, 70);
    assert_eq!(db.get_user(2), None);
}
