#[test]
fn rename_cases() {
    let mut n = Named::new();
    assert!(!n.set_name("anon".to_string()));
    assert_eq!(n.renames(), 0);
    assert!(n.set_name("bob".to_string()));
    assert_eq!(n.renames(), 1);
    assert!(!n.set_name("bob".to_string()));
    assert_eq!(n.renames(), 1);
}
