#[test]
fn sgreet_cases() {
    assert_eq!(greet("admin"), "root");
    assert_eq!(greet("bob"), "bob");
}
