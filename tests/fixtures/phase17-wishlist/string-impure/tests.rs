#[test]
fn string_impure_cases() {
    assert!(starts_a(String::from("abc")));
    assert!(!starts_a(String::from("xyz")));
}
