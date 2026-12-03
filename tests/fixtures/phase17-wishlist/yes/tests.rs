#[test]
fn yes_cases() {
    assert!(is_yes(String::from("yes")));
    assert!(!is_yes("no".to_string()));
}
