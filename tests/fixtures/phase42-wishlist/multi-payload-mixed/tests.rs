#[test]
fn home_cases() {
    assert!(is_home(Ev2::At(0, "home".to_string())));
    assert!(!is_home(Ev2::At(0, "away".to_string())));
    assert!(!is_home(Ev2::At(1, "home".to_string())));
    assert!(!is_home(Ev2::Empty));
}
