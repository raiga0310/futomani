use phase37_project::is_short;

#[test]
fn short_cases() {
    assert!(is_short(3));
    assert!(!is_short(10));
    assert!(!is_short(25));
}
