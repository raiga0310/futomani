#[test]
fn balanced_cases() {
    assert!(is_balanced(Ev::Pair(1, 1)));
    assert!(!is_balanced(Ev::Pair(1, 2)));
    assert!(!is_balanced(Ev::Single(3)));
}
