#[test]
fn flags_cases() {
    assert_eq!(flags(2), vec![true, false]);
    assert_eq!(flags(1), vec![true, false]);
    assert_eq!(flags(0), vec![false, true]);
    assert_eq!(flags(-1), vec![false, false]);
    assert_eq!(flags(-3), vec![false, false]);
}
