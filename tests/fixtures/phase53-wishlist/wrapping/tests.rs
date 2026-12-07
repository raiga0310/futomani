#[test]
fn bump_cases() {
    assert_eq!(bump(0), 1);
    assert_eq!(bump(254), 255);
    assert_eq!(bump(255), 0);
}
