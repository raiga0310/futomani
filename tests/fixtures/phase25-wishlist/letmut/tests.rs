#[test]
fn letmut_cases() {
    assert_eq!(bump(1), 2);
    assert_eq!(bump(-1), 0);
}
