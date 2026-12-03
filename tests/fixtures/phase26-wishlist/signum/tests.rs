#[test]
fn sign_cases() {
    assert_eq!(sign(-7), -1);
    assert_eq!(sign(-1), -1);
    assert_eq!(sign(0), 0);
    assert_eq!(sign(1), 1);
    assert_eq!(sign(9), 1);
}
