#[test]
fn accepts_cases() {
    assert!(accepts(&[0, 1]));
    assert!(!accepts(&[1, 2]));
    assert!(!accepts(&[2, 1]));
}
