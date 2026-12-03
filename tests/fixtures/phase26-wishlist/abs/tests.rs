#[test]
fn abs_cases() {
    assert!(is_big(150));
    assert!(is_big(-150));
    assert!(!is_big(50));
    assert!(!is_big(-50));
}
#[test]
fn abs_cut_cases() {
    assert!(is_big(101));
    assert!(!is_big(100));
    assert!(is_big(-101));
    assert!(!is_big(-100));
}
