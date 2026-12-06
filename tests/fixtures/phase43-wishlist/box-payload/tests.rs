#[test]
fn zero_cases() {
    assert!(is_zero(Ev::Num(Box::new(0))));
    assert!(!is_zero(Ev::Num(Box::new(1))));
}
