#[test]
fn add_cases() {
    let mut a = Acc::new();
    assert_eq!(a.add(5), 5);
    assert_eq!(a.add(-2), 3);
}

#[test]
fn add_zero() {
    let mut a = Acc::new();
    assert_eq!(a.add(0), 0);
}
