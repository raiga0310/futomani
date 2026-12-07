#[test]
fn div_cases() {
    assert_eq!(idiv(6, 2), 3);
    assert_eq!(idiv(5, 2), 2);
}

#[test]
#[should_panic]
fn div_by_zero() {
    idiv(1, 0);
}
