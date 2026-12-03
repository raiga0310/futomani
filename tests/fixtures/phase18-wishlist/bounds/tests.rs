#[test]
fn bounds_cases() {
    assert_eq!(bounds(-5), Pair { lo: -5, hi: 0 });
    assert_eq!(bounds(3), Pair { lo: 0, hi: 3 });
}
