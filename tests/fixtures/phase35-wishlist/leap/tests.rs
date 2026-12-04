#[test]
fn leap_tests() {
    assert_eq!(is_leap_year(1996), true);
    assert_eq!(is_leap_year(1997), false);
    assert_eq!(is_leap_year(1900), false);
    //assert_eq!(is_leap_year(2000), true);
}
