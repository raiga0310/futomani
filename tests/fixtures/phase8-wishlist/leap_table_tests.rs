#[test]
fn leap_table() {
    for (year, expected) in [(1996, true), (1997, false), (1900, false), (2000, true)] {
        assert_eq!(is_leap_year(year), expected);
    }
}
