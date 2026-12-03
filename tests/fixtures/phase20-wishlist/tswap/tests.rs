#[test]
fn tswap_cases() {
    assert_eq!(swap((1, 2)), (2, 1));
    assert_eq!(swap((3, 3)), (3, 3));
}
