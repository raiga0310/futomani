#[test]
fn discount_tests() {
    assert_eq!(discount_rate(30, Tier::Free), 10);
    assert_eq!(discount_rate(70, Tier::Free), 15);
    assert_eq!(discount_rate(10, Tier::Free), 0);
    assert_eq!(discount_rate(30, Tier::Pro), 10);
    assert_eq!(discount_rate(70, Tier::Pro), 15);
    assert_eq!(discount_rate(30, Tier::Premium), 20);
    assert_eq!(discount_rate(64, Tier::Free), 10);
    assert_eq!(discount_rate(66, Tier::Free), 15);
}
