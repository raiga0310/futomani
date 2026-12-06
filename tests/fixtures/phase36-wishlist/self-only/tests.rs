#[test]
fn get_cases() {
    let counter = Counter { n: 7 };
    assert_eq!(counter.get(), 7);
}
