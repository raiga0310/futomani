#[test]
fn add_cases() {
    assert_eq!(Counter { base: 10 }.add(1), 11);
    assert_eq!(Counter { base: 10 }.add(-10), 0);
    assert_eq!(Counter { base: 10 }.add(0), 10);
}
