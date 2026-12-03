#[test]
fn vaccepts_cases() {
    assert!(accepts(&vec![0, 1]));
    assert!(!accepts(&vec![1, 2]));
    assert!(!accepts(&vec![2, 1]));
}
