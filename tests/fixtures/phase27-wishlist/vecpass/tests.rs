#[test]
fn identity_cases() {
    assert_eq!(identity(vec![1, 2]), vec![1, 2]);
    assert_eq!(identity(vec![]), vec![]);
}
