#[test]
fn index_index_cases() {
    assert!(increasing(&[1, 2]));
    assert!(!increasing(&[2, 1]));
}
