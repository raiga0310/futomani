#[test]
fn some_case() {
    assert_eq!(expect_some(Some(3)), 3);
}

#[test]
#[should_panic]
fn none_case() {
    expect_some(None);
}
