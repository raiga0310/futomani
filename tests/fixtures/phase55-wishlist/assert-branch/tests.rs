#[test]
fn ok_case() {
    assert_eq!(guarded(3), 3);
}

#[test]
#[should_panic]
fn zero_case() {
    guarded(0);
}

#[test]
#[should_panic]
fn negative_case() {
    guarded(-2);
}
