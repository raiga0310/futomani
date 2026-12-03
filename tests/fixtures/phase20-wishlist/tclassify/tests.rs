#[test]
fn tclassify_cases() {
    assert_eq!(classify(-1), (false, 1));
    assert_eq!(classify(0), (true, 0));
}
