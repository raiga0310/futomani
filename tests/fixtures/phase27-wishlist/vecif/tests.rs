#[test]
fn span_cases() {
    assert_eq!(span(3), vec![0, 3]);
    assert_eq!(span(1), vec![0, 1]);
    assert_eq!(span(0), vec![]);
    assert_eq!(span(-2), vec![]);
}
