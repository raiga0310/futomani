#[test]
fn slabel_cases() {
    assert_eq!(label(true), "adult");
    assert_eq!(label(false), String::from("minor"));
}
