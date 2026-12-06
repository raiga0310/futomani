#[test]
fn dot_cases() {
    assert!(Shape::Dot.is_dot());
    assert!(!Shape::Circle(1).is_dot());
}
