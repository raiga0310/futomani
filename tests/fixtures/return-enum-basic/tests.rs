#[test]
fn cases() {
    assert_eq!(next(Light::Red), Light::Green);
    assert_eq!(next(Light::Green), Light::Red);
}
