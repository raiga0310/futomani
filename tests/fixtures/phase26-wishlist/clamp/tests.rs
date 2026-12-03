#[test]
fn clamp_cases() {
    assert_eq!(clamp_age(-1), 0);
    assert_eq!(clamp_age(0), 0);
    assert_eq!(clamp_age(1), 1);
    assert_eq!(clamp_age(30), 30);
    assert_eq!(clamp_age(119), 119);
    assert_eq!(clamp_age(120), 120);
    assert_eq!(clamp_age(121), 120);
    assert_eq!(clamp_age(200), 120);
}
