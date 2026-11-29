use crate::f as g;

fn check(x: bool, expected: bool) {
    assert_eq!(g(x), expected);
}

#[test]
fn cases() {
    check(true, true);
    assert_eq!(g(false), false);
}
