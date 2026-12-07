pub fn h(x: i32) -> bool {
    x > 0
}

pub fn g(x: i32) -> bool {
    h(x) && x < 10
}

pub fn f(x: i32) -> bool {
    g(x)
}
