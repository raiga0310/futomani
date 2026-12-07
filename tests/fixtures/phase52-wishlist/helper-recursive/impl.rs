pub fn steps(n: i32) -> i32 {
    if n <= 1 {
        0
    } else if n % 2 == 0 {
        1 + steps(n / 2)
    } else {
        1 + steps(3 * n + 1)
    }
}

pub fn quick(n: i32) -> bool {
    steps(n) < 5
}
