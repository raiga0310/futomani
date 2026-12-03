fn sign(x: i32) -> i32 {
    let neg = x < 0;
    return if neg { -1 } else { 1 };
}
