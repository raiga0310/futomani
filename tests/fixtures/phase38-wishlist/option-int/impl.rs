pub fn checked(x: i32) -> Option<i32> {
    if x > 0 {
        Some(x)
    } else {
        None
    }
}
