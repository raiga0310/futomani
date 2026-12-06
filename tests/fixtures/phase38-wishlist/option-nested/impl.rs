pub fn deep(x: i32) -> Option<Option<i32>> {
    if x > 0 {
        Some(Some(x))
    } else {
        None
    }
}
