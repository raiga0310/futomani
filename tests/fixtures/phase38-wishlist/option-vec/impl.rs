pub fn wrap(x: i32) -> Option<Vec<i32>> {
    if x > 0 {
        Some(vec![x])
    } else {
        None
    }
}
