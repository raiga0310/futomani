fn has_positive(xs: &[i32], key: i32) -> bool {
    key > 0 && xs.contains(&key)
}
