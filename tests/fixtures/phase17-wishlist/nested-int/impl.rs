fn deep_positive(x: Option<Option<i32>>) -> bool {
    matches!(x, Some(Some(n)) if n > 0)
}
