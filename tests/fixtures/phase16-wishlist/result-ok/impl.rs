fn ok_positive(r: Result<i32, ()>) -> bool {
    matches!(r, Ok(n) if n > 0)
}
