fn is_adult(age: Option<i32>) -> bool {
    matches!(age, Some(n) if n >= 18)
}
