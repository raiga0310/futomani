pub fn label(x: i32) -> Option<String> {
    if x > 0 {
        Some("pos".to_string())
    } else {
        None
    }
}
