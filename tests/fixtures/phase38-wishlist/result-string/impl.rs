pub fn name_or_code(x: i32) -> Result<String, i32> {
    if x >= 0 {
        Ok("ok".to_string())
    } else {
        Err(x)
    }
}
