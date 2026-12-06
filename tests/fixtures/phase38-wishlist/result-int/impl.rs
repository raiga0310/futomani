pub fn abs_or_err(x: i32) -> Result<i32, i32> {
    if x >= 0 {
        Ok(x)
    } else {
        Err(-x)
    }
}
