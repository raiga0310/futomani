pub fn parse_sign(x: i32) -> Result<i32, i32> {
    if x >= 0 {
        Ok(x)
    } else {
        Err(-x)
    }
}
