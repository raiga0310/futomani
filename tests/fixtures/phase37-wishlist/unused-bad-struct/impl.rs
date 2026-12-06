pub struct Reg {
    pub map: std::collections::HashMap<i32, i32>,
    pub n: i32,
}

pub fn is_short(x: i32) -> bool {
    x < 10
}
