pub struct Limits {
    pub max: i32,
}

impl Limits {
    pub fn classify(code: i32) -> i32 {
        if code < 0 {
            -1
        } else if code == 0 {
            0
        } else {
            1
        }
    }
}
