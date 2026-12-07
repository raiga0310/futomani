pub struct Err {
    msg: String,
    line: i32,
}

impl Err {
    pub fn new(msg: String, line: i32) -> Self {
        Err { msg, line }
    }

    pub fn line_of(&self) -> i32 {
        self.line
    }
}
