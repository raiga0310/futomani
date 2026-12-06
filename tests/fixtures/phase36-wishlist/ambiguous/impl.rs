pub struct Alpha {
    pub v: i32,
}

impl Alpha {
    pub fn code(x: i32) -> bool {
        x > 0
    }
}

pub struct Beta {
    pub v: i32,
}

impl Beta {
    pub fn code(x: i32) -> bool {
        x < 0
    }
}
