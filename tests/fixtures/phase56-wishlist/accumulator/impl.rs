pub struct Acc {
    total: i64,
}

impl Acc {
    pub fn new() -> Self {
        Acc { total: 0 }
    }

    pub fn add(&mut self, x: i64) -> i64 {
        self.total += x;
        self.total
    }
}
