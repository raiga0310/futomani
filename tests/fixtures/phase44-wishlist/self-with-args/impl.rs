pub struct Counter {
    pub base: i32,
}

impl Counter {
    pub fn add(&self, x: i32) -> i32 {
        self.base + x
    }
}
