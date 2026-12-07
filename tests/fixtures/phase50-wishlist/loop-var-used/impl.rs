pub struct Counter {
    count: i32,
}

impl Counter {
    pub fn new() -> Self {
        Counter { count: 0 }
    }

    pub fn add(&mut self, n: i32) -> i32 {
        self.count += n;
        self.count
    }

    pub fn reset_if_high(&mut self) -> bool {
        if self.count >= 10 {
            self.count = 0;
            true
        } else {
            false
        }
    }
}
