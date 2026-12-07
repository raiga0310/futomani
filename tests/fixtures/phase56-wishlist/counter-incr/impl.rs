pub struct Counter {
    count: i32,
}

impl Counter {
    pub fn new() -> Self {
        Counter { count: 0 }
    }

    pub fn incr(&mut self) -> i32 {
        self.count += 1;
        self.count
    }
}
