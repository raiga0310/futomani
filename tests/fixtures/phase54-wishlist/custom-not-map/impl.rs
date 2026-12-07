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

pub struct Holder {
    c: Counter,
    total: i32,
}

impl Holder {
    pub fn new() -> Self {
        Holder { c: Counter::new(), total: 0 }
    }

    pub fn bump(&mut self) -> i32 {
        self.total = self.c.incr();
        self.total
    }
}
