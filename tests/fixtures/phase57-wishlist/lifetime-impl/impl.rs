pub struct Counter<'a> {
    tag: &'a str,
    count: i32,
}

impl<'a> Counter<'a> {
    pub fn new(tag: &'a str) -> Self {
        Counter { tag, count: 0 }
    }

    pub fn incr(&mut self) -> i32 {
        self.count += 1;
        self.count
    }
}
