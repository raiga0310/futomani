pub struct Gate {
    count: i32,
}

impl Gate {
    pub fn new() -> Self {
        Gate { count: 0 }
    }

    pub fn bump(&mut self) -> bool {
        self.count += 1;
        self.count >= 10
    }
}
