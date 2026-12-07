pub struct Range {
    pub lo: i32,
    pub hi: i32,
}

impl Range {
    pub fn new(lo: i32, hi: i32) -> Self {
        Range { lo, hi }
    }

    pub fn contains(&self, v: i32) -> bool {
        v >= self.lo && v <= self.hi
    }
}
