use std::collections::HashMap;

pub struct Db {
    a: HashMap<i64, i64>,
    b: HashMap<i64, i64>,
}

impl Db {
    pub fn new() -> Self {
        Db { a: HashMap::new(), b: HashMap::new() }
    }

    pub fn insert(&mut self, key: i64, value: i64) -> Option<i64> {
        self.a.insert(key, value)
    }
}
