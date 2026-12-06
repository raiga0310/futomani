use std::collections::HashMap;

pub struct Db {
    map: HashMap<i64, i64>,
    capacity: usize,
}

impl Db {
    pub fn new() -> Self {
        Db { map: HashMap::new(), capacity: 16 }
    }

    pub fn insert(&mut self, key: i64, value: i64) -> Option<i64> {
        self.map.insert(key, value)
    }

    pub fn get(&self, key: i64) -> Option<i64> {
        self.map.get(&key).copied()
    }
}
