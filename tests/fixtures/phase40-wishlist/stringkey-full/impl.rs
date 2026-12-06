use std::collections::HashMap;

pub struct Db {
    map: HashMap<String, i64>,
}

impl Db {
    pub fn new() -> Self {
        Db { map: HashMap::new() }
    }

    pub fn insert(&mut self, key: String, value: i64) -> Option<i64> {
        self.map.insert(key, value)
    }

    pub fn get(&self, key: String) -> Option<i64> {
        self.map.get(&key).copied()
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }
}
