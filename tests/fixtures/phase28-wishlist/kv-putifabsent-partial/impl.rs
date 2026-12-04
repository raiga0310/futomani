use std::collections::HashMap;

pub struct Db {
    map: HashMap<i64, i64>,
}

impl Db {
    pub fn new() -> Self {
        Db { map: HashMap::new() }
    }

    pub fn insert(&mut self, key: i64, value: i64) -> Option<i64> {
        self.map.insert(key, value)
    }

    pub fn get(&self, key: i64) -> Option<i64> {
        self.map.get(&key).copied()
    }

    pub fn put_if_absent(&mut self, key: i64, value: i64) -> bool {
        if self.map.contains_key(&key) {
            false
        } else {
            self.map.insert(key, value);
            true
        }
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }
}
