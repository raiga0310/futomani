use std::collections::HashMap;

pub struct Db {
    map: HashMap<i64, String>,
}

impl Db {
    pub fn new() -> Self {
        Db { map: HashMap::new() }
    }

    pub fn insert(&mut self, key: i64, value: String) -> Option<String> {
        self.map.insert(key, value)
    }

    pub fn get(&self, key: i64) -> Option<String> {
        self.map.get(&key).cloned()
    }
}
