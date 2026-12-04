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

    pub fn remove(&mut self, key: i64) -> Option<i64> {
        self.map.remove(&key)
    }

    pub fn contains_key(&self, key: i64) -> bool {
        self.map.contains_key(&key)
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn insert_into_empty() {
        let mut db = Db::new();
        assert_eq!(db.insert(1, 10), None);
        assert_eq!(db.get(1), Some(10));
    }
}
