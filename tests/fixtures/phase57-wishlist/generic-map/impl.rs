use std::collections::HashMap;

pub struct Store<K> {
    map: HashMap<K, String>,
}

impl<K: Eq + std::hash::Hash> Store<K> {
    pub fn new() -> Self {
        Store { map: HashMap::new() }
    }

    pub fn put(&mut self, key: K, value: String) -> Option<String> {
        self.map.insert(key, value)
    }

    pub fn get(&self, key: K) -> Option<String> {
        self.map.get(&key).cloned()
    }
}
