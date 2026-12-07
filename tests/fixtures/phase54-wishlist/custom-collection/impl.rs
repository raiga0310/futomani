pub struct MultiMap {
    entries: Vec<(i64, String)>,
}

impl MultiMap {
    pub fn new() -> Self {
        MultiMap { entries: Vec::new() }
    }

    pub fn insert(&mut self, key: i64, value: String) {
        self.entries.push((key, value));
    }

    pub fn get_first(&self, key: i64) -> Option<String> {
        self.entries.iter().find(|(k, _)| *k == key).map(|(_, v)| v.clone())
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }
}

pub struct Store {
    m: MultiMap,
}

impl Store {
    pub fn new() -> Self {
        Store { m: MultiMap::new() }
    }

    pub fn put(&mut self, key: i64, value: String) {
        self.m.insert(key, value);
    }

    pub fn get(&self, key: i64) -> Option<String> {
        self.m.get_first(key)
    }
}
