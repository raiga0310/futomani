use std::collections::HashMap;

pub struct Db {
    users: HashMap<i64, String>,
    scores: HashMap<i64, i64>,
}

impl Db {
    pub fn new() -> Self {
        Db { users: HashMap::new(), scores: HashMap::new() }
    }

    pub fn insert_user(&mut self, key: i64, name: String) -> Option<String> {
        self.users.insert(key, name)
    }

    pub fn insert_score(&mut self, key: i64, score: i64) -> Option<i64> {
        self.scores.insert(key, score)
    }

    pub fn get_user(&self, key: i64) -> Option<String> {
        self.users.get(&key).cloned()
    }
}
