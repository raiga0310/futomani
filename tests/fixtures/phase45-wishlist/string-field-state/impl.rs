pub struct Named {
    name: String,
    count: i32,
}

impl Named {
    pub fn new() -> Self {
        Named { name: "anon".to_string(), count: 0 }
    }

    pub fn set_name(&mut self, name: String) -> bool {
        if self.name == name {
            false
        } else {
            self.name = name;
            self.count += 1;
            true
        }
    }

    pub fn renames(&self) -> i32 {
        self.count
    }
}
