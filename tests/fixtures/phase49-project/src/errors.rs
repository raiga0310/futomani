use crate::bad::Bad;

pub struct Err {
    pub msg: String,
    pub line: i32,
}

impl Err {
    pub fn new(msg: String, line: i32) -> Self {
        Err { msg, line }
    }

    pub fn line_of(&self) -> i32 {
        self.line
    }
}

pub struct Source {
    pub items: Vec<i32>,
}

impl Source {
    pub fn first(&self) -> Result<Bad, Err> {
        if self.items.is_empty() {
            Err(Err::new("empty".to_string(), 0))
        } else {
            Ok(Bad::One(self.items[0]))
        }
    }
}
