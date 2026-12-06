pub enum Entry<'a> {
    Text(&'a str),
    Empty,
}

pub struct Config {
    pub verbose: bool,
}

impl Config {
    pub fn accepts(x: i32) -> bool {
        x > 0
    }
}
