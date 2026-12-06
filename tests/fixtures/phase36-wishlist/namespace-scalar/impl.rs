pub struct Config {
    pub verbose: bool,
}

impl Config {
    pub fn level(code: i32) -> i32 {
        if code < 0 {
            -1
        } else if code == 0 {
            0
        } else {
            1
        }
    }
}
