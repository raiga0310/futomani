pub enum Ev {
    Pair(i32, i32),
    Empty,
}

pub fn make(x: i32) -> Ev {
    if x > 0 {
        Ev::Pair(x, x)
    } else {
        Ev::Empty
    }
}
