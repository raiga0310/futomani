pub enum Ev {
    Pair(i32, i32),
    Single(i32),
    Empty,
}

pub fn is_balanced(e: Ev) -> bool {
    match e {
        Ev::Pair(a, b) => a == b,
        _ => false,
    }
}
