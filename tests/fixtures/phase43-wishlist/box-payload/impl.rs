pub enum Ev {
    Num(Box<i32>),
    Empty,
}

pub fn is_zero(e: Ev) -> bool {
    match e {
        Ev::Num(n) => *n == 0,
        Ev::Empty => false,
    }
}
