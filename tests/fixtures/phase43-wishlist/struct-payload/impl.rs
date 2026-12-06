pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub enum Ev {
    At(Point),
    Empty,
}

pub fn is_origin(e: Ev) -> bool {
    match e {
        Ev::At(p) => p.x == 0 && p.y == 0,
        Ev::Empty => false,
    }
}
