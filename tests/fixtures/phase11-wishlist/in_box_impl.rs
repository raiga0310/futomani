pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub fn in_box(p: Point) -> bool {
    p.x >= 0 && p.x <= 10 && p.y >= 0 && p.y <= 10
}
