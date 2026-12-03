pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub struct Wrapper {
    pub inner: Point,
    pub active: bool,
}

pub fn active_in_range(w: Wrapper) -> bool {
    w.active && w.inner.x >= 0 && w.inner.x <= 10
}
