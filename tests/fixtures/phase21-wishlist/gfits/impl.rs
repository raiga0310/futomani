struct Point {
    x: i32,
    y: i32,
}

struct Size {
    w: i32,
    h: i32,
}

fn fits<T>(s: Size, p: T) -> bool {
    p.x <= s.w && p.y <= s.h
}
