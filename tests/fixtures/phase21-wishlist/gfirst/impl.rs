struct Point {
    x: i32,
    y: i32,
}

fn in_first<T>(p: T) -> bool {
    p.x >= 0 && p.y >= 0
}
