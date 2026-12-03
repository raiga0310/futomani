struct Point {
    x: i32,
    y: i32,
}

fn check<T>(p: Point, x: T) -> bool {
    p.x > 0 && x == 0
}
