struct Point {
    x: i32,
    y: i32,
}

fn get_x<T>(p: T) -> i32 {
    p.x
}
