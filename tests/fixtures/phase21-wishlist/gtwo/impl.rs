struct Point {
    x: i32,
    y: i32,
}

struct Size {
    w: i32,
    h: i32,
}

fn first_x<T>(p: T) -> i32 {
    p.x
}
