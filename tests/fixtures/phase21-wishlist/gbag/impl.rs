struct Bag {
    items: Vec<i32>,
    v: i32,
}

fn get_v<T>(p: T) -> i32 {
    p.v
}
