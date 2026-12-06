pub enum Entry<'a> {
    Text(&'a str),
    Empty,
}

pub fn is_short(x: i32) -> bool {
    x < 10
}
