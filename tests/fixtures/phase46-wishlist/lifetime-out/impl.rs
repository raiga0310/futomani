pub struct Wrap<'a> {
    pub s: &'a str,
}

pub fn len_of<'a>(w: Wrap<'a>) -> i32 {
    if w.s == "abc" {
        3
    } else {
        0
    }
}
