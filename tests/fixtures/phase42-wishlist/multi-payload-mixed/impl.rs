pub enum Ev2 {
    At(i32, String),
    Empty,
}

pub fn is_home(e: Ev2) -> bool {
    match e {
        Ev2::At(n, s) => n == 0 && s == "home",
        _ => false,
    }
}
