pub enum Tok {
    Num(i32),
    Word,
}

pub enum Ev {
    One(Tok),
    Empty,
}

pub fn is_positive(e: Ev) -> bool {
    match e {
        Ev::One(Tok::Num(n)) => n > 0,
        _ => false,
    }
}
