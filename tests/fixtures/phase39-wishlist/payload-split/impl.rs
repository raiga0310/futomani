pub enum Tok {
    Num(i32),
    Word,
    Eof,
}

pub fn is_positive_num(t: Tok) -> bool {
    match t {
        Tok::Num(n) => n > 0,
        _ => false,
    }
}
