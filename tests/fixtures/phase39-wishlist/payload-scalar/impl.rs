pub enum Tok {
    Num(i32),
    Word,
    Eof,
}

pub fn is_num(t: Tok) -> bool {
    match t {
        Tok::Num(_) => true,
        _ => false,
    }
}
