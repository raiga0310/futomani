pub enum Tok {
    Word(String),
    Num(i32),
    Eof,
}

pub fn is_word(t: Tok) -> bool {
    match t {
        Tok::Word(_) => true,
        _ => false,
    }
}
