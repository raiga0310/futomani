pub enum Tok {
    Num(i32),
    Word,
    Eof,
}

pub fn make(x: i32) -> Tok {
    if x > 0 {
        Tok::Num(x)
    } else {
        Tok::Word
    }
}
