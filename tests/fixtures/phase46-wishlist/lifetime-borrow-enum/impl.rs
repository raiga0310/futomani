pub enum Tok {
    Num(i32),
    Word,
}

pub fn is_num<'a>(t: &'a Tok) -> bool {
    match t {
        Tok::Num(_) => true,
        Tok::Word => false,
    }
}
