use crate::types::{Point, Tok};

pub fn is_word(t: Tok) -> bool {
    match t {
        Tok::Word(_) => true,
        Tok::Eof => false,
    }
}

pub fn is_origin(p: Point) -> bool {
    p.x == 0 && p.y == 0
}

pub fn is_word_reexported(t: crate::Tok) -> bool {
    match t {
        crate::Tok::Word(_) => true,
        crate::Tok::Eof => false,
    }
}

pub fn classify_missing(t: Missing) -> bool {
    match t {
        Missing::A => true,
        Missing::B => false,
    }
}
