pub enum Tok {
    Num { value: i32 },
    Word,
}

pub struct Wrap {
    pub t: Tok,
    pub n: i32,
}

pub fn is_positive(w: Wrap) -> bool {
    w.n > 0
}
