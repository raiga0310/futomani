pub enum Kind {
    A,
    B,
}

pub enum Ev {
    Wrap(Box<Kind>),
    Empty,
}

pub fn is_a(e: Ev) -> bool {
    match e {
        Ev::Wrap(k) => *k == Kind::A,
        Ev::Empty => false,
    }
}
