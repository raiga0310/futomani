#[derive(Debug, PartialEq, Eq)]
pub enum Color {
    Red,
    Green,
    Blue,
}

impl Color {
    pub fn is_default(c: Color) -> bool {
        c == Self::Red
    }
}
