#[derive(Debug, PartialEq, Eq)]
pub enum Color {
    Red,
    Green,
    Blue,
}

impl Color {
    pub fn other(c: Color) -> Self {
        if c == Self::Red {
            Self::Green
        } else {
            Self::Blue
        }
    }
}
