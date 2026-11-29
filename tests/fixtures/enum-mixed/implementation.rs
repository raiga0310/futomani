enum Color {
    Red,
    Green,
    Blue,
}

fn ready(c: Color, flag: bool) -> bool {
    (c == Color::Red) && flag
}
