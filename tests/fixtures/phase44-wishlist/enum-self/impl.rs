pub enum Shape {
    Circle(i32),
    Dot,
}

impl Shape {
    pub fn is_dot(&self) -> bool {
        match self {
            Shape::Dot => true,
            Shape::Circle(_) => false,
        }
    }
}
