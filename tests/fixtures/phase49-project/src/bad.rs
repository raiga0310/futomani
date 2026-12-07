pub enum Bad {
    Many(Vec<i32>),
    One(i32),
}

pub fn is_many(b: Bad) -> bool {
    match b {
        Bad::Many(_) => true,
        Bad::One(_) => false,
    }
}
