pub fn is_adult(age: i32) -> bool {
    age >= 18
}

pub fn can_drink(age: i32) -> bool {
    is_adult(age) && age < 65
}
