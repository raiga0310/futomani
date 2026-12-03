fn is_teen(age: i64) -> bool {
    let lo = age >= 13;
    let hi = age <= 19;
    lo && hi
}
