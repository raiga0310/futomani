fn rate(age: i64) -> i64 {
    let senior = age >= 65;
    let base = if senior {
        15
    } else if age >= 18 {
        10
    } else {
        0
    };
    base
}
