fn badge(status: &str) -> i64 {
    if status == "paid" {
        1
    } else if status == "pending" {
        2
    } else {
        0
    }
}
