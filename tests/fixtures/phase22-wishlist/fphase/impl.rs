fn phase(x: f64) -> &'static str {
    if x == 0.0 {
        "ice"
    } else if x == 100.0 {
        "steam"
    } else {
        "water"
    }
}
