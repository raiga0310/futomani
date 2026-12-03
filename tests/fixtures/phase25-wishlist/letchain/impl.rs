fn clamp_label(x: i32) -> i32 {
    let neg = x < 0;
    let big = x > 100;
    let mid = if neg {
        0
    } else if big {
        100
    } else {
        x
    };
    mid
}
