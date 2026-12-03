struct Pair {
    lo: i32,
    hi: i32,
}

fn bounds(x: i32) -> Pair {
    if x < 0 {
        Pair { lo: x, hi: 0 }
    } else {
        Pair { lo: 0, hi: x }
    }
}
