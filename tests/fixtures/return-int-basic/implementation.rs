fn classify(n: i32) -> i32 {
    assert!((0..=2).contains(&n));
    if n == 0 { 10 } else { 20 }
}
