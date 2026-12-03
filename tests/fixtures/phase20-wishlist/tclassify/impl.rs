fn classify(n: i32) -> (bool, i32) {
    (n >= 0, if n >= 0 { n } else { -n })
}
