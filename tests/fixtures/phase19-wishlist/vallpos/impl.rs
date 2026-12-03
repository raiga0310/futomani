fn all_positive(xs: Vec<i32>) -> bool {
    xs.iter().all(|&x| x > 0)
}
