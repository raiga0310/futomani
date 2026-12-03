fn accepts(xs: &Vec<i32>) -> bool {
    xs.is_sorted() && xs.contains(&0)
}
