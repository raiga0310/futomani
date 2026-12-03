fn accepts(xs: &[i32]) -> bool {
    xs.is_sorted() && xs.contains(&0)
}
