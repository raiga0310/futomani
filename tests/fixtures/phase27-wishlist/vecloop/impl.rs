pub fn upto(n: i32) -> Vec<i32> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < n {
        v.push(i);
        i += 1;
    }
    v
}
