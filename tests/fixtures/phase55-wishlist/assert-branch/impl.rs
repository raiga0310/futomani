pub fn guarded(x: i32) -> i32 {
    assert!(x > 0);
    x
}
