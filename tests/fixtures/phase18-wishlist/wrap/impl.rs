struct Wrap<T> {
    value: T,
}

fn positive(w: Wrap<i32>) -> bool {
    w.value > 0
}
