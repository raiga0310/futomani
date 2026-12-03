struct Wrap<T> {
    value: T,
}

fn positive<T>(w: Wrap<T>) -> bool {
    w.value > 0
}
