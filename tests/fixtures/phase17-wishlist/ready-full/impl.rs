fn ready(x: Option<Option<bool>>) -> bool {
    matches!(x, Some(Some(true)))
}
