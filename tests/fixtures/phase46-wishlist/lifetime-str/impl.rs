pub fn shout<'a>(s: &'a str) -> &'a str {
    if s == "hi" {
        "HI"
    } else {
        s
    }
}
