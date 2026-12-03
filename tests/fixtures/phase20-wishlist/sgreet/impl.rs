fn greet(s: &str) -> String {
    if s == "admin" {
        String::from("root")
    } else {
        s.to_string()
    }
}
