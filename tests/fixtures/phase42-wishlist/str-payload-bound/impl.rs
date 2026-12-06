pub enum Cmd {
    Run(String),
    Stop,
}

pub fn is_fast(c: Cmd) -> bool {
    match c {
        Cmd::Run(name) => name == "fast",
        Cmd::Stop => false,
    }
}
