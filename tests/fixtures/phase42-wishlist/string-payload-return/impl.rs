pub enum Cmd {
    Run(String),
    Stop,
}

pub fn label(x: i32) -> Cmd {
    if x > 0 {
        Cmd::Run("fast".to_string())
    } else {
        Cmd::Stop
    }
}
