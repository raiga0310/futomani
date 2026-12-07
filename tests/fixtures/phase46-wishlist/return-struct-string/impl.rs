pub struct Err {
    pub msg: String,
    pub code: i32,
}

pub fn make_err(code: i32) -> Err {
    if code == 0 {
        Err { msg: "ok".to_string(), code }
    } else {
        Err { msg: "bad".to_string(), code }
    }
}
