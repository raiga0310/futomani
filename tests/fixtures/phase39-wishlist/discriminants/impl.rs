pub enum Code {
    Ok = 0,
    NotFound = 404,
    ServerError = 500,
}

pub fn is_ok(c: Code) -> bool {
    c == Code::Ok
}
