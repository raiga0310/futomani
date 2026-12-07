pub struct Echo<T> {
    v: Option<T>,
}

impl<T> Echo<T> {
    pub fn new() -> Self {
        Echo { v: None }
    }

    pub fn has(&self) -> bool {
        self.v.is_some()
    }
}
