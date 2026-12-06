pub struct Gate {
    pub open: bool,
}

impl Gate {
    pub fn flip(&mut self) -> bool {
        self.open = !self.open;
        self.open
    }
}
