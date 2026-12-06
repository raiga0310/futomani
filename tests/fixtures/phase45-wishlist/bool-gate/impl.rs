pub struct Gate {
    open: bool,
}

impl Gate {
    pub fn closed() -> Self {
        Gate { open: false }
    }

    pub fn flip(&mut self) -> bool {
        self.open = !self.open;
        self.open
    }
}
