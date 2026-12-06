pub struct Marker;

impl Marker {
    pub fn new() -> Self {
        Marker
    }

    pub fn ping(&mut self) -> bool {
        true
    }
}
