pub enum Tier {
    Basic,
    Pro,
}

pub struct Cell {
    pub tier: Tier,
    pub age: u32,
}

pub fn senior_pro(c: Cell) -> bool {
    c.tier == Tier::Pro && c.age >= 65
}
