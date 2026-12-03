pub enum Tier {
    Basic,
    Pro,
}

pub fn is_top<T>(tier: T) -> bool {
    tier == Tier::Pro
}
