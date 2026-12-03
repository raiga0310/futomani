#[derive(Clone, Copy, PartialEq, Eq)]
enum Tier {
    Free,
    Pro,
    Premium,
}

fn discount_rate(age: i64, tier: Tier) -> i64 {
    if tier == Tier::Premium {
        20
    } else if age >= 65 {
        15
    } else if age >= 18 {
        10
    } else {
        0
    }
}
