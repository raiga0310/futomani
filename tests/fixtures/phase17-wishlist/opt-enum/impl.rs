#[derive(PartialEq)]
enum Tier {
    Free,
    Pro,
}

fn is_pro(t: Option<Tier>) -> bool {
    matches!(t, Some(Tier::Pro))
}
