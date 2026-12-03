#[test]
fn senior_pro_cases() {
    assert!(senior_pro(Cell { tier: Tier::Pro, age: 65 }));
    assert!(senior_pro(Cell { tier: Tier::Pro, age: 80 }));
    assert!(!senior_pro(Cell { tier: Tier::Pro, age: 64 }));
    assert!(!senior_pro(Cell { tier: Tier::Basic, age: 80 }));
}
