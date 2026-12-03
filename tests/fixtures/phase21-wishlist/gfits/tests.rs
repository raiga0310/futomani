#[test]
fn gfits_cases() {
    assert!(fits(Size { w: 10, h: 10 }, Point { x: 5, y: 5 }));
    assert!(!fits(Size { w: 10, h: 10 }, Point { x: 11, y: 5 }));
}
