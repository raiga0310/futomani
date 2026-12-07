#[test]
fn index_cases() {
    assert_eq!(second([7, 8], 0), 7);
    assert_eq!(second([7, 8], 1), 8);
}

#[test]
#[should_panic]
fn index_out_of_bounds() {
    second([7, 8], 2);
}
