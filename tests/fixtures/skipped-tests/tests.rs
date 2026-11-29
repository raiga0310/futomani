macro_rules! gen {
    () => {
        #[test]
        fn generated() {
            assert_eq!(f(true), true);
        }
    };
}

#[test]
fn table() {
    for x in [true, false] {
        assert!(f(x));
    }
}
