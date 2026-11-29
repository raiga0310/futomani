fn f(a: bool) -> bool {
    a
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn embedded_cases() {
        assert_eq!(f(true), true);
    }
}
