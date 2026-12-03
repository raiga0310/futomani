pub fn hamming_distance_str(a: &str, b: &str) -> u64 {
    assert_eq!(
        a.len(),
        b.len(),
        "Strings must have the same length for Hamming distance calculation"
    );

    a.chars()
        .zip(b.chars())
        .filter(|(ch_a, ch_b)| ch_a != ch_b)
        .count() as u64
}
