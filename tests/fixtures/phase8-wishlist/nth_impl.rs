fn nth(n: i64) -> i64 {
    let mut count = 0;
    let mut candidate = 2;
    loop {
        let mut is_prime = true;
        let mut d = 2;
        while d * d <= candidate {
            if candidate % d == 0 {
                is_prime = false;
                break;
            }
            d += 1;
        }
        if is_prime {
            if count == n {
                return candidate;
            }
            count += 1;
        }
        candidate += 1;
    }
}
