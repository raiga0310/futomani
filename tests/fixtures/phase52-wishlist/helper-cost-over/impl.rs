pub fn score(x: i32) -> i32 {
    let a = x + 1;
    let b = a + 1;
    let c = b + 1;
    let d = c + 1;
    let e = d + 1;
    let g = e + 1;
    let h = g + 1;
    let i = h + 1;
    let j = i + 1;
    let k = j + 1;
    let l = k + 1;
    let m = l + 1;
    let n = m + 1;
    let o = n + 1;
    let p = o + 1;
    let q = p + 1;
    let r = q + 1;
    let s = r + 1;
    let t = s + 1;
    t + 1
}

pub fn pass(x: i32) -> bool {
    score(x) >= 50
}
