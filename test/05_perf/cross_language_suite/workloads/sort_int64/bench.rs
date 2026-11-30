fn main() {
    const N: usize = 25000;
    let mut arr = Vec::with_capacity(N);
    let mut s: i64 = 1234567;
    for _ in 0..N { s = (s * 48271) % 2147483647; arr.push(s); }
    arr.sort_unstable();
    let mut chk: i64 = 0;
    for &x in &arr { chk = (chk * 131 + x) % 1000000007; }
    println!("sort_chk={}", chk);
}
