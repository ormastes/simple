fn main() {
    let mut s: i64 = 1234567;
    for _ in 0..100000 { s = (s * 48271) % 2147483647; }
    println!("loader_ok={}", s);
}
