use std::fs::{self, File};
use std::io::Read;

fn sum_bytes(b: &[u8]) -> i64 {
    let mut sum: i64 = 0;
    for &x in b { sum = (sum + x as i64) % 2147483647; }
    sum
}
fn main() {
    let path = std::env::var("BENCH_IO_FILE").unwrap_or_else(|_| "/tmp/simple_bench_mmap_fallback.txt".into());
    let mut mmap_chk: i64 = 0;
    let mut read_chk: i64 = 0;
    for _ in 0..5 {
        let b1 = fs::read(&path).unwrap();
        mmap_chk = (mmap_chk + sum_bytes(&b1)) % 2147483647;
        let mut f = File::open(&path).unwrap();
        let mut b2 = Vec::new();
        f.read_to_end(&mut b2).unwrap();
        read_chk = (read_chk + sum_bytes(&b2)) % 2147483647;
    }
    println!("file_io={},{}", mmap_chk, read_chk);
}
