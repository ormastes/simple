use std::collections::HashMap;

fn main() {
    let vocab: Vec<String> = (0..500).map(|i| format!("word_{}", i)).collect();
    let mut counts: HashMap<&str, i64> = HashMap::with_capacity(512);
    let mut s: i64 = 1234567;
    for _ in 0..30000 {
        s = (s * 48271) % 2147483647;
        let w = vocab[(s % 500) as usize].as_str();
        *counts.entry(w).or_insert(0) += 1;
    }
    let unique_cnt = counts.len() as i64;
    let mut max_cnt = 0i64;
    let mut chk = 0i64;
    for &c in counts.values() {
        if c > max_cnt { max_cnt = c; }
        chk = (chk + c * c) % 1000000007;
    }
    println!("word_freq={},{},{}", unique_cnt, max_cnt, chk);
}
