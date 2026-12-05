fn main() {
    const LIMIT: usize = 500000;
    let mut flags = vec![true; LIMIT + 1];
    let mut total_cnt: i64 = 0;
    let mut last_prime: i64 = 0;
    for _ in 0..3 {
        flags.fill(true);
        flags[0] = false; flags[1] = false;
        let mut p = 2;
        while p * p <= LIMIT {
            if flags[p] {
                let mut m = p * p;
                while m <= LIMIT { flags[m] = false; m += p; }
            }
            p += 1;
        }
        let mut cnt = 0i64;
        let mut last = 0i64;
        for i in 2..=LIMIT { if flags[i] { cnt += 1; last = i as i64; } }
        total_cnt += cnt; last_prime = last;
    }
    println!("sieve={},{}", total_cnt, last_prime);
}
