fn solve(row: usize, n: usize, cols: &mut [u8], d1: &mut [u8], d2: &mut [u8]) -> i64 {
    if row == n { return 1; }
    let mut tot = 0;
    for c in 0..n {
        let i1 = row + n - 1 - c;
        let i2 = row + c;
        if cols[c] == 0 && d1[i1] == 0 && d2[i2] == 0 {
            cols[c] = 1; d1[i1] = 1; d2[i2] = 1;
            tot += solve(row + 1, n, cols, d1, d2);
            cols[c] = 0; d1[i1] = 0; d2[i2] = 0;
        }
    }
    tot
}
fn main() {
    const N: usize = 10;
    let mut cols = [0u8; N];
    let mut d1 = [0u8; 2 * N];
    let mut d2 = [0u8; 2 * N];
    let mut acc = 0;
    for _ in 0..5 { acc += solve(0, N, &mut cols, &mut d1, &mut d2); }
    println!("queens={}", acc);
}
