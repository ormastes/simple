fn main() {
    let n = 120usize;
    let nn = n * n;
    let mut a = vec![0.0f64; nn];
    let mut b = vec![0.0f64; nn];
    let mut c = vec![0.0f64; nn];
    let tmp = 1.0 / (n as f64) / (n as f64);
    for i in 0..n {
        for j in 0..n {
            let ii = i as isize;
            let jj = j as isize;
            a[i * n + j] = tmp * ((ii - jj) as f64) * ((ii + jj) as f64);
            b[i * n + j] = tmp * (((jj - ii) as f64) + 1.0) * (((ii + jj) as f64) + 1.0);
        }
    }
    for i in 0..n {
        let row = i * n;
        for k in 0..n {
            let aik = a[row + k];
            let bk = k * n;
            for j in 0..n { c[row + j] += aik * b[bk + j]; }
        }
    }
    let sum: f64 = c.iter().sum();
    println!("matmul={}", (sum * 1000.0) as i64);
}
