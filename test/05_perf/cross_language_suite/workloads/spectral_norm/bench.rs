fn eval_a(i: usize, j: usize) -> f64 {
    let ij = i + j;
    1.0 / ((ij * (ij + 1) / 2 + i + 1) as f64)
}
fn mult_av(n: usize, v: &[f64], av: &mut [f64]) {
    for i in 0..n {
        let mut s = 0.0;
        for j in 0..n { s += eval_a(i, j) * v[j]; }
        av[i] = s;
    }
}
fn mult_atv(n: usize, v: &[f64], atv: &mut [f64]) {
    for i in 0..n {
        let mut s = 0.0;
        for j in 0..n { s += eval_a(j, i) * v[j]; }
        atv[i] = s;
    }
}
fn mult_atav(n: usize, v: &[f64], tmp: &mut [f64], out: &mut [f64]) {
    mult_av(n, v, tmp);
    mult_atv(n, tmp, out);
}
fn main() {
    const N: usize = 200;
    let mut u = vec![1.0; N];
    let mut v = vec![0.0; N];
    let mut tmp = vec![0.0; N];
    for _ in 0..10 {
        mult_atav(N, &u, &mut tmp, &mut v);
        mult_atav(N, &v, &mut tmp, &mut u);
    }
    let mut vbv = 0.0;
    let mut vv = 0.0;
    for i in 0..N { vbv += u[i] * v[i]; vv += v[i] * v[i]; }
    println!("spectral={}", ((vbv / vv).sqrt() * 1000000.0) as i64);
}
