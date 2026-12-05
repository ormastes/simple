use std::fmt::Write;

fn main() {
    let mut out = String::with_capacity(262144);
    for i in 0..5000 {
        let r = (i * 17) % 256;
        let g = (i * 31) % 256;
        let b = (i * 47) % 256;
        let _ = writeln!(out, "\x1b[38;2;{};{};{}mcell_{}\x1b[0m", r, g, b, i);
    }
    let bytes = out.as_bytes();
    let mut chk: i64 = 0;
    for &by in bytes { chk = (chk * 31 + by as i64) % 1000000007; }
    println!("term_ansi={},{}", bytes.len(), chk);
}
