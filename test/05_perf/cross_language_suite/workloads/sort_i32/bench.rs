use std::process::ExitCode;

fn decimal(s: &str, max: usize) -> Option<usize> {
    let n: usize = s.parse().ok()?;
    if s == n.to_string() && n <= max { Some(n) } else { None }
}

fn heap_sort(a: &mut [i32]) {
    let mut start = a.len()/2;
    let mut end = a.len();
    while end > 1 {
        let mut root = 0;
        if start > 0 { start -= 1; root = start; }
        else { end -= 1; a.swap(0, end); }
        let value = a[root];
        while root * 2 + 1 < end {
            let mut child = root * 2 + 1;
            if child + 1 < end && a[child] < a[child + 1] { child += 1; }
            if a[child] <= value { break; }
            a[root] = a[child]; root = child;
        }
        a[root] = value;
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 { return ExitCode::from(2); }
    let (Some(n), Some(distribution)) = (decimal(&args[1], 1000000), decimal(&args[2], 3)) else { return ExitCode::from(2); };
    let mut state = 1234567_i64;
    let mut values = Vec::with_capacity(n);
    for i in 0..n {
        state = state * 48271 % 2147483647;
        let value = match distribution { 1 => i as i32, 2 => (n-1-i) as i32, 3 => (state%16) as i32, _ => (state%65536) as i32 };
        values.push(value);
    }
    let total: i64 = values.iter().map(|&v| v as i64).sum();
    let mut sorted = values.clone();
    heap_sort(&mut sorted);
    let mut sum = 0_i64;
    let mut digest = 0_i64;
    for (i, &v) in sorted.iter().enumerate() {
        if i > 0 && sorted[i-1] > v { return ExitCode::FAILURE; }
        sum += i64::from(v);
        digest = (digest * 131 + i64::from(v)) % 1000000007;
    }
    if sum != total { return ExitCode::FAILURE; }
    println!("sort_i32={digest},{total}");
    ExitCode::SUCCESS
}
