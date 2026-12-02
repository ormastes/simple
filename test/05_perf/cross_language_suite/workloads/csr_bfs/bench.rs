use std::process::ExitCode;

fn decimal(s: &str, max: usize) -> Option<usize> {
    let n: usize = s.parse().ok()?;
    if s == n.to_string() && n <= max { Some(n) } else { None }
}

fn bfs(offsets: &[i32], targets: &[i32]) -> Vec<i32> {
    let n = offsets.len() - 1;
    let mut distances = vec![-1; n];
    let mut queue = Vec::with_capacity(n);
    distances[0] = 0;
    queue.push(0_i32);
    let mut head = 0;
    while head < queue.len() {
        let u = queue[head] as usize;
        head += 1;
        for e in offsets[u]..offsets[u+1] {
            let v = targets[e as usize] as usize;
            if distances[v] == -1 {
                distances[v] = distances[u] + 1;
                queue.push(v as i32);
            }
        }
    }
    distances
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 { return ExitCode::from(2); }
    let (Some(n), Some(degree)) = (decimal(&args[1], 100000), decimal(&args[2], 16)) else { return ExitCode::from(2); };
    if n == 0 || degree == 0 { return ExitCode::from(2); }
    let active = n - n / 8;
    let mut state = 1234567_i64;
    let mut offsets = Vec::with_capacity(n+1);
    let mut targets = Vec::with_capacity(n*degree);
    for u in 0..n {
        offsets.push((u*degree) as i32);
        let (lo, hi) = if u < active { (0, active) } else { (active, n) };
        for j in 0..degree {
            state = state * 48271 % 2147483647;
            let index = if j == 0 { (u-lo+1) % (hi-lo) } else { state as usize % (hi-lo) };
            targets.push((lo+index) as i32);
        }
    }
    offsets.push((n*degree) as i32);
    let distances = bfs(&offsets, &targets);
    let mut reachable = 0;
    let mut farthest = 0_i32;
    let mut digest = 0_i64;
    for d in distances {
        if d >= 0 { reachable += 1; }
        farthest = farthest.max(d);
        digest = (digest*131 + i64::from(d)+1) % 1000000007;
    }
    if reachable != active { return ExitCode::FAILURE; }
    println!("csr_bfs={digest},{reachable},{farthest}");
    ExitCode::SUCCESS
}
