fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 { std::process::exit(2); }
    let Ok(count) = args[1].parse::<usize>() else { std::process::exit(2) };
    if count > 1_000_000 || count.to_string() != args[1] { std::process::exit(2); }
    let pattern: [u8;13] = [97,237,149,156,240,159,153,130,101,204,129,90,32];
    let offsets: [usize;7] = [0,1,4,8,11,12,13];
    let len = count / 6 * 13 + offsets[count % 6];
    let mut bytes = vec![0u8; len];
    let mut written = 0;
    for i in 0..count {
        let fragment = i % 6;
        for j in offsets[fragment]..offsets[fragment+1] {
            bytes[written] = pattern[j];
            written += 1;
        }
    }
    let mut hash = 0u64;

    let (mut offset, mut count_scalars, mut hits) = (0usize, 0i64, 0usize);
    let mut last = -1i64;
    while offset < len {
        let first = u64::from(bytes[offset]);
        let (width, mut scalar) = if first >= 240 { (4, first % 8) }
        else if first >= 224 { (3, first % 16) }
        else if first >= 192 { (2, first % 32) }
        else { (1, first) };
        for j in 1..width {
            scalar = scalar * 64 + u64::from(bytes[offset+j]) % 64;
        }
        hash = (hash * 131 + scalar) % 1_000_000_007;
        if scalar == 128578 { hits += 1; last = count_scalars; }
        count_scalars += 1;
        offset += width;
    }
    println!("scalar_count={count_scalars} hash={hash} hits={hits} last={last}");
}
