use std::{env, process};

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 { process::exit(2); }
    let (Ok(seed), Ok(count)) = (args[1].parse::<u32>(), args[2].parse::<usize>()) else {
        process::exit(2);
    };
    if args[1] != seed.to_string() || args[2] != count.to_string() { process::exit(2); }
    if count > 2_097_152 { process::exit(2); }
    let mut values = vec![0u32; count];
    let mut state = seed;
    for value in &mut values {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        *value = state;
    }
    let (mut sum, mut below_half, mut nonzero) = (0u64, 0u64, 0u64);
    for number in values {
        sum += u64::from(number);
        below_half += u64::from(number < 2147483648);
        nonzero += u64::from(number != 0);
    }
    println!("array_u32={sum},{below_half},{nonzero}");
}
