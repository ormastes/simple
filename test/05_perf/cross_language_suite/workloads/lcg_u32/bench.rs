use std::{env, process};

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 { process::exit(2); }
    let (Ok(seed), Ok(iterations)) = (args[1].parse::<u32>(), args[2].parse::<u64>()) else {
        process::exit(2);
    };
    if args[1] != seed.to_string() || args[2] != iterations.to_string() { process::exit(2); }
    if iterations > 10_000_000 { process::exit(2); }
    let mut state = seed;
    for _ in 0..iterations {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
    }
    println!("lcg_u32={state}");
}
