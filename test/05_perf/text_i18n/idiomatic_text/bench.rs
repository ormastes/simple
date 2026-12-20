use std::env;
use std::process::ExitCode;

fn hash(values: impl Iterator<Item = u32>) -> u64 {
    values.fold(0, |acc, n| (acc * 131 + u64::from(n)) % 1_000_000_007)
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let Some(arg) = args.next() else { return ExitCode::from(2) };
    let Ok(count) = arg.parse::<usize>() else { return ExitCode::from(2) };
    if args.next().is_some() || count > 1_000_000 || count.to_string() != arg {
        return ExitCode::from(2);
    }
    let fragments = ["a", "한", "🙂", "e\u{301}", "Z", " "];
    let mut corpus = String::new();
    for index in 0..count {
        corpus.push_str(fragments[index % fragments.len()]);
    }
    let byte_hash = hash(corpus.bytes().map(u32::from));
    let mut scalars = 0;
    let mut hits = 0;
    let mut last = -1;
    let scalar_hash = hash(corpus.chars().map(|c| {
        if c == '🙂' {
            hits += 1;
            last = scalars;
        }
        scalars += 1;
        u32::from(c)
    }));
    println!("{} {byte_hash} {scalars} {scalar_hash} {hits} {last}", corpus.len());
    ExitCode::SUCCESS
}
