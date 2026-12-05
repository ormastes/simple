use std::fs::{self, OpenOptions};
use std::io::Write;
use std::thread;

fn main() {
    let dir = std::env::var("BENCH_ASYNC_DIR").unwrap_or_else(|_| "/tmp".into());
    let mut handles = Vec::new();
    for wid in 0..4 {
        let d = dir.clone();
        handles.push(thread::spawn(move || {
            let path = format!("{}/async_io_rs_w{}.dat", d, wid);
            let block = vec![b'A'; 1024];
            {
                let mut f = OpenOptions::new().create(true).truncate(true).write(true).open(&path).unwrap();
                for _ in 0..16 { f.write_all(&block).unwrap(); }
            }
            let data = fs::read(&path).unwrap();
            let _ = fs::remove_file(&path);
            data.iter().map(|&b| b as i64).sum::<i64>()
        }));
    }
    let total: i64 = handles.into_iter().map(|h| h.join().unwrap()).sum();
    println!("async_io={}", total);
}
