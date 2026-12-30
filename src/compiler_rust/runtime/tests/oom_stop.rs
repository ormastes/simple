//! Running out of memory stops the process with one message; an allocation
//! that failed is never returned as nil, a short array or a dropped element.
//! Each case runs in a child of this test binary under an address-space limit.
#![cfg(target_os = "linux")]

use simple_runtime::value::sffi::file_io::io_file::{rt_io_file_open_read, rt_io_file_read};
use simple_runtime::value::*;
use std::process::Command;

const CASE: &str = "SIMPLE_TEST_OOM_CASE";

/// Leave the process 32 MiB of address space.
fn limit_memory() {
    let pages: u64 = std::fs::read_to_string("/proc/self/statm")
        .unwrap()
        .split(' ')
        .next()
        .unwrap()
        .parse()
        .unwrap();
    let bytes = pages * 4096.max(unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as u64) + (32 << 20);
    let limit = libc::rlimit {
        rlim_cur: bytes,
        rlim_max: bytes,
    };
    assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_AS, &limit) }, 0);
}

/// Returns only when the runtime reported success or lost data.
fn run(case: &str) {
    let text = rt_string_new("abcdefgh".as_ptr(), 8);
    limit_memory();
    match case {
        "array_new" => drop(rt_array_new(100_000_000)),
        "byte_array_new" => drop(rt_byte_array_new(1_000_000_000)),
        "push" => {
            let a = rt_array_new(0);
            while rt_array_push(a, RuntimeValue::from_int(1)) {}
        }
        "push_bytes" => {
            let a = rt_byte_array_new(0);
            while rt_typed_bytes_u8_push(a, 1) {}
        }
        "concat" => {
            let mut t = text;
            while !t.is_nil() {
                t = rt_string_concat(t, t);
            }
        }
        "dict" => {
            let d = rt_dict_new(0);
            let mut i = 0;
            while rt_dict_set(d, RuntimeValue::from_int(i), text) {
                i += 1;
            }
        }
        "object" => while !rt_object_new(1, 1000).is_nil() {},
        "tuple" => while !rt_tuple_new(1000).is_nil() {},
        "file_read" => unsafe {
            let path = "/dev/zero";
            let fd = rt_io_file_open_read(path.as_ptr(), path.len() as u64);
            rt_io_file_read(fd, 1_000_000_000);
        },
        "flush_stdout" => {
            // Buffer output in C stdout (no newline, block-buffered when piped)
            // right before triggering OOM; stop() must flush it non-blockingly.
            unsafe {
                extern "C" {
                    #[link_name = "stdout"]
                    static c_stdout: *mut libc::FILE;
                }
                let msg = b"c-buffered-before-oom";
                libc::fwrite(msg.as_ptr().cast(), 1, msg.len(), c_stdout);
            }
            let _ = rt_array_new(100_000_000);
        }
        "stdout_locked" => {
            // Hold Rust's std::io::stdout().lock() on a background thread while
            // the main thread triggers OOM; stop() must NOT block on Rust's
            // stdout lock and must exit promptly with code 1.
            use std::sync::atomic::{AtomicBool, Ordering};
            use std::sync::Arc;
            let locked = Arc::new(AtomicBool::new(false));
            let locked_bg = Arc::clone(&locked);
            std::thread::spawn(move || {
                let _guard = std::io::stdout().lock();
                locked_bg.store(true, Ordering::Release);
                loop {
                    std::thread::sleep(std::time::Duration::from_secs(60));
                }
            });
            while !locked.load(Ordering::Acquire) {
                std::thread::yield_now();
            }
            let _ = rt_array_new(100_000_000);
        }
        "stdin_blocked" => {
            // Another thread blocks reading stdin while this thread triggers OOM.
            // stop() must exit promptly with code 1 and never hang on stdio locks.
            std::thread::spawn(|| {
                let mut buf = [0u8; 16];
                let _ = std::io::Read::read(&mut std::io::stdin(), &mut buf);
            });
            std::thread::sleep(std::time::Duration::from_millis(20));
            let _ = rt_array_new(100_000_000);
        }
        other => panic!("unknown case {other}"),
    }
}

#[test]
fn out_of_memory_stops_the_process() {
    if let Ok(case) = std::env::var(CASE) {
        run(&case);
        unsafe { libc::_exit(3) };
    }
    let mut wrong = Vec::new();
    for case in [
        "array_new",
        "byte_array_new",
        "push",
        "push_bytes",
        "concat",
        "dict",
        "object",
        "tuple",
        "file_read",
    ] {
        let out = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "out_of_memory_stops_the_process",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CASE, case)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        if out.status.code() != Some(1) || !err.contains("panic: out of memory: ") {
            wrong.push(format!("{case}: {} {}", out.status, err.trim()));
        }
    }
    assert!(wrong.is_empty(), "did not stop with the message:\n{}", wrong.join("\n"));
}

#[test]
fn out_of_memory_flushes_buffered_stdout_before_stopping() {
    let out = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "out_of_memory_stops_the_process",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CASE, "flush_stdout")
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "stderr={stderr}");
    assert!(stderr.contains("panic: out of memory: "), "stderr={stderr}");
    assert!(
        stdout.contains("c-buffered-before-oom"),
        "expected C buffered stdout to be flushed before OOM stop, got stdout={stdout:?}"
    );
}

#[test]
fn out_of_memory_does_not_deadlock_while_thread_holds_stdout_lock() {
    use std::process::Stdio;
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "out_of_memory_stops_the_process",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CASE, "stdout_locked")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let start = std::time::Instant::now();
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert_eq!(status.code(), Some(1), "expected OOM exit code 1");
            return;
        }
        if start.elapsed() > std::time::Duration::from_secs(5) {
            let _ = child.kill();
            panic!("OOM stop deadlocked while another thread held std::io::stdout().lock()");
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

#[test]
fn out_of_memory_does_not_hang_while_thread_reads_stdin() {
    use std::process::Stdio;
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "out_of_memory_stops_the_process",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CASE, "stdin_blocked")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // Hold stdin open so the child's reader thread stays blocked in read(stdin).
    let _keep_stdin_open = child.stdin.take();
    let start = std::time::Instant::now();
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert_eq!(status.code(), Some(1), "expected OOM exit code 1");
            return;
        }
        if start.elapsed() > std::time::Duration::from_secs(5) {
            let _ = child.kill();
            panic!("OOM stop hung while another thread was blocked reading stdin");
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}
