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
