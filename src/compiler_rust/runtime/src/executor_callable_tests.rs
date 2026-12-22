//! The closure word of a spawn must name code or a readable record of code.
//! Anything else is refused: it used to be jumped to, or read as a record. Each
//! test runs in its own process, because the old code crashed on these words.
//! Twin: the closure-slot cases of rt_thread_raw_worker_arg_selfcheck.c.
//! bug: isolated_thread_closure_slot_integer_jump_2026-12-22

use super::*;
use crate::own_process_test::in_own_process;
use crate::value::{rt_array_new, rt_string_new};

/// Mutable, so that the linker cannot put it into an executable segment.
static DATA: [AtomicU64; 4] = [const { AtomicU64::new(7) }; 4];

/// The handle from every spawn entry that takes this address as its worker.
fn spawn_every_way(address: u64) -> [u64; 4] {
    let five = RuntimeValue::from_int(5);
    [
        rt_thread_spawn_isolated(address << 3, five),
        rt_thread_spawn_isolated_with_args(address << 3, five, five),
        rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, address, five),
        rt_thread_spawn_limited(address << 3, five, -1, -1, -1, -1),
    ]
}

/// What 5 + 6 comes to in a worker at `address`, None when the spawn is refused.
fn sum(kind: i64, address: u64) -> Option<i64> {
    // A VALUE worker gets raw integers here, an ADDRESS worker tagged ones.
    let raw = kind == RT_WORKER_CLOSURE_VALUE;
    let word = if raw { address << 3 } else { address };
    let handle =
        rt_thread_spawn_isolated_with_args_kind(kind, word, RuntimeValue::from_int(5), RuntimeValue::from_int(6));
    (handle != 0).then(|| {
        let result = rt_thread_join(handle);
        rt_thread_free(handle);
        if raw {
            result.0 as i64
        } else {
            result.as_int()
        }
    })
}

#[test]
#[cfg(any(windows, target_os = "linux", target_os = "macos"))]
fn words_that_are_not_code_are_refused() {
    if !in_own_process("executor::callable_tests::words_that_are_not_code_are_refused") {
        return;
    }
    let data = DATA.as_ptr() as u64;
    let integer_entry = Box::new([1_000_003u64, NATIVE_DIRECT_FUNCTION_RECORD_MARKER]);
    let closure_of_integer = Box::new([1_000_003u64, 0]);
    let data_entry = Box::new([data, 0]);
    for (what, address) in [
        ("integer, unaligned", 1_000_003),
        ("integer, 4 mod 8", 1_000_004),
        ("integer, 8-aligned", 1_000_008),
        ("large integer", (1 << 45) + 3),
        ("large 8-aligned integer", 1 << 45),
        ("data address", data),
        ("unaligned data address", data + 4),
        ("direct record of an integer", integer_entry.as_ptr() as u64),
        ("closure record of an integer", closure_of_integer.as_ptr() as u64),
        ("record of a data address", data_entry.as_ptr() as u64),
    ] {
        assert_eq!(spawn_every_way(address), [0; 4], "{what}");
    }
    // Heap handles that are not closures.
    let text = b"not a closure";
    for value in [
        rt_string_new(text.as_ptr(), text.len() as u64),
        rt_array_new(4),
        RuntimeValue::from_int(i64::MAX - 5),
    ] {
        assert!(value.is_heap());
        assert_eq!(rt_thread_spawn_isolated(value.0, RuntimeValue::from_int(5)), 0);
        assert_eq!(
            rt_thread_spawn_limited(value.0, RuntimeValue::from_int(5), -1, -1, -1, -1),
            0
        );
    }
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
mod generated_code {
    use super::*;

    #[cfg(target_arch = "aarch64")]
    const ADD: [u8; 8] = [0x00, 0x00, 0x01, 0x8b, 0xc0, 0x03, 0x5f, 0xd6]; // add x0, x0, x1; ret
    #[cfg(target_arch = "x86_64")]
    const ADD: [u8; 5] = [0x48, 0x8d, 0x04, 0x37, 0xc3]; // lea rax, [rdi + rsi]; ret

    /// A code page with ADD at +4 and +32, then a zeroed data page.
    fn code_page() -> (u64, usize) {
        unsafe {
            let page = libc::sysconf(libc::_SC_PAGESIZE) as usize;
            let (rw, flags) = (
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            );
            let at = libc::mmap(std::ptr::null_mut(), 2 * page, rw, flags, -1, 0);
            assert_ne!(at, libc::MAP_FAILED);
            for offset in [4, 32] {
                std::ptr::copy_nonoverlapping(ADD.as_ptr(), at.cast::<u8>().add(offset), ADD.len());
            }
            assert_eq!(libc::mprotect(at, page, libc::PROT_READ | libc::PROT_EXEC), 0);
            (at as u64, page)
        }
    }

    #[test]
    fn generated_code_runs_and_its_neighbours_do_not() {
        if !in_own_process("executor::callable_tests::generated_code::generated_code_runs_and_its_neighbours_do_not") {
            return;
        }
        let (code, page) = code_page();
        let record = Box::new([code + 32, NATIVE_DIRECT_FUNCTION_RECORD_MARKER]);
        for kind in [RT_WORKER_CLOSURE_VALUE, RT_WORKER_CLOSURE_ADDRESS] {
            assert_eq!(sum(kind, code + 4), Some(11), "unaligned entry");
            assert_eq!(sum(kind, code + 32), Some(11), "aligned entry");
            assert_eq!(sum(kind, record.as_ptr() as u64), Some(11), "entry in a record");
        }
        let data = code + page as u64;
        for address in [data + 4, data + 32, data + page as u64 - 8] {
            assert_eq!(spawn_every_way(address), [0; 4], "data page");
        }
        unsafe {
            assert_eq!(libc::mprotect(code as *mut libc::c_void, page, libc::PROT_NONE), 0);
            assert_eq!(spawn_every_way(code + 4), [0; 4], "inaccessible page");
            assert_eq!(spawn_every_way(code + 32), [0; 4], "inaccessible page");
            assert_eq!(libc::munmap(code as *mut libc::c_void, page), 0);
            assert_eq!(spawn_every_way(code + 4), [0; 4], "unmapped page");
            assert_eq!(spawn_every_way(code + 32), [0; 4], "unmapped page");
        }
    }

    #[test]
    fn real_workers_still_run_without_a_mapping_probe() {
        if !in_own_process("executor::callable_tests::generated_code::real_workers_still_run_without_a_mapping_probe") {
            return;
        }
        let (code, _) = code_page();
        let record = Box::new([code + 32, NATIVE_DIRECT_FUNCTION_RECORD_MARKER]);
        let mut limit = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        unsafe {
            assert_eq!(libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit), 0);
            limit.rlim_cur = 0;
            assert_eq!(libc::setrlimit(libc::RLIMIT_NOFILE, &limit), 0);
        }
        assert!(std::fs::read("/proc/self/maps").is_err());
        assert_eq!(sum(RT_WORKER_CLOSURE_VALUE, record.as_ptr() as u64), Some(11));
        assert_eq!(sum(RT_WORKER_CLOSURE_VALUE, code + 4), Some(11));
        // Readability does not need the file: an unmapped record is still refused.
        assert_eq!(sum(RT_WORKER_CLOSURE_VALUE, 1_000_008), None);
    }
}
