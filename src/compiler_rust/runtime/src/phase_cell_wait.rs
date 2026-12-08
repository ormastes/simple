//! Cross-platform 32-bit phase-cell futex / parking wait & wake primitives (v1).
//!
//! Rust I7 twin of `rt_phase_cell_wait_u32_v1` and `rt_phase_cell_wake_v1` in
//! `src/runtime/runtime_thread.c`. Both lanes share identical status codes:
//!   0  = woken (or spurious wakeup; caller must re-check atomic word)
//!   1  = value mismatch (*word_ptr != expected_u32 as u32 before parking)
//!   2  = timed out (timeout_ns >= 0 elapsed)
//!  -1  = invalid pointer (null or not 4-byte aligned) or OS wait error

use std::sync::atomic::{fence, AtomicU32, Ordering};

#[inline]
fn validate_word_ptr(word_ptr: i64) -> Option<usize> {
    if word_ptr == 0 {
        return None;
    }
    let addr = word_ptr as u64 as usize;
    if (addr & 3usize) != 0 {
        return None;
    }
    Some(addr)
}

#[cfg(target_os = "linux")]
mod imp {
    use super::*;
    use std::time::Instant;

    const FUTEX_WAIT_PRIVATE: libc::c_int = libc::FUTEX_WAIT | libc::FUTEX_PRIVATE_FLAG;
    const FUTEX_WAKE_PRIVATE: libc::c_int = libc::FUTEX_WAKE | libc::FUTEX_PRIVATE_FLAG;

    pub unsafe fn wait_u32(addr: usize, expected: u32, timeout_ns: i64) -> i64 {
        let word = &*(addr as *const AtomicU32);
        if word.load(Ordering::SeqCst) != expected {
            return 1;
        }
        if timeout_ns == 0 {
            return 2;
        }

        let deadline = if timeout_ns > 0 {
            let max_wait = std::time::Duration::from_secs(365 * 24 * 3600);
            let dur = std::time::Duration::from_nanos(timeout_ns as u64);
            Some(
                Instant::now()
                    .checked_add(dur)
                    .unwrap_or_else(|| Instant::now() + max_wait),
            )
        } else {
            None
        };

        let mut ts = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };

        loop {
            if word.load(Ordering::SeqCst) != expected {
                return 1;
            }
            let ts_ptr = if let Some(dl) = deadline {
                let now = Instant::now();
                if now >= dl {
                    return 2;
                }
                let rem = dl.duration_since(now);
                ts.tv_sec = rem.as_secs().min(libc::time_t::MAX as u64) as libc::time_t;
                ts.tv_nsec = rem.subsec_nanos() as libc::c_long;
                &ts as *const libc::timespec
            } else {
                std::ptr::null()
            };

            let r = libc::syscall(
                libc::SYS_futex,
                addr as *mut libc::c_void,
                FUTEX_WAIT_PRIVATE,
                expected as libc::c_int,
                ts_ptr,
                std::ptr::null::<libc::c_void>(),
                0 as libc::c_int,
            );
            if r == 0 {
                return 0;
            }
            let err = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
            if err == libc::EAGAIN {
                return 1;
            }
            if err == libc::ETIMEDOUT {
                return 2;
            }
            if err == libc::EINTR {
                continue;
            }
            return -1;
        }
    }

    pub unsafe fn wake(addr: usize, count: i64) -> i64 {
        if count == 0 {
            return 0;
        }
        fence(Ordering::SeqCst);
        let wake_n: libc::c_int = if count < 0 || count > i32::MAX as i64 {
            i32::MAX as libc::c_int
        } else {
            count as libc::c_int
        };
        let r = libc::syscall(
            libc::SYS_futex,
            addr as *mut libc::c_void,
            FUTEX_WAKE_PRIVATE,
            wake_n,
            std::ptr::null::<libc::c_void>(),
            std::ptr::null::<libc::c_void>(),
            0 as libc::c_int,
        );
        if r < 0 {
            return -1;
        }
        r as i64
    }
}

#[cfg(not(target_os = "linux"))]
mod imp {
    use super::*;
    use std::sync::{Condvar, Mutex, OnceLock};
    use std::time::Duration;

    const BUCKETS: usize = 64;

    struct Bucket {
        lock: Mutex<u32>,
        cond: Condvar,
    }

    static TABLE: OnceLock<Vec<Bucket>> = OnceLock::new();

    fn table() -> &'static [Bucket] {
        TABLE.get_or_init(|| {
            (0..BUCKETS)
                .map(|_| Bucket {
                    lock: Mutex::new(0),
                    cond: Condvar::new(),
                })
                .collect()
        })
    }

    #[inline]
    fn bucket_for(addr: usize) -> &'static Bucket {
        let idx = ((addr >> 2).wrapping_mul(2654435761usize)) & (BUCKETS - 1);
        &table()[idx]
    }

    #[cfg(windows)]
    mod win {
        use std::ffi::c_void;
        use std::sync::OnceLock;
        use std::sync::atomic::{fence, AtomicU32, Ordering};
        use windows_sys::Win32::Foundation::{GetLastError, BOOL, ERROR_TIMEOUT, HMODULE};
        use windows_sys::Win32::System::LibraryLoader::{GetModuleHandleW, GetProcAddress, LoadLibraryW};

        type WaitOnAddressFn = unsafe extern "system" fn(*const c_void, *const c_void, usize, u32) -> BOOL;
        type WakeByAddressFn = unsafe extern "system" fn(*const c_void);

        struct WinWaitFns {
            wait_on_address: WaitOnAddressFn,
            wake_single: WakeByAddressFn,
            wake_all: WakeByAddressFn,
        }

        static WIN_WAIT_FNS: OnceLock<Option<WinWaitFns>> = OnceLock::new();

        pub fn fns() -> Option<&'static WinWaitFns> {
            WIN_WAIT_FNS
                .get_or_init(|| unsafe {
                    let dll: [u16; 32] = [
                        b'a' as u16, b'p' as u16, b'i' as u16, b'-' as u16, b'm' as u16, b's' as u16,
                        b'-' as u16, b'w' as u16, b'i' as u16, b'n' as u16, b'-' as u16, b'c' as u16,
                        b'o' as u16, b'r' as u16, b'e' as u16, b'-' as u16, b's' as u16, b'y' as u16,
                        b'n' as u16, b'c' as u16, b'h' as u16, b'-' as u16, b'l' as u16, b'1' as u16,
                        b'-' as u16, b'2' as u16, b'-' as u16, b'0' as u16, b'.' as u16, b'd' as u16,
                        b'l' as u16, b'l' as u16,
                    ];
                    let mut dll_nul = [0u16; 33];
                    dll_nul[..32].copy_from_slice(&dll);
                    let mut m: HMODULE = GetModuleHandleW(dll_nul.as_ptr());
                    if m.is_null() {
                        m = LoadLibraryW(dll_nul.as_ptr());
                    }
                    if m.is_null() {
                        let k32: [u16; 13] = [
                            b'k' as u16, b'e' as u16, b'r' as u16, b'n' as u16, b'e' as u16, b'l' as u16,
                            b'3' as u16, b'2' as u16, b'.' as u16, b'd' as u16, b'l' as u16, b'l' as u16, 0,
                        ];
                        m = GetModuleHandleW(k32.as_ptr());
                    }
                    if m.is_null() {
                        return None;
                    }
                    let p_wait = GetProcAddress(m, b"WaitOnAddress\0".as_ptr())?;
                    let p_wake1 = GetProcAddress(m, b"WakeByAddressSingle\0".as_ptr())?;
                    let p_wake_all = GetProcAddress(m, b"WakeByAddressAll\0".as_ptr())?;
                    Some(WinWaitFns {
                        wait_on_address: std::mem::transmute(p_wait),
                        wake_single: std::mem::transmute(p_wake1),
                        wake_all: std::mem::transmute(p_wake_all),
                    })
                })
                .as_ref()
        }

        pub unsafe fn try_wait(addr: usize, expected: u32, timeout_ns: i64) -> Option<i64> {
            let f = fns()?;
            let wait_ms: u32 = if timeout_ns < 0 {
                u32::MAX
            } else {
                let ms = ((timeout_ns as i128 + 999_999) / 1_000_000).max(1);
                ms.min((u32::MAX - 1) as i128) as u32
            };
            let captured = expected;
            let ok = (f.wait_on_address)(
                addr as *const c_void,
                &captured as *const u32 as *const c_void,
                std::mem::size_of::<u32>(),
                wait_ms,
            );
            if ok != 0 {
                return Some(0);
            }
            if GetLastError() == ERROR_TIMEOUT {
                let word = &*(addr as *const AtomicU32);
                return Some(if word.load(Ordering::SeqCst) != expected { 1 } else { 2 });
            }
            Some(-1)
        }

        pub unsafe fn try_wake(addr: usize, count: i64) -> Option<i64> {
            let f = fns()?;
            fence(Ordering::SeqCst);
            if count == 1 {
                (f.wake_single)(addr as *const c_void);
            } else {
                (f.wake_all)(addr as *const c_void);
            }
            Some(1)
        }
    }

    pub unsafe fn wait_u32(addr: usize, expected: u32, timeout_ns: i64) -> i64 {
        let word = &*(addr as *const AtomicU32);
        if word.load(Ordering::SeqCst) != expected {
            return 1;
        }
        if timeout_ns == 0 {
            return 2;
        }
        #[cfg(windows)]
        if let Some(rc) = win::try_wait(addr, expected, timeout_ns) {
            return rc;
        }

        let bucket = bucket_for(addr);
        let mut guard = match bucket.lock.lock() {
            Ok(g) => g,
            Err(poisoned) => poisoned.into_inner(),
        };
        if word.load(Ordering::SeqCst) != expected {
            return 1;
        }
        *guard = guard.saturating_add(1);
        let rc = if timeout_ns < 0 {
            guard = match bucket.cond.wait(guard) {
                Ok(g) => g,
                Err(poisoned) => poisoned.into_inner(),
            };
            0
        } else {
            let max_wait_ns: u64 = 365 * 24 * 3600 * 1_000_000_000;
            let capped_ns = (timeout_ns as u64).min(max_wait_ns);
            let dur = Duration::from_nanos(capped_ns);
            let (next_guard, wait_res) = match bucket.cond.wait_timeout(guard, dur) {
                Ok(pair) => pair,
                Err(poisoned) => poisoned.into_inner(),
            };
            guard = next_guard;
            if wait_res.timed_out() {
                if word.load(Ordering::SeqCst) != expected {
                    1
                } else {
                    2
                }
            } else {
                0
            }
        };
        *guard = guard.saturating_sub(1);
        rc
    }

    pub unsafe fn wake(addr: usize, count: i64) -> i64 {
        if count == 0 {
            return 0;
        }
        #[cfg(windows)]
        if let Some(rc) = win::try_wake(addr, count) {
            return rc;
        }
        fence(Ordering::SeqCst);
        let bucket = bucket_for(addr);
        let guard = match bucket.lock.lock() {
            Ok(g) => g,
            Err(poisoned) => poisoned.into_inner(),
        };
        let waiters = *guard;
        if waiters > 0 {
            bucket.cond.notify_all();
        }
        waiters as i64
    }
}

/// Wait on a 32-bit atomic phase-cell word at `word_ptr` while `*word_ptr == expected_u32 as u32`.
///
/// Status codes:
/// - `0`: woken (or spurious wakeup; caller re-checks atomic word)
/// - `1`: value mismatch observed before parking
/// - `2`: timed out (`timeout_ns >= 0` elapsed)
/// - `-1`: null or misaligned `word_ptr`, or OS wait error
#[no_mangle]
pub unsafe extern "C" fn rt_phase_cell_wait_u32_v1(word_ptr: i64, expected_u32: i64, timeout_ns: i64) -> i64 {
    let Some(addr) = validate_word_ptr(word_ptr) else {
        return -1;
    };
    imp::wait_u32(addr, expected_u32 as u32, timeout_ns)
}

/// Wake up to `count` threads parked on `word_ptr` (`count < 0` wakes all).
///
/// Returns woken count (`>= 0`), or `-1` on null/misaligned `word_ptr`.
#[no_mangle]
pub unsafe extern "C" fn rt_phase_cell_wake_v1(word_ptr: i64, count: i64) -> i64 {
    let Some(addr) = validate_word_ptr(word_ptr) else {
        return -1;
    };
    imp::wake(addr, count)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::thread;

    #[test]
    fn phase_cell_wait_rejects_null_and_misaligned() {
        unsafe {
            assert_eq!(rt_phase_cell_wait_u32_v1(0, 0, -1), -1);
            assert_eq!(rt_phase_cell_wake_v1(0, 1), -1);
            let buf = [0u8; 8];
            let base = buf.as_ptr() as usize;
            let unaligned = if (base & 3) == 0 { base + 1 } else { base };
            assert_eq!(rt_phase_cell_wait_u32_v1(unaligned as i64, 0, -1), -1);
            assert_eq!(rt_phase_cell_wake_v1(unaligned as i64, 1), -1);
        }
    }

    #[test]
    fn phase_cell_wait_mismatch_and_timeout_and_wake() {
        let cell = Arc::new(AtomicU32::new(1));
        let ptr = Arc::as_ptr(&cell) as i64;
        unsafe {
            assert_eq!(rt_phase_cell_wait_u32_v1(ptr, 0, -1), 1);
            assert_eq!(rt_phase_cell_wait_u32_v1(ptr, 1, 0), 2);
            assert_eq!(rt_phase_cell_wait_u32_v1(ptr, 1, 2_000_000), 2);
        }

        let c2 = Arc::clone(&cell);
        let waiter = thread::spawn(move || {
            let p = Arc::as_ptr(&c2) as i64;
            while c2.load(Ordering::Acquire) == 1 {
                let rc = unsafe { rt_phase_cell_wait_u32_v1(p, 1, -1) };
                assert!(rc == 0 || rc == 1);
            }
            c2.load(Ordering::Acquire)
        });

        thread::sleep(std::time::Duration::from_millis(5));
        cell.store(2, Ordering::Release);
        let woken = unsafe { rt_phase_cell_wake_v1(ptr, -1) };
        assert!(woken >= 0);
        assert_eq!(waiter.join().unwrap(), 2);
    }

    #[test]
    fn phase_cell_wait_handles_max_timeout_without_panic() {
        let cell = Arc::new(AtomicU32::new(5));
        let ptr = Arc::as_ptr(&cell) as i64;
        unsafe {
            assert_eq!(rt_phase_cell_wait_u32_v1(ptr, 4, i64::MAX), 1);
        }
        let c2 = Arc::clone(&cell);
        let waiter = thread::spawn(move || {
            let p = Arc::as_ptr(&c2) as i64;
            while c2.load(Ordering::Acquire) == 5 {
                let rc = unsafe { rt_phase_cell_wait_u32_v1(p, 5, i64::MAX) };
                assert!(rc == 0 || rc == 1);
            }
            c2.load(Ordering::Acquire)
        });
        thread::sleep(std::time::Duration::from_millis(2));
        cell.store(6, Ordering::Release);
        let woken = unsafe { rt_phase_cell_wake_v1(ptr, -1) };
        assert!(woken >= 0);
        assert_eq!(waiter.join().unwrap(), 6);
    }
}
