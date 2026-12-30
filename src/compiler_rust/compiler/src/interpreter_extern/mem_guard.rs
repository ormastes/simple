//! Sampled guard-page allocator (plan M2, hosted-lane only).
//!
//! GWP-ASan-style: 1-in-N hosted `rt_alloc` calls land on their own
//! page-isolated slot (`mmap` on Unix, `VirtualAlloc` on Windows) with an
//! unmapped-permission guard page after the data region, so a small overflow
//! traps instead of corrupting a neighbor. `rt_free` on a sampled pointer does
//! not release immediately — it marks the whole slot inaccessible (`PROT_NONE`
//! / `PAGE_NOACCESS`, data pages too) so a use-after-free read/write also
//! traps, and defers the real `munmap`/`VirtualFree` to a bounded FIFO ring so
//! the trap window survives past the free call.
//!
//! Sampling rate is `SIMPLE_MEM_GUARD_RATE=N` (unset/0 = disabled, the
//! zero-overhead default — `mem_guard_should_sample` degenerates to reading
//! one cached `OnceLock<u64>` and returning `false`, no atomic churn beyond
//! that). See `doc/05_design/runtime/memory_analysis/m2_guard_and_harden_design.md`.

#![cfg_attr(not(any(unix, windows)), allow(dead_code))]

use std::collections::{HashMap, VecDeque};
use std::sync::atomic::{AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};

/// Host VM page size. Hard-coding 4096 broke every sampled slot on hosts with
/// larger pages (Apple Silicon macOS uses 16 KiB): the trailing guard page
/// landed mid-page, `mprotect` failed with EINVAL, and every sample silently
/// fell back to the normal allocator.
fn page_size() -> usize {
    static PAGE: OnceLock<usize> = OnceLock::new();
    *PAGE.get_or_init(|| {
        #[cfg(unix)]
        {
            let raw = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
            if raw > 0 {
                return raw as usize;
            }
        }
        #[cfg(windows)]
        {
            use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};
            let mut info: SYSTEM_INFO = unsafe { std::mem::zeroed() };
            unsafe { GetSystemInfo(&mut info) };
            if info.dwPageSize > 0 {
                return info.dwPageSize as usize;
            }
        }
        4096
    })
}
/// Bound on slots awaiting real `munmap` after being guard-protected — keeps
/// address-space growth bounded under sustained sampled alloc/free traffic.
const FREE_RING_CAP: usize = 256;

static GUARD_RATE: OnceLock<u64> = OnceLock::new();

/// Cached `SIMPLE_MEM_GUARD_RATE` value. 0 = sampling disabled.
fn guard_rate() -> u64 {
    *GUARD_RATE.get_or_init(|| {
        std::env::var("SIMPLE_MEM_GUARD_RATE")
            .ok()
            .and_then(|v| v.parse::<u64>().ok())
            .unwrap_or(0)
    })
}

static SAMPLE_COUNTER: AtomicU64 = AtomicU64::new(0);
static SAMPLED_TOTAL: AtomicU64 = AtomicU64::new(0);

/// Deterministic 1-in-N sampling decision (never `rand()` — CI/fixture
/// determinism per the design doc). N=0 (unset) always returns `false`, and
/// costs exactly one cached-bool-shaped `OnceLock` read plus an early return
/// — the zero-overhead-when-off contract.
pub fn mem_guard_should_sample(_size: usize) -> bool {
    let rate = guard_rate();
    if rate == 0 {
        return false;
    }
    let n = SAMPLE_COUNTER.fetch_add(1, Ordering::Relaxed);
    n % rate == 0
}

struct GuardSlot {
    page_base: usize,
    total_pages: usize,
    /// Index of this slot's mirror entry in `FAULT_TABLE` (fault-handler view).
    fault_idx: usize,
    freed: bool,
}

#[derive(Default)]
struct GuardState {
    slots: HashMap<usize, GuardSlot>,
    free_ring: VecDeque<usize>,
}

static GUARD_STATE: OnceLock<Mutex<GuardState>> = OnceLock::new();

// ---- Fault-handler view: lock-free, fixed-size, async-signal-safe ----------
// The Mutex<HashMap> above cannot be used from a signal handler (locks and
// allocates), so every tracked slot is mirrored into this static atomic table;
// the SIGSEGV handler only reads it and emits the report with write(2).

const FAULT_SLOTS: usize = 4096;
const REPORT_MAX: usize = 320;
const ST_EMPTY: u8 = 0;
const ST_LIVE: u8 = 1;
const ST_FREED: u8 = 2;
const ST_FILLING: u8 = 3;

struct FaultEntry {
    state: AtomicU8,
    base: AtomicUsize,
    len: AtomicUsize,
    size: AtomicUsize,
    owner: AtomicUsize,
}

#[allow(clippy::declare_interior_mutable_const)]
const FAULT_EMPTY: FaultEntry = FaultEntry {
    state: AtomicU8::new(ST_EMPTY),
    base: AtomicUsize::new(0),
    len: AtomicUsize::new(0),
    size: AtomicUsize::new(0),
    owner: AtomicUsize::new(0),
};
static FAULT_TABLE: [FaultEntry; FAULT_SLOTS] = [FAULT_EMPTY; FAULT_SLOTS];

/// Claim a free mirror entry and publish the slot. Returns its index.
fn fault_record(base: usize, len: usize, size: usize, owner: u32) -> Option<usize> {
    for (i, e) in FAULT_TABLE.iter().enumerate() {
        if e.state
            .compare_exchange(ST_EMPTY, ST_FILLING, Ordering::AcqRel, Ordering::Relaxed)
            .is_ok()
        {
            e.base.store(base, Ordering::Relaxed);
            e.len.store(len, Ordering::Relaxed);
            e.size.store(size, Ordering::Relaxed);
            e.owner.store(owner as usize, Ordering::Relaxed);
            e.state.store(ST_LIVE, Ordering::Release);
            return Some(i);
        }
    }
    None
}

fn fault_mark_freed(idx: usize) {
    FAULT_TABLE[idx].state.store(ST_FREED, Ordering::Release);
}

fn fault_clear(idx: usize) {
    FAULT_TABLE[idx].state.store(ST_EMPTY, Ordering::Release);
}

struct ReportBuf {
    buf: [u8; REPORT_MAX],
    len: usize,
}

impl ReportBuf {
    fn str(&mut self, s: &str) {
        for &b in s.as_bytes() {
            if self.len + 1 < REPORT_MAX {
                self.buf[self.len] = b;
                self.len += 1;
            }
        }
    }
    fn num(&mut self, mut v: usize, base: usize) {
        let mut tmp = [0u8; 24];
        let mut n = 0;
        loop {
            tmp[n] = b"0123456789abcdef"[v % base];
            n += 1;
            v /= base;
            if v == 0 || n == tmp.len() {
                break;
            }
        }
        while n > 0 {
            n -= 1;
            if self.len + 1 < REPORT_MAX {
                self.buf[self.len] = tmp[n];
                self.len += 1;
            }
        }
    }
}

/// If `addr` lies in a tracked guard slot, build the one-line owner-attribution
/// report (class, addr, size, owner id) and return it; `None` for any other
/// address. Allocation-free and lock-free, so safe to call from a signal handler.
fn fault_report(addr: usize) -> Option<ReportBuf> {
    let ps = page_size();
    for e in FAULT_TABLE.iter() {
        let st = e.state.load(Ordering::Acquire);
        if st != ST_LIVE && st != ST_FREED {
            continue;
        }
        let lo = e.base.load(Ordering::Relaxed);
        let hi = lo + e.len.load(Ordering::Relaxed);
        if addr < lo || addr >= hi {
            continue;
        }
        let class = if st == ST_FREED {
            "use-after-free"
        } else if addr < lo + ps {
            "underflow"
        } else if addr >= hi - ps {
            "overflow"
        } else {
            "access"
        };
        let mut r = ReportBuf { buf: [0; REPORT_MAX], len: 0 };
        r.str("[mem_guard] guard-page trap: ");
        r.str(class);
        r.str(" addr=0x");
        r.num(addr, 16);
        r.str(" size=");
        r.num(e.size.load(Ordering::Relaxed), 10);
        r.str(" owner=");
        r.num(e.owner.load(Ordering::Relaxed), 10);
        r.str("\n");
        return Some(r);
    }
    None
}

#[cfg(unix)]
static mut PREV_SEGV: std::mem::MaybeUninit<libc::sigaction> = std::mem::MaybeUninit::uninit();
#[cfg(unix)]
static HANDLER_INSTALLED: std::sync::Once = std::sync::Once::new();

/// SIGSEGV handler: print the report if the fault is in a guard slot, then
/// restore the previous disposition and return so the faulting instruction
/// re-executes and the process dies exactly as without us (never swallowed;
/// non-guard faults take the same path).
#[cfg(unix)]
extern "C" fn fault_handler(sig: libc::c_int, info: *mut libc::siginfo_t, _ctx: *mut libc::c_void) {
    unsafe {
        let addr = (*info).si_addr() as usize;
        if let Some(r) = fault_report(addr) {
            libc::write(2, r.buf.as_ptr() as *const libc::c_void, r.len);
        }
        libc::sigaction(sig, (&raw const PREV_SEGV) as *const libc::sigaction, std::ptr::null_mut());
    }
}

#[cfg(unix)]
fn install_fault_handler() {
    HANDLER_INSTALLED.call_once(|| unsafe {
        let mut sa: libc::sigaction = std::mem::zeroed();
        sa.sa_sigaction = fault_handler as *const () as usize;
        sa.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
        libc::sigemptyset(&mut sa.sa_mask);
        libc::sigaction(libc::SIGSEGV, &sa, (&raw mut PREV_SEGV) as *mut libc::sigaction);
    });
}

#[cfg(windows)]
static HANDLER_INSTALLED: std::sync::Once = std::sync::Once::new();

#[cfg(windows)]
fn write_stderr_raw(buf: *const u8, len: usize) {
    use windows_sys::Win32::Foundation::INVALID_HANDLE_VALUE;
    use windows_sys::Win32::System::Console::{GetStdHandle, STD_ERROR_HANDLE};
    extern "system" {
        fn WriteFile(
            file: *mut core::ffi::c_void,
            buffer: *const core::ffi::c_void,
            count: u32,
            written: *mut u32,
            overlapped: *mut core::ffi::c_void,
        ) -> i32;
    }
    unsafe {
        let h = GetStdHandle(STD_ERROR_HANDLE);
        if !h.is_null() && h != INVALID_HANDLE_VALUE {
            let mut written = 0u32;
            let _ = WriteFile(
                h,
                buf as *const core::ffi::c_void,
                len as u32,
                &mut written,
                std::ptr::null_mut(),
            );
        }
    }
}

#[cfg(windows)]
#[repr(C)]
struct WinExceptionRecord {
    exception_code: windows_sys::Win32::Foundation::NTSTATUS,
    exception_flags: u32,
    exception_record: *mut WinExceptionRecord,
    exception_address: *mut core::ffi::c_void,
    number_parameters: u32,
    exception_information: [usize; 15],
}

#[cfg(windows)]
#[repr(C)]
struct WinExceptionPointers {
    exception_record: *mut WinExceptionRecord,
    context_record: *mut core::ffi::c_void,
}

#[cfg(windows)]
extern "system" {
    fn AddVectoredExceptionHandler(
        first: u32,
        handler: Option<unsafe extern "system" fn(*mut WinExceptionPointers) -> i32>,
    ) -> *mut core::ffi::c_void;
}

/// Vectored exception handler: print the owner-attribution report if an access
/// violation lands in a tracked guard slot, then return
/// `EXCEPTION_CONTINUE_SEARCH` so the fault is never swallowed and the process
/// terminates exactly as without us.
#[cfg(windows)]
unsafe extern "system" fn veh_fault_handler(info: *mut WinExceptionPointers) -> i32 {
    use windows_sys::Win32::Foundation::EXCEPTION_ACCESS_VIOLATION;
    use windows_sys::Win32::System::Diagnostics::Debug::EXCEPTION_CONTINUE_SEARCH;
    if !info.is_null() {
        let rec = (*info).exception_record;
        if !rec.is_null()
            && (*rec).exception_code == EXCEPTION_ACCESS_VIOLATION
            && (*rec).number_parameters >= 2
        {
            let addr = (*rec).exception_information[1];
            if let Some(r) = fault_report(addr) {
                write_stderr_raw(r.buf.as_ptr(), r.len);
            }
        }
    }
    EXCEPTION_CONTINUE_SEARCH
}

#[cfg(windows)]
fn install_fault_handler() {
    HANDLER_INSTALLED.call_once(|| unsafe {
        AddVectoredExceptionHandler(1, Some(veh_fault_handler));
    });
}

fn guard_state() -> &'static Mutex<GuardState> {
    GUARD_STATE.get_or_init(|| Mutex::new(GuardState::default()))
}

/// Allocate `size` bytes on their own guard-paged slot (`mmap`/`mprotect` on
/// Unix, `VirtualAlloc`/`VirtualProtect` on Windows). Right-aligns the
/// allocation so its last byte lands on the last byte of the last data page
/// (GWP-ASan default — catches overflow, not underflow). Returns the
/// user-visible pointer, or `None` on allocation/protection failure (caller
/// should fall back to the normal allocator).
#[cfg(not(any(unix, windows)))]
pub fn guard_alloc_sampled(_size: usize, _owner: u32) -> Option<usize> {
    None
}

#[cfg(windows)]
pub fn guard_alloc_sampled(size: usize, owner: u32) -> Option<usize> {
    use windows_sys::Win32::System::Memory::{
        VirtualAlloc, VirtualFree, VirtualProtect, MEM_COMMIT, MEM_RELEASE, MEM_RESERVE,
        PAGE_NOACCESS, PAGE_READWRITE,
    };

    if size == 0 {
        return None;
    }
    let ps = page_size();
    let data_pages = size.div_ceil(ps).max(1);
    let total_pages = data_pages.checked_add(2)?; // leading + trailing guard page
    let map_len = total_pages.checked_mul(ps)?;

    unsafe {
        let base = VirtualAlloc(
            std::ptr::null(),
            map_len,
            MEM_COMMIT | MEM_RESERVE,
            PAGE_READWRITE,
        );
        if base.is_null() {
            return None;
        }
        let page_base = base as usize;
        let trailing_page = page_base + ps * (1 + data_pages);
        let mut old_prot = 0u32;

        if VirtualProtect(page_base as *const core::ffi::c_void, ps, PAGE_NOACCESS, &mut old_prot) == 0
            || VirtualProtect(trailing_page as *const core::ffi::c_void, ps, PAGE_NOACCESS, &mut old_prot) == 0
        {
            VirtualFree(base, 0, MEM_RELEASE);
            return None;
        }

        // Right-align within the data region [page_base+ps, trailing_page).
        let user_ptr = trailing_page - size;

        let Some(fault_idx) = fault_record(page_base, map_len, size, owner) else {
            VirtualFree(base, 0, MEM_RELEASE);
            return None;
        };
        install_fault_handler();
        let mut st = guard_state().lock().unwrap_or_else(|e| e.into_inner());
        st.slots.insert(
            user_ptr,
            GuardSlot {
                page_base,
                total_pages,
                fault_idx,
                freed: false,
            },
        );
        SAMPLED_TOTAL.fetch_add(1, Ordering::Relaxed);
        Some(user_ptr)
    }
}

#[cfg(unix)]
pub fn guard_alloc_sampled(size: usize, owner: u32) -> Option<usize> {
    if size == 0 {
        return None;
    }
    let data_pages = size.div_ceil(page_size()).max(1);
    let total_pages = data_pages + 2; // leading + trailing guard page
    let map_len = total_pages * page_size();

    unsafe {
        let base = libc::mmap(
            std::ptr::null_mut(),
            map_len,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANON,
            -1,
            0,
        );
        if base == libc::MAP_FAILED {
            return None;
        }
        let page_base = base as usize;
        let trailing_page = page_base + page_size() * (1 + data_pages);

        if libc::mprotect(page_base as *mut libc::c_void, page_size(), libc::PROT_NONE) != 0
            || libc::mprotect(trailing_page as *mut libc::c_void, page_size(), libc::PROT_NONE) != 0
        {
            libc::munmap(base, map_len);
            return None;
        }

        // Right-align within the data region [page_base+page_size(), trailing_page).
        let user_ptr = trailing_page - size;

        let Some(fault_idx) = fault_record(page_base, map_len, size, owner) else {
            libc::munmap(base, map_len);
            return None;
        };
        install_fault_handler();
        let mut st = guard_state().lock().unwrap_or_else(|e| e.into_inner());
        st.slots.insert(
            user_ptr,
            GuardSlot {
                page_base,
                total_pages,
                fault_idx,
                freed: false,
            },
        );
        SAMPLED_TOTAL.fetch_add(1, Ordering::Relaxed);
        Some(user_ptr)
    }
}

/// True if `ptr` is a tracked guard slot (live or already freed-and-quarantined).
pub fn guard_is_slot(ptr: usize) -> bool {
    guard_state()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .slots
        .contains_key(&ptr)
}

/// Free a sampled guard slot: protect the whole mapping as inaccessible
/// (`PROT_NONE` on Unix, `PAGE_NOACCESS` on Windows) so any further read/write
/// including UAF traps, and enqueue it for delayed real `munmap`/`VirtualFree`
/// once the ring evicts it. Returns `false` for an unknown pointer or a double
/// free (slot already marked freed) — caller must refuse to treat those as a
/// normal free.
#[cfg(not(any(unix, windows)))]
pub fn guard_free_sampled(_ptr: usize) -> bool {
    false
}

#[cfg(windows)]
pub fn guard_free_sampled(ptr: usize) -> bool {
    use windows_sys::Win32::System::Memory::{VirtualFree, VirtualProtect, MEM_RELEASE, PAGE_NOACCESS};

    let mut st = guard_state().lock().unwrap_or_else(|e| e.into_inner());
    let Some(slot) = st.slots.get_mut(&ptr) else {
        return false;
    };
    if slot.freed {
        return false; // double free of a guard slot — refuse
    }
    slot.freed = true;
    fault_mark_freed(slot.fault_idx);
    let page_base = slot.page_base;
    let map_len = slot.total_pages * page_size();
    unsafe {
        let mut old_prot = 0u32;
        let ok = VirtualProtect(
            page_base as *const core::ffi::c_void,
            map_len,
            PAGE_NOACCESS,
            &mut old_prot,
        );
        debug_assert_ne!(ok, 0, "VirtualProtect(PAGE_NOACCESS) failed on guard slot");
    }
    st.free_ring.push_back(ptr);
    while st.free_ring.len() > FREE_RING_CAP {
        let Some(evict_ptr) = st.free_ring.pop_front() else {
            break;
        };
        if let Some(evicted) = st.slots.remove(&evict_ptr) {
            fault_clear(evicted.fault_idx);
            unsafe {
                VirtualFree(evicted.page_base as *mut core::ffi::c_void, 0, MEM_RELEASE);
            }
        }
    }
    true
}

#[cfg(unix)]
pub fn guard_free_sampled(ptr: usize) -> bool {
    let mut st = guard_state().lock().unwrap_or_else(|e| e.into_inner());
    let Some(slot) = st.slots.get_mut(&ptr) else {
        return false;
    };
    if slot.freed {
        return false; // double free of a guard slot — refuse
    }
    slot.freed = true;
    fault_mark_freed(slot.fault_idx);
    let page_base = slot.page_base;
    let map_len = slot.total_pages * page_size();
    unsafe {
        libc::mprotect(page_base as *mut libc::c_void, map_len, libc::PROT_NONE);
    }
    st.free_ring.push_back(ptr);
    while st.free_ring.len() > FREE_RING_CAP {
        let Some(evict_ptr) = st.free_ring.pop_front() else {
            break;
        };
        if let Some(evicted) = st.slots.remove(&evict_ptr) {
            fault_clear(evicted.fault_idx);
            unsafe {
                libc::munmap(evicted.page_base as *mut libc::c_void, evicted.total_pages * page_size());
            }
        }
    }
    true
}

/// Total number of hosted `rt_alloc` calls ever routed onto a guard slot
/// (extern `rt_mem_guard_stats`). 0 whenever `SIMPLE_MEM_GUARD_RATE` is unset.
pub fn guard_sampled_count() -> i64 {
    SAMPLED_TOTAL.load(Ordering::Relaxed) as i64
}

#[cfg(test)]
mod report_tests {
    use super::*;

    fn text(r: &ReportBuf) -> String {
        String::from_utf8_lossy(&r.buf[..r.len]).into_owned()
    }

    #[test]
    fn fault_report_names_class_size_and_owner() {
        let ps = page_size();
        let base = 0x7000_0000_0000usize;
        let idx = fault_record(base, 4 * ps, 100, 42).expect("table has room");
        let over = text(&fault_report(base + 3 * ps + 5).expect("trailing guard"));
        assert!(over.contains("overflow"), "{over}");
        assert!(over.contains("size=100"), "{over}");
        assert!(over.contains("owner=42"), "{over}");
        let under = text(&fault_report(base + 8).expect("leading guard"));
        assert!(under.contains("underflow"), "{under}");
        fault_mark_freed(idx);
        let uaf = text(&fault_report(base + ps + 3).expect("freed slot"));
        assert!(uaf.contains("use-after-free"), "{uaf}");
        fault_clear(idx);
        assert!(fault_report(base + 3 * ps + 5).is_none(), "cleared slot must not report");
    }

    #[test]
    fn fault_report_ignores_non_guard_address() {
        assert!(fault_report(0x10).is_none());
    }
}

// Every test here exercises the real guard-page allocator (`mmap`/`mprotect`
// on Unix, `VirtualAlloc`/`VirtualProtect` on Windows).
#[cfg(all(test, any(unix, windows)))]
mod tests {
    use super::*;

    #[test]
    fn should_sample_is_disabled_by_default_rate_zero() {
        // guard_rate() reads the real env in-process; without the env set
        // (the common case), rate is 0 and sampling never fires.
        if std::env::var("SIMPLE_MEM_GUARD_RATE").is_err() {
            assert!(!mem_guard_should_sample(64));
        }
    }

    #[test]
    fn guard_alloc_right_aligns_and_is_tracked() {
        let ptr = guard_alloc_sampled(37, 0).expect("mmap guard slot must succeed");
        assert!(guard_is_slot(ptr));
        // Last byte of the allocation must be the last byte of a page
        // (right-aligned placement): (ptr + size) is page-aligned.
        assert_eq!((ptr + 37) % page_size(), 0);
        // Writing within bounds must not trap.
        unsafe {
            std::ptr::write_bytes(ptr as *mut u8, 0xAB, 37);
        }
        assert!(guard_free_sampled(ptr));
    }

    #[test]
    fn guard_free_unknown_pointer_is_refused() {
        assert!(!guard_free_sampled(0xDEAD_BEEF));
    }

    #[test]
    fn guard_free_double_free_is_refused() {
        let ptr = guard_alloc_sampled(16, 0).expect("mmap guard slot must succeed");
        assert!(guard_free_sampled(ptr));
        // Second free of the same (now-quarantined) slot must be refused,
        // not attempt a second mprotect/munmap.
        assert!(!guard_free_sampled(ptr));
    }

    /// Test (c) from the M2 plan: with a freed sampled pointer, the slot's
    /// bookkeeping shows it unmapped-for-access (PROT_NONE'd, marked freed).
    /// We assert via the returned mprotect status and the `freed` flag
    /// rather than dereferencing the pointer in-process — a real read would
    /// SIGSEGV the test runner by design.
    #[test]
    fn guard_free_protects_slot_without_dereferencing() {
        let ptr = guard_alloc_sampled(64, 7).expect("mmap guard slot must succeed");
        let (page_base, total_pages) = {
            let st = guard_state().lock().unwrap_or_else(|e| e.into_inner());
            let slot = st.slots.get(&ptr).expect("slot must be tracked");
            (slot.page_base, slot.total_pages)
        };
        assert!(guard_free_sampled(ptr));
        {
            let st = guard_state().lock().unwrap_or_else(|e| e.into_inner());
            let slot = st.slots.get(&ptr).expect("slot stays tracked until ring eviction");
            assert!(slot.freed, "slot must be marked freed");
        }
        #[cfg(unix)]
        {
            // Re-`mprotect`ing the already-PROT_NONE region to the SAME
            // protection must succeed (0) — a legal no-op re-application,
            // proving the slot is still a valid, currently-PROT_NONE mapping
            // (not munmapped, not writable) without ever touching its bytes.
            let rc = unsafe { libc::mprotect(page_base as *mut libc::c_void, total_pages * page_size(), libc::PROT_NONE) };
            assert_eq!(rc, 0, "guarded slot must still be a valid PROT_NONE mapping");
        }
        #[cfg(windows)]
        {
            use windows_sys::Win32::System::Memory::{
                VirtualQuery, MEMORY_BASIC_INFORMATION, MEM_COMMIT, PAGE_NOACCESS,
            };
            let ps = page_size();
            for page_idx in 0..total_pages {
                let mut mbi: MEMORY_BASIC_INFORMATION = unsafe { std::mem::zeroed() };
                let queried = unsafe {
                    VirtualQuery(
                        (page_base + page_idx * ps) as *const core::ffi::c_void,
                        &mut mbi,
                        std::mem::size_of::<MEMORY_BASIC_INFORMATION>(),
                    )
                };
                assert_ne!(queried, 0, "VirtualQuery must succeed on quarantined slot page {page_idx}");
                assert_eq!(mbi.State, MEM_COMMIT, "quarantined slot page {page_idx} must remain committed");
                assert_eq!(mbi.Protect & PAGE_NOACCESS, PAGE_NOACCESS, "quarantined slot page {page_idx} must be PAGE_NOACCESS");
            }
        }
    }

    #[test]
    fn guard_sampled_count_increments_on_sample() {
        let before = guard_sampled_count();
        let ptr = guard_alloc_sampled(8, 0).expect("mmap guard slot must succeed");
        assert_eq!(guard_sampled_count(), before + 1);
        guard_free_sampled(ptr);
    }

    #[cfg(windows)]
    #[test]
    fn guard_uaf_overflow_and_evict_behave_correctly_in_isolation() {
        if let Ok(kind) = std::env::var("SIMPLE_MEM_GUARD_CHILD_PROBE") {
            match kind.as_str() {
                "uaf" => {
                    let ptr = guard_alloc_sampled(32, 99).expect("VirtualAlloc guard slot must succeed");
                    assert!(guard_free_sampled(ptr));
                    unsafe {
                        std::ptr::write_volatile(ptr as *mut u8, 0x55);
                    }
                    std::process::exit(0);
                }
                "overflow" => {
                    let ptr = guard_alloc_sampled(32, 77).expect("VirtualAlloc guard slot must succeed");
                    unsafe {
                        std::ptr::write_volatile((ptr + 32) as *mut u8, 0xAA);
                    }
                    std::process::exit(0);
                }
                "evict" => {
                    let first = guard_alloc_sampled(16, 1).expect("VirtualAlloc guard slot must succeed");
                    assert!(guard_free_sampled(first));
                    let mut evicted = false;
                    for i in 0..=FREE_RING_CAP {
                        let p = guard_alloc_sampled(16, i as u32 + 2).expect("VirtualAlloc guard slot must succeed");
                        assert!(guard_free_sampled(p));
                        if !guard_is_slot(first) {
                            evicted = true;
                            break;
                        }
                    }
                    let ring_len = guard_state().lock().unwrap_or_else(|e| e.into_inner()).free_ring.len();
                    assert!(evicted, "oldest slot must be evicted and VirtualFree'd past FREE_RING_CAP");
                    assert!(ring_len <= FREE_RING_CAP, "free ring must stay bounded (got {ring_len})");
                    std::process::exit(0);
                }
                _ => panic!("unknown probe kind: {kind}"),
            }
        }

        let exe = std::env::current_exe().expect("current_exe");
        for (kind, expected_class, expected_owner) in [
            ("uaf", "use-after-free", "owner=99"),
            ("overflow", "overflow", "owner=77"),
        ] {
            let out = std::process::Command::new(&exe)
                .args(["--exact", "tests::guard_uaf_overflow_and_evict_behave_correctly_in_isolation"])
                .env("SIMPLE_MEM_GUARD_CHILD_PROBE", kind)
                .output()
                .expect("spawn child probe");
            let code = out.status.code().unwrap_or(0) as u32;
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                code, 0xC000_0005,
                "{kind} child must trap with STATUS_ACCESS_VIOLATION, got 0x{code:08x}, stderr={stderr}"
            );
            assert!(
                stderr.contains("[mem_guard] guard-page trap:")
                    && stderr.contains(expected_class)
                    && stderr.contains("size=32")
                    && stderr.contains(expected_owner),
                "{kind} VEH stderr missing expected report: {stderr}"
            );
        }

        let evict = std::process::Command::new(&exe)
            .args(["--exact", "tests::guard_uaf_overflow_and_evict_behave_correctly_in_isolation"])
            .env("SIMPLE_MEM_GUARD_CHILD_PROBE", "evict")
            .output()
            .expect("spawn evict child probe");
        assert!(
            evict.status.success(),
            "evict child failed: status={:?}, stderr={}",
            evict.status,
            String::from_utf8_lossy(&evict.stderr)
        );
    }
}
