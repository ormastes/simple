//! A build session must keep no bookkeeping for an object freed inside it.
//!
//! A counting global allocator measures the net bytes this thread holds across
//! N alloc/free cycles under one session; they must not grow with N. Before
//! PR #15377 the session kept an ordered `Vec` beside its `owned` set and a
//! free never removed the Vec entry: 8 bytes per cycle.
//! See doc/08_tracking/bug/parse_phase_rss_growth_2026-12-07.md.
//!
//! What this test cannot see: a stale entry in an address-keyed table such as
//! `owned`. Freed addresses are reused by the next allocation, so a stale key
//! is overwritten in place and costs no new bytes. The lib test
//! `array_free_inside_session_drops_ownership`
//! (src/value/transient_scope_state_tests.rs) pins that a free removes the
//! address from `owned`; both tests are needed.
//!
//! This test must be ALONE on the runtime heap while it measures. The count is
//! per thread, but the registry shards are shared by every thread: another
//! test in this binary that fills them (the session-end sweep bench did, from
//! its own thread under `--include-ignored`) grows this thread's count by
//! 1.3-1.6 MB of spurious bytes, or hides a real leak. Add no other test that
//! touches the runtime heap to this file; give it its own test binary, as
//! `session_heap_end_sweep_timing.rs` has.
use simple_runtime::value::{rt_array_free, rt_array_new, rt_session_heap_begin, rt_session_heap_end, session_heap_owns};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct NetBytesAllocator;
thread_local! {
    /// Net bytes allocated by this thread while counting; None = not counting.
    static NET: Cell<Option<i64>> = const { Cell::new(None) };
}
fn note(delta: i64) {
    let _ = NET.try_with(|net| {
        if let Some(bytes) = net.get() {
            net.set(Some(bytes + delta));
        }
    });
}
unsafe impl GlobalAlloc for NetBytesAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note(layout.size() as i64);
        System.alloc(layout)
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        note(layout.size() as i64);
        System.alloc_zeroed(layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        note(size as i64 - layout.size() as i64);
        System.realloc(ptr, layout, size)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        note(-(layout.size() as i64));
        System.dealloc(ptr, layout);
    }
}
#[global_allocator]
static ALLOCATOR: NetBytesAllocator = NetBytesAllocator;

fn cycle(count: usize) {
    for _ in 0..count {
        rt_array_free(rt_array_new(4));
    }
}

/// Net bytes this thread gained over `count` alloc/free cycles.
fn net_bytes_over(count: usize) -> i64 {
    NET.with(|net| net.set(Some(0)));
    cycle(count);
    NET.with(|net| net.replace(None)).unwrap()
}

#[test]
fn freed_objects_leave_no_session_bytes_behind() {
    const CYCLES: usize = 65_536;
    let session = rt_session_heap_begin();
    assert_ne!(session, 0);
    // The session must adopt what it allocates, or the cycles below record
    // nothing and the byte count passes vacuously. Checked outside the window.
    let probe = rt_array_new(4);
    assert!(
        session_heap_owns(probe),
        "a fresh array must be owned by the active session"
    );
    rt_array_free(probe);
    assert!(!session_heap_owns(probe), "a freed array must leave the session");
    // Warm up first: registry shards, the session set and the allocator's own
    // tables reach their steady size here, not inside the measured window.
    cycle(CYCLES);
    let grown = net_bytes_over(CYCLES);
    assert!(rt_session_heap_end(session));
    // A per-cycle 8-byte entry grows a Vec by at least CYCLES * 8 / 2 bytes
    // (it doubles); 4 KiB is far below that and above one-off noise.
    assert!(
        grown <= 4096,
        "{CYCLES} alloc/free cycles under one session grew this thread's net heap by {grown} bytes \
         ({:.2} bytes/cycle); a freed object must leave no session bookkeeping",
        grown as f64 / CYCLES as f64
    );
}
