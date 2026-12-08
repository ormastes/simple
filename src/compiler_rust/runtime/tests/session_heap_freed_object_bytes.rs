//! A build session must keep no bookkeeping for an object freed inside it.
//!
//! Structure-agnostic: a counting global allocator measures the net bytes this
//! thread holds across N alloc/free cycles under one session. Whatever table
//! the session uses, a freed object must leave it, so the net bytes must not
//! grow with N. Before PR #15377 the session kept an ordered `Vec` beside its
//! `owned` set and a free never removed the Vec entry: 8 bytes per cycle.
//! See doc/08_tracking/bug/parse_phase_rss_growth_2026-12-07.md.
use simple_runtime::value::{rt_array_free, rt_array_new, rt_session_heap_begin, rt_session_heap_end};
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

/// Bench-style, run explicitly: `cargo test --release --test
/// session_heap_freed_object_bytes -- --ignored --nocapture`. Times the
/// session-end sweep over `SIMPLE_SWEEP_OBJECTS` (default 1,000,000) live
/// arrays, and a standalone sort of the same addresses for scale.
#[test]
#[ignore]
fn session_end_sweep_timing() {
    let objects: usize = std::env::var("SIMPLE_SWEEP_OBJECTS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1_000_000);
    let reps: usize = std::env::var("SIMPLE_SWEEP_REPS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(5);
    for rep in 0..reps {
        let session = rt_session_heap_begin();
        assert_ne!(session, 0);
        let mut bits: Vec<u64> = (0..objects).map(|_| rt_array_new(4).to_raw()).collect();
        let started = std::time::Instant::now();
        assert!(rt_session_heap_end(session));
        let sweep = started.elapsed();
        let started = std::time::Instant::now();
        bits.sort_unstable();
        let sort = started.elapsed();
        println!(
            "sweep rep={rep} objects={objects} session_end_ms={:.1} standalone_sort_ms={:.1}",
            sweep.as_secs_f64() * 1e3,
            sort.as_secs_f64() * 1e3
        );
    }
}
