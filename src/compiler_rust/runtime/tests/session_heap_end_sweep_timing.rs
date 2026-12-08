//! Bench-style, run explicitly: `cargo test --release --test
//! session_heap_end_sweep_timing -- --ignored --nocapture`. Times the
//! session-end sweep over `SIMPLE_SWEEP_OBJECTS` (default 1,000,000) live
//! arrays, and a standalone sort of the same addresses for scale.
//!
//! Kept out of `session_heap_freed_object_bytes`: that binary's counting
//! allocator must be the only thread using the runtime heap, and this test
//! fills the shared registry shards from its own thread.
use simple_runtime::value::{rt_array_new, rt_session_heap_begin, rt_session_heap_end};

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
