//! Lightweight, always-compiled allocation accounting used to diagnose
//! interpreter memory blowups (native-build worker OOM, 12.5 GB peak RSS while
//! compiling a 3-line file).
//!
//! Design notes / why it looks like this:
//!
//! * ptrace-based attach profiling (perf, gdb, heaptrack) is BLOCKED on the
//!   build hosts (`kernel.yama.ptrace_scope=1`, `perf_event_paranoid=4`), so
//!   the profile has to be produced by the process itself.
//! * The counters are maintained unconditionally (two relaxed atomics per
//!   allocation) so that no env var has to be set before the interesting
//!   allocation happens. Only the *reporting* is gated, behind
//!   `SIMPLE_MEM_TRACE=1`, matching the existing `SIMPLE_LOADER_TRACE` pattern.
//! * Attribution is *self* (exclusive) bytes: a module-load scope subtracts the
//!   bytes retained by the nested module loads it triggered, so a leaf module
//!   that retains 8 MB is visible instead of being hidden inside its root.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

// ---------------------------------------------------------------------------
// Global allocator wrapper
// ---------------------------------------------------------------------------

/// Currently-live heap bytes (allocated minus deallocated).
pub static LIVE_BYTES: AtomicUsize = AtomicUsize::new(0);
/// High-water mark of `LIVE_BYTES`.
pub static PEAK_BYTES: AtomicUsize = AtomicUsize::new(0);
/// Total number of allocation calls since process start.
pub static TOTAL_ALLOCS: AtomicU64 = AtomicU64::new(0);
/// Total bytes ever requested (never decremented).
pub static TOTAL_BYTES: AtomicU64 = AtomicU64::new(0);

/// A `GlobalAlloc` that forwards to an inner allocator while maintaining the
/// counters above. Each thread batches its deltas locally and publishes them to
/// the shared atomics only every `FLUSH_ALLOCS` allocations or `FLUSH_BYTES`
/// of live-byte drift (see `on_alloc`).
///
/// Generic over the inner allocator on purpose: the driver's default allocator
/// is mimalloc, and wrapping the *real* allocator keeps RSS behaviour faithful
/// (swapping in `System` would change the measurement being explained).
pub struct TrackingAlloc<A = System>(pub A);

impl<A> TrackingAlloc<A> {
    /// Wrap `inner` with allocation accounting.
    pub const fn new(inner: A) -> Self {
        TrackingAlloc(inner)
    }
}

// Per-thread batching of the counters above.
//
// Updating four shared atomics on EVERY allocation and free made all native
// compile workers fight over one cache line. Measured 2026-10-09 (Windows,
// 64 logical CPUs, release/1.0): `src/app/io/mod.spl` compiles in 17s of CPU
// alone but burned 408s of CPU (wall 449s, over the 300s per-file timeout)
// in a 31-thread cold build, and 29 files recompiled together each took ~150s
// of CPU regardless of their 6-20s serial cost. CPU time ~= wall time, so this
// was contended atomics, not scheduler starvation.
//
// Each thread keeps its pending deltas in const-initialised `Cell`s. Those have
// no destructor and never allocate, so they are safe to touch from inside the
// global allocator. The shared counters are updated every `FLUSH_ALLOCS`
// allocations or after `FLUSH_BYTES` of pending live-byte drift. `LIVE_BYTES`
// therefore lags by less than `FLUSH_BYTES` per thread. `PEAK_BYTES` is sampled
// at flush time. Both are diagnostics only (`SIMPLE_MEM_TRACE`).
const FLUSH_ALLOCS: u32 = 64;
const FLUSH_BYTES: isize = 1 << 20;

thread_local! {
    static PENDING_LIVE: std::cell::Cell<isize> = const { std::cell::Cell::new(0) };
    static PENDING_BYTES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static PENDING_ALLOCS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

#[inline]
fn publish(live_delta: isize, allocs: u64, bytes: u64) {
    if allocs != 0 {
        TOTAL_ALLOCS.fetch_add(allocs, Ordering::Relaxed);
        TOTAL_BYTES.fetch_add(bytes, Ordering::Relaxed);
    }
    let live = LIVE_BYTES
        .fetch_add(live_delta as usize, Ordering::Relaxed)
        .wrapping_add(live_delta as usize);
    // A cross-thread free can be flushed before the allocating thread's batch,
    // briefly wrapping LIVE_BYTES below zero; never let that wrapped value
    // become the permanent peak.
    if live_delta > 0 && (live as isize) > 0 {
        PEAK_BYTES.fetch_max(live, Ordering::Relaxed);
    }
}

#[inline]
fn record(live_delta: isize, allocs: u32, bytes: u64) {
    let batched = PENDING_LIVE.try_with(|pending_live| {
        let live = pending_live.get().wrapping_add(live_delta);
        let n = PENDING_ALLOCS.with(|c| c.get()) + allocs;
        let b = PENDING_BYTES.with(|c| c.get()) + bytes;
        if n >= FLUSH_ALLOCS || live >= FLUSH_BYTES || live <= -FLUSH_BYTES {
            pending_live.set(0);
            PENDING_ALLOCS.with(|c| c.set(0));
            PENDING_BYTES.with(|c| c.set(0));
            publish(live, n as u64, b);
        } else {
            pending_live.set(live);
            PENDING_ALLOCS.with(|c| c.set(n));
            PENDING_BYTES.with(|c| c.set(b));
        }
    });
    if batched.is_err() {
        // Thread-local storage is gone (thread teardown): publish directly.
        publish(live_delta, allocs as u64, bytes);
    }
}

#[inline]
fn on_alloc(size: usize) {
    record(size as isize, 1, size as u64);
}

// ---------------------------------------------------------------------------
// Oversized single-allocation guard (native-build worker OOM, defect 2)
// ---------------------------------------------------------------------------
//
// The native-build worker aborts with `memory allocation of 17179869184 bytes
// failed` -- exactly 2^34 in ONE request, while the process held only ~10.9 GB.
// 2^33 and 2^31 failures are also on record: a ladder exactly 3 bits apart,
// which is the signature of a tagged integer used raw as an element count (a
// 3-bit tag shift turns N into 8N, and 8 bytes/element multiplies by 8 again).
//
// A single capture of the call site settles it, so the check runs on the size
// BEFORE the inner allocator is called: the interesting request is the one that
// FAILS, and `on_alloc` only runs on success.
//
// See doc/08_tracking/bug/native_build_interpreted_worker_rss_blowup_2026-08-18.md

/// Fixed floor for the check on the hot path. Anything below this can never be
/// reported, so the hot path is one compare against a constant.
const BIG_ALLOC_FLOOR: usize = 256 * 1024 * 1024;

thread_local! {
    /// Re-entrancy guard: capturing a backtrace and formatting it allocates,
    /// and those allocations run through this same allocator.
    static IN_BIG_REPORT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Effective threshold in bytes, or `None` when the guard is off.
/// `SIMPLE_BIG_ALLOC_MB=<n>` sets it; `SIMPLE_MEM_TRACE=1` turns it on at the
/// 256 MB floor. Read lazily, and only from inside the re-entrancy guard.
fn big_alloc_threshold() -> Option<usize> {
    static T: OnceLock<Option<usize>> = OnceLock::new();
    *T.get_or_init(|| {
        if let Ok(v) = std::env::var("SIMPLE_BIG_ALLOC_MB") {
            if let Ok(n) = v.trim().parse::<usize>() {
                return Some(n * 1024 * 1024);
            }
        }
        if enabled() {
            Some(BIG_ALLOC_FLOOR)
        } else {
            None
        }
    })
}

/// Report one oversized allocation request with a backtrace. Never inlined and
/// never on the fast path.
#[cold]
#[inline(never)]
fn report_big_alloc(size: usize, kind: &str) {
    // `try_with` because this can run during TLS teardown.
    if IN_BIG_REPORT.try_with(|c| c.replace(true)).unwrap_or(true) {
        return;
    }
    if let Some(threshold) = big_alloc_threshold() {
        if size >= threshold {
            let pow2 = if size.is_power_of_two() {
                format!(" = 2^{}", size.trailing_zeros())
            } else {
                String::new()
            };
            eprintln!(
                "[mem][BIG] {kind} request of {size} bytes ({:.1} MB{pow2})                  while live={:.1}MB rss={:.1}MB allocs={}",
                mb(size),
                mb(live()),
                mb(rss_bytes()),
                TOTAL_ALLOCS.load(Ordering::Relaxed),
            );
            let _ = INTERP_STACK.try_with(|s| {
                let s = s.borrow();
                if !s.is_empty() {
                    let tail: Vec<&str> = s.iter().rev().take(25).map(|n| n.as_str()).collect();
                    eprintln!(
                        "[mem][BIG] interp stack (innermost first, depth {}): {}",
                        s.len(),
                        tail.join(" <- ")
                    );
                }
            });
            eprintln!("[mem][BIG] backtrace:\n{}", std::backtrace::Backtrace::force_capture());
        }
    }
    IN_BIG_REPORT.with(|c| c.set(false));
}

// ---------------------------------------------------------------------------
// Interpreted-function name stack (BIG-alloc attribution only)
// ---------------------------------------------------------------------------
//
// The Rust backtrace at a huge allocation shows only exec_node/exec_block
// interpreter frames; the pure-Simple function whose loop is doing the
// allocating is invisible. This TLS stack of interpreted function names is
// maintained only when the big-alloc guard is on, so the production hot path
// pays one branch on a cached bool per function call.

thread_local! {
    static INTERP_STACK: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

/// The innermost `n` interpreted function names, innermost first (empty
/// unless the big-alloc guard maintains the stack).
pub fn interp_stack_tail(n: usize) -> String {
    INTERP_STACK
        .try_with(|s| {
            let s = s.borrow();
            s.iter().rev().take(n).map(|f| f.as_str()).collect::<Vec<_>>().join(" <- ")
        })
        .unwrap_or_default()
}

/// True when the big-alloc guard is on (so the interp name stack is worth
/// maintaining).
pub fn big_alloc_guard_on() -> bool {
    big_alloc_threshold().is_some()
}

/// RAII frame naming the interpreted function currently executing.
/// A no-op unless the big-alloc guard is enabled.
pub struct InterpFrame(bool);

impl InterpFrame {
    pub fn enter(name: &str) -> Self {
        if !big_alloc_guard_on() {
            return InterpFrame(false);
        }
        let pushed = INTERP_STACK
            .try_with(|s| {
                s.borrow_mut().push(name.to_string());
                true
            })
            .unwrap_or(false);
        InterpFrame(pushed)
    }
}

impl Drop for InterpFrame {
    fn drop(&mut self) {
        if self.0 {
            let _ = INTERP_STACK.try_with(|s| {
                s.borrow_mut().pop();
            });
        }
    }
}

// Heap guard for sandboxed JIT code (codegen/jit_sandbox.rs).
//
// The step budget samples heap growth once per fuel slice, which a geometric
// allocation (`s = s + s`) outruns in a few dozen iterations. While a thread
// runs sandboxed code with a memory limit, an allocation of at least
// `SANDBOX_GUARD_FLOOR` bytes that would take the task past its limit leaves
// the sandbox BEFORE the allocator is entered. That skips the runtime frame
// that asked for the memory (it leaks what it owned); the guard is therefore
// disarmed while a host function runs.
const SANDBOX_GUARD_FLOOR: usize = 64 * 1024;

/// Threads with an armed guard. Zero in every process that never runs
/// memory-limited sandboxed code, so the check below is one relaxed load.
static SANDBOX_GUARDS: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static SANDBOX_GUARD_LIMIT: Cell<usize> = const { Cell::new(0) };
    static SANDBOX_GUARD_BASE: Cell<usize> = const { Cell::new(0) };
}

/// Arm (`limit > 0`) or disarm (`limit == 0`) this thread's sandbox heap
/// guard: the task may grow the live heap by `limit` bytes above `base`.
/// Returns the previous `(limit, base)` for the caller to restore.
pub fn sandbox_guard_set(limit: usize, base: usize) -> (usize, usize) {
    let old_limit = SANDBOX_GUARD_LIMIT.try_with(|c| c.replace(limit)).unwrap_or(0);
    let old_base = SANDBOX_GUARD_BASE.try_with(|c| c.replace(base)).unwrap_or(0);
    if old_limit == 0 && limit != 0 {
        SANDBOX_GUARDS.fetch_add(1, Ordering::Relaxed);
    } else if old_limit != 0 && limit == 0 {
        SANDBOX_GUARDS.fetch_sub(1, Ordering::Relaxed);
    }
    (old_limit, old_base)
}

#[cold]
#[inline(never)]
fn sandbox_guard_check(size: usize) {
    let limit = SANDBOX_GUARD_LIMIT.try_with(|c| c.get()).unwrap_or(0);
    if limit == 0 || simple_runtime::sandbox_exit::raise_held() {
        return;
    }
    let base = SANDBOX_GUARD_BASE.try_with(|c| c.get()).unwrap_or(0);
    if live().saturating_sub(base).saturating_add(size) > limit {
        // Disarm first: nothing below may trip the guard again.
        sandbox_guard_set(0, 0);
        crate::codegen::jit_sandbox::sandbox_raise(crate::codegen::jit_sandbox::TRAP_MEMORY);
    }
}

#[inline(always)]
fn check_big(size: usize, kind: &str) {
    if size >= SANDBOX_GUARD_FLOOR {
        if SANDBOX_GUARDS.load(Ordering::Relaxed) != 0 {
            sandbox_guard_check(size);
        }
        if size >= BIG_ALLOC_FLOOR {
            report_big_alloc(size, kind);
        }
    }
}

#[inline]
fn on_dealloc(size: usize) {
    record(-(size as isize), 0, 0);
}

unsafe impl<A: GlobalAlloc> GlobalAlloc for TrackingAlloc<A> {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        check_big(layout.size(), "alloc");
        let p = unsafe { self.0.alloc(layout) };
        if !p.is_null() {
            on_alloc(layout.size());
        }
        p
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        on_dealloc(layout.size());
        unsafe { self.0.dealloc(ptr, layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        check_big(layout.size(), "alloc_zeroed");
        let p = unsafe { self.0.alloc_zeroed(layout) };
        if !p.is_null() {
            on_alloc(layout.size());
        }
        p
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        check_big(new_size, "realloc");
        let p = unsafe { self.0.realloc(ptr, layout, new_size) };
        if !p.is_null() {
            on_dealloc(layout.size());
            on_alloc(new_size);
        }
        p
    }
}

/// True when `TrackingAlloc` has observed at least one allocation in this
/// process (true in `simple` where `TrackingAlloc` is `#[global_allocator]`,
/// false in unit-test or embedded binaries using the default Rust allocator).
#[inline]
pub fn is_active() -> bool {
    TOTAL_ALLOCS.load(Ordering::Relaxed) != 0
        || PENDING_ALLOCS.try_with(|c| c.get() != 0).unwrap_or(false)
}

/// Currently-live heap bytes. Includes this thread's unpublished delta, so a
/// same-thread before/after difference stays exact.
pub fn live() -> usize {
    let pending = PENDING_LIVE.try_with(|c| c.get()).unwrap_or(0);
    LIVE_BYTES.load(Ordering::Relaxed).wrapping_add(pending as usize)
}

/// High-water mark of live heap bytes.
pub fn peak() -> usize {
    PEAK_BYTES.load(Ordering::Relaxed)
}

/// Resident set size in bytes: `/proc/self/statm` on Linux, the working set
/// from `GetProcessMemoryInfo` on Windows, `0` elsewhere.
pub fn rss_bytes() -> usize {
    #[cfg(target_os = "linux")]
    {
        if let Ok(s) = std::fs::read_to_string("/proc/self/statm") {
            if let Some(pages) = s.split_whitespace().nth(1) {
                if let Ok(p) = pages.parse::<usize>() {
                    return p * 4096;
                }
            }
        }
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::ProcessStatus::{GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS};
        use windows_sys::Win32::System::Threading::GetCurrentProcess;
        let mut counters: PROCESS_MEMORY_COUNTERS = unsafe { std::mem::zeroed() };
        let size = std::mem::size_of::<PROCESS_MEMORY_COUNTERS>() as u32;
        // SAFETY: GetCurrentProcess is a pseudo-handle; `counters` is a valid,
        // correctly sized out-buffer for the size passed.
        if unsafe { GetProcessMemoryInfo(GetCurrentProcess(), &mut counters, size) } != 0 {
            return counters.WorkingSetSize;
        }
    }
    0
}

// ---------------------------------------------------------------------------
// Reporting gate
// ---------------------------------------------------------------------------

/// Hand the calling thread's freed heap pages back to the OS.
///
/// mimalloc parks a block freed by ANOTHER thread on the owning thread's page
/// until that thread next allocates from it; a thread that goes idle keeps
/// every such page resident. `native-build`'s parallel parse allocates each
/// closure AST on a rayon worker and the builder thread frees them all —
/// measured 2026-11-07 (Windows, 1598-module closure): tracked live heap
/// 67 MB vs 1.1 GB resident right after `build_import_map` returned. Call
/// this on each worker (`rayon::broadcast`) and on the freeing thread.
/// A no-op under the `System` allocator.
pub fn release_thread_heap() {
    #[cfg(feature = "alloc-mimalloc")]
    {
        // The binding lives behind libmimalloc-sys's `extended` feature, whose
        // `cty` dependency is not in the vendored registry; the symbol itself
        // is always in the static library that crate links. The `use` keeps
        // the crate (and its bundled library) on this crate's link line.
        use libmimalloc_sys as _;
        extern "C" {
            fn mi_collect(force: bool);
        }
        // SAFETY: `mi_collect` only walks the calling thread's own heap and
        // takes no pointers; it is safe to call from any thread at any time.
        unsafe {
            mi_collect(true);
        }
    }
}

#[cfg(all(test, feature = "alloc-mimalloc", any(target_os = "linux", windows)))]
mod cross_thread_free_tests {
    use super::{release_thread_heap, rss_bytes};
    use rayon::prelude::*;

    // `#[global_allocator]` is per binary and the lib test binary has no
    // driver, so install the production allocator here (cfg(test) only).
    #[global_allocator]
    static GLOBAL: super::TrackingAlloc<mimalloc::MiMalloc> = super::TrackingAlloc::new(mimalloc::MiMalloc);

    const BLOCKS: usize = 64 * 1024;
    const BLOCK: usize = 4096; // 256 MiB of small blocks, the AST shape

    /// The vendored build (`vendor/libmimalloc-sys/build.rs`) turns mimalloc's
    /// Linux default `allow_large_os_pages=2` off. With 2, the 1 GiB arena is
    /// madvised MADV_HUGEPAGE and a hello-world start pays transparent huge
    /// page faults: `simple x.smf` measured 43.6 ms CPU (P50, loaded host)
    /// against 9.9 ms with 0 on 2026-12-03. A vendor refresh that drops the
    /// define turns this red.
    #[cfg(target_os = "linux")]
    #[test]
    fn mimalloc_does_not_request_huge_pages_by_default() {
        extern "C" {
            fn mi_option_get(option: std::ffi::c_int) -> std::ffi::c_long;
        }
        const MI_OPTION_ALLOW_LARGE_OS_PAGES: std::ffi::c_int = 6;
        if std::env::var_os("MIMALLOC_ALLOW_LARGE_OS_PAGES").is_some()
            || std::env::var_os("MIMALLOC_LARGE_OS_PAGES").is_some()
        {
            return; // an explicit run-time choice overrides the default
        }
        // SAFETY: reads one integer option; no pointers.
        assert_eq!(unsafe { mi_option_get(MI_OPTION_ALLOW_LARGE_OS_PAGES) }, 0);
    }

    /// Replays the native-build shape: many small blocks allocated on pool
    /// threads and all freed on the caller. The bound is that
    /// `release_thread_heap` on every pool thread plus the caller hands at
    /// least half of the freed bytes back to the OS.
    #[test]
    fn pool_allocated_blocks_freed_on_caller_leave_rss_after_release() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        let before = rss_bytes();
        assert!(before > 0, "rss_bytes must be measurable on this platform");
        let blocks: Vec<Vec<u8>> = pool.install(|| {
            (0..BLOCKS).into_par_iter().map(|i| vec![((i & 0x7f) as u8) | 1; BLOCK]).collect()
        });
        let held = rss_bytes();
        let total = BLOCKS * BLOCK;
        assert!(held >= before + total / 2, "blocks not resident: before={before} held={held}");
        drop(blocks);
        let after_drop = rss_bytes();
        pool.broadcast(|_| release_thread_heap());
        release_thread_heap();
        let after_release = rss_bytes();
        eprintln!("rss before={before} held={held} after_drop={after_drop} after_release={after_release}");
        assert!(
            after_release + total / 2 <= held,
            "release returned too little: held={held} after_drop={after_drop} after_release={after_release}"
        );
    }
}

/// True when `SIMPLE_MEM_TRACE=1` (or `true`).
pub fn enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var("SIMPLE_MEM_TRACE")
            .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
            .unwrap_or(false)
    })
}

// ---------------------------------------------------------------------------
// captured_env_with_live_globals accounting (target #2)
// ---------------------------------------------------------------------------

/// Number of `captured_env_with_live_globals` invocations.
pub static CEWLG_CALLS: AtomicU64 = AtomicU64::new(0);
/// Total entries materialised into the fresh `base` map across all invocations.
pub static CEWLG_BASE_ENTRIES: AtomicU64 = AtomicU64::new(0);
/// Sum of net live-byte deltas across invocations (i.e. bytes NOT freed by the
/// time the function returned -- retained, not transient).
pub static CEWLG_NET_BYTES: AtomicU64 = AtomicU64::new(0);
/// Sum of gross live-byte deltas measured at peak inside the invocation.
pub static CEWLG_GROSS_BYTES: AtomicU64 = AtomicU64::new(0);

/// Record one `captured_env_with_live_globals` invocation.
pub fn record_captured_env(base_entries: usize, net_bytes: i64, gross_bytes: i64) {
    if !enabled() {
        return;
    }
    CEWLG_CALLS.fetch_add(1, Ordering::Relaxed);
    CEWLG_BASE_ENTRIES.fetch_add(base_entries as u64, Ordering::Relaxed);
    if net_bytes > 0 {
        CEWLG_NET_BYTES.fetch_add(net_bytes as u64, Ordering::Relaxed);
    }
    if gross_bytes > 0 {
        CEWLG_GROSS_BYTES.fetch_add(gross_bytes as u64, Ordering::Relaxed);
    }
}

fn mb(bytes: usize) -> f64 {
    bytes as f64 / (1024.0 * 1024.0)
}

// ---------------------------------------------------------------------------
// Phase / per-module accounting
// ---------------------------------------------------------------------------

#[derive(Default, Clone, Copy)]
struct ModuleCost {
    /// Bytes still live at scope exit that this module retained itself,
    /// excluding bytes retained by nested module loads.
    self_bytes: i64,
    /// Bytes retained by parsing this module's source into an AST.
    parse_bytes: i64,
    /// Source length in bytes.
    source_bytes: usize,
    /// Top-level AST items after cfg-stripping.
    ast_items: usize,
    /// How many times this module went through a full (non-cached) load.
    loads: u32,
    /// Entries in the module's filtered (visible-name) environment.
    env_entries: usize,
    /// Entries in the module's export map.
    export_entries: usize,
}

#[derive(Default)]
struct PhaseTotals {
    parse: i64,
    eval: i64,
    modules: u64,
    source_bytes: u64,
    ast_items: u64,
    env_entries: u64,
    export_entries: u64,
}

thread_local! {
    /// Stack of (live_bytes_at_enter, bytes_retained_by_children) for nested loads.
    static SCOPE_STACK: RefCell<Vec<(usize, i64)>> = const { RefCell::new(Vec::new()) };
    static MODULE_COSTS: RefCell<HashMap<String, ModuleCost>> = RefCell::new(HashMap::new());
    static PHASES: RefCell<PhaseTotals> = RefCell::new(PhaseTotals::default());
}

/// Push a module-load accounting scope. Paired with [`exit_module`].
pub fn enter_module() {
    if !enabled() {
        return;
    }
    SCOPE_STACK.with(|s| s.borrow_mut().push((live(), 0)));
}

/// Record the bytes retained by parsing `source` into `ast_items` top-level
/// nodes, measured as the live-bytes delta the caller observed across the parse.
pub fn record_parse(module: &str, delta: i64, source_bytes: usize, ast_items: usize) {
    if !enabled() {
        return;
    }
    MODULE_COSTS.with(|m| {
        let mut m = m.borrow_mut();
        let e = m.entry(module.to_string()).or_default();
        e.parse_bytes += delta;
        e.source_bytes = source_bytes;
        e.ast_items = ast_items;
    });
    PHASES.with(|p| {
        let mut p = p.borrow_mut();
        p.parse += delta;
        p.source_bytes += source_bytes as u64;
        p.ast_items += ast_items as u64;
    });
}

/// Record how wide a module's materialised environment and export map are.
/// These are the maps that get copied per module, so their entry counts are
/// what turns a small source file into megabytes of retained interpreter state.
pub fn record_env(module: &str, env_entries: usize, export_entries: usize) {
    if !enabled() {
        return;
    }
    MODULE_COSTS.with(|m| {
        let mut m = m.borrow_mut();
        let e = m.entry(module.to_string()).or_default();
        e.env_entries = env_entries;
        e.export_entries = export_entries;
    });
    PHASES.with(|p| {
        let mut p = p.borrow_mut();
        p.env_entries += env_entries as u64;
        p.export_entries += export_entries as u64;
    });
}

/// Pop the accounting scope opened by [`enter_module`] and attribute the
/// exclusive (self) retained bytes to `module`.
pub fn exit_module(module: &str) {
    if !enabled() {
        return;
    }
    let now = live();
    let (start, children) = match SCOPE_STACK.with(|s| s.borrow_mut().pop()) {
        Some(v) => v,
        None => return,
    };
    let total = now as i64 - start as i64;
    let self_bytes = total - children;
    // Propagate the inclusive delta to the parent scope, if any.
    SCOPE_STACK.with(|s| {
        if let Some(parent) = s.borrow_mut().last_mut() {
            parent.1 += total;
        }
    });
    MODULE_COSTS.with(|m| {
        let mut m = m.borrow_mut();
        let e = m.entry(module.to_string()).or_default();
        e.self_bytes += self_bytes;
        e.loads += 1;
    });
    let n = PHASES.with(|p| {
        let mut p = p.borrow_mut();
        p.eval += self_bytes;
        p.modules += 1;
        p.modules
    });
    // Periodic output so an OOM-aborted run still leaves a usable trace: the
    // abort never reaches a normal shutdown hook, so the report has to be
    // emitted incrementally rather than once at the end.
    if n % 100 == 0 {
        snapshot(&format!("after {n} module loads"));
    }
    if n % 500 == 0 {
        report_inner(&format!("after {n} module loads"));
    }
}

/// RAII wrapper around [`enter_module`] / [`exit_module`] so that every early
/// return out of the loader is still accounted for.
pub struct ModuleScope(Option<String>);

impl ModuleScope {
    /// Open an accounting scope for `module`. A no-op unless tracing is on.
    pub fn enter(module: &std::path::Path) -> Self {
        if !enabled() {
            return ModuleScope(None);
        }
        enter_module();
        ModuleScope(Some(module.display().to_string()))
    }
}

impl Drop for ModuleScope {
    fn drop(&mut self) {
        if let Some(name) = self.0.take() {
            exit_module(&name);
        }
    }
}

/// Print a one-line snapshot of the global counters, tagged with `label`.
pub fn snapshot(label: &str) {
    if !enabled() {
        return;
    }
    eprintln!(
        "[mem] {label} live={:.1}MB peak={:.1}MB rss={:.1}MB allocs={} total_alloc={:.1}MB",
        mb(live()),
        mb(peak()),
        mb(rss_bytes()),
        TOTAL_ALLOCS.load(Ordering::Relaxed),
        TOTAL_BYTES.load(Ordering::Relaxed) as f64 / (1024.0 * 1024.0),
    );
}

/// Print the full per-phase and per-module attribution report.
pub fn report(label: &str) {
    report_inner(label)
}

fn report_inner(label: &str) {
    if !enabled() {
        return;
    }
    snapshot(label);
    eprintln!(
        "[mem] packed arrays materialized/boxed: count={} elements={}",
        crate::value::ARRAY_MATERIALIZE_COUNT.load(Ordering::Relaxed),
        crate::value::ARRAY_MATERIALIZE_ELEMS.load(Ordering::Relaxed),
    );
    let (parse, eval, modules, src, items, envs, exports) = PHASES.with(|p| {
        let p = p.borrow();
        (
            p.parse,
            p.eval,
            p.modules,
            p.source_bytes,
            p.ast_items,
            p.env_entries,
            p.export_entries,
        )
    });
    eprintln!(
        "[mem] phases: module_loads={modules} source={:.1}MB ast_items={items} \
         parse_retained={:.1}MB eval_retained={:.1}MB parse_bytes_per_source_byte={:.1} \
         env_entries={envs} export_entries={exports}",
        src as f64 / (1024.0 * 1024.0),
        parse as f64 / (1024.0 * 1024.0),
        eval as f64 / (1024.0 * 1024.0),
        if src > 0 { parse as f64 / src as f64 } else { 0.0 },
    );

    let c = CEWLG_CALLS.load(Ordering::Relaxed);
    eprintln!(
        "[mem] captured_env_with_live_globals: calls={c} base_entries={} avg_width={:.1} \
         net_retained={:.1}MB gross={:.1}MB",
        CEWLG_BASE_ENTRIES.load(Ordering::Relaxed),
        if c > 0 {
            CEWLG_BASE_ENTRIES.load(Ordering::Relaxed) as f64 / c as f64
        } else {
            0.0
        },
        CEWLG_NET_BYTES.load(Ordering::Relaxed) as f64 / (1024.0 * 1024.0),
        CEWLG_GROSS_BYTES.load(Ordering::Relaxed) as f64 / (1024.0 * 1024.0),
    );
    crate::interpreter::report_globals_census();

    let mut rows: Vec<(String, ModuleCost)> =
        MODULE_COSTS.with(|m| m.borrow().iter().map(|(k, v)| (k.clone(), *v)).collect());
    rows.sort_by_key(|(_, c)| -(c.self_bytes + c.parse_bytes));
    eprintln!("[mem] top 30 modules by retained bytes (self + parse):");
    for (name, c) in rows.iter().take(30) {
        eprintln!(
            "[mem]   {:>9.2}MB self  {:>9.2}MB parse  src={:>7}B items={:>4} env={:>6} exp={:>6} loads={} {}",
            c.self_bytes as f64 / (1024.0 * 1024.0),
            c.parse_bytes as f64 / (1024.0 * 1024.0),
            c.source_bytes,
            c.ast_items,
            c.env_entries,
            c.export_entries,
            c.loads,
            name,
        );
    }
}

// ---------------------------------------------------------------------------
// End-of-run report
// ---------------------------------------------------------------------------

/// RAII guard that emits the full census when the driver's main work finishes.
///
/// Why this exists: before it, the only caller of [`report`] was
/// `clear_module_cache`, which the `lint` and `native-build` paths never reach.
/// Measured 2026-08-21: `SIMPLE_MEM_TRACE=1 simple lint <file>` printed **zero**
/// `[mem]` lines on the JIT path and one on the interpret path, so the census
/// was effectively dead on exactly the two paths worth profiling.
///
/// Must be constructed on the thread that runs the compile (`simple-main`, the
/// 64 MB-stack thread spawned by `main`), because `MODULE_COSTS` / `PHASES` are
/// thread-local — installing it on the process's original thread would report
/// empty tables.
///
/// A no-op unless `SIMPLE_MEM_TRACE=1`: [`report`] gates on [`enabled`] itself,
/// so the default path costs one env lookup at exit and nothing else.
pub struct ExitReport;

impl ExitReport {
    /// Install the end-of-run census reporter for the current thread.
    pub fn install() -> Self {
        ExitReport
    }
}

impl Drop for ExitReport {
    fn drop(&mut self) {
        report("process exit");
    }
}
