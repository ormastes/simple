//! Memory management extern functions
//!
//! Functions for querying and configuring memory limits for runner threads.

use super::mem_guard;
use crate::error::CompileError;
use crate::value::Value;
use std::collections::{HashMap, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};

// ============================================================================
// Hosted allocation metadata (rt_alloc / rt_free truth)
// ============================================================================

/// Size metadata for hosted `rt_alloc` allocations, keyed by pointer address.
/// Lets hosted `rt_free` reconstruct the layout and actually free, and keeps a
/// live-byte counter maintainable. Double-free stays refused: a pointer absent
/// from this map is never passed to the allocator.
static HOSTED_ALLOC_SIZES: OnceLock<Mutex<HashMap<usize, usize>>> = OnceLock::new();

/// Live bytes currently held by hosted `rt_alloc` allocations.
static HOSTED_LIVE_BYTES: AtomicUsize = AtomicUsize::new(0);

#[cfg(windows)]
#[derive(Clone, Copy)]
enum WindowsRawMappingKind {
    Anonymous,
    File,
}

#[cfg(windows)]
static WINDOWS_RAW_MAPPINGS: OnceLock<Mutex<HashMap<usize, WindowsRawMappingKind>>> = OnceLock::new();

#[cfg(windows)]
fn windows_raw_mappings() -> &'static Mutex<HashMap<usize, WindowsRawMappingKind>> {
    WINDOWS_RAW_MAPPINGS.get_or_init(|| Mutex::new(HashMap::new()))
}

fn hosted_alloc_sizes() -> &'static Mutex<HashMap<usize, usize>> {
    HOSTED_ALLOC_SIZES.get_or_init(|| Mutex::new(HashMap::new()))
}

/// Record a successful hosted allocation.
fn hosted_alloc_record(ptr: usize, size: usize) {
    let mut map = hosted_alloc_sizes().lock().unwrap_or_else(|e| e.into_inner());
    map.insert(ptr, size);
    HOSTED_LIVE_BYTES.fetch_add(size, Ordering::Relaxed);
}

/// Take (remove) the recorded size for a hosted allocation.
/// Returns `None` for unknown pointers (double free / foreign pointer) —
/// callers must refuse to free in that case.
fn hosted_free_take(ptr: usize) -> Option<usize> {
    let mut map = hosted_alloc_sizes().lock().unwrap_or_else(|e| e.into_inner());
    let size = map.remove(&ptr)?;
    HOSTED_LIVE_BYTES.fetch_sub(size, Ordering::Relaxed);
    Some(size)
}

/// Current hosted rt_alloc live bytes (counter-based, exact).
pub fn hosted_live_alloc_bytes() -> usize {
    HOSTED_LIVE_BYTES.load(Ordering::Relaxed)
}

// ============================================================================
// HARDEN mode (SIMPLE_MEM_HARDEN=1): quarantine + poison-on-free
// ============================================================================
//
// Zig-GPA-style debug allocator for the hosted rt_alloc/rt_free path (plan
// M2 §3). Off by default — `harden_enabled()` is a cached `OnceLock<bool>`
// read, mirroring `simple_runtime::value::heap`'s `ATTR_ENABLED` pattern, so
// the off path costs one bool check before the existing free.
//
// On free: poison the block (0xDE bytes, distinct from GC white/gray/black
// flag bits) and defer the real `dealloc` through a bounded FIFO ring
// (capacity by BOTH slot count and byte budget) instead of freeing
// immediately, so a read-after-free from a stale pointer reads poison
// instead of silently working — and `rt_mem_harden_check()` can detect a
// *write*-after-free by finding a quarantined block whose bytes no longer
// match the poison pattern.

const HARDEN_POISON_BYTE: u8 = 0xDE;
/// Ring capacity by slot count (plan: "e.g. 256 slots").
const QUARANTINE_MAX_SLOTS: usize = 256;
/// Ring capacity by bytes (plan: "1MB cap") — bounds one huge free from
/// starving the ring, independent of the slot-count cap.
const QUARANTINE_MAX_BYTES: usize = 1024 * 1024;

static HARDEN_ENABLED: OnceLock<bool> = OnceLock::new();

/// Cached `SIMPLE_MEM_HARDEN=1` gate — read once, never per-alloc.
fn harden_enabled() -> bool {
    *HARDEN_ENABLED.get_or_init(|| std::env::var("SIMPLE_MEM_HARDEN").map(|v| v == "1").unwrap_or(false))
}

/// Programmatic enable, for tests only (the M3 `--mem-infra=harden` CLI path
/// is a separate milestone). Mirrors
/// `simple_runtime::value::heap::mem_attr_enable`'s `OnceLock::set` shape —
/// must run before the first `rt_free` call to win the race, later calls are
/// no-ops.
#[cfg(test)]
fn mem_harden_enable() {
    let _ = HARDEN_ENABLED.set(true);
}

struct QuarantineEntry {
    ptr: usize,
    size: usize,
}

/// Freed-address history for blocks evicted from the quarantine ring (todo
/// 698), mirroring `RT_MEM_FREED_HISTORY_SLOTS` in runtime_memory.c. Only
/// written on eviction and only read on an untracked-pointer miss, so the
/// HARDEN hot path is unchanged and the disabled path never touches it.
/// Addresses only — no memory is retained.
const FREED_HISTORY_SLOTS: usize = 4096;

struct FreedHistoryEntry {
    ptr: usize,
    size: usize,
    /// Value of `QuarantineState::frees` when the block was first freed.
    seq: usize,
}

#[derive(Default)]
struct QuarantineState {
    ring: VecDeque<QuarantineEntry>,
    bytes: usize,
    /// Total quarantined frees so far (the C ring's write index).
    frees: usize,
    /// `seq` of each ring entry, parallel to `ring`.
    ring_seq: VecDeque<usize>,
    history: VecDeque<FreedHistoryEntry>,
}

static QUARANTINE: OnceLock<Mutex<QuarantineState>> = OnceLock::new();

fn quarantine() -> &'static Mutex<QuarantineState> {
    QUARANTINE.get_or_init(|| Mutex::new(QuarantineState::default()))
}

/// True if `ptr` currently sits in the quarantine ring (freed, not yet
/// really deallocated).
#[cfg(test)]
fn quarantine_contains(ptr: usize) -> bool {
    harden_double_free_diagnostic(ptr).is_some()
}

/// Exit status of a HARDEN double free. Same value as the C quarantine's
/// `RT_MEM_HARDEN_DOUBLE_FREE_EXIT` in `src/runtime/runtime_memory.c`, and
/// distinct from glibc's own double-free abort (SIGABRT, 134).
#[cfg_attr(test, allow(dead_code))]
const HARDEN_DOUBLE_FREE_EXIT: i32 = 86;

/// `Some(diagnostic)` when `ptr` is a block still in the quarantine ring,
/// i.e. freeing it again is a double free (todo 704: a silent refusal here
/// hid real double frees under HARDEN). Alloc/free sites are not tracked.
fn harden_double_free_diagnostic(ptr: usize) -> Option<String> {
    let q = quarantine().lock().unwrap_or_else(|e| e.into_inner());
    let len = q.ring.len();
    let (idx, entry) = q.ring.iter().enumerate().rev().find(|(_, e)| e.ptr == ptr)?;
    Some(format!(
        "SIMPLE_MEM_HARDEN: double free of block {:#x} (size {} bytes); \
         first freed {} free(s) ago and still quarantined (alloc/free sites not tracked)",
        ptr,
        entry.size,
        len - idx
    ))
}

/// `Some(diagnostic)` when `ptr` is not in the ring but its address was
/// evicted from it earlier, i.e. this free is a double free of a block that
/// already left the quarantine ring (todo 698). Same wording as
/// runtime_memory.c. If the address was handed back out by `rt_alloc` it is
/// live again and never reaches here (reuse is inherent to raw pointers).
fn harden_evicted_double_free_diagnostic(ptr: usize) -> Option<String> {
    let q = quarantine().lock().unwrap_or_else(|e| e.into_inner());
    // Newest-first: the most recent eviction of this address is the one the
    // second free refers to.
    let entry = q.history.iter().rev().find(|e| e.ptr == ptr)?;
    Some(format!(
        "SIMPLE_MEM_HARDEN: double free of block {:#x} (size {} bytes) in rt_free; \
         first freed {} free(s) ago and already left the quarantine ring \
         (alloc/free sites not tracked)",
        ptr,
        entry.size,
        q.frees - entry.seq
    ))
}

/// Poison `size` bytes at `ptr` and push onto the quarantine ring, evicting
/// (and genuinely deallocating, `Layout::from_size_align(size, 8)` — the
/// same alignment `rt_alloc` always uses) the oldest entries once either cap
/// is exceeded. `ptr`/`size` must be a just-removed `hosted_alloc_sizes`
/// entry (i.e. `rt_alloc` produced it and it has not already been freed).
fn harden_quarantine_free(ptr: usize, size: usize) {
    unsafe {
        std::ptr::write_bytes(ptr as *mut u8, HARDEN_POISON_BYTE, size);
    }
    let mut q = quarantine().lock().unwrap_or_else(|e| e.into_inner());
    q.ring.push_back(QuarantineEntry { ptr, size });
    let seq = q.frees;
    q.ring_seq.push_back(seq);
    q.frees += 1;
    q.bytes += size;
    while q.ring.len() > QUARANTINE_MAX_SLOTS || q.bytes > QUARANTINE_MAX_BYTES {
        let Some(evicted) = q.ring.pop_front() else { break };
        let seq = q.ring_seq.pop_front().unwrap_or(0);
        q.bytes -= evicted.size;
        if q.history.len() == FREED_HISTORY_SLOTS {
            q.history.pop_front();
        }
        q.history.push_back(FreedHistoryEntry {
            ptr: evicted.ptr,
            size: evicted.size,
            seq,
        });
        if let Ok(layout) = std::alloc::Layout::from_size_align(evicted.size, 8) {
            unsafe {
                std::alloc::dealloc(evicted.ptr as *mut u8, layout);
            }
        }
    }
}

/// Write-after-free detector: scan every quarantined block for bytes that no
/// longer match the poison pattern. Returns the count of tampered blocks (0
/// = clean). Always 0 when harden is off.
///
/// Callable from Simple as: `rt_mem_harden_check() -> i64`
pub fn rt_mem_harden_check(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_mem_harden_check requires 0 arguments"));
    }
    if !harden_enabled() {
        return Ok(Value::Int(0));
    }
    let q = quarantine().lock().unwrap_or_else(|e| e.into_inner());
    let mut tampered = 0i64;
    for entry in q.ring.iter() {
        let bytes = unsafe { std::slice::from_raw_parts(entry.ptr as *const u8, entry.size) };
        if bytes.iter().any(|&b| b != HARDEN_POISON_BYTE) {
            tampered += 1;
        }
    }
    Ok(Value::Int(tampered))
}

// ============================================================================
// GUARD mode (SIMPLE_MEM_GUARD_RATE=N): sampled guard-paged slots
// ============================================================================
//
// Thin extern surface over `mem_guard` — the mmap/mprotect mechanics live
// there (plan M2 §1-2); this module only owns the rt_alloc/rt_free hook
// points and the stats extern.

/// Sampled-allocation count so far (extern `rt_mem_guard_stats`). 0 whenever
/// `SIMPLE_MEM_GUARD_RATE` is unset — the zero-overhead-off default.
///
/// Callable from Simple as: `rt_mem_guard_stats() -> i64`
pub fn rt_mem_guard_stats(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_mem_guard_stats requires 0 arguments"));
    }
    Ok(Value::Int(mem_guard::guard_sampled_count()))
}

// ============================================================================
// Memory-profiling capability surface
// ============================================================================

/// ABI version of the hosted memory-profiling surface.
pub const MEM_PROFILE_ABI_VERSION: i64 = 1;
/// bit0: exact heap-registry HEADER byte counters (rt_heap_live_bytes etc.).
pub const MEM_PROFILE_FEATURE_HEADER_BYTES: i64 = 1 << 0;
/// bit1: hosted rt_alloc size metadata (rt_free really frees, live bytes tracked).
pub const MEM_PROFILE_FEATURE_HOSTED_ALLOC_METADATA: i64 = 1 << 1;
/// bit2: memory_usage() reports real process RSS (not a stub).
pub const MEM_PROFILE_FEATURE_REAL_MEMORY_USAGE: i64 = 1 << 2;
/// bit3: per-owner allocation attribution (SIMPLE_MEM_ATTR=1, plan M1).
pub const MEM_PROFILE_FEATURE_OWNER_ATTRIBUTION: i64 = 1 << 3;

/// Memory-profiling ABI version.
///
/// Callable from Simple as: `rt_mem_profile_abi_version() -> i64`
pub fn rt_mem_profile_abi_version(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_mem_profile_abi_version requires 0 arguments"));
    }
    Ok(Value::Int(MEM_PROFILE_ABI_VERSION))
}

/// Memory-profiling feature bitmask.
///
/// Callable from Simple as: `rt_mem_profile_features() -> i64`
/// bit0 = header-bytes, bit1 = hosted-alloc-metadata, bit2 = real-memory-usage.
pub fn rt_mem_profile_features(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_mem_profile_features requires 0 arguments"));
    }
    let mut features = MEM_PROFILE_FEATURE_HEADER_BYTES | MEM_PROFILE_FEATURE_HOSTED_ALLOC_METADATA;
    if process_rss_bytes().is_some() {
        features |= MEM_PROFILE_FEATURE_REAL_MEMORY_USAGE;
    }
    if simple_runtime::value::heap::rt_mem_attr_enabled() != 0 {
        features |= MEM_PROFILE_FEATURE_OWNER_ATTRIBUTION;
    }
    Ok(Value::Int(features))
}

/// Whether per-owner allocation attribution is on (SIMPLE_MEM_ATTR=1).
///
/// Callable from Simple as: `rt_mem_attr_enabled() -> i64`
pub fn rt_mem_attr_enabled(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_mem_attr_enabled requires 0 arguments"));
    }
    Ok(Value::Int(simple_runtime::value::heap::rt_mem_attr_enabled()))
}

/// Set the attribution owner label for subsequent allocations on this thread.
/// No-op when attribution is off.
///
/// Callable from Simple as: `rt_mem_attr_set_owner(name: text)`
pub fn rt_mem_attr_set_owner(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_mem_attr_set_owner requires 1 argument (name)",
        ));
    }
    let Value::Str(name) = &args[0] else {
        return Err(CompileError::runtime("rt_mem_attr_set_owner requires a text name"));
    };
    simple_runtime::value::heap::set_current_owner(name.as_ref());
    Ok(Value::Nil)
}

/// Top-n per-owner report as "name\tlive\tpeak\tallocs" rows.
///
/// Callable from Simple as: `rt_mem_attr_report(n: i64) -> text`
pub fn rt_mem_attr_report(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_mem_attr_report requires 1 argument (n)"));
    }
    let Value::Int(n) = args[0] else {
        return Err(CompileError::runtime("rt_mem_attr_report requires an i64 n"));
    };
    let n = n.max(0) as usize;
    Ok(Value::Str(simple_runtime::value::heap::owner_report(n).into()))
}

/// Print the top-n per-owner report directly to stdout.
///
/// Mirrors the native runtime symbol of the same name (heap.rs) so the seed's
/// tree-walk interpreter has parity with natively compiled code.
///
/// Callable from Simple as: `rt_mem_attr_report_print(n: i64)`
pub fn rt_mem_attr_report_print(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_mem_attr_report_print requires 1 argument (n)",
        ));
    }
    let n = args[0].as_int()?.max(0) as usize;
    println!("{}", simple_runtime::value::heap::owner_report(n));
    Ok(Value::Nil)
}

/// Get current memory usage in bytes
///
/// Callable from Simple as: `memory_usage()`
///
/// # Returns
/// * Real process RSS on Linux (/proc/self/statm); elsewhere a counter-based
///   value (heap-registry header bytes + hosted rt_alloc live bytes). Never a
///   hardcoded 0.
pub fn memory_usage(_args: &[Value]) -> Result<Value, CompileError> {
    let usage = get_current_memory_usage();
    Ok(Value::Int(usage as i64))
}

/// Return the hosted runtime's live heap-registry entry count.
pub fn rt_heap_registry_count(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_heap_registry_count requires 0 arguments"));
    }
    Ok(Value::Int(simple_runtime::value::heap::rt_heap_registry_count()))
}

/// Return live heap-object header bytes.
///
/// Callable from Simple as: `rt_heap_live_bytes() -> i64`
pub fn rt_heap_live_bytes(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_heap_live_bytes requires 0 arguments"));
    }
    Ok(Value::Int(simple_runtime::value::heap::rt_heap_live_bytes()))
}

/// Return the process-monotonic count of registered heap allocations.
///
/// Diagnostic only. Paired with `rt_heap_free_count`, this is the cheapest way
/// to see whether a transient scope actually reclaimed anything: a region that
/// allocates but never frees leaves `alloc - free` climbing monotonically.
///
/// Callable from Simple as: `rt_heap_alloc_count() -> i64`
pub fn rt_heap_alloc_count(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_heap_alloc_count requires 0 arguments"));
    }
    Ok(Value::Int(simple_runtime::value::heap::rt_heap_alloc_count()))
}

/// Return the process-monotonic count of unregistered (freed) heap allocations.
///
/// Callable from Simple as: `rt_heap_free_count() -> i64`
pub fn rt_heap_free_count(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_heap_free_count requires 0 arguments"));
    }
    Ok(Value::Int(simple_runtime::value::heap::rt_heap_free_count()))
}

/// Return the peak of `rt_heap_live_bytes` for this process.
///
/// Callable from Simple as: `rt_heap_peak_bytes() -> i64`
pub fn rt_heap_peak_bytes(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_heap_peak_bytes requires 0 arguments"));
    }
    Ok(Value::Int(simple_runtime::value::heap::rt_heap_peak_bytes()))
}

/// Return live container backing-buffer bytes.
///
/// Callable from Simple as: `rt_heap_aux_live_bytes() -> i64`
pub fn rt_heap_aux_live_bytes(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_heap_aux_live_bytes requires 0 arguments"));
    }
    Ok(Value::Int(simple_runtime::value::heap::rt_heap_aux_live_bytes()))
}

/// Return live array element-buffer capacity bytes.
///
/// Callable from Simple as: `rt_heap_array_capacity_bytes() -> i64`
pub fn rt_heap_array_capacity_bytes(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(
            "rt_heap_array_capacity_bytes requires 0 arguments",
        ));
    }
    Ok(Value::Int(simple_runtime::value::heap::rt_heap_array_capacity_bytes()))
}

/// Live header bytes for one `HeapObjectType` tag (0 for out-of-range kinds).
///
/// Callable from Simple as: `rt_heap_live_bytes_by_kind(kind: i64) -> i64`
pub fn rt_heap_live_bytes_by_kind(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_heap_live_bytes_by_kind requires 1 argument (kind)",
        ));
    }
    let Value::Int(kind) = args[0] else {
        return Err(CompileError::runtime("rt_heap_live_bytes_by_kind requires an i64 kind"));
    };
    Ok(Value::Int(simple_runtime::value::heap::rt_heap_live_bytes_by_kind(
        kind,
    )))
}

/// Live object count for one `HeapObjectType` tag (0 for out-of-range kinds).
///
/// Callable from Simple as: `rt_heap_live_count_by_kind(kind: i64) -> i64`
pub fn rt_heap_live_count_by_kind(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_heap_live_count_by_kind requires 1 argument (kind)",
        ));
    }
    let Value::Int(kind) = args[0] else {
        return Err(CompileError::runtime("rt_heap_live_count_by_kind requires an i64 kind"));
    };
    Ok(Value::Int(simple_runtime::value::heap::rt_heap_live_count_by_kind(
        kind,
    )))
}

/// Dispatch a hosted-runtime transient parser-array scope operation.
pub fn rt_transient_array_scope_begin(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(
            "rt_transient_array_scope_begin requires 0 arguments",
        ));
    }
    Ok(Value::Bool(simple_runtime::value::rt_transient_array_scope_begin()))
}

pub fn rt_transient_array_scope_pause(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(
            "rt_transient_array_scope_pause requires 0 arguments",
        ));
    }
    Ok(Value::Bool(simple_runtime::value::rt_transient_array_scope_pause()))
}

pub fn rt_transient_heap_promote(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_transient_heap_promote requires 1 argument (value)",
        ));
    }
    let value = &args[0];
    let promoted = match value {
        // Raw runtime handles cross the interpreter boundary as integer carriers.
        Value::Int(raw) => {
            simple_runtime::value::rt_transient_heap_promote(simple_runtime::value::RuntimeValue::from_raw(*raw as u64))
        }
        Value::UInt { value, .. } => {
            simple_runtime::value::rt_transient_heap_promote(simple_runtime::value::RuntimeValue::from_raw(*value))
        }
        // A nil optional owns no transient heap state: promotion is a no-op
        // success, exactly as in the C and Rust runtimes
        // (value/collections.rs rt_transient_heap_promote). Returning false
        // here made every seed retained parse of a file without an
        // @representation block panic "transient retained parser ownership
        // failed (declaration=false)".
        Value::Nil => true,
        // Interpreter composites are Arc/owned Rust values, not allocations in
        // the runtime transient scope, so they are already retained. The
        // protocol still matches the C and Rust runtimes: promotion succeeds
        // only inside a paused scope, so a caller that promotes outside one
        // fails here exactly as it would natively.
        _ => simple_runtime::value::transient_heap_scope_paused(),
    };
    Ok(Value::Bool(promoted))
}

/// `rt_enum_box_free(value) -> i64`: free a caller-owned enum box, never its
/// payload. A raw runtime handle (integer carrier) goes to the runtime; an
/// interpreter enum value is owned by the interpreter, so nothing is freed (0).
pub fn rt_enum_box_free(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_enum_box_free requires 1 argument (value)"));
    }
    let freed = match &args[0] {
        Value::Int(raw) => {
            simple_runtime::value::rt_enum_box_free(simple_runtime::value::RuntimeValue::from_raw(*raw as u64))
        }
        Value::UInt { value, .. } => {
            simple_runtime::value::rt_enum_box_free(simple_runtime::value::RuntimeValue::from_raw(*value))
        }
        _ => 0,
    };
    Ok(Value::Int(freed))
}

pub fn rt_transient_heap_promote_share_begin(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(
            "rt_transient_heap_promote_share_begin requires 0 arguments",
        ));
    }
    Ok(Value::Bool(
        simple_runtime::value::rt_transient_heap_promote_share_begin(),
    ))
}

pub fn rt_transient_heap_promote_share_end(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(
            "rt_transient_heap_promote_share_end requires 0 arguments",
        ));
    }
    Ok(Value::Bool(simple_runtime::value::rt_transient_heap_promote_share_end()))
}

fn require_no_args(name: &str, args: &[Value]) -> Result<(), CompileError> {
    if args.is_empty() {
        Ok(())
    } else {
        Err(CompileError::runtime(format!("{} requires 0 arguments", name)))
    }
}

/// Build session heap (BSM T1, runtime value/collections.rs).
pub fn rt_session_heap_begin(args: &[Value]) -> Result<Value, CompileError> {
    require_no_args("rt_session_heap_begin", args)?;
    Ok(Value::Int(simple_runtime::value::rt_session_heap_begin() as i64))
}

pub fn rt_session_heap_end(args: &[Value]) -> Result<Value, CompileError> {
    let session = match args {
        [Value::Int(id)] => u32::try_from(*id).ok(),
        [Value::UInt { value, .. }] => u32::try_from(*value).ok(),
        _ => {
            return Err(CompileError::runtime(
                "rt_session_heap_end requires 1 argument (session id)",
            ))
        }
    };
    Ok(Value::Bool(
        session.is_some_and(|id| simple_runtime::value::rt_session_heap_end(id)),
    ))
}

pub fn rt_session_alloc_begin(args: &[Value]) -> Result<Value, CompileError> {
    require_no_args("rt_session_alloc_begin", args)?;
    Ok(Value::Bool(simple_runtime::value::rt_session_alloc_begin()))
}

pub fn rt_session_alloc_end(args: &[Value]) -> Result<Value, CompileError> {
    require_no_args("rt_session_alloc_end", args)?;
    Ok(Value::Bool(simple_runtime::value::rt_session_alloc_end()))
}

pub fn rt_session_heap_id(args: &[Value]) -> Result<Value, CompileError> {
    require_no_args("rt_session_heap_id", args)?;
    Ok(Value::Int(simple_runtime::value::rt_session_heap_id() as i64))
}

/// Same carrier rules as `rt_transient_heap_promote`: raw handles adopt in the
/// runtime; nil is a no-op success; interpreter composites own no runtime
/// transient state, so they succeed exactly when adoption is possible at all.
pub fn rt_transient_heap_adopt(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_transient_heap_adopt requires 1 argument (value)",
        ));
    }
    let adopted = match &args[0] {
        Value::Int(raw) => {
            simple_runtime::value::rt_transient_heap_adopt(simple_runtime::value::RuntimeValue::from_raw(*raw as u64))
        }
        Value::UInt { value, .. } => {
            simple_runtime::value::rt_transient_heap_adopt(simple_runtime::value::RuntimeValue::from_raw(*value))
        }
        Value::Nil => true,
        _ => simple_runtime::value::rt_session_heap_id() != 0 && simple_runtime::value::transient_heap_scope_paused(),
    };
    Ok(Value::Bool(adopted))
}

/// Observe this thread's transient parser-array scope without mutating it:
/// 0 = no scope, 1 = active, 2 = paused (the Rust runtime's own state).
pub fn rt_transient_array_scope_state_v1(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(
            "rt_transient_array_scope_state_v1 requires 0 arguments",
        ));
    }
    Ok(Value::Int(simple_runtime::value::rt_transient_array_scope_state_v1()))
}

pub fn rt_transient_array_scope_identity_v1(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(
            "rt_transient_array_scope_identity_v1 requires 0 arguments",
        ));
    }
    Ok(Value::Int(simple_runtime::value::rt_transient_array_scope_identity_v1()))
}

pub fn rt_allocation_owner_identity_v1(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(
            "rt_allocation_owner_identity_v1 requires 0 arguments",
        ));
    }
    Ok(Value::Int(simple_runtime::value::rt_allocation_owner_identity_v1()))
}

pub fn rt_transient_array_scope_end(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(
            "rt_transient_array_scope_end requires 0 arguments",
        ));
    }
    Ok(Value::Bool(simple_runtime::value::rt_transient_array_scope_end()))
}

/// Get memory limit in bytes (0 if unlimited)
///
/// Callable from Simple as: `memory_limit()`
///
/// # Returns
/// * Memory limit in bytes as an integer (0 = unlimited)
pub fn memory_limit(_args: &[Value]) -> Result<Value, CompileError> {
    let limit = get_current_memory_limit();
    Ok(Value::Int(limit as i64))
}

/// Get memory usage as percentage of limit (0-100)
///
/// Callable from Simple as: `memory_usage_percent()`
///
/// # Returns
/// * Memory usage as percentage (0.0 if unlimited)
pub fn memory_usage_percent(_args: &[Value]) -> Result<Value, CompileError> {
    let limit = get_current_memory_limit();
    if limit == 0 {
        return Ok(Value::Float(0.0));
    }
    let usage = get_current_memory_usage();
    let percent = (usage as f64 / limit as f64) * 100.0;
    Ok(Value::Float(percent))
}

/// Check if memory is limited
///
/// Callable from Simple as: `is_memory_limited()`
///
/// # Returns
/// * Bool indicating whether memory limit is enabled
pub fn is_memory_limited(_args: &[Value]) -> Result<Value, CompileError> {
    let limit = get_current_memory_limit();
    Ok(Value::Bool(limit > 0))
}

/// Get default memory limit constant (1 GB)
///
/// Callable from Simple as: `default_memory_limit()`
///
/// # Returns
/// * Default memory limit in bytes (1 GB)
pub fn default_memory_limit(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(simple_common::gc::DEFAULT_MEMORY_LIMIT as i64))
}

/// Format bytes as human-readable string
///
/// Callable from Simple as: `format_bytes(bytes)`
///
/// # Arguments
/// * `args` - [bytes: Int]
///
/// # Returns
/// * Formatted string (e.g., "1.5 GB", "256 MB", "1024 KB")
pub fn format_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let bytes = args
        .first()
        .ok_or_else(|| CompileError::runtime("format_bytes requires 1 argument (bytes)"))?
        .as_int()? as usize;

    let formatted = if bytes >= 1024 * 1024 * 1024 {
        format!("{:.2} GB", bytes as f64 / (1024.0 * 1024.0 * 1024.0))
    } else if bytes >= 1024 * 1024 {
        format!("{:.2} MB", bytes as f64 / (1024.0 * 1024.0))
    } else if bytes >= 1024 {
        format!("{:.2} KB", bytes as f64 / 1024.0)
    } else {
        format!("{} bytes", bytes)
    };

    Ok(Value::text(formatted))
}

/// Parse a memory size string (e.g., "100M", "2G")
///
/// Callable from Simple as: `parse_memory_size(size_str)`
///
/// # Arguments
/// * `args` - [size_str: String]
///
/// # Returns
/// * Size in bytes as Int, or -1 if invalid
pub fn parse_memory_size(args: &[Value]) -> Result<Value, CompileError> {
    let size_str = args
        .first()
        .ok_or_else(|| CompileError::runtime("parse_memory_size requires 1 argument (size_str)"))?;

    let s = match size_str {
        Value::Str(s) => s.clone(),
        _ => return Err(CompileError::runtime("parse_memory_size: argument must be a string")),
    };

    let result = parse_size_string(&s).unwrap_or(usize::MAX);
    if result == usize::MAX {
        Ok(Value::Int(-1))
    } else {
        Ok(Value::Int(result as i64))
    }
}

/// Convert raw IEEE-754 bits to f32.
pub fn f32_from_bits(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("f32_from_bits requires 1 argument (bits)"));
    }

    let bits = args[0].as_int()? as u32;
    Ok(Value::Float(f32::from_bits(bits) as f64))
}

pub fn spl_i64_is_zero(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("spl_i64_is_zero requires 1 argument (value)"));
    }
    let value = args[0].as_int()?;
    Ok(Value::Int(if value == 0 { 1 } else { 0 }))
}

// Internal helper functions

/// Real process resident-set size on Linux, from /proc/self/statm
/// (field 1 = resident pages) * page size. `None` off-Linux or on parse failure.
#[cfg(target_os = "linux")]
fn process_rss_bytes() -> Option<usize> {
    let statm = std::fs::read_to_string("/proc/self/statm").ok()?;
    let rss_pages: usize = statm.split_whitespace().nth(1)?.parse().ok()?;
    let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    if page_size <= 0 {
        return None;
    }
    Some(rss_pages * page_size as usize)
}

#[cfg(not(target_os = "linux"))]
fn process_rss_bytes() -> Option<usize> {
    None
}

fn get_current_memory_usage() -> usize {
    // Prefer OS truth (real RSS). Fall back to exact counters we do maintain:
    // heap-registry header bytes + hosted rt_alloc live bytes.
    process_rss_bytes().unwrap_or_else(|| {
        let heap_header_bytes = simple_runtime::value::heap::rt_heap_live_bytes().max(0) as usize;
        heap_header_bytes + hosted_live_alloc_bytes()
    })
}

fn get_current_memory_limit() -> usize {
    // Return the default memory limit
    // In a full implementation, this would query the thread-local allocator
    simple_common::gc::DEFAULT_MEMORY_LIMIT
}

fn parse_size_string(s: &str) -> Option<usize> {
    let s = s.trim().to_uppercase();

    if let Some(num) = s.strip_suffix("GB") {
        num.trim().parse::<usize>().ok().map(|n| n * 1024 * 1024 * 1024)
    } else if let Some(num) = s.strip_suffix('G') {
        num.trim().parse::<usize>().ok().map(|n| n * 1024 * 1024 * 1024)
    } else if let Some(num) = s.strip_suffix("MB") {
        num.trim().parse::<usize>().ok().map(|n| n * 1024 * 1024)
    } else if let Some(num) = s.strip_suffix('M') {
        num.trim().parse::<usize>().ok().map(|n| n * 1024 * 1024)
    } else if let Some(num) = s.strip_suffix("KB") {
        num.trim().parse::<usize>().ok().map(|n| n * 1024)
    } else if let Some(num) = s.strip_suffix('K') {
        num.trim().parse::<usize>().ok().map(|n| n * 1024)
    } else {
        s.parse::<usize>().ok()
    }
}

// ============================================================================
// System Allocator Functions
// ============================================================================

/// Allocate memory with specified size and alignment
///
/// Callable from Simple as: `sys_malloc(size, align)`
///
/// # Arguments
/// * `args` - [size: usize, align: usize]
///
/// # Returns
/// * Byte array representing allocated memory pointer
pub fn sys_malloc(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime("sys_malloc requires 2 arguments (size, align)"));
    }

    let size = args[0].as_int()? as usize;
    let align = args[1].as_int()? as usize;

    // Allocate memory using Rust's allocator
    let layout = std::alloc::Layout::from_size_align(size, align)
        .map_err(|_| CompileError::runtime("sys_malloc: invalid size or alignment"))?;

    unsafe {
        let ptr = std::alloc::alloc(layout);
        if ptr.is_null() {
            return Err(CompileError::runtime("sys_malloc: allocation failed"));
        }

        // Return pointer as a single-element byte array containing the pointer address
        // We use a trick: encode the pointer as an Int value
        Ok(Value::Int(ptr as i64))
    }
}

/// Free memory allocated by sys_malloc
///
/// Callable from Simple as: `sys_free(ptr, size, align)`
///
/// # Arguments
/// * `args` - [ptr: [u8], size: usize, align: usize]
pub fn sys_free(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "sys_free requires 3 arguments (ptr, size, align)",
        ));
    }

    let ptr_val = args[0].as_int()?;
    let size = args[1].as_int()? as usize;
    let align = args[2].as_int()? as usize;

    if ptr_val == 0 {
        // Null pointer - nothing to free
        return Ok(Value::Nil);
    }

    // Deallocate memory
    let layout = std::alloc::Layout::from_size_align(size, align)
        .map_err(|_| CompileError::runtime("sys_free: invalid size or alignment"))?;

    unsafe {
        let ptr = ptr_val as *mut u8;
        std::alloc::dealloc(ptr, layout);
    }

    Ok(Value::Nil)
}

// ============================================================================
// Raw Memory Operations (for LLVM-lib SFFI backend)
// ============================================================================

/// Allocate zeroed memory with alignment 8.
///
/// Callable from Simple as: `rt_alloc(size: i64) -> i64`
/// Returns pointer as i64, 0 on failure.
pub fn rt_alloc(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_alloc requires 1 argument (size)"));
    }
    let size = args[0].as_int()? as usize;
    if size == 0 {
        return Ok(Value::Int(0));
    }
    // GUARD mode: 1-in-N sampled allocations land on their own guard-paged
    // mmap slot instead of the normal allocator. Falls through to the
    // normal path on mmap/mprotect failure rather than failing the alloc.
    if mem_guard::mem_guard_should_sample(size) {
        let owner = simple_runtime::value::heap::current_owner_id();
        if let Some(ptr) = mem_guard::guard_alloc_sampled(size, owner) {
            return Ok(Value::Int(ptr as i64));
        }
    }
    let layout =
        std::alloc::Layout::from_size_align(size, 8).map_err(|_| CompileError::runtime("rt_alloc: invalid size"))?;
    unsafe {
        let ptr = std::alloc::alloc_zeroed(layout);
        if ptr.is_null() {
            return Ok(Value::Int(0));
        }
        hosted_alloc_record(ptr as usize, size);
        Ok(Value::Int(ptr as usize as i64))
    }
}

/// Free memory allocated by rt_alloc. No-op for null pointers.
///
/// Callable from Simple as: `rt_free(ptr: i64)`
///
/// The allocation size is looked up from the hosted metadata map, so the
/// memory is genuinely deallocated. Unknown pointers (double free or a
/// pointer rt_alloc never produced) are refused: nothing is freed.
pub fn rt_free(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_free requires 1 argument (ptr)"));
    }
    let ptr_val = args[0].as_int()?;
    if ptr_val == 0 {
        return Ok(Value::Nil);
    }
    let ptr = ptr_val as usize;
    // GUARD mode: sampled pointers never went through hosted_alloc_sizes —
    // mprotect(PROT_NONE) the slot (UAF trap) instead of deallocating.
    // A double free here is refused by guard_free_sampled itself.
    if mem_guard::guard_is_slot(ptr) {
        mem_guard::guard_free_sampled(ptr);
        return Ok(Value::Nil);
    }
    let Some(size) = hosted_free_take(ptr) else {
        // HARDEN: a second free of a still-quarantined block is a double
        // free and must fail loudly (mirrors runtime_memory.c).
        // A block that already left the ring is found in the evicted-address
        // history instead (todo 698).
        let diagnostic = harden_enabled()
            .then(|| harden_double_free_diagnostic(ptr).or_else(|| harden_evicted_double_free_diagnostic(ptr)))
            .flatten();
        if let Some(diagnostic) = diagnostic {
            #[cfg(test)]
            return Err(CompileError::runtime(diagnostic));
            #[cfg(not(test))]
            {
                eprintln!("{diagnostic}");
                std::process::exit(HARDEN_DOUBLE_FREE_EXIT);
            }
        }
        // Otherwise: a foreign pointer (never an rt_alloc block, or HARDEN
        // off) — refuse (do not touch the allocator).
        return Ok(Value::Nil);
    };
    // HARDEN mode: poison + defer the real free through the quarantine ring
    // instead of deallocating now.
    if harden_enabled() {
        harden_quarantine_free(ptr, size);
        return Ok(Value::Nil);
    }
    // Layout mirrors rt_alloc (align 8); size came from the metadata map.
    let layout = std::alloc::Layout::from_size_align(size, 8)
        .map_err(|_| CompileError::runtime("rt_free: corrupt allocation metadata"))?;
    unsafe {
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
    Ok(Value::Nil)
}

/// Write i64 value at addr+offset.
///
/// Callable from Simple as: `rt_ptr_write_i64(addr: i64, offset: i64, value: i64)`
pub fn rt_ptr_write_i64(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_ptr_write_i64 requires 3 arguments (addr, offset, value)",
        ));
    }
    let addr = args[0].as_int()?;
    let offset = args[1].as_int()?;
    if addr <= 0 || offset < 0 {
        return Err(CompileError::runtime(
            "rt_ptr_write_i64 requires a nonnull address and nonnegative offset",
        ));
    }
    let value = args[2].as_int()?;
    unsafe {
        let ptr = (addr as usize as *mut u8).offset(offset as isize) as *mut i64;
        ptr.write(value);
    }
    Ok(Value::Nil)
}

/// Read i64 value from addr+offset.
///
/// Callable from Simple as: `rt_ptr_read_i64(addr: i64, offset: i64) -> i64`
pub fn rt_ptr_read_i64(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_ptr_read_i64 requires 2 arguments (addr, offset)",
        ));
    }
    let addr = args[0].as_int()?;
    let offset = args[1].as_int()?;
    if addr <= 0 || offset < 0 {
        return Err(CompileError::runtime(
            "rt_ptr_read_i64 requires a nonnull address and nonnegative offset",
        ));
    }
    unsafe {
        let ptr = (addr as usize as *const u8).offset(offset as isize) as *const i64;
        Ok(Value::Int(ptr.read_unaligned()))
    }
}

/// Read one unsigned byte from addr+offset without over-reading.
pub fn rt_ptr_read_u8(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_ptr_read_u8 requires 2 arguments (addr, offset)",
        ));
    }
    let addr = args[0].as_int()?;
    let offset = args[1].as_int()?;
    if addr <= 0 || offset < 0 {
        return Err(CompileError::runtime(
            "rt_ptr_read_u8 requires a nonnull address and nonnegative offset",
        ));
    }
    unsafe {
        let ptr = (addr as usize as *const u8).offset(offset as isize);
        Ok(Value::Int(ptr.read() as i64))
    }
}

/// Hosted interpreter bridge for the loader's raw mmap contract.
#[cfg(unix)]
pub fn rt_mmap_raw(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 6 {
        return Err(CompileError::runtime("rt_mmap_raw requires 6 arguments"));
    }
    let addr = args[0].as_int()? as usize as *mut libc::c_void;
    let length = args[1].as_int()?;
    let prot = args[2].as_int()?;
    let offset = args[5].as_int()?;
    let write_exec = i64::from(libc::PROT_WRITE | libc::PROT_EXEC);
    if length <= 0 || offset < 0 || (prot & write_exec) == write_exec {
        return Ok(Value::Int(-1));
    }
    let mapped = unsafe {
        libc::mmap(
            addr,
            length as usize,
            prot as i32,
            args[3].as_int()? as i32,
            args[4].as_int()? as i32,
            offset as libc::off_t,
        )
    };
    if mapped == libc::MAP_FAILED {
        Ok(Value::Int(-1))
    } else {
        Ok(Value::Int(mapped as usize as i64))
    }
}

#[cfg(windows)]
pub fn rt_mmap_raw(args: &[Value]) -> Result<Value, CompileError> {
    use std::os::windows::io::AsRawHandle;
    use windows_sys::Win32::Foundation::CloseHandle;
    use windows_sys::Win32::System::Diagnostics::Debug::FlushInstructionCache;
    use windows_sys::Win32::System::Memory::{
        CreateFileMappingW, MapViewOfFileEx, UnmapViewOfFile, VirtualAlloc, VirtualProtect, FILE_MAP_COPY,
        FILE_MAP_EXECUTE, FILE_MAP_READ, FILE_MAP_WRITE, MEM_COMMIT, MEM_RESERVE, PAGE_EXECUTE, PAGE_EXECUTE_READ,
        PAGE_NOACCESS, PAGE_READONLY, PAGE_READWRITE, PAGE_WRITECOPY,
    };

    if args.len() != 6 {
        return Err(CompileError::runtime("rt_mmap_raw requires 6 arguments"));
    }
    let addr = args[0].as_int()?;
    let length = args[1].as_int()?;
    let prot = args[2].as_int()?;
    let flags = args[3].as_int()?;
    let fd = args[4].as_int()?;
    let offset = args[5].as_int()?;
    if length <= 0 || offset < 0 || (prot & 0x6) == 0x6 || (prot & !0x7) != 0 {
        return Ok(Value::Int(-1));
    }

    let (pointer, kind) = if fd == -1 {
        let protection = match prot {
            0 => PAGE_NOACCESS,
            1 => PAGE_READONLY,
            2 | 3 => PAGE_READWRITE,
            4 => PAGE_EXECUTE,
            5 => PAGE_EXECUTE_READ,
            _ => return Ok(Value::Int(-1)),
        };
        let pointer = unsafe {
            VirtualAlloc(
                if addr == 0 {
                    std::ptr::null()
                } else {
                    addr as usize as *const _
                },
                length as usize,
                MEM_COMMIT | MEM_RESERVE,
                protection,
            )
        };
        (pointer, WindowsRawMappingKind::Anonymous)
    } else {
        let shared = (flags & 0x1) != 0;
        let private_map = (flags & 0x2) != 0;
        if fd < 0 || shared == private_map {
            return Ok(Value::Int(-1));
        }
        let Some(file) = super::file_io::windows_raw_fd_file(fd) else {
            return Ok(Value::Int(-1));
        };
        let (section_protection, view_access) = if (prot & 0x2) != 0 {
            if private_map {
                (PAGE_WRITECOPY, FILE_MAP_COPY)
            } else {
                (PAGE_READWRITE, FILE_MAP_WRITE)
            }
        } else if (prot & 0x4) != 0 {
            (PAGE_EXECUTE_READ, FILE_MAP_READ | FILE_MAP_EXECUTE)
        } else {
            (PAGE_READONLY, FILE_MAP_READ)
        };
        let section = unsafe {
            CreateFileMappingW(
                file.as_raw_handle() as _,
                std::ptr::null(),
                section_protection,
                0,
                0,
                std::ptr::null(),
            )
        };
        if section.is_null() {
            return Ok(Value::Int(-1));
        }
        let view = unsafe {
            MapViewOfFileEx(
                section,
                view_access,
                ((offset as u64) >> 32) as u32,
                (offset as u64 & 0xffff_ffff) as u32,
                length as usize,
                if addr == 0 {
                    std::ptr::null()
                } else {
                    addr as usize as *const _
                },
            )
        };
        unsafe { CloseHandle(section) };
        if view.Value.is_null() {
            return Ok(Value::Int(-1));
        }
        let final_protection = match prot {
            0 => Some(PAGE_NOACCESS),
            2 => Some(if private_map { PAGE_WRITECOPY } else { PAGE_READWRITE }),
            4 => Some(PAGE_EXECUTE),
            _ => None,
        };
        if let Some(protection) = final_protection {
            let mut old_protection = 0;
            if unsafe { VirtualProtect(view.Value, length as usize, protection, &mut old_protection) } == 0 {
                unsafe { UnmapViewOfFile(view) };
                return Ok(Value::Int(-1));
            }
        }
        if (prot & 0x4) != 0
            && unsafe {
                FlushInstructionCache(
                    windows_sys::Win32::System::Threading::GetCurrentProcess(),
                    view.Value,
                    length as usize,
                )
            } == 0
        {
            unsafe { UnmapViewOfFile(view) };
            return Ok(Value::Int(-1));
        }
        (view.Value, WindowsRawMappingKind::File)
    };

    if pointer.is_null() {
        return Ok(Value::Int(-1));
    }
    windows_raw_mappings()
        .lock()
        .unwrap_or_else(|error| error.into_inner())
        .insert(pointer as usize, kind);
    Ok(Value::Int(pointer as usize as i64))
}

#[cfg(not(any(unix, windows)))]
pub fn rt_mmap_raw(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("rt_mmap_raw is unavailable on this host"))
}

#[cfg(unix)]
pub fn rt_munmap_raw(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime("rt_munmap_raw requires 2 arguments"));
    }
    let addr = args[0].as_int()?;
    let length = args[1].as_int()?;
    if addr <= 0 || length <= 0 {
        return Ok(Value::Int(-1));
    }
    let result = unsafe { libc::munmap(addr as usize as *mut libc::c_void, length as usize) };
    Ok(Value::Int(i64::from(result)))
}

#[cfg(windows)]
pub fn rt_munmap_raw(args: &[Value]) -> Result<Value, CompileError> {
    use windows_sys::Win32::System::Memory::{UnmapViewOfFile, VirtualFree, MEM_RELEASE, MEMORY_MAPPED_VIEW_ADDRESS};

    if args.len() != 2 {
        return Err(CompileError::runtime("rt_munmap_raw requires 2 arguments"));
    }
    let addr = args[0].as_int()?;
    let length = args[1].as_int()?;
    if addr <= 0 || length <= 0 {
        return Ok(Value::Int(-1));
    }
    let address = addr as usize;
    let kind = windows_raw_mappings()
        .lock()
        .unwrap_or_else(|error| error.into_inner())
        .remove(&address);
    let Some(kind) = kind else {
        return Ok(Value::Int(-1));
    };
    let status = unsafe {
        match kind {
            WindowsRawMappingKind::Anonymous => VirtualFree(address as *mut _, 0, MEM_RELEASE),
            WindowsRawMappingKind::File => UnmapViewOfFile(MEMORY_MAPPED_VIEW_ADDRESS {
                Value: address as *mut _,
            }),
        }
    };
    if status == 0 {
        windows_raw_mappings()
            .lock()
            .unwrap_or_else(|error| error.into_inner())
            .insert(address, kind);
        Ok(Value::Int(-1))
    } else {
        Ok(Value::Int(0))
    }
}

#[cfg(not(any(unix, windows)))]
pub fn rt_munmap_raw(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("rt_munmap_raw is unavailable on this host"))
}

#[cfg(unix)]
pub fn rt_mprotect(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime("rt_mprotect requires 3 arguments"));
    }
    let addr = args[0].as_int()?;
    let length = args[1].as_int()?;
    let prot = args[2].as_int()?;
    let write_exec = i64::from(libc::PROT_WRITE | libc::PROT_EXEC);
    if addr <= 0 || length <= 0 || (prot & write_exec) == write_exec {
        return Ok(Value::Int(-1));
    }
    #[cfg(not(any(
        target_arch = "x86",
        target_arch = "x86_64",
        target_os = "macos",
        all(target_os = "linux", target_arch = "aarch64")
    )))]
    if (prot & i64::from(libc::PROT_EXEC)) != 0 {
        // No verified cache-sync primitive is wired for this host in this lane.
        // Fail before granting execute permission on non-coherent targets.
        return Ok(Value::Int(-1));
    }
    // aarch64 Linux: the cache maintenance below reads the range (DC CVAU needs
    // read permission at EL0), so execute-only would SIGSEGV instead of
    // failing closed. Refuse it.
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    if (prot & i64::from(libc::PROT_EXEC)) != 0 && (prot & i64::from(libc::PROT_READ)) == 0 {
        return Ok(Value::Int(-1));
    }
    let result = unsafe { libc::mprotect(addr as usize as *mut libc::c_void, length as usize, prot as i32) };
    // aarch64 Linux: same contract as runtime_legacy_core.c rt_mprotect
    // (__builtin___clear_cache after an execute grant). On a sync failure the
    // range is made inaccessible and -1 returned: fail closed, never RX over
    // stale instructions.
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    if result == 0 && (prot & i64::from(libc::PROT_EXEC)) != 0 {
        if !aarch64_sync_instruction_cache(addr as usize, length as usize) {
            unsafe { libc::mprotect(addr as usize as *mut libc::c_void, length as usize, libc::PROT_NONE) };
            return Ok(Value::Int(-1));
        }
    }
    // Mirror runtime unix_common.h rt_mprotect: an execute grant must be
    // followed by an instruction-cache sync on non-coherent targets (Apple
    // Silicon). macOS exports `sys_icache_invalidate` from libSystem.
    #[cfg(all(target_os = "macos", not(any(target_arch = "x86", target_arch = "x86_64"))))]
    if result == 0 && (prot & i64::from(libc::PROT_EXEC)) != 0 {
        extern "C" {
            fn sys_icache_invalidate(start: *mut libc::c_void, len: libc::size_t);
        }
        unsafe { sys_icache_invalidate(addr as usize as *mut libc::c_void, length as usize) };
    }
    Ok(Value::Int(i64::from(result)))
}

/// AArch64 user-mode I-cache maintenance for `[start, start + len)`:
/// DC CVAU per D-line, DSB ISH, IC IVAU per I-line, DSB ISH, ISB. Line sizes
/// come from CTR_EL0 (readable at EL0 on Linux). Returns false on overflow.
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
fn aarch64_sync_instruction_cache(start: usize, len: usize) -> bool {
    let Some(end) = start.checked_add(len) else {
        return false;
    };
    let ctr: u64;
    unsafe { core::arch::asm!("mrs {0}, ctr_el0", out(reg) ctr, options(nomem, nostack)) };
    let dline = 4usize << ((ctr >> 16) & 0xF);
    let iline = 4usize << (ctr & 0xF);
    let mut addr = start & !(dline - 1);
    while addr < end {
        unsafe { core::arch::asm!("dc cvau, {0}", in(reg) addr, options(nostack)) };
        addr += dline;
    }
    unsafe { core::arch::asm!("dsb ish", options(nostack)) };
    let mut addr = start & !(iline - 1);
    while addr < end {
        unsafe { core::arch::asm!("ic ivau, {0}", in(reg) addr, options(nostack)) };
        addr += iline;
    }
    unsafe { core::arch::asm!("dsb ish", "isb", options(nostack)) };
    true
}

/// Windows `rt_mprotect`: POSIX `PROT_*` bits (1 read, 2 write, 4 exec) mapped
/// onto `VirtualProtect`, with the same W^X refusal as the Unix arm. A
/// copy-on-write file view (`rt_mmap_raw` MAP_PRIVATE) rejects PAGE_READWRITE,
/// so a writable request falls back to PAGE_WRITECOPY. Execute grants flush the
/// instruction cache, mirroring `rt_mmap_raw`.
#[cfg(windows)]
pub fn rt_mprotect(args: &[Value]) -> Result<Value, CompileError> {
    use windows_sys::Win32::System::Diagnostics::Debug::FlushInstructionCache;
    use windows_sys::Win32::System::Memory::{
        VirtualProtect, PAGE_EXECUTE, PAGE_EXECUTE_READ, PAGE_NOACCESS, PAGE_READONLY, PAGE_READWRITE, PAGE_WRITECOPY,
    };

    if args.len() != 3 {
        return Err(CompileError::runtime("rt_mprotect requires 3 arguments"));
    }
    let addr = args[0].as_int()?;
    let length = args[1].as_int()?;
    let prot = args[2].as_int()?;
    if addr <= 0 || length <= 0 || (prot & 0x6) == 0x6 || (prot & !0x7) != 0 {
        return Ok(Value::Int(-1));
    }
    let protection = match prot {
        0 => PAGE_NOACCESS,
        1 => PAGE_READONLY,
        2 | 3 => PAGE_READWRITE,
        4 => PAGE_EXECUTE,
        5 => PAGE_EXECUTE_READ,
        _ => return Ok(Value::Int(-1)),
    };
    let pointer = addr as usize as *const core::ffi::c_void;
    let mut old_protection = 0;
    let mut ok = unsafe { VirtualProtect(pointer, length as usize, protection, &mut old_protection) } != 0;
    if !ok && protection == PAGE_READWRITE {
        ok = unsafe { VirtualProtect(pointer, length as usize, PAGE_WRITECOPY, &mut old_protection) } != 0;
    }
    if !ok {
        return Ok(Value::Int(-1));
    }
    if (prot & 0x4) != 0
        && unsafe {
            FlushInstructionCache(
                windows_sys::Win32::System::Threading::GetCurrentProcess(),
                pointer,
                length as usize,
            )
        } == 0
    {
        return Ok(Value::Int(-1));
    }
    Ok(Value::Int(0))
}

#[cfg(not(any(unix, windows)))]
pub fn rt_mprotect(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("rt_mprotect is unavailable on this host"))
}

/// Hosted interpreter bridge for the canonical runtime page-size query.
///
/// Loader code uses this value to align W^X protection transitions.  Keeping
/// the query in the same hosted memory family as mmap/mprotect prevents the
/// interpreter from accepting those operations but rejecting their required
/// alignment primitive as an unknown extern.
pub fn rt_page_size(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_page_size requires 0 arguments"));
    }
    #[cfg(unix)]
    {
        let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if page_size <= 0 {
            return Err(CompileError::runtime("rt_page_size is unavailable on this host"));
        }
        Ok(Value::Int(page_size as i64))
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};
        let mut info: SYSTEM_INFO = unsafe { std::mem::zeroed() };
        unsafe { GetSystemInfo(&mut info) };
        if info.dwPageSize == 0 {
            return Err(CompileError::runtime("rt_page_size is unavailable on this host"));
        }
        Ok(Value::Int(i64::from(info.dwPageSize)))
    }
    #[cfg(not(any(unix, windows)))]
    {
        Err(CompileError::runtime("rt_page_size is unavailable on this host"))
    }
}

macro_rules! unix_address_length_status {
    ($name:literal, $args:expr, $call:path) => {{
        let args = $args;
        if args.len() != 2 {
            return Err(CompileError::runtime(concat!($name, " requires 2 arguments")));
        }
        let addr = args[0].as_int()?;
        let length = args[1].as_int()?;
        if addr <= 0 || length <= 0 {
            return Ok(Value::Int(-1));
        }
        let result = unsafe { $call(addr as usize as *mut libc::c_void, length as usize) };
        Ok(Value::Int(i64::from(result)))
    }};
}

#[cfg(unix)]
pub fn rt_mlock(args: &[Value]) -> Result<Value, CompileError> {
    unix_address_length_status!("rt_mlock", args, libc::mlock)
}

#[cfg(not(unix))]
pub fn rt_mlock(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("rt_mlock is unavailable on this host"))
}

#[cfg(unix)]
pub fn rt_munlock(args: &[Value]) -> Result<Value, CompileError> {
    unix_address_length_status!("rt_munlock", args, libc::munlock)
}

#[cfg(not(unix))]
pub fn rt_munlock(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("rt_munlock is unavailable on this host"))
}

#[cfg(unix)]
pub fn rt_madvise_raw(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime("rt_madvise_raw requires 3 arguments"));
    }
    let addr = args[0].as_int()?;
    let length = args[1].as_int()?;
    if addr <= 0 || length <= 0 {
        return Ok(Value::Int(-1));
    }
    let result = unsafe {
        libc::madvise(
            addr as usize as *mut libc::c_void,
            length as usize,
            args[2].as_int()? as i32,
        )
    };
    Ok(Value::Int(i64::from(result)))
}

/// Windows `rt_madvise_raw`: parity with the C runtime
/// (src/runtime/platform/platform_win.h) — Windows has no madvise equivalent,
/// so the call reports failure (-1) instead of an interpreter error and never
/// fabricates success. Callers treat advice as best-effort.
#[cfg(windows)]
pub fn rt_madvise_raw(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime("rt_madvise_raw requires 3 arguments"));
    }
    args[0].as_int()?;
    args[1].as_int()?;
    args[2].as_int()?;
    Ok(Value::Int(-1))
}

#[cfg(not(any(unix, windows)))]
pub fn rt_madvise_raw(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("rt_madvise_raw is unavailable on this host"))
}

#[cfg(unix)]
pub fn rt_msync_flags(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime("rt_msync_flags requires 3 arguments"));
    }
    let addr = args[0].as_int()?;
    let length = args[1].as_int()?;
    if addr <= 0 || length <= 0 {
        return Ok(Value::Int(-1));
    }
    let result = unsafe {
        libc::msync(
            addr as usize as *mut libc::c_void,
            length as usize,
            args[2].as_int()? as i32,
        )
    };
    Ok(Value::Int(i64::from(result)))
}

/// Windows `rt_msync_flags`: parity with the C runtime
/// (src/runtime/platform/platform_win.h) — `FlushViewOfFile`, flags ignored.
#[cfg(windows)]
pub fn rt_msync_flags(args: &[Value]) -> Result<Value, CompileError> {
    use windows_sys::Win32::System::Memory::FlushViewOfFile;
    if args.len() != 3 {
        return Err(CompileError::runtime("rt_msync_flags requires 3 arguments"));
    }
    let addr = args[0].as_int()?;
    let length = args[1].as_int()?;
    args[2].as_int()?;
    if addr <= 0 || length <= 0 {
        return Ok(Value::Int(-1));
    }
    let ok = unsafe { FlushViewOfFile(addr as usize as *const core::ffi::c_void, length as usize) } != 0;
    Ok(Value::Int(if ok { 0 } else { -1 }))
}

#[cfg(not(any(unix, windows)))]
pub fn rt_msync_flags(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("rt_msync_flags is unavailable on this host"))
}

#[cfg(test)]
mod ptr_read_u8_tests {
    use super::{rt_mmap_raw, rt_mprotect, rt_munmap_raw, rt_page_size, rt_ptr_read_u8};
    use crate::value::Value;

    #[cfg(unix)]
    #[test]
    fn reads_exact_unsigned_byte_offsets() {
        let bytes = [0x00_u8, 0x7f, 0x80, 0xff, 0x5a];
        let addr = bytes.as_ptr() as usize as i64;
        for (offset, expected) in bytes.iter().enumerate() {
            let value = rt_ptr_read_u8(&[Value::Int(addr), Value::Int(offset as i64)]).expect("byte read");
            assert_eq!(value.as_int().expect("integer byte"), i64::from(*expected));
        }
    }

    #[test]
    fn rejects_missing_arguments() {
        assert!(rt_ptr_read_u8(&[]).is_err());
        assert!(rt_ptr_read_u8(&[Value::Int(1)]).is_err());
    }

    #[test]
    fn page_size_bridge_is_positive_and_rejects_arguments() {
        assert!(rt_page_size(&[]).unwrap().as_int().unwrap() > 0);
        assert!(rt_page_size(&[Value::Int(1)]).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn maps_protects_and_unmaps_host_memory() {
        let mapped = rt_mmap_raw(&[
            Value::Int(0),
            Value::Int(4096),
            Value::Int(libc::PROT_READ as i64 | libc::PROT_WRITE as i64),
            Value::Int(libc::MAP_PRIVATE as i64 | libc::MAP_ANONYMOUS as i64),
            Value::Int(-1),
            Value::Int(0),
        ])
        .unwrap()
        .as_int()
        .unwrap();
        assert_ne!(mapped, -1);
        assert_eq!(
            rt_mprotect(&[Value::Int(mapped), Value::Int(4096), Value::Int(libc::PROT_READ as i64),])
                .unwrap()
                .as_int()
                .unwrap(),
            0
        );
        assert_eq!(
            rt_munmap_raw(&[Value::Int(mapped), Value::Int(4096)])
                .unwrap()
                .as_int()
                .unwrap(),
            0
        );
    }

    #[cfg(unix)]
    #[test]
    fn rejects_write_execute_mappings_and_transitions() {
        let write_exec = libc::PROT_WRITE as i64 | libc::PROT_EXEC as i64;
        let mapped = rt_mmap_raw(&[
            Value::Int(0),
            Value::Int(4096),
            Value::Int(write_exec),
            Value::Int(libc::MAP_PRIVATE as i64 | libc::MAP_ANONYMOUS as i64),
            Value::Int(-1),
            Value::Int(0),
        ])
        .unwrap()
        .as_int()
        .unwrap();
        assert_eq!(mapped, -1);

        let rw = rt_mmap_raw(&[
            Value::Int(0),
            Value::Int(4096),
            Value::Int(libc::PROT_READ as i64 | libc::PROT_WRITE as i64),
            Value::Int(libc::MAP_PRIVATE as i64 | libc::MAP_ANONYMOUS as i64),
            Value::Int(-1),
            Value::Int(0),
        ])
        .unwrap()
        .as_int()
        .unwrap();
        assert_ne!(rw, -1);
        assert_eq!(
            rt_mprotect(&[Value::Int(rw), Value::Int(4096), Value::Int(write_exec)])
                .unwrap()
                .as_int()
                .unwrap(),
            -1
        );
        assert_eq!(
            rt_munmap_raw(&[Value::Int(rw), Value::Int(4096)])
                .unwrap()
                .as_int()
                .unwrap(),
            0
        );
    }

    /// Regression: on Apple Silicon the interpreter refused every execute
    /// grant (no cache-sync primitive was wired), so the loader's RW->RX
    /// transition failed and no SMF/JIT symbol could be mapped on macOS arm64.
    /// Same regression on aarch64 Linux (XRay in-process patching): the seed
    /// refused PROT_EXEC there too; it now syncs the I-cache like the C runtime.
    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
    #[test]
    fn arm64_mprotect_grants_rx_and_executes() {
        let rw = rt_mmap_raw(&[
            Value::Int(0),
            Value::Int(4096),
            Value::Int((libc::PROT_READ | libc::PROT_WRITE) as i64),
            Value::Int((libc::MAP_PRIVATE | libc::MAP_ANON) as i64),
            Value::Int(-1),
            Value::Int(0),
        ])
        .unwrap()
        .as_int()
        .unwrap();
        assert_ne!(rw, -1);
        // movz w0, #42 ; ret
        let code: [u8; 8] = [0x40, 0x05, 0x80, 0x52, 0xC0, 0x03, 0x5F, 0xD6];
        unsafe { std::ptr::copy_nonoverlapping(code.as_ptr(), rw as usize as *mut u8, code.len()) };
        let rx = (libc::PROT_READ | libc::PROT_EXEC) as i64;
        let status = rt_mprotect(&[Value::Int(rw), Value::Int(4096), Value::Int(rx)]).unwrap();
        assert_eq!(status, Value::Int(0));
        let f: extern "C" fn() -> i32 = unsafe { std::mem::transmute(rw as usize) };
        assert_eq!(f(), 42);
        let write_exec = (libc::PROT_WRITE | libc::PROT_EXEC) as i64;
        let refused = rt_mprotect(&[Value::Int(rw), Value::Int(4096), Value::Int(write_exec)]).unwrap();
        assert_eq!(refused, Value::Int(-1), "W^X must still be refused");
        assert_eq!(
            rt_munmap_raw(&[Value::Int(rw), Value::Int(4096)]).unwrap(),
            Value::Int(0)
        );
    }

    /// Regression: the Windows seed had no `rt_mprotect` ("unavailable on this
    /// host"), so the module loader's W^X transitions failed and
    /// module_loader_relocation_spec could not load any SMF on Windows.
    #[cfg(windows)]
    #[test]
    fn windows_mprotect_transitions_and_rejects_write_execute() {
        const PROT_READ: i64 = 1;
        const PROT_WRITE: i64 = 2;
        const PROT_EXEC: i64 = 4;
        let rw = rt_mmap_raw(&[
            Value::Int(0),
            Value::Int(4096),
            Value::Int(PROT_READ | PROT_WRITE),
            Value::Int(0x2 | 0x20),
            Value::Int(-1),
            Value::Int(0),
        ])
        .unwrap()
        .as_int()
        .unwrap();
        assert_ne!(rw, -1);
        let mprotect = |prot: i64| {
            rt_mprotect(&[Value::Int(rw), Value::Int(4096), Value::Int(prot)])
                .expect("rt_mprotect must be available on Windows")
                .as_int()
                .unwrap()
        };
        assert_eq!(mprotect(PROT_READ), 0);
        assert_eq!(mprotect(PROT_READ | PROT_EXEC), 0);
        assert_eq!(mprotect(PROT_READ | PROT_WRITE), 0);
        assert_eq!(mprotect(PROT_WRITE | PROT_EXEC), -1, "W^X must be refused");
        assert_eq!(
            rt_munmap_raw(&[Value::Int(rw), Value::Int(4096)])
                .unwrap()
                .as_int()
                .unwrap(),
            0
        );
    }
}

/// Read i32 value from addr+offset.
///
/// Callable from Simple as: `rt_ptr_read_i32(addr: i64, offset: i64) -> i32`
pub fn rt_ptr_read_i32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_ptr_read_i32 requires 2 arguments (addr, offset)",
        ));
    }
    let addr = args[0].as_int()?;
    let offset = args[1].as_int()?;
    if addr <= 0 || offset < 0 {
        return Err(CompileError::runtime(
            "rt_ptr_read_i32 requires a nonnull address and nonnegative offset",
        ));
    }
    unsafe {
        let ptr = (addr as usize as *const u8).offset(offset as isize) as *const i32;
        Ok(Value::Int(ptr.read_unaligned() as i64))
    }
}

/// Write i32 value at addr+offset.
///
/// Callable from Simple as: `rt_ptr_write_i32(addr: i64, offset: i64, value: i64)`
pub fn rt_ptr_write_i32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_ptr_write_i32 requires 3 arguments (addr, offset, value)",
        ));
    }
    let addr = args[0].as_int()?;
    let offset = args[1].as_int()?;
    if addr <= 0 || offset < 0 {
        return Err(CompileError::runtime(
            "rt_ptr_write_i32 requires a nonnull address and nonnegative offset",
        ));
    }
    let value = args[2].as_int()? as i32;
    unsafe {
        let ptr = (addr as usize as *mut u8).offset(offset as isize) as *mut i32;
        ptr.write(value);
    }
    Ok(Value::Nil)
}

/// Write one i16 at addr+offset. The caller owns the allocation and bounds.
pub fn rt_ptr_write_i16(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_ptr_write_i16 requires 3 arguments (addr, offset, value)",
        ));
    }
    let addr = args[0].as_int()?;
    let offset = args[1].as_int()?;
    if addr <= 0 || offset < 0 {
        return Err(CompileError::runtime(
            "rt_ptr_write_i16 requires a nonnull address and nonnegative offset",
        ));
    }
    let value = args[2].as_int()? as i16;
    unsafe {
        let ptr = (addr as usize as *mut u8).offset(offset as isize) as *mut i16;
        ptr.write_unaligned(value);
    }
    Ok(Value::Nil)
}

/// Volatile MMIO/RAM read/write primitives (u8/u16/u32), single address arg
/// (no offset) — mirrors `rt_mmio_*` in
/// `src/runtime/startup/baremetal/runtime_minimal.c`, which is compiled only
/// into baremetal SimpleOS images and is absent from every hosted build.
/// Hosted callers (e.g. `src/os/gui/render.spl`'s shadow-buffer path, which
/// always targets a plain `rt_alloc`ed RAM address in this tree, never a real
/// device register) need the identical volatile-pointer semantics, so this is
/// a genuine implementation, not a mock/double: the same read-what-was-written
/// contract holds on both RAM and true MMIO. See
/// doc/08_tracking/bug/render_spl_specs_cannot_execute_mmio_externs_2026-08-06.md.
///
/// Callable from Simple as: `rt_mmio_read_u32(addr: u64) -> u32`
#[inline]
fn checked_mmio_addr(args: &[Value], alignment: usize, name: &str) -> Result<usize, CompileError> {
    let raw = args[0].as_int()?;
    if raw <= 0 {
        return Err(CompileError::runtime(format!(
            "{name} requires a positive non-null host address"
        )));
    }
    let addr = usize::try_from(raw)
        .map_err(|_| CompileError::runtime(format!("{name} address does not fit the host pointer width")))?;
    if addr & (alignment - 1) != 0 {
        return Err(CompileError::runtime(format!(
            "{name} requires {alignment}-byte aligned address"
        )));
    }
    Ok(addr)
}

pub fn rt_mmio_read_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_mmio_read_u32 requires 1 argument (addr)"));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u32>(), "rt_mmio_read_u32")?;
    unsafe { Ok(Value::Int((addr as *const u32).read_volatile() as i64)) }
}

/// Callable from Simple as: `rt_mmio_write_u32(addr: u64, value: u32)`
pub fn rt_mmio_write_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_mmio_write_u32 requires 2 arguments (addr, value)",
        ));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u32>(), "rt_mmio_write_u32")?;
    let value = args[1].as_int()? as u32;
    unsafe { (addr as *mut u32).write_volatile(value) };
    Ok(Value::Nil)
}

/// Callable from Simple as: `rt_mmio_read_u16(addr: u64) -> u16`
pub fn rt_mmio_read_u16(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_mmio_read_u16 requires 1 argument (addr)"));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u16>(), "rt_mmio_read_u16")?;
    unsafe { Ok(Value::Int((addr as *const u16).read_volatile() as i64)) }
}

/// Callable from Simple as: `rt_mmio_write_u16(addr: u64, value: u16)`
pub fn rt_mmio_write_u16(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_mmio_write_u16 requires 2 arguments (addr, value)",
        ));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u16>(), "rt_mmio_write_u16")?;
    let value = args[1].as_int()? as u16;
    unsafe { (addr as *mut u16).write_volatile(value) };
    Ok(Value::Nil)
}

/// Callable from Simple as: `rt_mmio_read_u8(addr: u64) -> u8`
pub fn rt_mmio_read_u8(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_mmio_read_u8 requires 1 argument (addr)"));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u8>(), "rt_mmio_read_u8")?;
    unsafe { Ok(Value::Int((addr as *const u8).read_volatile() as i64)) }
}

/// Callable from Simple as: `rt_mmio_write_u8(addr: u64, value: u8)`
pub fn rt_mmio_write_u8(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_mmio_write_u8 requires 2 arguments (addr, value)",
        ));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u8>(), "rt_mmio_write_u8")?;
    let value = args[1].as_int()? as u8;
    unsafe { (addr as *mut u8).write_volatile(value) };
    Ok(Value::Nil)
}

/// Interpreter parity for the native acquire/release/full memory barriers.
fn memory_barrier(args: &[Value], ordering: std::sync::atomic::Ordering, name: &str) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime(format!("{name} requires 0 arguments")));
    }
    std::sync::atomic::fence(ordering);
    Ok(Value::Nil)
}

pub fn rt_memory_barrier(args: &[Value]) -> Result<Value, CompileError> {
    memory_barrier(args, std::sync::atomic::Ordering::SeqCst, "rt_memory_barrier")
}

pub fn rt_load_barrier(args: &[Value]) -> Result<Value, CompileError> {
    memory_barrier(args, std::sync::atomic::Ordering::Acquire, "rt_load_barrier")
}

pub fn rt_store_barrier(args: &[Value]) -> Result<Value, CompileError> {
    memory_barrier(args, std::sync::atomic::Ordering::Release, "rt_store_barrier")
}

/// Interpreter no-op counterparts of the native CPU control-register and TLB
/// primitives (`rt_read_cr3` / `rt_write_cr3` / `rt_invlpg` in
/// `runtime_native.c` and baremetal `runtime_minimal.c`). The host
/// interpreter has no CR3 or TLB: reads return 0 and the mutating calls do
/// nothing, which is exactly what the kernel-memory integration specs
/// (test/02_integration/os/) need to exercise VMM flows end to end
/// (2026-11-12, work/fix-pmm-crash-20261112).
pub fn rt_read_cr3(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_read_cr3 requires 0 arguments"));
    }
    Ok(Value::Int(0))
}

pub fn rt_write_cr3(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_write_cr3 requires 1 argument (value)"));
    }
    Ok(Value::Nil)
}

pub fn rt_invlpg(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_invlpg requires 1 argument (addr)"));
    }
    Ok(Value::Nil)
}

/// Volatile read/write family mirroring the native runtime's
/// `rt_volatile_read_u{8,16,32,64}` / `rt_volatile_write_u{8,16,32,64}`.
/// Addresses are process-memory addresses, as with the sibling raw pointer
/// accessors. The volatile operations preserve the native lane's access
/// semantics while the registered barriers above preserve ordering.
///
/// Callable from Simple as: `rt_volatile_read_u8(addr: i64) -> u8`
pub fn rt_volatile_read_u8(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_volatile_read_u8 requires 1 argument (addr)"));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u8>(), "rt_volatile_read_u8")?;
    unsafe { Ok(Value::Int((addr as *const u8).read_volatile() as i64)) }
}

/// Callable from Simple as: `rt_volatile_read_u16(addr: i64) -> u16`
pub fn rt_volatile_read_u16(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_volatile_read_u16 requires 1 argument (addr)"));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u16>(), "rt_volatile_read_u16")?;
    unsafe { Ok(Value::Int((addr as *const u16).read_volatile() as i64)) }
}

/// Callable from Simple as: `rt_volatile_read_u32(addr: i64) -> u32`
pub fn rt_volatile_read_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_volatile_read_u32 requires 1 argument (addr)"));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u32>(), "rt_volatile_read_u32")?;
    unsafe { Ok(Value::Int((addr as *const u32).read_volatile() as i64)) }
}

/// Callable from Simple as: `rt_volatile_read_u64(addr: i64) -> u64`
pub fn rt_volatile_read_u64(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_volatile_read_u64 requires 1 argument (addr)"));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u64>(), "rt_volatile_read_u64")?;
    unsafe { Ok(Value::Int((addr as *const u64).read_volatile() as i64)) }
}

/// Callable from Simple as: `rt_volatile_write_u8(addr: i64, value: i64)`
pub fn rt_volatile_write_u8(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_volatile_write_u8 requires 2 arguments (addr, value)",
        ));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u8>(), "rt_volatile_write_u8")?;
    let value = args[1].as_int()? as u8;
    unsafe { (addr as *mut u8).write_volatile(value) };
    Ok(Value::Nil)
}

/// Callable from Simple as: `rt_volatile_write_u16(addr: i64, value: i64)`
pub fn rt_volatile_write_u16(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_volatile_write_u16 requires 2 arguments (addr, value)",
        ));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u16>(), "rt_volatile_write_u16")?;
    let value = args[1].as_int()? as u16;
    unsafe { (addr as *mut u16).write_volatile(value) };
    Ok(Value::Nil)
}

/// Callable from Simple as: `rt_volatile_write_u32(addr: i64, value: i64)`
pub fn rt_volatile_write_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_volatile_write_u32 requires 2 arguments (addr, value)",
        ));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u32>(), "rt_volatile_write_u32")?;
    let value = args[1].as_int()? as u32;
    unsafe { (addr as *mut u32).write_volatile(value) };
    Ok(Value::Nil)
}

/// Callable from Simple as: `rt_volatile_write_u64(addr: i64, value: i64)`
pub fn rt_volatile_write_u64(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_volatile_write_u64 requires 2 arguments (addr, value)",
        ));
    }
    let addr = checked_mmio_addr(args, core::mem::align_of::<u64>(), "rt_volatile_write_u64")?;
    let value = args[1].as_int()? as u64;
    unsafe { (addr as *mut u64).write_volatile(value) };
    Ok(Value::Nil)
}

/// Read one byte from a raw address (hosted/interpreter counterpart of a
/// kernel `copy_from_user`).
///
/// This is the same trust model as the other `rt_ptr_*`/`rt_mmio_*` raw
/// accessors in this file: it performs an unvalidated volatile read of the
/// given address. It does NOT walk page tables or check VMA permissions —
/// callers on the OS kernel side (`_copy_user_bytes`/`_copy_user_u64`/
/// `_copy_user_cstr` in `src/os/kernel/ipc/syscall_process.spl`) are
/// responsible for validating the address range (via `_is_user_read_range`/
/// `_is_userspace_range`) *before* calling this, exactly as the sibling
/// `_vmm_read_physmap_byte` path validates via `vmm_pt_range_user_readable`
/// before touching physical memory. Under the hosted interpreter (specs),
/// "user" addresses are genuine addresses in the interpreter's own process
/// (e.g. `rt_string_data(...)`), so a raw read is correct here, matching
/// `rt_ptr_read_i64`/`rt_mmio_read_u8`.
///
/// Callable from Simple as: `rt_copy_user_byte(ptr_addr: u64) -> u8`
pub fn rt_copy_user_byte(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime(
            "rt_copy_user_byte requires 1 argument (ptr_addr)",
        ));
    }
    let addr = args[0].as_int()? as usize;
    unsafe { Ok(Value::Int((addr as *const u8).read_volatile() as i64)) }
}

/// Write u8 value at addr+offset.
///
/// Callable from Simple as: `rt_ptr_write_u8(addr: i64, offset: i64, value: i64)`
pub fn rt_ptr_write_u8(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_ptr_write_u8 requires 3 arguments (addr, offset, value)",
        ));
    }
    let addr = args[0].as_int()?;
    let offset = args[1].as_int()?;
    if addr <= 0 || offset < 0 {
        return Err(CompileError::runtime(
            "rt_ptr_write_u8 requires a nonnull address and nonnegative offset",
        ));
    }
    let value = args[2].as_int()? as u8;
    unsafe {
        let ptr = (addr as usize as *mut u8).offset(offset as isize);
        ptr.write(value);
    }
    Ok(Value::Nil)
}

/// Bulk-write a byte array at addr+offset in ONE extern call.
///
/// Callable from Simple as:
/// `rt_ptr_write_bytes(addr: i64, offset: i64, bytes: [u8]) -> i64`
/// Returns the number of bytes written. Mirrors the C runtime's
/// `rt_ptr_write_bytes` (src/runtime/runtime_memory.c). Exists because the SMF
/// segment loader used to write executable sections one byte per SFFI call.
pub fn rt_ptr_write_bytes(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 3 {
        return Err(CompileError::runtime(
            "rt_ptr_write_bytes requires 3 arguments (addr, offset, bytes)",
        ));
    }
    let addr = args[0].as_int()?;
    let offset = args[1].as_int()?;
    if addr == 0 || offset < 0 {
        return Ok(Value::Int(0));
    }
    let dst = unsafe { (addr as usize as *mut u8).offset(offset as isize) };
    match &args[2] {
        // Fast path: contiguous bytes already -- one memcpy, no per-element work.
        Value::ByteArray(v) | Value::FrozenByteArray(v) => {
            if v.is_empty() {
                return Ok(Value::Int(0));
            }
            unsafe { std::ptr::copy_nonoverlapping(v.as_ptr(), dst, v.len()) };
            Ok(Value::Int(v.len() as i64))
        }
        // Boxed-element arrays: write straight through the destination pointer
        // rather than materialising an intermediate Vec first.
        Value::Array(v) | Value::FrozenArray(v) => {
            if v.is_empty() {
                return Ok(Value::Int(0));
            }
            for (i, item) in v.iter().enumerate() {
                let b = match item {
                    Value::Int(n) => *n as u8,
                    Value::UInt { value, .. } => *value as u8,
                    other => other.as_int()? as u8,
                };
                unsafe { dst.add(i).write(b) };
            }
            Ok(Value::Int(v.len() as i64))
        }
        _ => Err(CompileError::runtime(
            "rt_ptr_write_bytes expects a byte array as its third argument",
        )),
    }
}

/// Data pointer of a packed byte array.
///
/// Callable from Simple as: `rt_array_data_ptr(arr: [u8]) -> i64`
///
/// Return contract:
/// - `ByteArray`/`FrozenByteArray` (packed `[u8]`, which every `[u8]`-typed
///   binding now uses — see `coerce_to_declared_type`): the real data pointer,
///   valid while the caller retains the array and does not grow it. An EMPTY
///   packed array still answers non-zero, like the C and Rust runtimes (whose
///   data block always exists): `text_byte_buffer` reads 0 as allocation
///   failure. `Vec::as_ptr` is non-null even with no elements.
/// - Any boxed `Array` (an untyped `[]` that was never bound as `[u8]`, a
///   bare literal argument, or a non-`u8` array passed through a generic
///   declaration): 0, meaning INVALID — "no contiguous byte storage in this
///   engine". It is not an address, and it is not "empty". Callers MUST treat
///   it as a failure or take a per-byte path (`text_byte_extraction_checked`
///   reports `AllocationFailed`; `smf_mmap_native` copies byte-wise). Every
///   `[u8]`-typed binding is packed, so a live `[u8]` held in a typed
///   `val`/`var` never reaches this case.
/// Bug: doc/08_tracking/bug/seed_u64_signed_compare_and_u8_data_ptr_2026-10-19.md
pub fn rt_array_data_ptr(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_array_data_ptr requires 1 argument (array)"));
    }
    Ok(Value::Int(match &args[0] {
        Value::ByteArray(v) | Value::FrozenByteArray(v) => v.as_ptr() as i64,
        _ => 0,
    }))
}

/// Bytes-basis length (interpreter twin of runtime_native.c): the logical byte
/// count of packed `[u8]` storage, or -1 when the backing is a boxed array.
pub fn rt_array_bytes_basis_len(args: &[Value]) -> Result<Value, CompileError> {
    let arg = args
        .first()
        .ok_or_else(|| CompileError::runtime("rt_array_bytes_basis_len requires 1 argument (array)"))?;
    Ok(Value::Int(match arg {
        Value::ByteArray(v) | Value::FrozenByteArray(v) => v.len() as i64,
        _ => -1,
    }))
}

/// Bytes-basis address (interpreter twin of runtime_native.c): the data
/// pointer of non-empty packed `[u8]` storage, or 0. The pointer stays valid
/// while the caller retains the array value, as the native contract requires.
pub fn rt_array_bytes_basis_ptr(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime(
            "rt_array_bytes_basis_ptr requires 1 argument (array)",
        ));
    }
    rt_array_data_ptr(args)
}

/// Shared element validation for the `[u8]` twins below: the logical byte
/// count of either native representation, or -22 (matching the runtimes'
/// `-EINVAL`) when the value is not an array, holds a non-int element, or
/// holds an element outside `0..=255`.
/// A boxed `[u8]` element is either a plain `Value::Int` or the width-tagged
/// `Value::UInt` an untyped `[1u8, 2u8]` literal produces; both must lie in
/// `0..=255`. Rejecting `UInt` made every write of such a literal fail.
fn is_byte_element(item: &Value) -> bool {
    match item {
        Value::Int(byte) => (0..=255).contains(byte),
        Value::UInt { value, .. } => *value <= 255,
        _ => false,
    }
}

fn byte_array_validate_len(arg: &Value) -> i64 {
    match arg {
        Value::ByteArray(v) | Value::FrozenByteArray(v) => v.len() as i64,
        Value::Array(items) | Value::FrozenArray(items) => {
            for item in items.iter() {
                if !is_byte_element(item) {
                    return -22;
                }
            }
            items.len() as i64
        }
        Value::FixedSizeArray { data, .. } => {
            for item in data.iter() {
                if !is_byte_element(item) {
                    return -22;
                }
            }
            data.len() as i64
        }
        _ => -22,
    }
}

/// Bytes-validate (interpreter twin of runtime_native.c:9132 /
/// runtime collections.rs): the logical byte count of a packed or boxed
/// `[u8]`, or -22. `std.nogc_sync_mut.sffi.file_bytes` calls this on `Any`
/// handles, so the raw-i64 generic dynamic-SFFI marshalling cannot see the
/// value; without this registration the call died with either
/// "unknown extern function" or "no compiler-owned ABI contract".
pub fn rt_array_bytes_validate(args: &[Value]) -> Result<Value, CompileError> {
    let arg = args
        .first()
        .ok_or_else(|| CompileError::runtime("rt_array_bytes_validate requires 1 argument (array)"))?;
    Ok(Value::Int(byte_array_validate_len(arg)))
}

/// Checked copy (interpreter twin of runtime_native.c:9147): validates the
/// source, refuses a short/NULL destination, then copies into the
/// caller-owned packed storage whose pointer `rt_array_bytes_basis_ptr`
/// handed out (a real in-process buffer hosted), returning the length.
pub fn rt_array_bytes_copy_checked(args: &[Value]) -> Result<Value, CompileError> {
    let source = args.first().ok_or_else(|| {
        CompileError::runtime("rt_array_bytes_copy_checked requires 3 arguments (array, out, capacity)")
    })?;
    let out = args
        .get(1)
        .and_then(|value| value.as_int().ok())
        .ok_or_else(|| CompileError::runtime("rt_array_bytes_copy_checked requires an integer out pointer"))?;
    let capacity = args
        .get(2)
        .and_then(|value| value.as_int().ok())
        .ok_or_else(|| CompileError::runtime("rt_array_bytes_copy_checked requires an integer capacity"))?;
    let length = byte_array_validate_len(source);
    if length < 0 || capacity < length || (length > 0 && out == 0) {
        return Ok(Value::Int(-22));
    }
    let destination = out as usize as *mut u8;
    match source {
        Value::ByteArray(v) | Value::FrozenByteArray(v) => {
            // Safety: `out` came from `rt_array_bytes_basis_ptr` for a packed
            // buffer of `capacity >= length` bytes in this process.
            unsafe { std::ptr::copy_nonoverlapping(v.as_ptr(), destination, length as usize) };
        }
        Value::Array(items) | Value::FrozenArray(items) => {
            for (index, item) in items.iter().enumerate() {
                // Safety: same destination contract as above; elements were
                // range-checked by byte_array_validate_len.
                unsafe { destination.add(index).write(item.as_int().unwrap_or_default() as u8) };
            }
        }
        Value::FixedSizeArray { data, .. } => {
            for (index, item) in data.iter().enumerate() {
                unsafe { destination.add(index).write(item.as_int().unwrap_or_default() as u8) };
            }
        }
        _ => return Ok(Value::Int(-22)),
    }
    Ok(Value::Int(length))
}

/// Element-agnostic alias of `rt_array_data_ptr` — the interpreter twin of a
/// symbol BOTH runtimes already export as a direct call to their own
/// `rt_array_data_ptr`: `src/runtime/runtime_native.c` and
/// `src/compiler_rust/runtime/src/value/collections.rs`. Only this registry
/// lacked the twin, so every `[u8]` caller — `src/lib/common/crypto/secure_memory.spl`,
/// `src/lib/nogc_sync_mut/io/tcp_read_span.spl` and the two gpu SFFI modules —
/// died with `semantic: unknown extern function: rt_array_data_ptr_text` under
/// the interpreter (and therefore under `bin/simple test`) while the identical
/// code worked under JIT and native. The alias carries no separate contract:
/// see `rt_array_data_ptr`'s doc comment for the packed-vs-boxed return rule,
/// including that a boxed array answers 0 meaning INVALID, not "empty".
/// Bug: doc/08_tracking/bug/secure_memory_u8_zeroize_unregistered_extern_2026-10-22.md
pub fn rt_array_data_ptr_text(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime(
            "rt_array_data_ptr_text requires 1 argument (array)",
        ));
    }
    rt_array_data_ptr(args)
}

/// Hosted `unsafe_addr_of(ref: any) -> u64` — baremetal SimpleOS code (e.g.
/// `src/os/kernel/fd_io.spl::_vfs_ipc_request`) declares this extern with no
/// interpreter binding, so any hosted spec that reaches it died with
/// `unknown extern function: unsafe_addr_of`. See
/// doc/08_tracking/bug/interpreter_extern_registry_gap_blocks_os_specs_2026-08-04.md.
///
/// A hosted interpreter cannot take the true machine address of a boxed
/// `Value` the way freestanding codegen can, so this returns the real data
/// pointer only for the variants that have contiguous backing storage
/// (`ByteArray`/`FrozenByteArray`/`Str`), mirroring `rt_array_data_ptr`
/// immediately above, and `0` for every other variant. Callers that then feed
/// the result straight into a real syscall (as `_vfs_ipc_request` does) never
/// dereference it hosted, because the paired `rt_x86_syscall` stub below
/// fails closed before any kernel would read the pointer — see that
/// function's doc comment. Non-contiguous variants intentionally return 0
/// rather than a fabricated address: 0 is a safe, recognizable "no real
/// pointer" sentinel that callers already treat as invalid.
pub fn unsafe_addr_of(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("unsafe_addr_of requires 1 argument (ref)"));
    }
    let addr: u64 = match &args[0] {
        Value::ByteArray(v) | Value::FrozenByteArray(v) if !v.is_empty() => v.as_ptr() as u64,
        Value::Str(s) => {
            let bytes = s.as_str().as_bytes();
            if bytes.is_empty() {
                0
            } else {
                bytes.as_ptr() as u64
            }
        }
        _ => 0,
    };
    Ok(Value::UInt { value: addr, width: 64 })
}

/// Hosted `rt_x86_syscall(id, arg0, arg1, arg2, arg3, arg4) -> i64` —
/// baremetal SimpleOS userland (`src/os/userlib/syscall_raw.spl::syscall`)
/// declares this `@cfg(x86_64)` extern to emit a real `syscall` instruction
/// on freestanding builds; it had no interpreter binding at all, so any
/// hosted spec that reached it (e.g. `posix_dup2` -> `posix_close` ->
/// `_vfs_ipc_request`) died with `unknown extern function: rt_x86_syscall`.
/// See doc/08_tracking/bug/interpreter_extern_registry_gap_blocks_os_specs_2026-08-04.md.
///
/// There is no real SimpleOS kernel to trap into from a hosted process, and
/// issuing the literal `syscall` instruction here would invoke the HOST
/// OS's syscall table with attacker-controlled register contents — not a
/// safe stub. The honest hosted double is ENOSYS (-38): every caller in
/// `src/os/**` already treats a negative return as "this operation is
/// unavailable" and degrades gracefully (`_vfs_ipc_request` returns a
/// transport-failure reply; `fd_dup2`'s local table update does not depend
/// on the syscall succeeding), so specs that only assert local-state
/// effects pass unchanged.
pub fn rt_x86_syscall(_args: &[Value]) -> Result<Value, CompileError> {
    const ENOSYS: i64 = 38;
    Ok(Value::Int(-ENOSYS))
}

/// All-i64 bulk copy: `memcpy(addr + offset, src, len)`.
///
/// Callable from Simple as:
/// `rt_ptr_write_bytes_raw(addr: i64, offset: i64, src: i64, len: i64) -> i64`
/// The all-i64 signature is the point: it is JIT-linkable, so the call does not
/// cross the JIT->interpreter bridge that boxes a `[u8]` argument element by
/// element. Mirrors `rt_ptr_write_bytes_raw` in src/runtime/runtime_memory.c.
pub fn rt_ptr_write_bytes_raw(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_ptr_write_bytes_raw requires 4 arguments (addr, offset, src, len)",
        ));
    }
    let addr = args[0].as_int()?;
    let offset = args[1].as_int()?;
    let src = args[2].as_int()?;
    let len = args[3].as_int()?;
    if len == 0 {
        return Ok(Value::Int(0));
    }
    if addr <= 0 || src <= 0 || offset < 0 || len < 0 {
        return Err(CompileError::runtime(
            "rt_ptr_write_bytes_raw requires nonnull buffers, nonnegative offset, and nonnegative length",
        ));
    }
    unsafe {
        std::ptr::copy_nonoverlapping(
            src as usize as *const u8,
            (addr as usize as *mut u8).offset(offset as isize),
            len as usize,
        )
    };
    Ok(Value::Int(len))
}

/// Call a raw code address as a zero-argument function returning i64.
///
/// Callable from Simple as: `rt_call_ptr_0(addr: i64) -> i64`
/// The caller is responsible for the address being mapped executable; the
/// loader writes into an RW mapping and mprotects it RX before calling, so
/// W^X is preserved.
pub fn rt_call_ptr_0(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_call_ptr_0 requires 1 argument (addr)"));
    }
    let addr = args[0].as_int()?;
    if addr <= 0 {
        return Err(CompileError::runtime(
            "rt_call_ptr_0 received a null or invalid function address",
        ));
    }
    let f: extern "C" fn() -> i64 = unsafe { std::mem::transmute(addr as usize as *const ()) };
    Ok(Value::Int(f()))
}

fn call_ptr_args<const N: usize>(name: &str, args: &[Value]) -> Result<(i64, [i64; N]), CompileError> {
    if args.len() != N + 1 {
        return Err(CompileError::runtime(format!("{name} requires {} arguments", N + 1)));
    }
    let addr = args[0].as_int()?;
    let mut out = [0; N];
    for (index, value) in args[1..].iter().enumerate() {
        out[index] = value.as_int()?;
    }
    Ok((addr, out))
}

/// `rt_call_ptr_1(addr: i64, a1: i64) -> i64`
pub fn rt_call_ptr_1(args: &[Value]) -> Result<Value, CompileError> {
    let (addr, a) = call_ptr_args::<1>("rt_call_ptr_1", args)?;
    if addr <= 0 {
        return Err(CompileError::runtime(
            "rt_call_ptr_1 received a null or invalid function address",
        ));
    }
    let f: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(addr as usize as *const ()) };
    Ok(Value::Int(f(a[0])))
}

/// `rt_call_ptr_2(addr: i64, a1: i64, a2: i64) -> i64`
pub fn rt_call_ptr_2(args: &[Value]) -> Result<Value, CompileError> {
    let (addr, a) = call_ptr_args::<2>("rt_call_ptr_2", args)?;
    if addr <= 0 {
        return Err(CompileError::runtime(
            "rt_call_ptr_2 received a null or invalid function address",
        ));
    }
    let f: extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(addr as usize as *const ()) };
    Ok(Value::Int(f(a[0], a[1])))
}

/// `rt_call_ptr_3(addr: i64, a1: i64, a2: i64, a3: i64) -> i64`
pub fn rt_call_ptr_3(args: &[Value]) -> Result<Value, CompileError> {
    let (addr, a) = call_ptr_args::<3>("rt_call_ptr_3", args)?;
    if addr <= 0 {
        return Err(CompileError::runtime(
            "rt_call_ptr_3 received a null or invalid function address",
        ));
    }
    let f: extern "C" fn(i64, i64, i64) -> i64 = unsafe { std::mem::transmute(addr as usize as *const ()) };
    Ok(Value::Int(f(a[0], a[1], a[2])))
}

/// Fill memory with a byte value.
///
/// Callable from Simple as: `rt_memset(addr: i64, value: i64, n: i64) -> i64`
/// Returns the destination address.
pub fn rt_memset(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 3 {
        return Err(CompileError::runtime("rt_memset requires 3 arguments (addr, value, n)"));
    }
    let addr = args[0].as_int()? as usize;
    let value = args[1].as_int()? as u8;
    let n = args[2].as_int()? as usize;
    unsafe {
        std::ptr::write_bytes(addr as *mut u8, value, n);
    }
    Ok(Value::Int(addr as i64))
}

/// Copy memory from src to dst.
///
/// Callable from Simple as: `rt_memcpy(dst: i64, src: i64, n: i64) -> i64`
/// Returns the destination address.
pub fn rt_memcpy(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 3 {
        return Err(CompileError::runtime("rt_memcpy requires 3 arguments (dst, src, n)"));
    }
    let dst = args[0].as_int()? as usize;
    let src = args[1].as_int()? as usize;
    let n = args[2].as_int()? as usize;
    unsafe {
        std::ptr::copy_nonoverlapping(src as *const u8, dst as *mut u8, n);
    }
    Ok(Value::Int(dst as i64))
}

/// Reallocate memory
///
/// Callable from Simple as: `sys_realloc(ptr, old_size, new_size, align)`
///
/// # Arguments
/// * `args` - [ptr: [u8], old_size: usize, new_size: usize, align: usize]
///
/// # Returns
/// * New pointer as byte array
pub fn sys_realloc(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "sys_realloc requires 4 arguments (ptr, old_size, new_size, align)",
        ));
    }

    let ptr_val = args[0].as_int()?;
    let old_size = args[1].as_int()? as usize;
    let new_size = args[2].as_int()? as usize;
    let align = args[3].as_int()? as usize;

    let old_layout = std::alloc::Layout::from_size_align(old_size, align)
        .map_err(|_| CompileError::runtime("sys_realloc: invalid old size or alignment"))?;

    unsafe {
        let old_ptr = ptr_val as *mut u8;
        let new_ptr = std::alloc::realloc(old_ptr, old_layout, new_size);

        if new_ptr.is_null() {
            return Err(CompileError::runtime("sys_realloc: reallocation failed"));
        }

        Ok(Value::Int(new_ptr as i64))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn alloc(size: i64) -> i64 {
        rt_alloc(&[Value::Int(size)]).unwrap().as_int().unwrap()
    }

    fn map_contains(ptr: i64) -> bool {
        hosted_alloc_sizes()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .contains_key(&(ptr as usize))
    }

    #[test]
    fn rt_array_bytes_validate_accepts_packed_and_boxed_and_rejects_bad_elements() {
        let packed = Value::byte_array(vec![0, 127, 255]);
        assert_eq!(rt_array_bytes_validate(&[packed]).unwrap(), Value::Int(3));

        let boxed = Value::array(vec![Value::Int(1), Value::Int(255)]);
        assert_eq!(rt_array_bytes_validate(&[boxed]).unwrap(), Value::Int(2));

        let fixed = Value::fixed_size_array(2, vec![Value::Int(7), Value::Int(8)]).unwrap();
        assert_eq!(rt_array_bytes_validate(&[fixed]).unwrap(), Value::Int(2));

        let suffixed = Value::array(vec![
            Value::UInt { value: 0x53, width: 8 },
            Value::UInt { value: 0, width: 8 },
        ]);
        assert_eq!(rt_array_bytes_validate(&[suffixed]).unwrap(), Value::Int(2));

        let wide = Value::array(vec![Value::UInt { value: 256, width: 16 }]);
        assert_eq!(rt_array_bytes_validate(&[wide]).unwrap(), Value::Int(-22));

        let out_of_range = Value::array(vec![Value::Int(256)]);
        assert_eq!(rt_array_bytes_validate(&[out_of_range]).unwrap(), Value::Int(-22));

        let non_int = Value::array(vec![Value::Str("x".to_string().into())]);
        assert_eq!(rt_array_bytes_validate(&[non_int]).unwrap(), Value::Int(-22));

        assert_eq!(rt_array_bytes_validate(&[Value::Int(9)]).unwrap(), Value::Int(-22));
        assert!(rt_array_bytes_validate(&[]).is_err());
    }

    #[test]
    fn rt_array_bytes_copy_checked_copies_and_refuses_short_or_null_destinations() {
        let mut destination = vec![0u8; 4];
        // The buffer never reallocates, so this one-time raw pointer stays valid.
        let destination_ptr = destination.as_mut_ptr() as i64;

        let packed = Value::byte_array(vec![9, 8, 7]);
        let copied = rt_array_bytes_copy_checked(&[packed, Value::Int(destination_ptr), Value::Int(4)]).unwrap();
        assert_eq!(copied, Value::Int(3));
        assert_eq!(destination[..3], [9, 8, 7]);

        let short_capacity = rt_array_bytes_copy_checked(&[
            Value::byte_array(vec![1, 2, 3]),
            Value::Int(destination_ptr),
            Value::Int(2),
        ])
        .unwrap();
        assert_eq!(short_capacity, Value::Int(-22), "capacity < length refuses");

        let null_out =
            rt_array_bytes_copy_checked(&[Value::byte_array(vec![1]), Value::Int(0), Value::Int(1)]).unwrap();
        assert_eq!(null_out, Value::Int(-22), "NULL destination with len > 0 refuses");

        let invalid_source = rt_array_bytes_copy_checked(&[
            Value::array(vec![Value::Int(-1)]),
            Value::Int(destination_ptr),
            Value::Int(4),
        ])
        .unwrap();
        assert_eq!(invalid_source, Value::Int(-22), "unvalidated source refuses");
    }

    #[test]
    fn transient_promote_of_composite_requires_paused_scope() {
        // Same protocol as the C/Rust runtimes: false outside a paused scope.
        let composite = Value::array(vec![Value::Int(1)]);
        let promote = |v: &Value| rt_transient_heap_promote(&[v.clone()]).unwrap();
        assert_eq!(promote(&composite), Value::Bool(false), "no scope open");
        assert_eq!(rt_transient_array_scope_begin(&[]).unwrap(), Value::Bool(true));
        assert_eq!(promote(&composite), Value::Bool(false), "scope open but not paused");
        assert_eq!(rt_transient_array_scope_pause(&[]).unwrap(), Value::Bool(true));
        assert_eq!(promote(&composite), Value::Bool(true), "paused scope");
        assert_eq!(
            promote(&Value::Nil),
            Value::Bool(true),
            "nil owns nothing: no-op success, as in the runtimes"
        );
        assert_eq!(rt_transient_array_scope_end(&[]).unwrap(), Value::Bool(true));
        assert_eq!(promote(&composite), Value::Bool(false), "scope ended");
    }

    #[test]
    fn transient_array_scope_state_v1_tracks_begin_pause_end() {
        let state = || rt_transient_array_scope_state_v1(&[]).unwrap();
        assert_eq!(state(), Value::Int(0), "no scope open");
        assert_eq!(rt_transient_array_scope_begin(&[]).unwrap(), Value::Bool(true));
        assert_eq!(state(), Value::Int(1), "active");
        assert_eq!(rt_transient_array_scope_pause(&[]).unwrap(), Value::Bool(true));
        assert_eq!(state(), Value::Int(2), "paused");
        assert_eq!(rt_transient_array_scope_end(&[]).unwrap(), Value::Bool(true));
        assert_eq!(state(), Value::Int(0), "ended");
        assert!(rt_transient_array_scope_state_v1(&[Value::Int(1)]).is_err());
    }

    #[test]
    fn rt_alloc_records_size_metadata() {
        let ptr = alloc(64);
        assert_ne!(ptr, 0, "rt_alloc(64) must not fail");
        assert!(map_contains(ptr), "allocation must be recorded in the metadata map");
        let recorded = hosted_alloc_sizes()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&(ptr as usize))
            .copied();
        assert_eq!(recorded, Some(64));
        assert!(hosted_live_alloc_bytes() >= 64);
        rt_free(&[Value::Int(ptr)]).unwrap();
    }

    #[test]
    fn rt_free_releases_and_double_free_is_refused() {
        let ptr = alloc(128);
        assert_ne!(ptr, 0);
        let live_before_free = hosted_live_alloc_bytes();

        rt_free(&[Value::Int(ptr)]).unwrap();
        assert!(!map_contains(ptr), "freed pointer must leave the metadata map");
        // Counter drops by exactly this allocation's size relative to the
        // pre-free snapshot (other tests only add, never remove, our entry).
        assert!(hosted_live_alloc_bytes() <= live_before_free - 128);

        // Double free: pointer no longer in the map -> must be refused, not
        // crash. HARDEN is process-global (another test enables it); a block
        // that landed in its quarantine must instead be reported (todo 704),
        // including after concurrent frees evicted it (todo 698).
        let quarantined =
            quarantine_contains(ptr as usize) || harden_evicted_double_free_diagnostic(ptr as usize).is_some();
        let result = rt_free(&[Value::Int(ptr)]);
        assert_eq!(result.is_ok(), !quarantined, "double free outcome");
        assert!(!map_contains(ptr));
    }

    #[test]
    fn rt_free_refuses_foreign_pointer() {
        // A pointer rt_alloc never produced must not reach the allocator.
        let bogus = 0xDEAD_B000_i64;
        assert!(!map_contains(bogus));
        assert!(rt_free(&[Value::Int(bogus)]).is_ok());
    }

    #[test]
    fn rt_free_null_is_noop() {
        assert!(rt_free(&[Value::Int(0)]).is_ok());
    }

    #[test]
    fn memory_usage_is_positive() {
        // Hold a live hosted allocation so even the counter fallback is > 0.
        let ptr = alloc(4096);
        let usage = memory_usage(&[]).unwrap().as_int().unwrap();
        assert!(usage > 0, "memory_usage() must not report 0, got {usage}");
        rt_free(&[Value::Int(ptr)]).unwrap();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn memory_usage_reports_real_rss_on_linux() {
        let rss = process_rss_bytes().expect("statm RSS must parse on Linux");
        // Any live Rust test process is at least 1 MiB resident.
        assert!(rss > 1024 * 1024, "implausible RSS: {rss}");
        let usage = memory_usage(&[]).unwrap().as_int().unwrap() as usize;
        assert!(usage > 1024 * 1024);
    }

    #[test]
    fn mem_profile_capability_externs() {
        let version = rt_mem_profile_abi_version(&[]).unwrap().as_int().unwrap();
        assert_eq!(version, 1);
        let features = rt_mem_profile_features(&[]).unwrap().as_int().unwrap();
        assert_ne!(features & MEM_PROFILE_FEATURE_HEADER_BYTES, 0);
        assert_ne!(features & MEM_PROFILE_FEATURE_HOSTED_ALLOC_METADATA, 0);
        #[cfg(target_os = "linux")]
        assert_ne!(features & MEM_PROFILE_FEATURE_REAL_MEMORY_USAGE, 0);
    }

    #[test]
    fn transient_heap_promote_accepts_interpreter_owned_graphs() {
        // Interpreter-owned graphs are accepted inside a paused scope, the
        // only state in which the runtimes allow promotion at all.
        let graph = Value::array(vec![Value::Int(1)]);
        assert!(matches!(rt_transient_array_scope_begin(&[]), Ok(Value::Bool(true))));
        assert!(matches!(rt_transient_array_scope_pause(&[]), Ok(Value::Bool(true))));
        assert!(matches!(rt_transient_heap_promote(&[graph]), Ok(Value::Bool(true))));
        assert!(matches!(rt_transient_array_scope_end(&[]), Ok(Value::Bool(true))));
        // Integer carriers go straight to the runtime twin, which (since the
        // 2026-10-22 scalar exemption in value/collections.rs) treats a
        // non-heap scalar as a no-op success, outside any scope too.
        assert!(matches!(
            rt_transient_heap_promote(&[Value::Int(0)]),
            Ok(Value::Bool(true))
        ));
        assert!(matches!(
            rt_transient_heap_promote(&[Value::UInt { value: 0, width: 64 }]),
            Ok(Value::Bool(true))
        ));
        assert!(rt_transient_heap_promote(&[]).is_err());
    }

    #[test]
    fn transient_heap_promote_nil_is_noop_success_in_any_scope_state() {
        // Mirrors value/collections.rs: nil owns no transient state.
        assert!(matches!(
            rt_transient_heap_promote(&[Value::Nil]),
            Ok(Value::Bool(true))
        ));
        assert!(matches!(rt_transient_array_scope_begin(&[]), Ok(Value::Bool(true))));
        assert!(matches!(rt_transient_array_scope_pause(&[]), Ok(Value::Bool(true))));
        assert!(matches!(
            rt_transient_heap_promote(&[Value::Nil]),
            Ok(Value::Bool(true))
        ));
        assert!(matches!(rt_transient_array_scope_end(&[]), Ok(Value::Bool(true))));
    }

    #[test]
    fn transient_scope_operations_reject_extra_arguments() {
        let extra = [Value::Int(1)];
        assert!(rt_transient_array_scope_begin(&extra).is_err());
        assert!(rt_transient_array_scope_pause(&extra).is_err());
        assert!(rt_transient_array_scope_end(&extra).is_err());
    }

    #[test]
    fn heap_metrics_reject_abi_misuse_without_hiding_genuine_zero() {
        let extra = [Value::Int(1)];
        assert!(rt_heap_registry_count(&extra).is_err());
        assert!(rt_heap_live_bytes(&extra).is_err());
        assert!(rt_heap_aux_live_bytes(&extra).is_err());
        assert!(rt_heap_array_capacity_bytes(&extra).is_err());
        assert!(rt_heap_live_bytes_by_kind(&[]).is_err());
        assert!(rt_heap_live_count_by_kind(&[Value::Bool(false)]).is_err());
        assert!(matches!(
            rt_heap_live_count_by_kind(&[Value::Int(i64::MAX)]),
            Ok(Value::Int(0))
        ));
    }

    #[test]
    fn memory_attribution_handlers_reject_fabricated_defaults() {
        assert!(rt_mem_attr_enabled(&[Value::Int(1)]).is_err());
        assert!(rt_mem_attr_set_owner(&[]).is_err());
        assert!(rt_mem_attr_set_owner(&[Value::Bool(false)]).is_err());
        assert!(rt_mem_attr_report(&[]).is_err());
        assert!(rt_mem_attr_report(&[Value::Bool(false)]).is_err());
        assert!(rt_mem_attr_report_print(&[]).is_err());
    }

    #[test]
    fn memory_profile_handlers_reject_extra_arguments() {
        let extra = [Value::Int(1)];
        assert!(rt_mem_harden_check(&extra).is_err());
        assert!(rt_mem_guard_stats(&extra).is_err());
        assert!(rt_mem_profile_abi_version(&extra).is_err());
        assert!(rt_mem_profile_features(&extra).is_err());
    }

    // ========================================================================
    // HARDEN mode (SIMPLE_MEM_HARDEN=1): quarantine + poison-on-free (M2 §3)
    // ========================================================================

    #[test]
    fn harden_quarantine_catches_write_after_free() {
        mem_harden_enable();
        let ptr = alloc(64);
        assert_ne!(ptr, 0);
        assert!(!quarantine_contains(ptr as usize), "not quarantined before free");

        rt_free(&[Value::Int(ptr)]).unwrap();
        // Freed pointer must be gone from the live map (same observable
        // contract as the non-harden path) but the block itself is NOT
        // really deallocated yet — it sits in the quarantine ring.
        assert!(!map_contains(ptr), "freed pointer must leave the live metadata map");
        assert!(
            quarantine_contains(ptr as usize),
            "freed block must enter the quarantine ring"
        );

        // Read-after-free: the block is poisoned (0xDE), not garbage/reused.
        let byte = unsafe { std::ptr::read(ptr as *const u8) };
        assert_eq!(
            byte, HARDEN_POISON_BYTE,
            "quarantined block must read as poison before tampering"
        );
        assert_eq!(
            rt_mem_harden_check(&[]).unwrap().as_int().unwrap(),
            0,
            "untouched quarantine must report clean"
        );

        // Write-after-free: tamper one byte through the stale pointer.
        unsafe {
            std::ptr::write(ptr as *mut u8, 0x41);
        }
        let tampered = rt_mem_harden_check(&[]).unwrap().as_int().unwrap();
        assert!(
            tampered >= 1,
            "rt_mem_harden_check must report >=1 tampered block, got {tampered}"
        );

        // Double free of a quarantined (not really-freed) block must fail
        // loudly (todo 704) -- the production build prints this diagnostic
        // and exits HARDEN_DOUBLE_FREE_EXIT; the test build returns it.
        let err = rt_free(&[Value::Int(ptr)]).expect_err("double free must be reported");
        assert!(
            format!("{err:?}").contains("SIMPLE_MEM_HARDEN: double free"),
            "diagnostic must name the double free: {err:?}"
        );
    }

    #[test]
    fn harden_reports_double_free_after_quarantine_eviction() {
        // Mirrors src/runtime/test/rt_mem_harden_evicted_double_free_selfcheck.c
        // (todo 698): free a block, free more than QUARANTINE_MAX_SLOTS
        // others so the ring evicts (really deallocates) it, then free it
        // again. All churn blocks are allocated BEFORE the first free, so no
        // rt_alloc in this test can reuse the evicted address.
        mem_harden_enable();
        let victim = alloc(48);
        let churn: Vec<i64> = (0..QUARANTINE_MAX_SLOTS + 8).map(|_| alloc(32)).collect();
        assert_ne!(victim, 0);
        rt_free(&[Value::Int(victim)]).unwrap();
        for p in &churn {
            rt_free(&[Value::Int(*p)]).unwrap();
        }
        assert!(
            !quarantine_contains(victim as usize),
            "victim must have left the quarantine ring"
        );
        // A concurrently running test's rt_alloc may have been handed the
        // evicted address back; that free would be legitimate (the reuse
        // window is inherent to raw pointers, as in the C runtime).
        if map_contains(victim) {
            return;
        }
        let err = rt_free(&[Value::Int(victim)]).expect_err("evicted double free must be reported");
        let text = format!("{err:?}");
        assert!(text.contains("SIMPLE_MEM_HARDEN: double free"), "{text}");
        assert!(text.contains("left the quarantine ring"), "{text}");
    }

    #[test]
    fn harden_quarantine_reuse_impossible_before_eviction() {
        mem_harden_enable();
        let ptr = alloc(32);
        rt_free(&[Value::Int(ptr)]).unwrap();
        // A fresh allocation of the same size must not reuse the still-quarantined
        // block's address — the real `dealloc` for it has not happened yet, so
        // the system allocator cannot have handed the address back out.
        let ptr2 = alloc(32);
        assert_ne!(ptr, 0);
        assert_ne!(ptr2, 0);
        assert_ne!(
            ptr, ptr2,
            "quarantined block's address must not be reused before ring eviction"
        );
        rt_free(&[Value::Int(ptr2)]).unwrap();
    }

    // ========================================================================
    // GUARD mode (SIMPLE_MEM_GUARD_RATE=N): sampled guard-paged slots (M2 §1-2)
    // ========================================================================

    #[test]
    fn rt_mem_guard_stats_extern_returns_a_count() {
        // Off by default (no env set in this process): count is a
        // non-negative counter, and calling the extern never panics/errors.
        // (mem_guard's own unit tests cover the sampled-alloc bookkeeping in
        // detail; this just exercises the extern wiring end to end.)
        let count = rt_mem_guard_stats(&[]).unwrap().as_int().unwrap();
        assert!(count >= 0);
    }

    #[test]
    fn raw_function_calls_reject_null_without_fabricating_zero() {
        assert!(rt_call_ptr_0(&[Value::Int(0)]).is_err());
        assert!(rt_call_ptr_1(&[Value::Int(0), Value::Int(1)]).is_err());
        assert!(rt_call_ptr_2(&[Value::Int(0), Value::Int(1), Value::Int(2)]).is_err());
        assert!(rt_call_ptr_3(&[Value::Int(0), Value::Int(1), Value::Int(2), Value::Int(3),]).is_err());
    }

    #[test]
    fn memory_barriers_match_native_arity_and_unit_result() {
        for barrier in [rt_memory_barrier, rt_load_barrier, rt_store_barrier] {
            assert_eq!(barrier(&[]).unwrap(), Value::Nil);
            assert!(barrier(&[Value::Int(0)]).is_err());
        }
    }

    #[test]
    fn raw_function_call_argument_shape_is_exact() {
        assert!(rt_call_ptr_1(&[Value::Int(1)]).is_err());
        assert!(rt_call_ptr_1(&[Value::Int(1), Value::Int(2), Value::Int(3)]).is_err());
    }

    #[test]
    fn raw_integer_function_calls_preserve_legitimate_zero_and_arguments() {
        extern "C" fn zero() -> i64 {
            0
        }
        extern "C" fn add_one(value: i64) -> i64 {
            value + 1
        }
        extern "C" fn add_two(left: i64, right: i64) -> i64 {
            left + right
        }
        extern "C" fn add_three(a: i64, b: i64, c: i64) -> i64 {
            a + b + c
        }

        assert_eq!(
            rt_call_ptr_0(&[Value::Int(zero as usize as i64)])
                .unwrap()
                .as_int()
                .unwrap(),
            0
        );
        assert_eq!(
            rt_call_ptr_1(&[Value::Int(add_one as usize as i64), Value::Int(8)])
                .unwrap()
                .as_int()
                .unwrap(),
            9
        );
        assert_eq!(
            rt_call_ptr_2(&[Value::Int(add_two as usize as i64), Value::Int(8), Value::Int(13),])
                .unwrap()
                .as_int()
                .unwrap(),
            21
        );
        assert_eq!(
            rt_call_ptr_3(&[
                Value::Int(add_three as usize as i64),
                Value::Int(8),
                Value::Int(13),
                Value::Int(21),
            ])
            .unwrap()
            .as_int()
            .unwrap(),
            42
        );
    }

    #[test]
    fn raw_pointer_writes_reject_invalid_descriptors_and_write_exact_widths() {
        for write in [rt_ptr_write_u8, rt_ptr_write_i16, rt_ptr_write_i32, rt_ptr_write_i64] {
            assert!(write(&[Value::Int(0), Value::Int(0), Value::Int(1)]).is_err());
            assert!(write(&[Value::Int(1), Value::Int(-1), Value::Int(1)]).is_err());
        }

        let mut bytes = [0u8; 16];
        let address = bytes.as_mut_ptr() as usize as i64;
        rt_ptr_write_u8(&[Value::Int(address), Value::Int(0), Value::Int(0xab)]).unwrap();
        rt_ptr_write_i16(&[Value::Int(address), Value::Int(2), Value::Int(0x1234)]).unwrap();
        rt_ptr_write_i32(&[Value::Int(address), Value::Int(4), Value::Int(0x1234_5678)]).unwrap();
        rt_ptr_write_i64(&[Value::Int(address), Value::Int(8), Value::Int(0x0102_0304_0506_0708)]).unwrap();
        assert_eq!(bytes[0], 0xab);
        assert_eq!(i16::from_ne_bytes(bytes[2..4].try_into().unwrap()), 0x1234);
        assert_eq!(i32::from_ne_bytes(bytes[4..8].try_into().unwrap()), 0x1234_5678);
        assert_eq!(
            i64::from_ne_bytes(bytes[8..16].try_into().unwrap()),
            0x0102_0304_0506_0708
        );
    }

    #[test]
    fn raw_pointer_reads_reject_invalid_descriptors_and_read_unaligned_widths() {
        for read in [rt_ptr_read_u8, rt_ptr_read_i32, rt_ptr_read_i64] {
            assert!(read(&[Value::Int(0), Value::Int(0)]).is_err());
            assert!(read(&[Value::Int(1), Value::Int(-1)]).is_err());
        }

        let bytes: [u8; 13] = [
            0xff, 0x78, 0x56, 0x34, 0x12, 0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01,
        ];
        let address = bytes.as_ptr() as usize as i64;
        assert_eq!(
            rt_ptr_read_u8(&[Value::Int(address), Value::Int(0)])
                .unwrap()
                .as_int()
                .unwrap(),
            0xff
        );
        assert_eq!(
            rt_ptr_read_i32(&[Value::Int(address), Value::Int(1)])
                .unwrap()
                .as_int()
                .unwrap(),
            0x1234_5678
        );
        assert_eq!(
            rt_ptr_read_i64(&[Value::Int(address), Value::Int(5)])
                .unwrap()
                .as_int()
                .unwrap(),
            0x0102_0304_0506_0708
        );
    }

    #[test]
    fn raw_pointer_bulk_copy_distinguishes_empty_success_from_invalid_descriptors() {
        assert_eq!(
            rt_ptr_write_bytes_raw(&[Value::Int(0), Value::Int(0), Value::Int(0), Value::Int(0),])
                .unwrap()
                .as_int()
                .unwrap(),
            0
        );
        assert!(rt_ptr_write_bytes_raw(&[Value::Int(0), Value::Int(0), Value::Int(1), Value::Int(1),]).is_err());

        let source = [1u8, 2, 3, 4];
        let mut destination = [0u8; 4];
        let written = rt_ptr_write_bytes_raw(&[
            Value::Int(destination.as_mut_ptr() as usize as i64),
            Value::Int(0),
            Value::Int(source.as_ptr() as usize as i64),
            Value::Int(source.len() as i64),
        ])
        .unwrap()
        .as_int()
        .unwrap();
        assert_eq!(written, 4);
        assert_eq!(destination, source);
    }

    #[test]
    fn mmio_rejects_null_and_misaligned_addresses_before_volatile_access() {
        assert!(rt_mmio_read_u8(&[Value::Int(0)]).is_err());
        assert!(rt_mmio_write_u32(&[Value::Int(-1), Value::Int(1)]).is_err());
        assert!(rt_mmio_read_u16(&[Value::Int(3)]).is_err());
        assert!(rt_mmio_write_u32(&[Value::Int(6), Value::Int(1)]).is_err());

        let mut value = 0x1234_5678u32;
        let address = (&mut value as *mut u32) as usize as i64;
        assert_eq!(
            rt_mmio_read_u32(&[Value::Int(address)]).unwrap().as_int().unwrap(),
            0x1234_5678
        );
        rt_mmio_write_u32(&[Value::Int(address), Value::Int(0x7654_3210)]).unwrap();
        assert_eq!(value, 0x7654_3210);
    }

    #[test]
    fn volatile_rejects_null_and_misaligned_addresses_before_access() {
        assert!(rt_volatile_read_u8(&[Value::Int(0)]).is_err());
        assert!(rt_volatile_write_u64(&[Value::Int(-1), Value::Int(1)]).is_err());
        assert!(rt_volatile_read_u16(&[Value::Int(3)]).is_err());
        assert!(rt_volatile_write_u32(&[Value::Int(6), Value::Int(1)]).is_err());

        let mut value = 0x1234_5678u32;
        let address = (&mut value as *mut u32) as usize as i64;
        assert_eq!(
            rt_volatile_read_u32(&[Value::Int(address)]).unwrap().as_int().unwrap(),
            0x1234_5678
        );
        rt_volatile_write_u32(&[Value::Int(address), Value::Int(0x7654_3210)]).unwrap();
        assert_eq!(value, 0x7654_3210);
    }
}

/// Raw runtime handle carried by an interpreter value, or None for interpreter
/// composites (Arc/owned Rust values that the runtime rc table never owns).
fn rc_runtime_handle(name: &str, args: &[Value]) -> Result<Option<simple_runtime::value::RuntimeValue>, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(format!("{name} requires 1 argument (value)")));
    }
    Ok(match &args[0] {
        Value::Int(raw) => Some(simple_runtime::value::RuntimeValue::from_raw(*raw as u64)),
        Value::UInt { value, .. } => Some(simple_runtime::value::RuntimeValue::from_raw(*value)),
        _ => None,
    })
}

/// Object-graph refcount (BSM P4): interpreter composites are not rc roots,
/// so share/retain/release answer false and count/graph_bytes answer -1.
pub fn rt_rc_share(args: &[Value]) -> Result<Value, CompileError> {
    let handle = rc_runtime_handle("rt_rc_share", args)?;
    Ok(Value::Bool(
        handle.is_some_and(|v| simple_runtime::value::rt_rc_share(v)),
    ))
}

pub fn rt_rc_retain(args: &[Value]) -> Result<Value, CompileError> {
    let handle = rc_runtime_handle("rt_rc_retain", args)?;
    Ok(Value::Bool(
        handle.is_some_and(|v| simple_runtime::value::rt_rc_retain(v)),
    ))
}

pub fn rt_rc_release(args: &[Value]) -> Result<Value, CompileError> {
    let handle = rc_runtime_handle("rt_rc_release", args)?;
    Ok(Value::Bool(
        handle.is_some_and(|v| simple_runtime::value::rt_rc_release(v)),
    ))
}

pub fn rt_rc_count(args: &[Value]) -> Result<Value, CompileError> {
    let handle = rc_runtime_handle("rt_rc_count", args)?;
    Ok(Value::Int(handle.map_or(-1, |v| simple_runtime::value::rt_rc_count(v))))
}

pub fn rt_heap_graph_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let handle = rc_runtime_handle("rt_heap_graph_bytes", args)?;
    Ok(Value::Int(
        handle.map_or(-1, |v| simple_runtime::value::rt_heap_graph_bytes(v)),
    ))
}
