//! Level-gated hot-path counters for the AST interpreter (default OFF).
//!
//! Enable with `SIMPLE_PERF_COUNTERS=1`; a one-line-per-counter report is
//! written to stderr (or to `SIMPLE_PERF_COUNTERS_OUT`) at process exit.
//! Off-path cost is a single relaxed atomic load + branch.

use std::sync::atomic::{AtomicBool, AtomicU64, AtomicU8, Ordering};

const UNKNOWN: u8 = 0;
const OFF: u8 = 1;
const ON: u8 = 2;
static STATE: AtomicU8 = AtomicU8::new(UNKNOWN);
static ATEXIT_REGISTERED: AtomicBool = AtomicBool::new(false);

macro_rules! counters {
    ($($name:ident),* $(,)?) => {
        $(pub static $name: AtomicU64 = AtomicU64::new(0);)*
        fn render_rows() -> Vec<(&'static str, u64)> {
            vec![$((stringify!($name), $name.load(Ordering::Relaxed))),*]
        }
    };
}

counters!(
    // Module-owned call path (exec_function_with_values_and_writeback_inner,
    // the overload every imported function dispatches through) and the
    // shared execute_function_body: call count plus nanoseconds per phase.
    // Added 2026-11-07 to locate a measured 12-16 us per owned call
    // (`min_i64(i, 7)` from std.common.math: 15.5 us vs 35 ns for a
    // same-file fn) — doc/08_tracking/bug/seed_per_call_env_rebuild_o_globals_regression_2026-08-21.md
    OWNED_CALLS,
    OWNED_NS_PUBLISH_REPOINT,
    OWNED_NS_SCOPE,
    OWNED_NS_ARG_PLACES,
    OWNED_NS_BIND,
    OWNED_NS_PARK,
    OWNED_NS_BODY,
    OWNED_NS_SYNC,
    OWNED_NS_WRITEBACK,
    OWNED_NS_RESTORE,
    OWNED_NS_BORROW_WB,
    // evaluate_call (interpreter_call/mod.rs) priority ladder for an
    // identifier callee, nanoseconds per rung, plus call_extern_function's
    // argument evaluation vs. dispatch. Added 2026-11-07: `math_min_i64(i, 7)`
    // called from `main` measured 6.6 us, and a one-line fn wrapping it 13.7 us.
    EVALCALL_IDENT_CALLS,
    EVALCALL_NS_P1_EXTERN_CHECK,
    EVALCALL_NS_P1_EXTERN_CALL,
    EVALCALL_NS_P2_BUILTIN,
    EVALCALL_NS_P3_BDD,
    EVALCALL_NS_P39_LOCAL,
    EVALCALL_NS_P4_OVERLOADS,
    EVALCALL_NS_P45_DECORATED,
    EVALCALL_NS_P49_ENV_SHADOW,
    EVALCALL_NS_P5_FLAT_EXEC,
    EXTERN_CALLS,
    EXTERN_NS_ARGS,
    EXTERN_NS_DISPATCH,
    BODY_CALLS,
    BODY_NS_PRELUDE,
    BODY_NS_MARK_LOCALS,
    BODY_NS_EXEC_BLOCK,
    BODY_NS_EPILOGUE,
    // copy_value_type_in_place (argument binding, value-type struct copy)
    VT_CALLS,
    VT_ARRAY_ELEMS_SCANNED,
    VT_ARRAY_CLONES,
    VT_ARRAY_ELEMS_CLONED,
    VT_OBJECT_FIELD_CLONES,
    // identifier-receiver array mutation (arr.push(x) and friends)
    ARR_MUT_CALLS,
    ARR_MUT_COW_CLONES,
    ARR_MUT_COW_ELEMS_CLONED,
    // identifier-receiver array element store (`arr[i] = v`, node_exec.rs):
    // in-place stores of an owned module global vs. generic-path deep copies
    INDEX_STORE_GLOBAL_IN_PLACE,
    INDEX_STORE_COW_CLONES,
    INDEX_STORE_COW_ELEMS_CLONED,
    // identifier-receiver dict mutation (d.insert(k, v) / d.remove(k) and friends)
    DICT_MUT_CALLS,
    DICT_MUT_COW_CLONES,
    DICT_MUT_COW_ENTRIES_CLONED,
    // object-field array mutation (obj.field.push(x) / self.field.push(x))
    SELF_FIELD_ARR_MUT_CALLS,
    SELF_FIELD_ARR_COW_CLONES,
    SELF_FIELD_ARR_COW_ELEMS_CLONED,
    // filter_functions_from_value: imported-module dict rebuilt vs memo hit
    // steal_owned_global (promotion-time unique ownership of a global collection)
    STEAL_OK,
    STEAL_NO_BINDING,
    STEAL_OUTER_SHARED,
    STEAL_INNER_SHARED,
    STEAL_MISSING,
    STEAL_MISMATCH,
    // park_written_back_arguments (caller handle released across a nested call)
    PARK_ARG_OK,
    PARK_ARG_RESTORED,
    // f(obj.field) write-back: object field-map copy-on-write against a handle
    // the suspended caller frame is about to overwrite (dead alias).
    FIELD_WRITEBACK_CALLS,
    FIELD_WRITEBACK_MAP_CLONES,
    FILTERED_DICT_BUILDS,
    FILTERED_DICT_HITS,
    // import-resolution probe file reads (see module_cache::probe_source_cached)
    PROBE_SOURCE_READS,
    PROBE_SOURCE_HITS,
    // imported-module AST memo (hir::lower::import_loader::parsed_imported_module):
    // parses/hits ATTRIBUTED TO THE HIR LANE, i.e. the fills that lane caused.
    IMPORT_AST_PARSES,
    IMPORT_AST_HITS,
    // cross-lane source+AST cache (module_cache::shared_source). PARSES counts
    // physical files read+parsed once for every lane; HITS counts every lookup
    // served from it. The interpreter counters below split its own consumption:
    // AST_REUSE borrowed the shared parse, PARSES had to parse its own source
    // because host `@cfg` stripping changed the bytes.
    SHARED_SRC_PARSES,
    SHARED_SRC_HITS,
    // entries the module loader seeded with its own parse (module_cache::shared_source_seed)
    SHARED_SRC_SEEDS,
    INTERP_MODULE_AST_REUSE,
    // AST_REUSEs that took the cache's AST by ownership instead of cloning it
    // (module_cache::take_shared_ast).
    INTERP_MODULE_AST_TAKEN,
    INTERP_MODULE_PARSES,
    // place-receiver mutation (`self.inner.xs.push(x)`, `rows[i].push(x)`,
    // `self.d.insert(k, v)`, `arr[i].inc()`) — the in-place kernel in
    // interpreter_helpers/patterns.rs::try_place_mutation_in_place.
    PLACE_MUT_CALLS,
    PLACE_MUT_COW_CLONES,
    PLACE_MUT_COW_ELEMS_CLONED,
    // numbered-layer-directory memos (module_resolver::resolution)
    NUMBERED_DIR_MISSES,
    NUMBERED_DIR_HITS,
    SEGMENT_WITHIN_NUMBERED_MISSES,
    SEGMENT_WITHIN_NUMBERED_HITS,
    // while-loop iterations executed by an inline-integer fast path instead of
    // the generic AST walk (interpreter_control.rs: the one-arg/two-arg helper
    // matchers and the generalised inline-expression matcher). Bumped once per
    // loop with the iteration count, so it is free in the hot loop.
    //
    // This is also the observable that makes those fast paths diagnosable. A
    // matched loop used to touch no counter at all, so the process emitted NO
    // `interp-perf-counters:` block, and "no block" had to be read as "a fast
    // path ran" -- see the hazard section of
    // doc/08_tracking/bug/interpreter_while_loop_fast_path_shape_cliff_2026-09-12.md.
    // Now a matched loop reports the iterations it accelerated.
    WHILE_INLINE_INT_ITERS,
    // block-scope shadow bookkeeping (interpreter/block_exec.rs:
    // capture_node_scope_shadows / restore_block_scope_shadows). Every
    // execution of a block that directly declares a `var`/`val`/`const`/
    // `static` pays this, which for a loop body means once per iteration --
    // measured, on child USER CPU time, at ~250 ns/iteration on top of the same
    // body with the temporary hoisted out of the loop, i.e. about 20% of a
    // ~1,170 ns generic iteration. (Wall clock on the measuring host does not
    // survive its own control; see
    // doc/08_tracking/bug/perf_wall_clock_ratio_unmeasurable_on_loaded_host_2026-09-13.md.)
    // NAMES counts names captured; OWNER_WRITES and
    // OWNER_PROBES count the module-global-store accesses that only a name
    // aliasing a module global needs. They are the observable that makes the
    // per-name bookkeeping countable from a spec instead of asserted, and they
    // fail a spec closed when the block-scope path is not entered at all.
    BLOCK_SHADOW_NAMES,
    BLOCK_SHADOW_OWNER_WRITES,
    BLOCK_SHADOW_OWNER_PROBES,
    // CowEnv declared narrow-int / `T?` table (todo 896): TABLE_ALLOCS counts
    // per-frame table boxes, KEY_INSERTS counts new name slots. Re-binding a
    // name in a loop body must leave KEY_INSERTS flat.
    DECLARED_WIDTH_TABLE_ALLOCS,
    DECLARED_WIDTH_KEY_INSERTS,
    // retention bounds on the loader memos (module_cache, bounded_cache).
    // EVICTIONS counts entries dropped to stay under the limit; PINNED_SKIPS
    // counts enforcement passes that could free nothing because every
    // over-limit candidate was still borrowed (the cache then stays OVER its
    // limit rather than freeing a live entry); RETAINED_MAX is a high-water
    // entry count, written with `set_max`, not `bump`.
    PARSED_SOURCE_EVICTIONS,
    PARSED_SOURCE_PINNED_SKIPS,
    PARSED_SOURCE_RETAINED_MAX,
    PROBE_SOURCE_EVICTIONS,
    PROBE_SOURCE_PINNED_SKIPS,
    PROBE_SOURCE_RETAINED_MAX,
    PATH_KEY_EVICTIONS,
    PATH_KEY_PINNED_SKIPS,
    PATH_KEY_RETAINED_MAX,
    FILTERED_DICT_EVICTIONS,
    FILTERED_DICT_PINNED_SKIPS,
    FILTERED_DICT_RETAINED_MAX,
    // --- owned-receiver method call (`obj.m(a, b)` on a class instance) ---
    // The most frequent interpreted shape in src/lib/common (21,601 call sites
    // measured 2026-09-13). CALLS counts dispatches through the owned-receiver
    // kernel; the other two count per-call work that kernel used to REPEAT, so a
    // change that reintroduces it is visible as a COUNT and not only as a time —
    // which matters because wall-clock ratios do not survive this host.
    MECALL_CALLS,
    // Class/impl method-table probes (`lookup_class_method_index` /
    // `lookup_impl_method_index`). Was 2 per owned-receiver call: an
    // existence pre-check made before the receiver could be taken out of its
    // slot, then the identical lookup again inside the executor. The resolved
    // method is now threaded through, so this tracks MECALL_CALLS.
    MECALL_METHOD_LOOKUPS,
    // Owned `String` copies allocated per owned-receiver call: the frame's
    // `"self"` key, the self object's class name, and the receiver's own name
    // for the write-back pair. The pre-change kernel allocated a FOURTH, a
    // `class.clone()` whose only job was to carry the class name across the
    // `env.remove` that the borrow checker forced — deleted by resolving the
    // method under the same borrow.
    MECALL_STRING_ALLOCS,
    // Heap-allocating temporary CONTAINERS built per owned-receiver call while
    // binding arguments and writing mutated container arguments back: a
    // `Vec<&Parameter>` of the bindable parameters, a `Vec<Option<Value>>` of
    // routed values, and a second `Vec<&Parameter>` on the write-back side —
    // three per call, none of which survives the call, and all three of which a
    // wholly-positional call (the overwhelmingly common spelling) needs for
    // nothing. Counted, not just timed, because a per-call saving of this size
    // sits below this host's measurement noise while being exactly reproducible
    // as a COUNT.
    //
    // Reading the number: three per call before; **zero** now on the positional
    // path, and **two** on the labelled/default path, whose routing still needs
    // the parameter list and the routed-value slots. The write-back's vector is
    // gone in both cases — it is an iterator now.
    MECALL_CONTAINER_ALLOCS,
    // call-entry publish of a frame's global aliases
    // (interpreter_call/core/function_exec.rs::publish_live_bound_globals,
    // reached from `publish_and_repoint` on EVERY call out of a frame).
    //
    // These make the caller-frame-width term of the per-call cost countable.
    // PERF-7 measured the cost of a method call growing by ~650 ns for 20
    // extra locals in the CALLER and could not isolate the mechanism
    // (doc/08_tracking/bug/interpreter_per_call_cost_grows_with_caller_frame_width_2026-09-13.md).
    // SCANNED is the bound publish candidates this scan visits per call
    // (CowEnv::bound_publish_candidate_entries). If it tracks the caller's
    // width or module global count, the scan is the mechanism. NONLOCAL is the
    // `nonlocal_overlay` superset width, the pre-2026-11-27 scan basis, kept
    // as the comparison signal: a module-level caller frame's superset holds
    // every declared global, so NONLOCAL >> SCANNED there is the O(module
    // globals)-per-call defect made countable. PUBLISHED is the entries
    // actually written to the global store, i.e. the work the scan exists to
    // do.
    PUBLISH_GLOBALS_CALLS,
    PUBLISH_GLOBALS_SCANNED,
    PUBLISH_GLOBALS_NONLOCAL,
    PUBLISH_GLOBALS_PUBLISHED,
);

#[inline(always)]
pub fn enabled() -> bool {
    match STATE.load(Ordering::Relaxed) {
        OFF => false,
        ON => true,
        _ => init(),
    }
}

#[cold]
fn init() -> bool {
    let on = std::env::var("SIMPLE_PERF_COUNTERS").is_ok_and(|v| !v.is_empty() && v != "0");
    if on && !ATEXIT_REGISTERED.swap(true, Ordering::Relaxed) {
        #[cfg(unix)]
        unsafe {
            libc::atexit(dump_at_exit);
            libc::signal(libc::SIGTERM, dump_on_signal as *const () as libc::sighandler_t);
            libc::signal(libc::SIGINT, dump_on_signal as *const () as libc::sighandler_t);
        }
        // `libc` is a cfg(unix)-only dependency of this crate, so the call
        // above cannot compile on Windows. atexit itself is standard C and the
        // MSVC CRT exports it, so declare it directly rather than dropping the
        // feature: SIMPLE_PERF_COUNTERS is a documented debugging tool
        // (.claude/rules/commands.md) and a silently-inert counter dump would
        // be worse than none.
        #[cfg(not(unix))]
        unsafe {
            extern "C" {
                fn atexit(cb: extern "C" fn()) -> i32;
            }
            atexit(dump_at_exit);
        }
    }
    STATE.store(if on { ON } else { OFF }, Ordering::Relaxed);
    on
}

/// Force the gate on/off regardless of `SIMPLE_PERF_COUNTERS` (mechanism
/// tests: the gate is latched on first use, so an env var set after another
/// test already ran in the same process would be ignored).
pub fn set_enabled(on: bool) {
    STATE.store(if on { ON } else { OFF }, Ordering::Relaxed);
}

/// Attribution trace for the hot counters (default OFF): with
/// `SIMPLE_PERF_COUNTERS_TRACE=<min_len>` each COW clone or value-type scan of an
/// array of at least `min_len` elements logs one stderr line naming the
/// receiver/parameter, so a counter that grows quadratically can be tied to the
/// Simple-level variable that causes it.
pub fn trace_min_len() -> u64 {
    static MIN: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *MIN.get_or_init(|| {
        std::env::var("SIMPLE_PERF_COUNTERS_TRACE")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0)
    })
}

pub fn trace_array(site: &str, name: &str, len: usize) {
    if enabled() {
        let min = trace_min_len();
        if min > 0 && len as u64 >= min {
            eprintln!("[perf-trace] {site} name={name} len={len}");
        }
    }
}

#[inline(always)]
pub fn bump(counter: &AtomicU64, by: u64) {
    if enabled() {
        counter.fetch_add(by, Ordering::Relaxed);
    }
}

/// Start of a timed phase: `None` (no clock read) unless the counters are on.
#[inline(always)]
pub fn phase_start() -> Option<std::time::Instant> {
    if enabled() {
        Some(std::time::Instant::now())
    } else {
        None
    }
}

/// Add the nanoseconds since `start` to `counter`; nothing when `start` is
/// `None`. Pairs with `phase_start` so an OFF run never reads the clock.
#[inline(always)]
pub fn phase_end(counter: &AtomicU64, start: Option<std::time::Instant>) {
    if let Some(start) = start {
        counter.fetch_add(start.elapsed().as_nanos() as u64, Ordering::Relaxed);
    }
}

/// Raise `counter` to `value` if `value` is larger, for high-water marks such
/// as `*_RETAINED_MAX`. Adding these with `bump` would report the sum of every
/// sample, which is meaningless for a maximum.
#[inline(always)]
pub fn set_max(counter: &AtomicU64, value: u64) {
    if enabled() {
        counter.fetch_max(value, Ordering::Relaxed);
    }
}

/// Dump on SIGTERM/SIGINT as well as at exit.
///
/// `atexit` never runs when the process is killed by a signal, and the
/// workloads these counters are most useful on are exactly the ones that get
/// killed by a `timeout` budget. Only installed when `SIMPLE_PERF_COUNTERS`
/// is set, so the default path is unchanged. The handler allocates, which is
/// not async-signal-safe in general; that is acceptable for an opt-in
/// diagnostic whose next action is to terminate the process anyway.
// `libc` is a cfg(unix)-only dependency of this crate, and the only call
// sites (the `libc::signal` installs above) are already `#[cfg(unix)]`.
// Without the same gate here the definition itself is compiled on Windows
// and fails with E0433 `unresolved module or unlinked crate libc`, which
// breaks the Rust seed build for the whole MSVC bootstrap lane.
#[cfg(unix)]
extern "C" fn dump_on_signal(sig: libc::c_int) {
    dump_at_exit();
    unsafe { libc::_exit(128 + sig) };
}

extern "C" fn dump_at_exit() {
    flush_at_process_exit();
}

static DUMPED: AtomicBool = AtomicBool::new(false);

/// Write the report once. No-op unless the counters are on. Called from the
/// `atexit` arm AND explicitly by the driver before its terminal
/// `std::process::exit`: on Windows that call is `ExitProcess`, which never
/// runs CRT `atexit` handlers, so without the explicit call
/// `SIMPLE_PERF_COUNTERS=1` produced no report at all there (measured
/// 2026-11-07: `lint` with the counters on, 126 s, zero output).
pub fn flush_at_process_exit() {
    if STATE.load(Ordering::Relaxed) != ON || DUMPED.swap(true, Ordering::Relaxed) {
        return;
    }
    let text = render();
    match std::env::var("SIMPLE_PERF_COUNTERS_OUT") {
        Ok(path) if !path.is_empty() => {
            let _ = std::fs::write(path, text);
        }
        _ => eprintln!("{}", text),
    }
}

/// Render the counter report. Public so specs can assert on it.
pub fn render() -> String {
    let mut out = String::from("interp-perf-counters:\n");
    for (name, value) in render_rows() {
        out.push_str(&format!("  {:<28} {:>16}\n", name, value));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn render_lists_every_counter_and_its_value() {
        VT_ARRAY_ELEMS_CLONED.store(7, Ordering::Relaxed);
        let text = render();
        assert!(text.starts_with("interp-perf-counters:\n"));
        for (name, _) in render_rows() {
            assert!(text.contains(name), "counter {name} missing from report");
        }
        assert!(text.contains("VT_ARRAY_ELEMS_CLONED"));
        assert!(text.contains('7'));
        VT_ARRAY_ELEMS_CLONED.store(0, Ordering::Relaxed);
    }

    #[test]
    fn set_max_keeps_the_high_water_not_the_sum() {
        let was = STATE.load(Ordering::Relaxed);
        set_enabled(true);
        let counter = AtomicU64::new(0);
        set_max(&counter, 5);
        set_max(&counter, 3);
        set_max(&counter, 9);
        set_max(&counter, 4);
        assert_eq!(counter.load(Ordering::Relaxed), 9, "a maximum, not 5+3+9+4");
        STATE.store(was, Ordering::Relaxed);
    }
}
