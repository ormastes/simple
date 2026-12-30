//! Lifetime of what an isolated thread is given: its closure and the copies of
//! its arguments live until the worker is done, even when the spawner's
//! transient scope ends first, and nothing outlives its last owner. Each test
//! runs in its own process, so the live-object count is exact.
//! bug: isolated_thread_inputs_freed_by_spawner_scope_2026-12-22

use super::*;
use crate::own_process_test::in_own_process;
use crate::value::heap::{rt_heap_alloc_count, rt_heap_free_count};
use crate::value::{
    closure_pin_stats, rt_array_free, rt_array_len, rt_array_new, rt_array_push, rt_closure_get_capture,
    rt_closure_new, rt_closure_set_capture, rt_enum_new, rt_enum_payload, rt_object_field_get, rt_object_field_set,
    rt_object_new, rt_session_heap_begin, rt_session_heap_end, rt_string_free, rt_string_new,
    rt_transient_array_scope_begin, rt_transient_array_scope_end,
};

const WIDE: i64 = i64::MAX - 5;
const ALL_OK: u64 = 0b1111;

static GATE: AtomicBool = AtomicBool::new(false);

fn wait_for(ready: impl Fn() -> bool, what: &str) {
    let start = std::time::Instant::now();
    while !ready() {
        assert!(start.elapsed() < Duration::from_secs(60), "timed out: {what}");
        thread::yield_now();
    }
}

fn wait_gate() {
    wait_for(|| GATE.load(Ordering::Acquire), "gate");
}

fn live_objects() -> i64 {
    rt_heap_alloc_count() - rt_heap_free_count()
}

fn live_pins() -> i64 {
    closure_pin_stats().2
}

fn text(content: &str) -> RuntimeValue {
    rt_string_new(content.as_ptr(), content.len() as u64)
}

fn is_text(value: RuntimeValue, want: &str) -> bool {
    crate::value::heap::with_typed_ptr::<crate::value::RuntimeString, _>(
        value,
        crate::value::HeapObjectType::String,
        |ptr| unsafe { (*ptr).as_bytes() == want.as_bytes() },
    ) == Some(true)
}

/// Text inside an enum inside an object: every node is its own allocation.
fn nested(content: &str) -> RuntimeValue {
    let object = rt_object_new(9, 1);
    assert!(rt_object_field_set(object, 0, rt_enum_new(7, 1, text(content))));
    object
}

fn is_nested(value: RuntimeValue, want: &str) -> bool {
    is_text(rt_enum_payload(rt_object_field_get(value, 0)), want)
}

fn capturing(entry: *const (), captured: i64) -> RuntimeValue {
    let closure = rt_closure_new(entry as *const u8, 1);
    assert!(rt_closure_set_capture(closure, 0, RuntimeValue::from_int(captured)));
    closure
}

// Workers answer one bit per input that reads back intact AFTER the gate.
fn value_bits(closure: RuntimeValue, first: bool, second: bool) -> RuntimeValue {
    let captured = rt_closure_get_capture(closure, 0) == RuntimeValue::from_int(4242);
    let bits = 1 | u64::from(captured) << 1 | u64::from(first) << 2 | u64::from(second) << 3;
    RuntimeValue(bits)
}

extern "C" fn value_text_wide(closure: RuntimeValue, a: RuntimeValue, b: RuntimeValue) -> RuntimeValue {
    wait_gate();
    value_bits(closure, is_text(a, "copied text"), b.as_heap_i64() == Some(WIDE))
}

extern "C" fn value_nested_float(closure: RuntimeValue, a: RuntimeValue, b: RuntimeValue) -> RuntimeValue {
    wait_gate();
    value_bits(
        closure,
        is_nested(a, "nested text"),
        b.is_float() && b.as_float() == 0.1,
    )
}

extern "C" fn value_text(closure: RuntimeValue, a: RuntimeValue) -> RuntimeValue {
    wait_gate();
    value_bits(closure, is_text(a, "copied text"), true)
}

extern "C" fn raw_text_wide(a: RuntimeValue, b: i64) -> RuntimeValue {
    wait_gate();
    RuntimeValue(0b11 | u64::from(is_text(a, "copied text")) << 2 | u64::from(b == WIDE) << 3)
}

extern "C" fn raw_text(a: RuntimeValue) -> RuntimeValue {
    wait_gate();
    RuntimeValue(0b1011 | u64::from(is_text(a, "copied text")) << 2)
}

type Free = extern "C" fn(u64);
type Join = extern "C" fn(u64) -> RuntimeValue;

/// Every spawn entry and worker ABI, with inputs built in the caller's scope.
fn spawn_every_way(raw2: &[u64; 2], raw1: &[u64; 2]) -> Vec<(&'static str, u64, Join, Free)> {
    let word = |record: &[u64; 2]| (record.as_ptr() as u64) << 3;
    let wide = || RuntimeValue::from_int(WIDE);
    let copied = || text("copied text");
    let closure = |entry: *const ()| capturing(entry, 4242).0;
    let (tw, nf, t) = (
        value_text_wide as *const (),
        value_nested_float as *const (),
        value_text as *const (),
    );
    let float = || RuntimeValue::from_float(0.1);
    let (join, free): (Join, Free) = (rt_thread_join, rt_thread_free);
    let (join_l, free_l): (Join, Free) = (rt_thread_join_limited, rt_thread_free_limited);
    vec![
        (
            "value2",
            rt_thread_spawn_isolated_with_args(closure(tw), copied(), wide()),
            join,
            free,
        ),
        (
            "nested2",
            rt_thread_spawn_isolated_with_args(closure(nf), nested("nested text"), float()),
            join,
            free,
        ),
        ("value1", rt_thread_spawn_isolated(closure(t), copied()), join, free),
        (
            "raw2",
            rt_thread_spawn_isolated_with_args(word(raw2), copied(), wide()),
            join,
            free,
        ),
        ("raw1", rt_thread_spawn_isolated(word(raw1), copied()), join, free),
        (
            "limited value2",
            rt_thread_spawn_limited_with_args(closure(tw), copied(), wide(), -1, -1, -1, -1),
            join_l,
            free_l,
        ),
        (
            "limited value1",
            rt_thread_spawn_limited(closure(t), copied(), -1, -1, -1, -1),
            join_l,
            free_l,
        ),
        (
            "limited raw2",
            rt_thread_spawn_limited_with_args(word(raw2), copied(), wide(), -1, -1, -1, -1),
            join_l,
            free_l,
        ),
        (
            "limited raw1",
            rt_thread_spawn_limited(word(raw1), copied(), -1, -1, -1, -1),
            join_l,
            free_l,
        ),
    ]
}

fn raw_records() -> ([u64; 2], [u64; 2]) {
    let record = |entry: *const ()| [entry as u64, NATIVE_DIRECT_FUNCTION_RECORD_MARKER];
    (record(raw_text_wide as *const ()), record(raw_text as *const ()))
}

#[test]
fn inputs_outlive_the_spawner_scope_until_join() {
    if !in_own_process("executor::lifetime_tests::inputs_outlive_the_spawner_scope_until_join") {
        return;
    }
    let baseline = live_objects();
    let (raw2, raw1) = raw_records();
    assert!(rt_transient_array_scope_begin());
    let spawned = spawn_every_way(&raw2, &raw1);
    assert!(rt_transient_array_scope_end());
    GATE.store(true, Ordering::Release);
    let mut wrong = Vec::new();
    for (what, handle, join, free) in &spawned {
        assert_ne!(*handle, 0, "{what}: spawn rejected");
        let got = join(*handle).0;
        if got != ALL_OK {
            wrong.push(format!("{what}={got:04b}"));
        }
        free(*handle);
    }
    assert!(
        wrong.is_empty(),
        "{} of {} workers read freed inputs: {wrong:?}",
        wrong.len(),
        spawned.len()
    );
    assert_eq!((live_objects() - baseline, live_pins()), (0, 0), "leaked objects, pins");
}

#[test]
fn inputs_are_freed_by_the_scope_when_the_worker_finishes_first() {
    if !in_own_process("executor::lifetime_tests::inputs_are_freed_by_the_scope_when_the_worker_finishes_first") {
        return;
    }
    let baseline = live_objects();
    let (raw2, raw1) = raw_records();
    GATE.store(true, Ordering::Release);
    assert!(rt_transient_array_scope_begin());
    for (what, handle, join, free) in spawn_every_way(&raw2, &raw1) {
        assert_eq!(join(handle).0, ALL_OK, "{what}");
        free(handle);
    }
    assert_eq!(live_pins(), 0);
    assert!(rt_transient_array_scope_end());
    assert_eq!(live_objects() - baseline, 0, "leaked objects");
}

#[test]
fn inputs_outlive_the_spawner_session() {
    if !in_own_process("executor::lifetime_tests::inputs_outlive_the_spawner_session") {
        return;
    }
    let baseline = live_objects();
    let session = rt_session_heap_begin();
    assert_ne!(session, 0);
    let closure = capturing(value_text_wide as *const (), 4242).0;
    let handle = rt_thread_spawn_isolated_with_args(closure, text("copied text"), RuntimeValue::from_int(WIDE));
    assert!(rt_session_heap_end(session));
    GATE.store(true, Ordering::Release);
    assert_eq!(rt_thread_join(handle).0, ALL_OK);
    rt_thread_free(handle);
    assert_eq!((live_objects() - baseline, live_pins()), (0, 0), "leaked objects, pins");
}

static INTACT: AtomicU64 = AtomicU64::new(0);

extern "C" fn detached_worker(closure: RuntimeValue, a: RuntimeValue, b: RuntimeValue) -> RuntimeValue {
    let seen = value_text_wide(closure, a, b).0;
    INTACT.fetch_add(u64::from(seen == ALL_OK), Ordering::SeqCst);
    DONE.fetch_add(1, Ordering::SeqCst);
    RuntimeValue::NIL
}

static DONE: AtomicU64 = AtomicU64::new(0);

#[test]
fn inputs_of_a_detached_worker_live_and_die_with_it() {
    if !in_own_process("executor::lifetime_tests::inputs_of_a_detached_worker_live_and_die_with_it") {
        return;
    }
    let baseline = live_objects();
    assert!(rt_transient_array_scope_begin());
    let closure = capturing(detached_worker as *const (), 4242).0;
    let (a, b) = (text("copied text"), RuntimeValue::from_int(WIDE));
    let isolated = rt_thread_spawn_isolated_with_args(closure, a, b);
    let limited = rt_thread_spawn_limited_with_args(closure, a, b, -1, -1, -1, -1);
    assert!(isolated != 0 && limited != 0);
    rt_thread_free(isolated);
    rt_thread_free_limited(limited);
    assert!(rt_transient_array_scope_end());
    GATE.store(true, Ordering::Release);
    wait_for(|| DONE.load(Ordering::SeqCst) == 2, "detached workers");
    assert_eq!(INTACT.load(Ordering::SeqCst), 2, "detached workers with intact inputs");
    wait_for(
        || live_objects() == baseline && live_pins() == 0,
        "inputs of detached workers to be freed",
    );
}

#[test]
fn a_refused_spawn_keeps_nothing() {
    if !in_own_process("executor::lifetime_tests::a_refused_spawn_keeps_nothing") {
        return;
    }
    let start = live_objects();
    for scoped in [false, true] {
        if scoped {
            assert!(rt_transient_array_scope_begin());
        }
        let closure = capturing(value_text_wide as *const (), 4242).0;
        let (array, copied) = (rt_array_new(1), nested("nested text"));
        // A graph refused half way: its first field was already copied.
        let half = rt_object_new(9, 2);
        assert!(rt_object_field_set(half, 0, text("copied text")) && rt_object_field_set(half, 1, array));
        let before = live_objects();
        assert_eq!(rt_thread_spawn_isolated_with_args(closure, copied, array), 0);
        assert_eq!(rt_thread_spawn_isolated_with_args(closure, copied, half), 0);
        assert_eq!(rt_thread_spawn_isolated(closure, half), 0);
        assert_eq!(
            rt_thread_spawn_limited_with_args(closure, copied, half, -1, -1, -1, -1),
            0
        );
        assert_eq!(rt_thread_spawn_limited(closure, half, -1, -1, -1, -1), 0);
        assert_eq!(
            (live_objects() - before, live_pins()),
            (0, 0),
            "scoped={scoped}: leaked objects, pins"
        );
        if scoped {
            let outside = before - start;
            assert!(rt_transient_array_scope_end());
            // Only the unscoped round's own inputs remain (half of `outside`).
            assert_eq!(live_objects() - start, outside / 2);
        }
    }
}

extern "C" fn return_second(_closure: RuntimeValue, _a: RuntimeValue, b: RuntimeValue) -> RuntimeValue {
    wait_gate();
    b
}

#[test]
fn a_returned_input_belongs_to_the_joiner() {
    if !in_own_process("executor::lifetime_tests::a_returned_input_belongs_to_the_joiner") {
        return;
    }
    let baseline = live_objects();
    assert!(rt_transient_array_scope_begin());
    let closure = capturing(return_second as *const (), 0).0;
    let handle = rt_thread_spawn_isolated_with_args(closure, text("not returned"), nested("nested text"));
    assert!(rt_transient_array_scope_end());
    GATE.store(true, Ordering::Release);
    assert!(rt_transient_array_scope_begin());
    let result = rt_thread_join(handle);
    rt_thread_free(handle);
    assert!(
        is_nested(result, "nested text"),
        "result was freed with the worker's inputs"
    );
    // Join does not look inside the result, so every input came along: object,
    // enum, text, the other argument and the closure.
    assert_eq!((live_objects() - baseline, live_pins()), (5, 0));
    assert!(rt_transient_array_scope_end());
    assert_eq!(live_objects() - baseline, 0);
}

#[test]
fn a_returned_text_is_the_only_input_kept() {
    if !in_own_process("executor::lifetime_tests::a_returned_text_is_the_only_input_kept") {
        return;
    }
    let baseline = live_objects();
    assert!(rt_transient_array_scope_begin());
    let closure = capturing(return_second as *const (), 0).0;
    let handle = rt_thread_spawn_isolated_with_args(closure, nested("not returned"), text("copied text"));
    assert!(rt_transient_array_scope_end());
    GATE.store(true, Ordering::Release);
    let result = rt_thread_join(handle);
    rt_thread_free(handle);
    assert!(is_text(result, "copied text"));
    assert_eq!((live_objects() - baseline, live_pins()), (1, 0));
}

static SHARED: Mutex<()> = Mutex::new(());

extern "C" fn push_to_shared_array(closure: RuntimeValue, count: RuntimeValue) -> RuntimeValue {
    let array = rt_closure_get_capture(closure, 0);
    for i in 0..count.as_int() {
        let _guard = SHARED.lock().unwrap();
        rt_array_push(array, RuntimeValue::from_int(i));
    }
    array
}

/// Join must not read a result other workers still write to. The first worker
/// finishes at once, so its join overlaps the pushes of the other five.
#[test]
fn join_does_not_walk_a_result_other_workers_mutate() {
    if !in_own_process("executor::lifetime_tests::join_does_not_walk_a_result_other_workers_mutate") {
        return;
    }
    for round in 0..40 {
        let array = rt_array_new(1);
        // Every other round ends the scope first, so the shared closure is an
        // orphan while the workers run.
        let scoped = round % 2 == 1 && rt_transient_array_scope_begin();
        let closure = rt_closure_new(push_to_shared_array as *const () as *const u8, 1);
        assert!(rt_closure_set_capture(closure, 0, array));
        let count = |k: i64| RuntimeValue::from_int(1 + k * 20_000);
        let handles: Vec<_> = (0..6).map(|k| rt_thread_spawn_isolated(closure.0, count(k))).collect();
        if scoped {
            assert!(rt_transient_array_scope_end());
        }
        for handle in handles {
            assert_eq!(rt_thread_join(handle), array);
            rt_thread_free(handle);
        }
        assert_eq!(rt_array_len(array), 6 + 15 * 20_000, "round {round}");
        rt_array_free(array);
    }
    assert_eq!(live_pins(), 0);
}

static REUSED: AtomicU64 = AtomicU64::new(0);

extern "C" fn free_and_reuse(_closure: RuntimeValue, a: RuntimeValue) -> RuntimeValue {
    wait_gate();
    assert_eq!(rt_string_free(a), 1);
    let fresh = text("fresh text!");
    REUSED.store(u64::from(fresh.0 == a.0), Ordering::SeqCst);
    INTACT.store(fresh.0, Ordering::SeqCst);
    RuntimeValue::NIL
}

#[test]
fn an_input_the_worker_freed_is_not_freed_again() {
    if !in_own_process("executor::lifetime_tests::an_input_the_worker_freed_is_not_freed_again") {
        return;
    }
    assert!(rt_transient_array_scope_begin());
    let handle = rt_thread_spawn_isolated(capturing(free_and_reuse as *const (), 0).0, text("copied text"));
    assert!(rt_transient_array_scope_end());
    GATE.store(true, Ordering::Release);
    rt_thread_join(handle);
    rt_thread_free(handle);
    // glibc hands the block straight back, so the worker's own text sits at the
    // freed input's address when the pins are released.
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    assert_eq!(REUSED.load(Ordering::SeqCst), 1);
    assert!(is_text(RuntimeValue(INTACT.load(Ordering::SeqCst)), "fresh text!"));
}
