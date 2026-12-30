use super::*;
use std::sync::atomic::{AtomicI32, AtomicI64};
use std::time::Duration;

#[test]
fn test_threaded_mode() {
    let executor = FutureExecutor::new(AsyncMode::Threaded);
    executor.set_worker_count(2);
    executor.start();

    let (ran, ran_rx) = std::sync::mpsc::channel();
    executor.submit(move || ran.send(1).unwrap());

    assert_eq!(ran_rx.recv_timeout(Duration::from_secs(60)), Ok(1));
    // The task is gone, and its sender with it: it ran exactly once.
    assert_eq!(
        ran_rx.recv_timeout(Duration::from_secs(60)),
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected)
    );
    executor.shutdown();
}

#[test]
fn test_threaded_mode_current_task_id() {
    let executor = FutureExecutor::new(AsyncMode::Threaded);
    executor.set_worker_count(1);
    executor.start();

    let (observed, observed_rx) = std::sync::mpsc::channel();
    let task_id = executor.submit(move || observed.send(rt_executor_current_task_id()).unwrap());

    assert_eq!(observed_rx.recv_timeout(Duration::from_secs(60)), Ok(task_id as i64));
    assert_eq!(rt_executor_current_task_id(), 0);
    executor.shutdown();
}

/// The test plays a worker that has read the shutdown flag as false and still
/// holds the queue lock when another thread shuts the executor down. Its wait
/// must be woken; the old shutdown set the flag and notified without the lock.
/// bug: executor_shutdown_lost_wakeup_2026-12-22
#[test]
fn shutdown_wakes_a_worker_that_is_about_to_wait() {
    let executor = Arc::new(FutureExecutor::new(AsyncMode::Manual)); // no workers of its own
    let (lock, cvar) = &*executor.task_queue;
    let queue = lock.lock().unwrap();
    assert!(!executor.shutdown.load(Ordering::SeqCst));
    let stopper = thread::spawn({
        let executor = executor.clone();
        move || executor.shutdown()
    });
    // Time for an unlocked shutdown to finish; a locked one waits for us.
    let start = std::time::Instant::now();
    while !stopper.is_finished() && start.elapsed() < Duration::from_millis(300) {
        thread::yield_now();
    }
    let (queue, wait) = cvar.wait_timeout(queue, Duration::from_secs(20)).unwrap();
    assert!(!wait.timed_out(), "the worker missed the shutdown wakeup");
    drop(queue);
    stopper.join().unwrap();
}

#[test]
fn test_manual_mode() {
    let executor = FutureExecutor::new(AsyncMode::Manual);

    let counter = Arc::new(AtomicI32::new(0));
    let counter_clone = counter.clone();

    executor.submit(move || {
        counter_clone.fetch_add(1, Ordering::SeqCst);
    });

    // Task should not execute until polled
    assert_eq!(counter.load(Ordering::SeqCst), 0);
    assert_eq!(executor.pending_count(), 1);

    // Now poll
    assert!(executor.poll_one());
    assert_eq!(counter.load(Ordering::SeqCst), 1);
    assert_eq!(executor.pending_count(), 0);
}

#[test]
fn test_manual_mode_current_task_id() {
    let executor = FutureExecutor::new(AsyncMode::Manual);

    let observed = Arc::new(AtomicI64::new(0));
    let observed_clone = observed.clone();

    let task_id = executor.submit(move || {
        observed_clone.store(rt_executor_current_task_id(), Ordering::SeqCst);
    });

    assert_eq!(rt_executor_current_task_id(), 0);
    assert!(executor.poll_one());
    assert_eq!(observed.load(Ordering::SeqCst), task_id as i64);
    assert_eq!(rt_executor_current_task_id(), 0);
}

#[test]
fn test_promise() {
    let promise: Promise<i32> = Promise::new();
    let promise_clone = promise.clone();

    assert_eq!(promise.state(), PromiseState::Pending);

    thread::spawn(move || {
        thread::sleep(Duration::from_millis(10));
        promise_clone.resolve(42);
    });

    let result = promise.wait();
    assert_eq!(result, Ok(42));
    assert_eq!(promise.state(), PromiseState::Fulfilled);
}

#[test]
fn test_promise_reject() {
    let promise: Promise<i32> = Promise::new();
    promise.reject("error".to_string());

    assert_eq!(promise.state(), PromiseState::Rejected);
    assert_eq!(promise.try_get(), Some(Err("error".to_string())));
}

// ========================================================================
// Panic-boundary tests (W2-1)
// ========================================================================

#[test]
fn test_worker_survives_panicking_task() {
    // A task that panics must not kill the worker; a subsequent task must complete.
    let executor = FutureExecutor::new(AsyncMode::Threaded);
    executor.set_worker_count(1);
    executor.start();

    // Submit a panicking task with a unique sentinel string.
    executor.submit(|| {
        panic!("W2-1-sentinel-panic-7f3a2b");
    });

    // Worker must still be alive: the only worker runs this after the panic was
    // recorded, so no fixed wait is needed. The limit is only for a hang.
    let (ran, wait) = std::sync::mpsc::channel();
    executor.submit(move || ran.send(()).unwrap());
    wait.recv_timeout(Duration::from_secs(60))
        .expect("worker did not survive panicking task");

    // The panic message must have been recorded.
    let recorded = take_last_task_panic();
    assert!(
        recorded.as_deref().unwrap_or("").contains("W2-1-sentinel-panic-7f3a2b"),
        "expected sentinel in last-panic slot, got: {:?}",
        recorded
    );

    executor.shutdown();
}

// ========================================================================
// Isolated Thread tests
// ========================================================================

fn native_closure_record(func: *const ()) -> Box<[u64; 2]> {
    // Word 1 is read for the direct-function marker; keep it in bounds.
    Box::new([func as usize as u64, 0])
}

fn native_direct_function_record(func: *const ()) -> Box<[u64; 2]> {
    Box::new([func as usize as u64, NATIVE_DIRECT_FUNCTION_RECORD_MARKER])
}

extern "C" fn double_value(_closure: u64, v: RuntimeValue) -> RuntimeValue {
    let n = v.as_int();
    RuntimeValue::from_int(n * 2)
}

extern "C" fn add_values(_closure: u64, v1: RuntimeValue, v2: RuntimeValue) -> RuntimeValue {
    let a = v1.as_int();
    let b = v2.as_int();
    RuntimeValue::from_int(a + b)
}

#[test]
fn test_isolated_thread_spawn_and_join() {
    let closure = native_closure_record(double_value as *const ());
    let handle = rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, closure.as_ptr() as u64, RuntimeValue::from_int(21));

    assert!(handle != 0);
    assert!(rt_thread_id(handle) > 0);

    let result = rt_thread_join(handle);
    assert!(result.is_int());
    assert_eq!(result.as_int(), 42);

    rt_thread_free(handle);
}

#[test]
fn test_isolated_thread_spawn_with_args_and_join() {
    let closure = native_closure_record(add_values as *const ());
    let handle = rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_ADDRESS,
        closure.as_ptr() as u64,
        RuntimeValue::from_int(10),
        RuntimeValue::from_int(32),
    );

    assert!(handle != 0);

    let result = rt_thread_join(handle);
    assert!(result.is_int());
    assert_eq!(result.as_int(), 42);

    rt_thread_free(handle);
}

#[test]
fn test_isolated_thread_rejects_mutable_heap_graph_before_spawn() {
    let closure = native_closure_record(double_value as *const ());
    let array = crate::value::rt_array_new(1);
    let handle = rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, closure.as_ptr() as u64, array);

    assert_eq!(handle, 0);
    crate::value::rt_array_free(array);
}

#[test]
fn test_isolated_thread_with_args_rejects_heap_graph_in_second_input() {
    let closure = native_closure_record(add_values as *const ());
    let array = crate::value::rt_array_new(1);
    let handle =
        rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_ADDRESS, closure.as_ptr() as u64, RuntimeValue::from_int(1), array);

    assert_eq!(handle, 0);
    crate::value::rt_array_free(array);
}

#[test]
fn test_isolated_thread_accepts_synchronized_channel_handle() {
    extern "C" fn channel_worker(_closure: u64, value: RuntimeValue) -> RuntimeValue {
        RuntimeValue::from_bool(value.heap_type() == Some(crate::value::HeapObjectType::Channel))
    }

    let closure = native_closure_record(channel_worker as *const ());
    let channel = crate::value::rt_channel_new();
    let handle = rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, closure.as_ptr() as u64, channel);

    assert_ne!(handle, 0);
    assert_eq!(rt_thread_join(handle), RuntimeValue::TRUE);
    rt_thread_free(handle);
    crate::value::rt_channel_free(channel);
}

#[test]
fn test_limited_thread_rejects_mutable_heap_graph_before_spawn() {
    let closure = native_closure_record(double_value as *const ());
    let array = crate::value::rt_array_new(1);
    let handle = rt_thread_spawn_limited(closure.as_ptr() as u64 | 1, array, -1, -1, -1, -1);

    assert_eq!(handle, 0);
    crate::value::rt_array_free(array);
}

#[test]
fn test_limited_thread_with_args_rejects_heap_graph_in_second_input() {
    let closure = native_closure_record(add_values as *const ());
    let array = crate::value::rt_array_new(1);
    let handle = rt_thread_spawn_limited_with_args(
        closure.as_ptr() as u64 | 1,
        RuntimeValue::from_int(1),
        array,
        -1,
        -1,
        -1,
        -1,
    );

    assert_eq!(handle, 0);
    crate::value::rt_array_free(array);
}

#[test]
fn test_isolated_thread_spawn_and_join_direct_function_record() {
    // A direct-function entry takes no hidden environment argument.
    extern "C" fn direct_worker(v: RuntimeValue) -> RuntimeValue {
        RuntimeValue::from_int(v.as_int() + 1)
    }

    let closure = native_direct_function_record(direct_worker as *const ());
    let handle = rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, 
        (&*closure) as *const [u64; 2] as *const usize as u64,
        RuntimeValue::from_int(41),
    );

    assert!(handle != 0);
    let result = rt_thread_join(handle);
    assert!(result.is_int());
    assert_eq!(result.as_int(), 42);

    rt_thread_free(handle);
}

#[test]
fn test_isolated_thread_static_direct_record_is_data_not_code() {
    // A record in a loaded object's data segment resolves under dladdr, so
    // dladdr alone would call the record itself as code. It also sits above
    // 2^47 on aarch64 PIE, which the old x86_64-only ceiling read as an
    // int-tagged word.
    extern "C" fn static_direct_worker(v: RuntimeValue) -> RuntimeValue {
        RuntimeValue::from_int(v.as_int() + 2)
    }
    // Mirror codegen's layout: two 64-bit slots on every target (the
    // zero pad widens a 32-bit fn pointer to its little-endian u64 slot).
    #[repr(C, align(8))]
    struct DirectRecord {
        entry: extern "C" fn(RuntimeValue) -> RuntimeValue,
        _pad: [u8; 8 - std::mem::size_of::<usize>()],
        marker: u64,
    }
    static RECORD: DirectRecord = DirectRecord {
        entry: static_direct_worker,
        _pad: [0; 8 - std::mem::size_of::<usize>()],
        marker: NATIVE_DIRECT_FUNCTION_RECORD_MARKER,
    };
    let record_addr = &RECORD as *const DirectRecord as u64;
    assert!(!native_word_exceeds_user_va(record_addr));
    let handle = rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, record_addr, RuntimeValue::from_int(40));
    assert!(handle != 0);
    let result = rt_thread_join(handle);
    assert!(result.is_int());
    assert_eq!(result.as_int(), 42);
    rt_thread_free(handle);
}

#[cfg(target_arch = "aarch64")]
#[test]
fn test_native_word_user_va_ceiling_aarch64() {
    // 48-bit user VA; a Top-Byte-Ignore tag is not part of the address.
    assert!(!native_word_exceeds_user_va(0x0000_ffff_ffff_fff8));
    assert!(!native_word_exceeds_user_va(0x5a00_aaaa_aaab_0000));
    // addr << 3 of an aarch64 PIE address lands above the ceiling.
    assert!(native_word_exceeds_user_va(0x0000_aaaa_aaab_0000u64 << 3));
}

#[test]
fn test_isolated_thread_spawn_with_args_and_join_direct_function_record() {
    extern "C" fn direct_add(left: RuntimeValue, right: RuntimeValue) -> RuntimeValue {
        RuntimeValue::from_int(left.as_int() + right.as_int())
    }

    let closure = native_direct_function_record(direct_add as *const ());
    let handle = rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_ADDRESS,
        (&*closure) as *const [u64; 2] as *const usize as u64,
        RuntimeValue::from_int(10),
        RuntimeValue::from_int(32),
    );

    assert!(handle != 0);
    let result = rt_thread_join(handle);
    assert!(result.is_int());
    assert_eq!(result.as_int(), 42);

    rt_thread_free(handle);
}

// doc/08_tracking/bug/isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12.md
// The worker ABI is an explicit kind chosen by the spawner, never inferred
// from the closure word's value. ADDRESS: machine address, RuntimeValue args.
// VALUE: tagged RuntimeValue decoded by its own tag -- TAG_INT (addr << 3) is
// a raw native record with raw i64 args, TAG_HEAP (addr | 1) a heap record
// with RuntimeValue args. Results must not depend on where the allocator put
// a record, on test order, or on concurrent spawns.

extern "C" fn add_raw_words(_closure: u64, a: u64, b: u64) -> RuntimeValue {
    RuntimeValue::from_int(a as i64 + b as i64)
}

extern "C" fn direct_add_raw(a: u64, b: u64) -> RuntimeValue {
    RuntimeValue::from_int(a as i64 + b as i64)
}

extern "C" fn direct_add_values(left: RuntimeValue, right: RuntimeValue) -> RuntimeValue {
    RuntimeValue::from_int(left.as_int() + right.as_int())
}

#[test]
fn test_worker_closure_kind_decode_is_explicit() {
    let addr: u64 = 0x0000_0001_0000_0000;
    assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_ADDRESS, addr), Some((addr, false)));
    assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_VALUE, addr << 3), Some((addr, true)));
    assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_VALUE, addr | 1), Some((addr, false)));
    // The same word means different things under different kinds -- the kind,
    // not the value, decides.
    assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_ADDRESS, addr << 3), Some((addr << 3, false)));
    assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_VALUE, addr), Some((addr >> 3, true)));
    // Rejections: unknown kinds, non-callable RuntimeValue tags (nil, bool,
    // float...), payloads in the null page, and "addresses" above user VA.
    for kind in [0, 3, -1, i64::MAX] {
        assert_eq!(native_worker_closure_word(kind, addr), None, "kind {}", kind);
    }
    for tag in 2..8u64 {
        assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_VALUE, addr | tag), None, "tag {}", tag);
    }
    assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_VALUE, RuntimeValue::NIL.0), None);
    assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_VALUE, 4095 << 3), None);
    assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_ADDRESS, 4095), None);
    assert_eq!(native_worker_closure_word(RT_WORKER_CLOSURE_ADDRESS, u64::MAX & !0x7), None);
    assert_eq!(rt_thread_spawn_isolated_kind(0, addr, RuntimeValue::from_int(1)), 0);
}

#[test]
fn test_isolated_thread_value_int_tagged_record_selects_raw_abi_at_any_address() {
    // Every heap address, including ones far below the old VA-ceiling cutoff,
    // decodes the same way: the tag says raw ABI.
    for _ in 0..64 {
        let closure = native_closure_record(add_raw_words as *const ());
        let word = (closure.as_ptr() as u64) << 3;
        let handle = rt_thread_spawn_isolated_with_args(word, RuntimeValue::from_int(10), RuntimeValue::from_int(32));
        assert!(handle != 0);
        assert_eq!(rt_thread_join(handle).as_int(), 42);
        rt_thread_free(handle);
    }
}

#[test]
fn test_isolated_thread_value_heap_tagged_record_keeps_runtime_value_abi() {
    let closure = native_closure_record(add_values as *const ());
    let word = (closure.as_ptr() as u64) | 1;
    let handle = rt_thread_spawn_isolated_with_args(word, RuntimeValue::from_int(10), RuntimeValue::from_int(32));
    assert!(handle != 0);
    assert_eq!(rt_thread_join(handle).as_int(), 42);
    rt_thread_free(handle);
}

#[test]
fn test_isolated_thread_classifier_follows_kind_not_value() {
    let closure = native_closure_record(add_values as *const ());
    let addr = closure.as_ptr() as u64;
    match unsafe { native_callable(RT_WORKER_CLOSURE_ADDRESS, addr) } {
        Some(NativeCallable::ClosureRecord { closure_ptr, raw_worker_args, .. }) => {
            assert_eq!(closure_ptr, addr);
            assert!(!raw_worker_args);
        }
        _ => panic!("ADDRESS record must classify as a RuntimeValue-ABI closure record"),
    }
    match unsafe { native_callable(RT_WORKER_CLOSURE_VALUE, addr << 3) } {
        Some(NativeCallable::ClosureRecord { closure_ptr, raw_worker_args, .. }) => {
            assert_eq!(closure_ptr, addr);
            assert!(raw_worker_args);
        }
        _ => panic!("VALUE int-tagged record must classify as a raw-ABI closure record"),
    }
    let direct = native_direct_function_record(add_values as *const ());
    match unsafe { native_callable(RT_WORKER_CLOSURE_VALUE, (direct.as_ptr() as u64) << 3) } {
        Some(NativeCallable::DirectFunction { raw_worker_args, .. }) => assert!(raw_worker_args),
        _ => panic!("VALUE int-tagged direct-function record must stay a direct function"),
    }
}

// Worker arguments arrive bit-exact whatever the i64 looks like. `from_int`
// boxes a value outside the 61-bit immediate on the heap; a raw i64 worker must
// receive the number, never the box handle. Same value classes as the C twin,
// src/runtime/test/rt_thread_raw_worker_arg_selfcheck.c.
fn mix_words(a: i64, b: i64) -> u64 {
    (a as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (b as u64).wrapping_mul(0xC2B2_AE3D_27D4_EB4F).rotate_left(23)
}

extern "C" fn raw_mix1(a: i64) -> RuntimeValue {
    RuntimeValue(mix_words(a, 77))
}

extern "C" fn raw_mix2(a: i64, b: i64) -> RuntimeValue {
    RuntimeValue(mix_words(a, b))
}

extern "C" fn raw_record_mix1(env: u64, a: i64) -> RuntimeValue {
    RuntimeValue(mix_words(a, 77).wrapping_add(env))
}

extern "C" fn raw_record_mix2(env: u64, a: i64, b: i64) -> RuntimeValue {
    RuntimeValue(mix_words(a, b).wrapping_add(env))
}

extern "C" fn value_record_mix2(env: u64, a: RuntimeValue, b: RuntimeValue) -> RuntimeValue {
    RuntimeValue(mix_words(a.as_int(), b.as_int()).wrapping_add(env))
}

fn adversarial_i64_values() -> Vec<i64> {
    let live = Box::leak(Box::new([0u64; 2])).as_ptr() as i64;
    let code = raw_mix2 as *const () as i64;
    let mut values = vec![0, 1, -1, 2, 3, 7, 8, 9, 11, 19, -7, -8, -9, 4095, 4096, 4097, 80, 256];
    values.extend([(1 << 60) - 1, 1 << 60, -(1 << 60), -(1 << 60) - 1, 1 << 61, 1 << 62]);
    values.extend([i64::MAX, i64::MIN, i64::MIN + 1, 1_798_000_000_000_000_000]);
    values.extend([live, live | 1, live | 3, live << 3, -live, live >> 3, code, code | 1]);
    // The handle word of a live wide box, passed as a plain integer.
    values.push(RuntimeValue::from_int(i64::MAX).0 as i64);
    values
}

/// Join every (handle, expected word) and return how many results were wrong.
fn count_wrong_results(spawned: Vec<(u64, u64)>) -> usize {
    let mut wrong = 0;
    // Reverse order, so joins do not follow spawn order.
    for (handle, want) in spawned.into_iter().rev() {
        assert_ne!(handle, 0, "spawn rejected");
        wrong += usize::from(rt_thread_join(handle).0 != want);
        rt_thread_free(handle);
    }
    wrong
}

#[test]
fn test_isolated_thread_raw_record_args_are_exact_for_any_i64() {
    let values = adversarial_i64_values();
    let (mut checked, mut wrong) = (0, 0);
    for (i, &a) in values.iter().enumerate() {
        let b = values[(i * 7 + 3) % values.len()];
        let (va, vb) = (RuntimeValue::from_int(a), RuntimeValue::from_int(b));
        let direct1 = native_direct_function_record(raw_mix1 as *const ());
        let direct2 = native_direct_function_record(raw_mix2 as *const ());
        let record1 = native_closure_record(raw_record_mix1 as *const ());
        let record2 = native_closure_record(raw_record_mix2 as *const ());
        let word = |record: &[u64; 2]| (record.as_ptr() as u64) << 3;
        let env = |record: &[u64; 2]| record.as_ptr() as u64;
        let (one, two) = (mix_words(a, 77), mix_words(a, b));
        let spawned = vec![
            (rt_thread_spawn_isolated(word(&direct1), va), one),
            (rt_thread_spawn_isolated_with_args(word(&direct2), va, vb), two),
            (
                rt_thread_spawn_isolated(word(&record1), va),
                one.wrapping_add(env(&record1)),
            ),
            (
                rt_thread_spawn_isolated_with_args(word(&record2), va, vb),
                two.wrapping_add(env(&record2)),
            ),
            (rt_thread_spawn_limited(word(&direct1), va, -1, -1, -1, -1), one),
            (
                rt_thread_spawn_limited_with_args(word(&direct2), va, vb, -1, -1, -1, -1),
                two,
            ),
        ];
        checked += spawned.len();
        wrong += count_wrong_results(spawned);
    }
    assert_eq!(wrong, 0, "{wrong} of {checked} raw-record results wrong");
}

#[test]
fn test_isolated_thread_bare_code_address_runs_with_exact_raw_args() {
    // Natively compiled code passes a non-capturing fn value as its bare entry
    // address; the C twin accepts it, so this one must too.
    let values = adversarial_i64_values();
    let (entry1, entry2) = (raw_mix1 as *const () as u64, raw_mix2 as *const () as u64);
    let (mut checked, mut wrong) = (0, 0);
    for (i, &a) in values.iter().enumerate() {
        let b = values[(i * 5 + 1) % values.len()];
        let (va, vb) = (RuntimeValue::from_int(a), RuntimeValue::from_int(b));
        let spawned = vec![
            (rt_thread_spawn_isolated(entry1, va), mix_words(a, 77)),
            (rt_thread_spawn_isolated_with_args(entry2, va, vb), mix_words(a, b)),
            (rt_thread_spawn_limited(entry1, va, -1, -1, -1, -1), mix_words(a, 77)),
            (
                rt_thread_spawn_limited_with_args(entry2, va, vb, -1, -1, -1, -1),
                mix_words(a, b),
            ),
        ];
        checked += spawned.len();
        wrong += count_wrong_results(spawned);
    }
    assert_eq!(wrong, 0, "{wrong} of {checked} bare-entry results wrong");
}

#[test]
fn test_isolated_thread_value_abi_args_are_exact_for_any_i64() {
    let values = adversarial_i64_values();
    let (mut checked, mut wrong) = (0, 0);
    for (i, &a) in values.iter().enumerate() {
        let b = values[(i * 3 + 5) % values.len()];
        let record = native_closure_record(value_record_mix2 as *const ());
        let addr = record.as_ptr() as u64;
        let (va, vb) = (RuntimeValue::from_int(a), RuntimeValue::from_int(b));
        let want = mix_words(a, b).wrapping_add(addr);
        let spawned = vec![
            (rt_thread_spawn_isolated_with_args(addr | 1, va, vb), want),
            (
                rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_ADDRESS, addr, va, vb),
                want,
            ),
        ];
        checked += spawned.len();
        wrong += count_wrong_results(spawned);
    }
    assert_eq!(wrong, 0, "{wrong} of {checked} RuntimeValue-ABI results wrong");
}

#[test]
fn test_isolated_thread_raw_wide_arg_outlives_spawner_scope() {
    // The spawner's transient scope frees the box before the worker is joined,
    // so the value must be decoded at spawn time.
    let record = native_direct_function_record(raw_mix2 as *const ());
    let word = (record.as_ptr() as u64) << 3;
    let mut wrong = 0;
    for i in 0..64i64 {
        assert!(crate::value::rt_transient_array_scope_begin());
        let (a, b) = (i64::MAX - i, i64::MIN + i);
        let handle = rt_thread_spawn_isolated_with_args(word, RuntimeValue::from_int(a), RuntimeValue::from_int(b));
        assert!(crate::value::rt_transient_array_scope_end());
        wrong += count_wrong_results(vec![(handle, mix_words(a, b))]);
    }
    assert_eq!(wrong, 0, "{wrong} of 64 scoped results wrong");
}

#[test]
fn test_isolated_thread_raw_abi_passes_heap_values_as_handles() {
    // Only boxed i64 forms are decoded on the raw path. Unlike the C twin,
    // which shares the handle, this owner deep-copies text, float, enum and u64
    // values (same content, new handle) and rejects a mutable array.
    use crate::value::{rt_array_free, rt_array_new, rt_enum_new, rt_string_new, HeapObjectType};
    extern "C" fn describe(value: RuntimeValue, tag: i64) -> RuntimeValue {
        assert_eq!(tag, i64::MAX);
        let ok = match value.heap_type() {
            Some(HeapObjectType::String) => {
                crate::value::rt_string_eq(value, rt_string_new(b"worker text".as_ptr(), 11)) != 0
            }
            Some(HeapObjectType::Float) => value.as_float() == 0.1,
            Some(HeapObjectType::UInt) => value.as_heap_u64() == Some(0x8000_0000_0000_0001),
            Some(HeapObjectType::Enum) => crate::value::rt_enum_discriminant(value) == 1,
            _ => false,
        };
        RuntimeValue::from_bool(ok)
    }
    let direct = native_direct_function_record(describe as *const ());
    let words = [(direct.as_ptr() as u64) << 3, describe as *const () as u64];
    let wide = RuntimeValue::from_int(i64::MAX);
    let values = [
        ("text", rt_string_new(b"worker text".as_ptr(), 11)),
        ("float", RuntimeValue::from_float(0.1)),
        ("u64", RuntimeValue::from_u64(0x8000_0000_0000_0001)),
        ("enum", rt_enum_new(7, 1, RuntimeValue::NIL)),
    ];
    for word in words {
        for (what, value) in values {
            for handle in [
                rt_thread_spawn_isolated_with_args(word, value, wide),
                rt_thread_spawn_limited_with_args(word, value, wide, -1, -1, -1, -1),
            ] {
                assert_ne!(handle, 0, "{what}: spawn rejected");
                assert_eq!(rt_thread_join(handle), RuntimeValue::TRUE, "{what}");
                rt_thread_free(handle);
            }
        }
        let array = rt_array_new(4);
        assert_eq!(rt_thread_spawn_isolated_with_args(word, array, wide), 0);
        assert_eq!(rt_thread_spawn_limited_with_args(word, array, wide, -1, -1, -1, -1), 0);
        rt_array_free(array);
    }
}

#[test]
fn test_isolated_thread_raw_abi_keeps_non_integer_values() {
    let direct = native_direct_function_record(raw_mix2 as *const ());
    let word = (direct.as_ptr() as u64) << 3;
    for value in [RuntimeValue::NIL, RuntimeValue::TRUE, RuntimeValue::FALSE] {
        let handle = rt_thread_spawn_isolated_with_args(word, value, RuntimeValue::from_int(5));
        assert_eq!(count_wrong_results(vec![(handle, mix_words(value.0 as i64, 5))]), 0);
    }
}

#[cfg(windows)]
#[test]
fn test_isolated_thread_unmapped_word_fails_closed() {
    // A record word naming no committed memory is rejected, never read.
    let unmapped: u64 = 0x0000_1230_0000_0000;
    assert!(unsafe { native_callable(RT_WORKER_CLOSURE_ADDRESS, unmapped) }.is_none());
    assert_eq!(rt_thread_spawn_isolated(unmapped << 3, RuntimeValue::from_int(1)), 0);
    assert_eq!(
        rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, unmapped, RuntimeValue::from_int(1)),
        0
    );
}

// Two committed records at A and A << 3, each with a code entry: the word
// A << 3 is a valid machine address AND a valid int-tagged RuntimeValue. Any
// value-based classifier must guess (the 2026-11-06 resolver rejected it as
// ambiguous; the VA-ceiling rule took the address). With an explicit kind the
// spawner's declaration decides, so both spawns succeed deterministically and
// reach DIFFERENT workers.
struct DualDecodeFixture {
    low: usize,
    high: usize,
}

#[cfg(windows)]
unsafe fn map_fixed_page(addr: usize) -> bool {
    use windows_sys::Win32::System::Memory::{VirtualAlloc, MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE};
    VirtualAlloc(addr as *const std::ffi::c_void, 4096, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE) as usize == addr
}

#[cfg(windows)]
unsafe fn unmap_page(addr: usize) {
    use windows_sys::Win32::System::Memory::{VirtualFree, MEM_RELEASE};
    VirtualFree(addr as *mut std::ffi::c_void, 0, MEM_RELEASE);
}

#[cfg(unix)]
unsafe fn map_fixed_page(addr: usize) -> bool {
    let p = libc::mmap(
        addr as *mut libc::c_void,
        4096,
        libc::PROT_READ | libc::PROT_WRITE,
        libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
        -1,
        0,
    );
    if p == libc::MAP_FAILED {
        return false;
    }
    if p as usize != addr {
        libc::munmap(p, 4096);
        return false;
    }
    true
}

#[cfg(unix)]
unsafe fn unmap_page(addr: usize) {
    libc::munmap(addr as *mut libc::c_void, 4096);
}

impl DualDecodeFixture {
    fn new() -> Self {
        // Windows allocation granularity is 64 KiB, so both pages are 64 KiB
        // aligned. A << 3 stays below every user-VA ceiling, so the word is a
        // plausible address on every host.
        for shift in [28u32, 30, 32, 34, 36, 38, 40] {
            for slot in 1..8usize {
                let low = (slot << shift) + 0x10000 * 3;
                let high = low << 3;
                unsafe {
                    if !map_fixed_page(low) {
                        continue;
                    }
                    if !map_fixed_page(high) {
                        unmap_page(low);
                        continue;
                    }
                    *(low as *mut [u64; 2]) = [add_raw_words as *const () as usize as u64, 0];
                    *(high as *mut [u64; 2]) = [add_values as *const () as usize as u64, 0];
                }
                return DualDecodeFixture { low, high };
            }
        }
        panic!("could not map a dual-decode fixture page pair");
    }
}

impl Drop for DualDecodeFixture {
    fn drop(&mut self) {
        unsafe {
            unmap_page(self.low);
            unmap_page(self.high);
        }
    }
}

#[test]
fn test_isolated_thread_dual_decodable_word_follows_declared_kind() {
    let fx = DualDecodeFixture::new();
    let word = fx.high as u64;
    assert_eq!(word, (fx.low as u64) << 3);
    assert!(!native_word_exceeds_user_va(word));
    // VALUE: int-tagged -> record at A, raw worker (add_raw_words).
    let h = rt_thread_spawn_isolated_with_args(word, RuntimeValue::from_int(10), RuntimeValue::from_int(32));
    assert!(h != 0, "VALUE spawn of a dual-decodable word must not be rejected");
    assert_eq!(rt_thread_join(h).as_int(), 42);
    rt_thread_free(h);
    // ADDRESS: record at A << 3, RuntimeValue worker (add_values).
    let h = rt_thread_spawn_isolated_with_args_kind(
        RT_WORKER_CLOSURE_ADDRESS,
        word,
        RuntimeValue::from_int(10),
        RuntimeValue::from_int(32),
    );
    assert!(h != 0, "ADDRESS spawn of a dual-decodable word must not be rejected");
    assert_eq!(rt_thread_join(h).as_int(), 42);
    rt_thread_free(h);
}

#[test]
fn test_isolated_thread_explicit_kind_stress_concurrent_spawners() {
    // Stress: 16 spawners x 64 spawns = 1024 spawns per run, interleaving
    // every encoding (VALUE int-tagged raw, VALUE heap-tagged, ADDRESS,
    // direct-function records, and the dual-decodable fixture word) with
    // integer arguments that look like pointers (record addresses, page
    // multiples, values below 4096). A value-based classifier shows up as a
    // wrong sum or a rejected spawn.
    let fx = std::sync::Arc::new(DualDecodeFixture::new());
    let spawners: Vec<_> = (0..16i64)
        .map(|s| {
            let fx = fx.clone();
            thread::spawn(move || {
                for i in 0..64i64 {
                    let rv_record = native_closure_record(add_values as *const ());
                    let raw_record = native_closure_record(add_raw_words as *const ());
                    let rv_direct = native_direct_function_record(direct_add_values as *const ());
                    let raw_direct = native_direct_function_record(direct_add_raw as *const ());
                    let left = match i % 4 {
                        0 => raw_record.as_ptr() as i64,
                        1 => fx.low as i64,
                        2 => 0x1000 * (s + 1),
                        _ => 8 * i,
                    };
                    let right = 42 - left;
                    let (kind, word) = match (s + i) % 6 {
                        0 => (RT_WORKER_CLOSURE_VALUE, (raw_record.as_ptr() as u64) << 3),
                        1 => (RT_WORKER_CLOSURE_VALUE, (rv_record.as_ptr() as u64) | 1),
                        2 => (RT_WORKER_CLOSURE_ADDRESS, rv_record.as_ptr() as u64),
                        3 => (RT_WORKER_CLOSURE_VALUE, (raw_direct.as_ptr() as u64) << 3),
                        4 => (RT_WORKER_CLOSURE_ADDRESS, rv_direct.as_ptr() as u64),
                        _ if i % 2 == 0 => (RT_WORKER_CLOSURE_VALUE, fx.high as u64),
                        _ => (RT_WORKER_CLOSURE_ADDRESS, fx.high as u64),
                    };
                    let handle = rt_thread_spawn_isolated_with_args_kind(
                        kind,
                        word,
                        RuntimeValue::from_int(left),
                        RuntimeValue::from_int(right),
                    );
                    assert!(handle != 0, "spawner {} iter {} kind {} rejected", s, i, kind);
                    let result = rt_thread_join(handle);
                    assert!(result.is_int());
                    assert_eq!(result.as_int(), 42, "spawner {} iter {} kind {}", s, i, kind);
                    rt_thread_free(handle);
                }
            })
        })
        .collect();
    for s in spawners {
        s.join().expect("spawner panicked");
    }
}

#[test]
fn test_isolated_thread_legacy_value_entry_stress_concurrent_spawners() {
    // Same stress through the Simple-facing legacy entry (kind VALUE):
    // int-tagged raw records, heap-tagged records, and the dual-decodable
    // word, 16 x 64 = 1024 spawns per run.
    let fx = std::sync::Arc::new(DualDecodeFixture::new());
    let spawners: Vec<_> = (0..16i64)
        .map(|s| {
            let fx = fx.clone();
            thread::spawn(move || {
                for i in 0..64i64 {
                    let rv_record = native_closure_record(add_values as *const ());
                    let raw_record = native_closure_record(add_raw_words as *const ());
                    let left = if i % 2 == 0 { raw_record.as_ptr() as i64 } else { 0x1000 * (s + 1) };
                    let word = match (s + i) % 3 {
                        0 => (raw_record.as_ptr() as u64) << 3,
                        1 => (rv_record.as_ptr() as u64) | 1,
                        _ => fx.high as u64,
                    };
                    let handle = rt_thread_spawn_isolated_with_args(
                        word,
                        RuntimeValue::from_int(left),
                        RuntimeValue::from_int(42 - left),
                    );
                    assert!(handle != 0, "spawner {} iter {} word {:#x} rejected", s, i, word);
                    let result = rt_thread_join(handle);
                    assert_eq!(result.as_int(), 42, "spawner {} iter {} word {:#x}", s, i, word);
                    rt_thread_free(handle);
                }
            })
        })
        .collect();
    for s in spawners {
        s.join().expect("spawner panicked");
    }
}

#[test]
fn test_isolated_thread_is_done() {
    extern "C" fn slow_work(_closure: u64, v: RuntimeValue) -> RuntimeValue {
        thread::sleep(Duration::from_millis(50));
        v
    }

    let closure = native_closure_record(slow_work as *const ());
    let handle = rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, closure.as_ptr() as u64, RuntimeValue::from_int(1));

    // Thread should not be done immediately
    assert_eq!(rt_thread_is_done(handle), 0);

    // Wait for completion
    let result = rt_thread_join(handle);
    assert!(result.is_int());

    // Now should be done
    assert_eq!(rt_thread_is_done(handle), 1);

    rt_thread_free(handle);
}

#[test]
fn test_isolated_thread_error_non_blocking_and_captures_panic() {
    extern "C" fn clean_work(_closure: u64, v: RuntimeValue) -> RuntimeValue {
        v
    }

    let ok_closure = native_closure_record(clean_work as *const ());
    let ok_handle =
        rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, ok_closure.as_ptr() as u64, RuntimeValue::from_int(7));
    let _ = rt_thread_join(ok_handle);
    let ok_err = rt_thread_error(ok_handle);
    assert_eq!(crate::value::rt_string_len(ok_err), 0);
    rt_thread_free(ok_handle);

    // Exercise the real `WorkerCall::spawn()` panic path across multiple tight
    // iterations, verifying that `DoneGuard` publishes `done = true` strictly
    // AFTER `worker_error` is populated so `rt_thread_error(h)` is non-empty
    // the exact instant `rt_thread_is_done(h) == 1`.
    for iter in 0..16 {
        let call = WorkerCall::prepare(
            RT_WORKER_CLOSURE_ADDRESS,
            ok_closure.as_ptr() as u64,
            &[RuntimeValue::from_int(iter)],
        )
        .expect("WorkerCall::prepare should succeed for clean_work");
        let bad_id = call.spawn("panic-order-test", None, move || {
            panic!("runtime worker panic sentinel 20261227 iter={iter}");
        });
        while rt_thread_is_done(bad_id) == 0 {
            std::hint::spin_loop();
        }
        let err_val = rt_thread_error(bad_id);
        let err_len = crate::value::rt_string_len(err_val) as usize;
        assert!(
            err_len > 0,
            "iter {iter}: expected non-empty error immediately when rt_thread_is_done == 1"
        );
        let err_ptr = crate::value::rt_string_data(err_val);
        let err_str = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(err_ptr, err_len)) };
        let expected = format!("runtime worker panic sentinel 20261227 iter={iter}");
        assert!(
            err_str.contains(&expected),
            "iter {iter}: unexpected error text: {err_str}"
        );
        rt_thread_free(bad_id);
        assert_eq!(crate::value::rt_string_len(rt_thread_error(bad_id)), 0);
    }
}

#[test]
fn test_byte_array_from_hex_and_boxed_array_from_hex() {
    let hex_str = "00010f7f80feff";
    let hex_rv = unsafe { crate::value::rt_string_new(hex_str.as_ptr(), hex_str.len() as u64) };
    let packed = crate::value::rt_byte_array_from_hex(hex_rv);
    assert_eq!(crate::value::rt_array_len(packed), 7);
    assert_eq!(crate::value::rt_bytes_u8_at(packed, 0), 0x00);
    assert_eq!(crate::value::rt_bytes_u8_at(packed, 3), 0x7F);
    assert_eq!(crate::value::rt_bytes_u8_at(packed, 4), 0x80);
    assert_eq!(crate::value::rt_bytes_u8_at(packed, 6), 0xFF);

    let boxed = crate::value::rt_array_from_hex_bytes(hex_rv);
    assert_eq!(crate::value::rt_array_len(boxed), 7);
    assert_eq!(crate::value::rt_array_get(boxed, 0).as_int(), 0x00);
    assert_eq!(crate::value::rt_array_get(boxed, 3).as_int(), 0x7F);
    assert_eq!(crate::value::rt_array_get(boxed, 4).as_int(), 0x80);
    assert_eq!(crate::value::rt_array_get(boxed, 6).as_int(), 0xFF);
}

#[test]
fn test_thread_available_parallelism() {
    let cores = rt_thread_available_parallelism();
    assert!(cores >= 1);
}

#[test]
fn test_thread_sleep() {
    let start = std::time::Instant::now();
    rt_thread_sleep(50);
    let elapsed = start.elapsed();
    assert!(elapsed >= Duration::from_millis(40));
}

#[test]
fn test_thread_yield() {
    // Just verify it doesn't panic
    rt_thread_yield();
}

// ========================================================================
// Pool function-value kind (pool_native_function_payload_value_heuristic_2026-11-06)
// ========================================================================

const POOL_DIRECT_FUNCTION_MARKER: u64 = 0x5344_4952_4543_5446;

extern "C" fn pool_plus_one(input: i64) -> i64 {
    input + 1
}

extern "C" fn pool_plus_thousand(input: i64) -> i64 {
    input + 1000
}

// Direct-function records at A and A << 3. The word A << 3 is both the
// int-tagged Simple value of the record at A and the machine address of the
// record at A << 3; only the submitter knows which one it means.
struct PoolDualFixture {
    low: usize,
    high: usize,
}

impl PoolDualFixture {
    fn new() -> Self {
        for shift in [29u32, 31, 33, 35, 37, 39] {
            for slot in 1..8usize {
                let low = (slot << shift) + 0x10000 * 5;
                let high = low << 3;
                unsafe {
                    if !map_fixed_page(low) {
                        continue;
                    }
                    if !map_fixed_page(high) {
                        unmap_page(low);
                        continue;
                    }
                    *(low as *mut [u64; 2]) = [pool_plus_one as *const () as usize as u64, POOL_DIRECT_FUNCTION_MARKER];
                    *(high as *mut [u64; 2]) =
                        [pool_plus_thousand as *const () as usize as u64, POOL_DIRECT_FUNCTION_MARKER];
                }
                return PoolDualFixture { low, high };
            }
        }
        panic!("could not map a pool dual-decode fixture page pair");
    }
}

impl Drop for PoolDualFixture {
    fn drop(&mut self) {
        unsafe {
            unmap_page(self.low);
            unmap_page(self.high);
        }
    }
}

fn pool_direct_record(func: extern "C" fn(i64) -> i64) -> Box<[u64; 2]> {
    Box::new([func as *const () as usize as u64, POOL_DIRECT_FUNCTION_MARKER])
}

fn pool_run(state: i64, submit: impl Fn(i64) -> i64) -> i64 {
    let task = submit(state);
    assert!(task > 0, "pool submit rejected: {}", task);
    let result = unsafe { crate::rt_pool_task_join_i64_v1(task) };
    assert_eq!(unsafe { crate::rt_pool_task_release_i64_v1(task) }, 1);
    result
}

#[test]
fn test_pool_legacy_value_entry_stress_dual_decodable_word() {
    // The legacy entry is the Simple facade's: kind VALUE. 8 submitters x 128
    // = 1024 tasks mixing the dual-decodable word (int-tagged record at A,
    // must run pool_plus_one) and heap-tagged direct records.
    let fx = std::sync::Arc::new(PoolDualFixture::new());
    assert!(!native_word_exceeds_user_va(fx.high as u64));
    let state = unsafe { crate::rt_pool_state_create_v1(64) };
    assert!(state != 0);
    let submitters: Vec<_> = (0..8i64)
        .map(|s| {
            let fx = fx.clone();
            thread::spawn(move || {
                for i in 0..128i64 {
                    let rec = pool_direct_record(pool_plus_one);
                    let word = if (s + i) % 2 == 0 { fx.high as i64 } else { (rec.as_ptr() as i64) | 1 };
                    let r = pool_run(state, |st| unsafe { crate::rt_pool_state_try_submit_i64_v1(st, word, i) });
                    assert_eq!(r, i + 1, "submitter {} iter {} word {:#x}", s, i, word);
                }
            })
        })
        .collect();
    for s in submitters {
        s.join().expect("submitter panicked");
    }
    unsafe {
        crate::rt_pool_state_close_v1(state);
        crate::rt_pool_state_destroy_v1(state);
    }
}

#[test]
fn test_pool_explicit_kind_stress_and_rejection() {
    // 8 submitters x 128 = 1024 tasks through the kind entry, interleaving
    // ADDRESS records, VALUE int-tagged and heap-tagged records, and the
    // dual-decodable word under both kinds (A -> +1, A << 3 -> +1000).
    let fx = std::sync::Arc::new(PoolDualFixture::new());
    let state = unsafe { crate::rt_pool_state_create_v1(64) };
    assert!(state != 0);
    let submitters: Vec<_> = (0..8i64)
        .map(|s| {
            let fx = fx.clone();
            thread::spawn(move || {
                for i in 0..128i64 {
                    let rec = pool_direct_record(pool_plus_one);
                    let addr = rec.as_ptr() as i64;
                    let (kind, word, want) = match (s + i) % 5 {
                        0 => (RT_WORKER_CLOSURE_ADDRESS, addr, i + 1),
                        1 => (RT_WORKER_CLOSURE_VALUE, addr << 3, i + 1),
                        2 => (RT_WORKER_CLOSURE_VALUE, addr | 1, i + 1),
                        3 => (RT_WORKER_CLOSURE_VALUE, fx.high as i64, i + 1),
                        _ => (RT_WORKER_CLOSURE_ADDRESS, fx.high as i64, i + 1000),
                    };
                    let r = pool_run(state, |st| unsafe {
                        crate::rt_pool_state_try_submit_i64_kind_v1(st, kind, word, i)
                    });
                    assert_eq!(r, want, "submitter {} iter {} kind {} word {:#x}", s, i, kind, word);
                }
            })
        })
        .collect();
    for s in submitters {
        s.join().expect("submitter panicked");
    }
    // Unknown kinds and non-int/heap tags are rejected, never guessed.
    let rec = pool_direct_record(pool_plus_one);
    let addr = rec.as_ptr() as i64;
    for (kind, word) in [(0, addr), (3, addr), (-1, addr << 3), (RT_WORKER_CLOSURE_VALUE, addr | 2)] {
        assert_eq!(unsafe { crate::rt_pool_state_try_submit_i64_kind_v1(state, kind, word, 1) }, -3);
    }
    // ADDRESS above the user-VA ceiling is no address.
    assert_eq!(
        unsafe { crate::rt_pool_state_try_submit_i64_kind_v1(state, RT_WORKER_CLOSURE_ADDRESS, addr << 20, 1) },
        -3
    );
    unsafe {
        crate::rt_pool_state_close_v1(state);
        crate::rt_pool_state_destroy_v1(state);
    }
}

// bug: seed_jit_spawned_thread_never_runs_join_segv_2026-11-09
// A seed-JIT closure is a registered HeapObjectType::Closure (rt_closure_new)
// passed as a TAG_HEAP RuntimeValue. Its word 0 is the HeapHeader, so treating
// it as a native record called the header as code: body never ran, join SEGV'd.
extern "C" fn boxed_add(closure: RuntimeValue, v1: RuntimeValue, v2: RuntimeValue) -> RuntimeValue {
    assert_eq!(closure.heap_type(), Some(crate::value::HeapObjectType::Closure));
    RuntimeValue::from_int(v1.as_int() + v2.as_int())
}

extern "C" fn boxed_double(closure: RuntimeValue, v: RuntimeValue) -> RuntimeValue {
    assert_eq!(closure.heap_type(), Some(crate::value::HeapObjectType::Closure));
    RuntimeValue::from_int(v.as_int() * 2)
}

#[test]
fn test_isolated_thread_runs_runtime_heap_closure() {
    let closure = crate::value::rt_closure_new(boxed_double as *const u8, 0);
    let handle = rt_thread_spawn_isolated(closure.0, RuntimeValue::from_int(21));
    assert!(handle != 0);
    let result = rt_thread_join(handle);
    assert!(result.is_int());
    assert_eq!(result.as_int(), 42);
    rt_thread_free(handle);
}

#[test]
fn test_isolated_thread_with_args_runs_runtime_heap_closure() {
    let closure = crate::value::rt_closure_new(boxed_add as *const u8, 0);
    let handle =
        rt_thread_spawn_isolated_with_args(closure.0, RuntimeValue::from_int(3), RuntimeValue::from_int(4));
    assert!(handle != 0);
    let result = rt_thread_join(handle);
    assert!(result.is_int());
    assert_eq!(result.as_int(), 7);
    rt_thread_free(handle);
}

#[test]
fn test_isolated_thread_runtime_heap_closure_stress() {
    let closure = crate::value::rt_closure_new(boxed_add as *const u8, 0);
    let handles: Vec<u64> = (0..64)
        .map(|i| rt_thread_spawn_isolated_with_args(closure.0, RuntimeValue::from_int(i), RuntimeValue::from_int(i)))
        .collect();
    for (i, handle) in handles.into_iter().enumerate() {
        assert!(handle != 0);
        let result = rt_thread_join(handle);
        assert_eq!(result.as_int(), 2 * i as i64);
        rt_thread_free(handle);
    }
}

#[cfg(target_os = "macos")]
#[test]
fn test_darwin_native_address_is_code_mach_vm_submaps_and_data_rejection() {
    // Mutable statics live in __DATA,__data / __DATA,__bss (unlike immutable
    // `static`, which LLVM merges into __TEXT,__const).
    static DATA: [AtomicI64; 2] = [AtomicI64::new(1), AtomicI64::new(2)];
    static BSS: [AtomicI64; 2] = [AtomicI64::new(0), AtomicI64::new(0)];

    unsafe {
        let local_code = boxed_double as *const () as usize;
        assert!(super::native_address_is_code(local_code));
        assert!(!super::native_address_is_code(DATA.as_ptr() as usize));
        assert!(!super::native_address_is_code(BSS.as_ptr() as usize));

        // dyld shared cache entries live in nested VM submaps.
        let shared_code = libc::dlsym(libc::RTLD_DEFAULT, b"puts\0".as_ptr() as *const libc::c_char) as usize;
        let shared_data = libc::dlsym(libc::RTLD_DEFAULT, b"__stdoutp\0".as_ptr() as *const libc::c_char) as usize;
        assert!(shared_code != 0);
        assert!(shared_data != 0);
        assert!(super::native_address_is_code(libc::puts as *const () as usize));
        assert!(super::native_address_is_code(shared_code));
        assert!(!super::native_address_is_code(shared_data));

        #[cfg(target_arch = "aarch64")]
        {
            let tag = 0x42usize << 56;
            assert!(super::native_address_is_code(local_code | tag));
            assert!(super::native_address_is_code(shared_code | tag));
            assert!(!super::native_address_is_code((DATA.as_ptr() as usize) | tag));
            assert!(!super::native_address_is_code(tag | 1));
        }

        assert!(!super::native_address_is_code(0));
        assert!(!super::native_address_is_code(1));
        assert!(!super::native_address_is_code(4095));

        let page_size_l = libc::sysconf(libc::_SC_PAGESIZE);
        assert!(page_size_l > 0);
        let page_size = page_size_l as usize;

        let map_exec = |bytes: usize| -> *mut libc::c_void {
            let mut p = libc::mmap(
                std::ptr::null_mut(),
                bytes,
                libc::PROT_READ | libc::PROT_EXEC,
                libc::MAP_PRIVATE | libc::MAP_ANON,
                -1,
                0,
            );
            if p == libc::MAP_FAILED {
                p = libc::mmap(
                    std::ptr::null_mut(),
                    bytes,
                    libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
                    libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_JIT,
                    -1,
                    0,
                );
            }
            p
        };

        let rw_page = libc::mmap(
            std::ptr::null_mut(),
            page_size,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANON,
            -1,
            0,
        );
        assert!(rw_page != libc::MAP_FAILED);
        assert!(!super::native_address_is_code(rw_page as usize));
        assert_eq!(libc::munmap(rw_page, page_size), 0);
        assert!(!super::native_address_is_code(rw_page as usize));

        let rx_page = map_exec(page_size);
        assert!(rx_page != libc::MAP_FAILED);
        assert!(super::native_address_is_code(rx_page as usize));
        assert_eq!(libc::mprotect(rx_page, page_size, libc::PROT_NONE), 0);
        assert!(!super::native_address_is_code(rx_page as usize));
        assert_eq!(libc::munmap(rx_page, page_size), 0);
        assert!(!super::native_address_is_code(rx_page as usize));

        // Unmap page 0 while page 1 stays RX so mach_vm_region_recurse advances past the gap.
        let two_pages = map_exec(2 * page_size);
        assert!(two_pages != libc::MAP_FAILED);
        let page0 = two_pages as *mut u8;
        let page1 = page0.add(page_size);
        assert!(super::native_address_is_code(page0 as usize));
        assert!(super::native_address_is_code(page1 as usize));
        assert_eq!(libc::munmap(page0 as *mut libc::c_void, page_size), 0);
        assert!(!super::native_address_is_code(page0 as usize));
        assert!(super::native_address_is_code(page1 as usize));
        assert_eq!(libc::munmap(page1 as *mut libc::c_void, page_size), 0);
        assert!(!super::native_address_is_code(page1 as usize));
    }
}
