//! Thread handles under concurrent use: one join wins, a free during a join is
//! safe, and a handle kept after its free names nothing. Each test runs in its
//! own process, because the old code used freed memory here.
//! Twin: rt_thread_owner_contract_selfcheck.c.
//! bug: isolated_thread_done_flag_data_race_2026-12-22

use super::*;
use crate::own_process_test::in_own_process;

static GATE: AtomicBool = AtomicBool::new(false);

extern "C" fn nap(value: i64, _: i64) -> RuntimeValue {
    thread::sleep(Duration::from_millis(1));
    RuntimeValue(value as u64)
}

extern "C" fn gated(value: i64, _: i64) -> RuntimeValue {
    while !GATE.load(Ordering::Acquire) {
        thread::yield_now();
    }
    RuntimeValue(value as u64)
}

/// One of the two handle families.
struct Family {
    spawn: fn(u64, i64) -> u64,
    join: extern "C" fn(u64) -> RuntimeValue,
    is_done: extern "C" fn(u64) -> i64,
    id: extern "C" fn(u64) -> i64,
    free: extern "C" fn(u64),
}

const ZERO: RuntimeValue = RuntimeValue(0); // the tagged integer 0

const FAMILIES: [Family; 2] = [
    Family {
        spawn: |worker, value| rt_thread_spawn_isolated_with_args(worker, RuntimeValue::from_int(value), ZERO),
        join: rt_thread_join,
        is_done: rt_thread_is_done,
        id: rt_thread_id,
        free: rt_thread_free,
    },
    Family {
        spawn: |worker, value| {
            rt_thread_spawn_limited_with_args(worker, RuntimeValue::from_int(value), ZERO, -1, -1, -1, -1)
        },
        join: rt_thread_join_limited,
        is_done: rt_thread_is_done_limited,
        id: rt_thread_id_limited,
        free: rt_thread_free_limited,
    },
];

/// Two callers join and then free one handle, as thread_join_by_id does, while
/// new threads could take over whatever the frees released.
#[test]
fn concurrent_join_then_free_has_one_winner() {
    if !in_own_process("executor::handle_tests::concurrent_join_then_free_has_one_winner") {
        return;
    }
    let worker = nap as *const () as u64;
    for family in &FAMILIES {
        for _ in 0..200 {
            let handle = (family.spawn)(worker, 4242);
            assert_ne!(handle, 0);
            let results = thread::scope(|scope| {
                let join_free = || {
                    let result = (family.join)(handle);
                    (family.free)(handle);
                    result
                };
                let joiners = [scope.spawn(join_free), scope.spawn(join_free)];
                for value in 77..81 {
                    let other = (family.spawn)(worker, value);
                    assert!(other != 0 && other != handle);
                    assert_eq!((family.join)(other).0, value as u64);
                    (family.free)(other);
                }
                joiners.map(|joiner| joiner.join().unwrap())
            });
            assert!(results.contains(&RuntimeValue(4242)) && results.contains(&RuntimeValue::NIL));
        }
    }
}

#[test]
fn free_during_a_join_keeps_the_join_alive() {
    if !in_own_process("executor::handle_tests::free_during_a_join_keeps_the_join_alive") {
        return;
    }
    for family in &FAMILIES {
        GATE.store(false, Ordering::Release);
        let handle = (family.spawn)(gated as *const () as u64, 4242);
        let joiner = thread::spawn({
            let join = family.join;
            move || join(handle)
        });
        while thread_of(handle).unwrap().worker.lock().unwrap().is_some() {
            thread::yield_now();
        }
        // The worker still runs, and the join that lost answers at once.
        assert_eq!((family.is_done)(handle), 0);
        assert_eq!((family.join)(handle), RuntimeValue::NIL);
        (family.free)(handle);
        assert_eq!((family.is_done)(handle), 1);
        GATE.store(true, Ordering::Release);
        assert_eq!(joiner.join().unwrap().0, 4242);
    }
}

#[test]
fn a_freed_handle_names_nothing() {
    if !in_own_process("executor::handle_tests::a_freed_handle_names_nothing") {
        return;
    }
    let worker = nap as *const () as u64;
    for family in &FAMILIES {
        let stale = (family.spawn)(worker, 1);
        (family.free)(stale);
        let live = (family.spawn)(worker, 2);
        assert_ne!(live, stale);
        assert!((family.id)(live) > 0);
        for handle in [stale, u64::MAX] {
            assert_eq!((family.join)(handle), RuntimeValue::NIL);
            assert_eq!((family.is_done)(handle), 1);
            assert_eq!((family.id)(handle), 0);
            assert_eq!(rt_thread_was_killed(handle), 0);
            assert_eq!(rt_thread_get_violation_type(handle), VIOLATION_NONE);
            assert_eq!(rt_thread_get_violation_value(handle), 0);
            (family.free)(handle);
        }
        assert_eq!((family.join)(live).0, 2);
        (family.free)(live);
    }
}

/// A limited worker that panicked, as a handle. A real worker's panic would
/// abort at its `extern "C"` boundary.
fn panicked_worker(message: &'static str) -> u64 {
    let id = NEXT_THREAD_ID.fetch_add(1, Ordering::SeqCst);
    let worker = thread::spawn(move || std::panic::panic_any(message));
    let thread = ThreadHandle {
        worker: Mutex::new(Some((worker, Arc::new(WorkerInputs(Vec::new()))))),
        done: Arc::default(),
        error: Arc::new(Mutex::new(None)),
        limits: Some(LimitState {
            cpu_time_limit: Some(3),
            memory_limit: Some(4096),
            ..LimitState::default()
        }),
    };
    THREADS.write().unwrap().insert(id, Arc::new(thread));
    id
}

#[test]
fn either_join_records_a_limit_violation() {
    for family in &FAMILIES {
        for (message, kind, value) in [
            ("CPU time exceeded", VIOLATION_CPU_TIME, 3),
            ("memory allocation failed", VIOLATION_MEMORY, 4096),
            ("other", VIOLATION_UNKNOWN, 0),
        ] {
            let handle = panicked_worker(message);
            assert_eq!(rt_thread_was_killed(handle), 0);
            assert_eq!((family.join)(handle), RuntimeValue::NIL);
            assert_eq!(rt_thread_was_killed(handle), 1);
            assert_eq!(rt_thread_get_violation_type(handle), kind);
            assert_eq!(rt_thread_get_violation_value(handle), value);
            (family.free)(handle);
        }
    }
}
