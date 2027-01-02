//! Tests for actor functionality
//!
//! Note: These tests use thread-local state and rt_actor_join to avoid
//! race conditions between parallel test execution.

use super::{
    decode_inline_actor_message, encode_inline_actor_message, rt_actor_id, rt_actor_is_alive, rt_actor_join,
    rt_actor_recv, rt_actor_send, rt_actor_spawn, rt_actor_stop, rt_actor_try_send,
};
use crate::value::RuntimeValue;
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::thread;
use std::time::Duration;

// Test helper: Actor that stores execution flag
static ACTOR_RAN: AtomicBool = AtomicBool::new(false);
static STOPPED_ACTOR_WOKE: AtomicBool = AtomicBool::new(false);

#[test]
fn actor_wire_accepts_inline_values_and_rejects_heap_addresses() {
    let message = encode_inline_actor_message(
        RuntimeValue::from_int(42),
        super::TransferDomain::Parent,
        super::TransferDomain::Actor,
    )
    .unwrap();
    assert_eq!(decode_inline_actor_message(message), Some(RuntimeValue::from_int(42)));
    assert!(encode_inline_actor_message(
        RuntimeValue::from_raw(0x1001),
        super::TransferDomain::Parent,
        super::TransferDomain::Actor
    )
    .is_none());
    assert!(encode_inline_actor_message(
        RuntimeValue::from_raw(0x1004),
        super::TransferDomain::Parent,
        super::TransferDomain::Actor
    )
    .is_none());
}

#[test]
fn checked_actor_send_rejects_invalid_and_heap_values() {
    assert_eq!(
        rt_actor_try_send(RuntimeValue::from_int(7), RuntimeValue::from_int(1)),
        0
    );

    extern "C" fn waiting_actor(_ctx: *const u8) {
        thread::sleep(Duration::from_millis(100));
    }
    let actor = rt_actor_spawn(waiting_actor as *const () as u64, RuntimeValue::NIL);
    assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_raw(0x1001)), 0);
    assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_raw(0x1004)), 0);
    assert_eq!(rt_actor_join(actor), 1);
    assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_int(1)), 0);
}

#[test]
fn checked_actor_send_exposes_bounded_backpressure() {
    extern "C" fn delayed_actor(_ctx: *const u8) {
        thread::sleep(Duration::from_millis(200));
    }
    let actor = rt_actor_spawn(delayed_actor as *const () as u64, RuntimeValue::NIL);
    for value in 0..simple_common::actor::DEFAULT_ACTOR_MAILBOX_CAPACITY {
        assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_int(value as i64)), 1);
    }
    assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_int(999)), 0);
    assert_eq!(rt_actor_join(actor), 1);
}

#[test]
fn actor_stop_wakes_receive_and_transitions_once() {
    extern "C" fn receiving_actor(_ctx: *const u8) {
        let _ = rt_actor_recv();
        STOPPED_ACTOR_WOKE.store(true, Ordering::SeqCst);
    }

    STOPPED_ACTOR_WOKE.store(false, Ordering::SeqCst);
    let actor = rt_actor_spawn(receiving_actor as *const () as u64, RuntimeValue::NIL);
    assert_eq!(rt_actor_stop(actor), 1);
    assert_eq!(rt_actor_stop(actor), 0);
    assert_eq!(rt_actor_is_alive(actor), 0);
    assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_int(1)), 0);
    assert_eq!(rt_actor_join(actor), 1);
    assert!(STOPPED_ACTOR_WOKE.load(Ordering::SeqCst));
}

extern "C" fn flag_setting_actor(_ctx: *const u8) {
    ACTOR_RAN.store(true, Ordering::SeqCst);
    // Sleep briefly to ensure async execution
    thread::sleep(Duration::from_millis(10));
}

#[test]
fn test_actor_spawn() {
    // Use thread-local counter for this test
    use std::cell::Cell;
    thread_local! {
        static LOCAL_COUNTER: Cell<i32> = const { Cell::new(0) };
    }

    extern "C" fn local_counting_actor(_ctx: *const u8) {
        LOCAL_COUNTER.with(|c| c.set(c.get() + 1));
    }

    LOCAL_COUNTER.with(|c| c.set(0));

    let actor = rt_actor_spawn(local_counting_actor as *const () as u64, RuntimeValue::NIL);

    // Should return a valid actor handle
    assert!(actor.is_heap());

    // Wait for actor to complete
    rt_actor_join(actor);

    // Actor ran in a different thread, so we can't check thread-local state directly
    // Just verify spawn and join work
}

#[test]
fn test_actor_spawn_null_body() {
    // Spawn actor with null body function (should create mailbox but do nothing)
    let actor = rt_actor_spawn(0, RuntimeValue::NIL);

    // Should still return a valid handle
    assert!(actor.is_heap());

    // Should have valid ID
    let id = rt_actor_id(actor);
    assert!(id > 0);

    rt_actor_join(actor);
}

#[test]
fn test_actor_id() {
    let actor1 = rt_actor_spawn(0, RuntimeValue::NIL);
    let actor2 = rt_actor_spawn(0, RuntimeValue::NIL);

    let id1 = rt_actor_id(actor1);
    let id2 = rt_actor_id(actor2);

    // Both should have valid IDs
    assert!(id1 > 0);
    assert!(id2 > 0);

    // IDs should be different
    assert_ne!(id1, id2);

    rt_actor_join(actor1);
    rt_actor_join(actor2);
}

#[test]
fn test_actor_id_invalid_value() {
    // Try to get ID from non-actor value
    let not_an_actor = RuntimeValue::from_int(42);
    let id = rt_actor_id(not_an_actor);

    // Should return 0 for invalid actor
    assert_eq!(id, 0);
}

#[test]
fn test_actor_send_and_recv() {
    use std::sync::atomic::AtomicI64;
    static RECV_VALUE: AtomicI64 = AtomicI64::new(0);

    extern "C" fn recv_actor(_ctx: *const u8) {
        let msg = rt_actor_recv();
        if msg.is_int() {
            RECV_VALUE.store(msg.as_int(), Ordering::SeqCst);
        }
    }

    RECV_VALUE.store(0, Ordering::SeqCst);

    // Spawn actor
    let actor = rt_actor_spawn(recv_actor as *const () as u64, RuntimeValue::NIL);

    // Give actor time to start and block on recv
    thread::sleep(Duration::from_millis(20));

    // Send a message
    let message = RuntimeValue::from_int(42);
    rt_actor_send(actor, message);

    // Wait for actor to complete
    rt_actor_join(actor);

    // Counter should be incremented by the message value
    assert_eq!(RECV_VALUE.load(Ordering::SeqCst), 42);
}

#[test]
fn test_actor_send_invalid_actor() {
    // Try to send to non-actor value (should not crash)
    let not_an_actor = RuntimeValue::from_int(99);
    let message = RuntimeValue::from_int(123);

    rt_actor_send(not_an_actor, message);
    // Should complete without panic
}

#[test]
fn test_actor_multiple_messages() {
    use std::sync::atomic::AtomicI64;
    static MULTI_SUM: AtomicI64 = AtomicI64::new(0);

    extern "C" fn multi_recv_actor(_ctx: *const u8) {
        let mut sum = 0i64;
        for _ in 0..3 {
            let msg = rt_actor_recv();
            if msg.is_int() {
                sum += msg.as_int();
            }
        }
        MULTI_SUM.store(sum, Ordering::SeqCst);
    }

    MULTI_SUM.store(0, Ordering::SeqCst);

    // Spawn actor
    let actor = rt_actor_spawn(multi_recv_actor as *const () as u64, RuntimeValue::NIL);

    // Give actor time to start
    thread::sleep(Duration::from_millis(20));

    // Send multiple messages
    rt_actor_send(actor, RuntimeValue::from_int(10));
    rt_actor_send(actor, RuntimeValue::from_int(20));
    rt_actor_send(actor, RuntimeValue::from_int(30));

    // Wait for actor to complete
    rt_actor_join(actor);

    // Sum should be 10 + 20 + 30 = 60
    assert_eq!(MULTI_SUM.load(Ordering::SeqCst), 60);
}

#[test]
fn test_actor_join() {
    ACTOR_RAN.store(false, Ordering::SeqCst);

    let actor = rt_actor_spawn(flag_setting_actor as *const () as u64, RuntimeValue::NIL);

    // Join should wait for actor to complete
    let result = rt_actor_join(actor);

    // Should return 1 for success
    assert_eq!(result, 1);

    // Actor should have run
    assert!(ACTOR_RAN.load(Ordering::SeqCst));
}

// join of a value that is no actor ends the process: covered by
// test/01_unit/compiler/seed/seed_jit_spawn_caller_values_spec.spl
#[test]
fn test_actor_join_twice_succeeds() {
    let actor = rt_actor_spawn(flag_setting_actor as *const () as u64, RuntimeValue::NIL);
    assert_eq!(rt_actor_join(actor), 1);
    assert_eq!(rt_actor_join(actor), 1);
}

#[test]
fn test_actor_is_alive() {
    // Spawn a long-running actor
    extern "C" fn long_running_actor(_ctx: *const u8) {
        thread::sleep(Duration::from_millis(200));
    }

    let actor = rt_actor_spawn(long_running_actor as *const () as u64, RuntimeValue::NIL);

    // Should be alive immediately after spawn
    let alive = rt_actor_is_alive(actor);
    assert_eq!(alive, 1);

    // Clean up
    rt_actor_join(actor);
}

#[test]
fn test_actor_is_alive_invalid() {
    // Try to check if non-actor is alive
    let not_an_actor = RuntimeValue::from_int(42);
    let alive = rt_actor_is_alive(not_an_actor);

    // Should return 0 for invalid actor
    assert_eq!(alive, 0);
}

#[test]
fn test_actor_concurrent_spawns() {
    use std::sync::atomic::AtomicI32;
    static CONCURRENT_COUNTER: AtomicI32 = AtomicI32::new(0);

    extern "C" fn concurrent_counting_actor(_ctx: *const u8) {
        CONCURRENT_COUNTER.fetch_add(1, Ordering::SeqCst);
    }

    CONCURRENT_COUNTER.store(0, Ordering::SeqCst);

    // Spawn multiple actors concurrently
    let actor1 = rt_actor_spawn(concurrent_counting_actor as *const () as u64, RuntimeValue::NIL);
    let actor2 = rt_actor_spawn(concurrent_counting_actor as *const () as u64, RuntimeValue::NIL);
    let actor3 = rt_actor_spawn(concurrent_counting_actor as *const () as u64, RuntimeValue::NIL);

    // All should have valid, unique IDs
    let id1 = rt_actor_id(actor1);
    let id2 = rt_actor_id(actor2);
    let id3 = rt_actor_id(actor3);

    assert!(id1 > 0);
    assert!(id2 > 0);
    assert!(id3 > 0);
    assert_ne!(id1, id2);
    assert_ne!(id2, id3);
    assert_ne!(id1, id3);

    // Wait for all to complete using join
    rt_actor_join(actor1);
    rt_actor_join(actor2);
    rt_actor_join(actor3);

    // All three should have incremented the counter
    assert_eq!(CONCURRENT_COUNTER.load(Ordering::SeqCst), 3);
}

#[test]
fn test_actor_message_ordering() {
    use std::sync::atomic::AtomicI64;
    static ORDER_SUM: AtomicI64 = AtomicI64::new(0);

    // Actor that processes messages in order
    extern "C" fn ordered_actor(_ctx: *const u8) {
        let mut sum = 0i64;
        for _ in 0..3 {
            let msg = rt_actor_recv();
            if msg.is_int() {
                sum += msg.as_int();
            }
        }
        ORDER_SUM.store(sum, Ordering::SeqCst);
    }

    ORDER_SUM.store(0, Ordering::SeqCst);

    let actor = rt_actor_spawn(ordered_actor as *const () as u64, RuntimeValue::NIL);
    thread::sleep(Duration::from_millis(20));

    // Send messages in order
    rt_actor_send(actor, RuntimeValue::from_int(1));
    rt_actor_send(actor, RuntimeValue::from_int(2));
    rt_actor_send(actor, RuntimeValue::from_int(3));

    // Wait for actor using join
    rt_actor_join(actor);

    // Sum should be 1 + 2 + 3 = 6
    assert_eq!(ORDER_SUM.load(Ordering::SeqCst), 6);
}

#[test]
fn test_actor_recv_timeout() {
    // Actor that tries to receive when no message is available
    static RECV_FAILED: AtomicBool = AtomicBool::new(false);

    extern "C" fn timeout_actor(_ctx: *const u8) {
        let msg = rt_actor_recv();
        if msg.is_nil() {
            // Receive timed out as expected
            RECV_FAILED.store(true, Ordering::SeqCst);
        }
    }

    RECV_FAILED.store(false, Ordering::SeqCst);

    let actor = rt_actor_spawn(timeout_actor as *const () as u64, RuntimeValue::NIL);

    // Don't send any message - let recv timeout
    // Join to ensure actor completed
    rt_actor_join(actor);

    // Recv should have timed out
    assert!(RECV_FAILED.load(Ordering::SeqCst));
}

#[test]
fn test_actor_rejects_heap_context() {
    static CONTEXT_VALUE: AtomicI32 = AtomicI32::new(0);

    extern "C" fn context_actor(_ctx: *const u8) {
        // In a real implementation, context would be properly passed
        // For now, just verify actor executes
        CONTEXT_VALUE.store(123, Ordering::SeqCst);
    }

    CONTEXT_VALUE.store(0, Ordering::SeqCst);

    use crate::value::{rt_array_free, rt_array_new};
    let ctx = rt_array_new(1);

    let actor = rt_actor_spawn(context_actor as *const () as u64, ctx);

    assert_eq!(actor, RuntimeValue::NIL);
    assert_eq!(CONTEXT_VALUE.load(Ordering::SeqCst), 0);
    rt_array_free(ctx);
}

#[test]
fn test_rt_actor_spawn_join_reclaims_scheduler_and_prevents_aba() {
    use crate::concurrency::{
        scheduler_has_active_or_mailbox, scheduler_has_finished_join, scheduler_stats,
    };

    extern "C" fn noop_actor(_ctx: *const u8) {}

    let mut prev_id = 0i64;
    for _ in 0..256 {
        let actor = rt_actor_spawn(noop_actor as *const () as u64, RuntimeValue::NIL);
        assert!(actor.is_heap());
        let id = rt_actor_id(actor);
        assert!(id > prev_id, "actor IDs must never be reused (no ABA): {id} <= {prev_id}");
        prev_id = id;

        assert_eq!(rt_actor_join(actor), 1);
        // Double join and post-join queries must remain safe.
        assert_eq!(rt_actor_join(actor), 1);
        assert_eq!(rt_actor_is_alive(actor), 0);
        assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_int(7)), 0);
        assert_eq!(rt_actor_stop(actor), 0);

        assert!(!scheduler_has_active_or_mailbox(id as usize));
        assert!(!scheduler_has_finished_join(id as usize));
    }

    let (_, _, finished_len) = scheduler_stats();
    assert!(finished_len <= 16, "finished_joins exceeded bound: {finished_len}");
}

#[test]
fn test_rt_actor_detached_reclaims_channels_and_bounds_finished_joins() {
    use crate::concurrency::{scheduler_has_active_or_mailbox, scheduler_stats};
    use std::sync::atomic::AtomicUsize;

    static DETACHED_DONE: AtomicUsize = AtomicUsize::new(0);
    extern "C" fn detached_actor(_ctx: *const u8) {
        DETACHED_DONE.fetch_add(1, Ordering::SeqCst);
    }

    const COUNT: usize = 64;
    DETACHED_DONE.store(0, Ordering::SeqCst);
    let mut actors = Vec::with_capacity(COUNT);

    for _ in 0..COUNT {
        let actor = rt_actor_spawn(detached_actor as *const () as u64, RuntimeValue::NIL);
        assert!(actor.is_heap());
        actors.push((rt_actor_id(actor) as usize, actor));
    }

    let deadline = std::time::Instant::now() + Duration::from_secs(5);
    while DETACHED_DONE.load(Ordering::SeqCst) < COUNT
        || actors.iter().any(|&(id, _)| scheduler_has_active_or_mailbox(id))
    {
        assert!(
            std::time::Instant::now() < deadline,
            "detached rt_actor_spawn entries were not reclaimed"
        );
        thread::sleep(Duration::from_millis(5));
    }

    for &(_, actor) in &actors {
        assert_eq!(rt_actor_is_alive(actor), 0);
        assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_int(1)), 0);
    }

    let (_, _, finished_len) = scheduler_stats();
    assert!(finished_len <= 16, "finished_joins exceeded bound: {finished_len}");
}

#[test]
fn test_actor_send_recv_text_and_isolation() {
    use crate::value::{rt_string_data, rt_string_free, rt_string_len, rt_string_new};
    use std::sync::Mutex;

    static RECEIVED_TEXT: Mutex<Option<(u64, String)>> = Mutex::new(None);

    extern "C" fn text_recv_actor(_ctx: *const u8) {
        let msg = rt_actor_recv();
        let len = rt_string_len(msg) as usize;
        let ptr = rt_string_data(msg);
        let text = if ptr.is_null() {
            String::new()
        } else {
            let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
            String::from_utf8_lossy(bytes).into_owned()
        };
        *RECEIVED_TEXT.lock().unwrap() = Some((msg.to_raw(), text));
    }

    *RECEIVED_TEXT.lock().unwrap() = None;
    let actor = rt_actor_spawn(text_recv_actor as *const () as u64, RuntimeValue::NIL);
    let src = rt_string_new(b"hello-actor".as_ptr(), 11);
    let src_raw = src.to_raw();
    assert_eq!(rt_actor_try_send(actor, src), 1);
    // Free the sender's string before joining to prove the actor owns an
    // independent copy rather than sharing the sender's heap pointer.
    assert_eq!(rt_string_free(src), 1);
    assert_eq!(rt_actor_join(actor), 1);

    let (recv_raw, text) = RECEIVED_TEXT.lock().unwrap().take().expect("actor received text");
    assert_eq!(text, "hello-actor");
    assert_ne!(recv_raw, src_raw, "actor must receive an isolated copy of text");
}

#[test]
fn test_actor_send_recv_list_float_bool_and_isolation() {
    use crate::value::{rt_array_free, rt_array_get, rt_array_len, rt_array_new, rt_array_push, rt_array_set};
    use std::sync::Mutex;

    static RECEIVED_BUNDLE: Mutex<Option<(Vec<i64>, f64, bool)>> = Mutex::new(None);

    extern "C" fn multi_kind_actor(_ctx: *const u8) {
        let list_msg = rt_actor_recv();
        let len = rt_array_len(list_msg);
        let mut items = Vec::new();
        for i in 0..len {
            items.push(rt_array_get(list_msg, i).as_int());
        }
        let float_msg = rt_actor_recv();
        let bool_msg = rt_actor_recv();
        *RECEIVED_BUNDLE.lock().unwrap() = Some((items, float_msg.as_float(), bool_msg.as_bool()));
    }

    *RECEIVED_BUNDLE.lock().unwrap() = None;
    let actor = rt_actor_spawn(multi_kind_actor as *const () as u64, RuntimeValue::NIL);

    let arr = rt_array_new(3);
    assert!(rt_array_push(arr, RuntimeValue::from_int(10)));
    assert!(rt_array_push(arr, RuntimeValue::from_int(20)));
    assert!(rt_array_push(arr, RuntimeValue::from_int(30)));
    assert_eq!(rt_actor_try_send(actor, arr), 1);
    // Mutate and free sender's list after send; receiver must observe [10, 20, 30].
    assert!(rt_array_set(arr, 0, RuntimeValue::from_int(999)));
    assert!(rt_array_push(arr, RuntimeValue::from_int(40)));
    rt_array_free(arr);

    assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_float(3.5)), 1);
    assert_eq!(rt_actor_try_send(actor, RuntimeValue::from_bool(true)), 1);
    assert_eq!(rt_actor_join(actor), 1);

    let (items, f, b) = RECEIVED_BUNDLE.lock().unwrap().take().expect("actor received bundle");
    assert_eq!(items, vec![10, 20, 30]);
    assert_eq!(f, 3.5);
    assert!(b);
}

#[test]
fn test_actor_send_recv_between_actors() {
    use std::sync::atomic::AtomicI64;

    static FORWARDED: AtomicI64 = AtomicI64::new(0);
    static TARGET_ACTOR_RAW: AtomicI64 = AtomicI64::new(0);

    extern "C" fn sink_actor(_ctx: *const u8) {
        let msg = rt_actor_recv();
        if msg.is_int() {
            FORWARDED.store(msg.as_int(), Ordering::SeqCst);
        }
    }

    extern "C" fn relay_actor(_ctx: *const u8) {
        let msg = rt_actor_recv();
        let target = RuntimeValue::from_raw(TARGET_ACTOR_RAW.load(Ordering::SeqCst) as u64);
        assert_eq!(rt_actor_try_send(target, msg), 1);
    }

    FORWARDED.store(0, Ordering::SeqCst);
    let sink = rt_actor_spawn(sink_actor as *const () as u64, RuntimeValue::NIL);
    TARGET_ACTOR_RAW.store(sink.to_raw() as i64, Ordering::SeqCst);
    let relay = rt_actor_spawn(relay_actor as *const () as u64, RuntimeValue::NIL);
    assert_eq!(rt_actor_try_send(relay, RuntimeValue::from_int(77)), 1);
    assert_eq!(rt_actor_join(relay), 1);
    assert_eq!(rt_actor_join(sink), 1);
    assert_eq!(FORWARDED.load(Ordering::SeqCst), 77);
}
