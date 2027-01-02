use crate::concurrency::{join_actor, send_to, spawn_actor, Message};
use std::time::Duration;

#[test]
fn actor_spawn_and_join() {
    let handle = spawn_actor(|inbox, outbox| {
        if let Ok(msg) = inbox.recv() {
            outbox.send(msg).unwrap();
        }
    });

    handle.send(Message::Value("hello".to_string())).unwrap();
    let reply = handle.recv().unwrap();
    assert!(matches!(reply, Message::Value(s) if s == "hello"));
    handle.join().unwrap();
}

#[test]
fn actor_id_is_unique() {
    let h1 = spawn_actor(|_, _| {});
    let h2 = spawn_actor(|_, _| {});

    assert_ne!(h1.id(), h2.id());

    h1.join().unwrap();
    h2.join().unwrap();
}

#[test]
fn actor_handles_compare_equal_by_id() {
    let h1 = spawn_actor(|_, _| {});
    let h1_clone = h1.clone();

    assert_eq!(h1, h1_clone);
    assert_eq!(h1.id(), h1_clone.id());

    h1.join().unwrap();
}

#[test]
fn actor_send_bytes_message() {
    let handle = spawn_actor(|inbox, outbox| {
        if let Ok(Message::Bytes(data)) = inbox.recv() {
            outbox.send(Message::Bytes(data)).unwrap();
        }
    });

    handle.send(Message::Bytes(vec![1, 2, 3, 4])).unwrap();
    let reply = handle.recv().unwrap();
    assert!(matches!(reply, Message::Bytes(v) if v == vec![1, 2, 3, 4]));
    handle.join().unwrap();
}

#[test]
fn actor_recv_timeout_returns_error_on_timeout() {
    let handle = spawn_actor(|_inbox, _outbox| {
        // Actor does nothing, causing timeout on recv
        std::thread::sleep(Duration::from_millis(100));
    });

    let result = handle.recv_timeout(Duration::from_millis(10));
    assert!(result.is_err());
    assert!(result.unwrap_err().contains("timeout"));
    handle.join().unwrap();
}

#[test]
fn actor_try_recv_returns_none_when_empty() {
    let handle = spawn_actor(|_inbox, _outbox| {
        std::thread::sleep(Duration::from_millis(50));
    });

    // No message has been sent by actor yet
    let result = handle.try_recv().unwrap();
    assert!(result.is_none());
    handle.join().unwrap();
}

#[test]
fn actor_try_recv_returns_message_when_available() {
    let handle = spawn_actor(|_inbox, outbox| {
        outbox.send(Message::Value("ready".to_string())).unwrap();
    });

    // Wait briefly for actor to send
    std::thread::sleep(Duration::from_millis(20));

    let result = handle.try_recv().unwrap();
    assert!(result.is_some());
    assert!(matches!(result.unwrap(), Message::Value(s) if s == "ready"));
    handle.join().unwrap();
}

#[test]
fn scheduler_send_to_works() {
    let handle = spawn_actor(|inbox, outbox| {
        if let Ok(msg) = inbox.recv() {
            outbox.send(msg).unwrap();
        }
    });

    let id = handle.id();
    send_to(id, Message::Value("via scheduler".to_string())).unwrap();

    let reply = handle.recv().unwrap();
    assert!(matches!(reply, Message::Value(s) if s == "via scheduler"));
    handle.join().unwrap();
}

#[test]
fn scheduler_send_to_unknown_actor_fails() {
    let result = send_to(999999, Message::Value("test".to_string()));
    assert!(result.is_err());
    assert!(result.unwrap_err().contains("unknown actor"));
}

#[test]
fn scheduler_join_actor_works() {
    let handle = spawn_actor(|_inbox, _outbox| {
        // Quick actor
    });

    let id = handle.id();
    join_actor(id).unwrap();
    // join_actor returns Ok even if already joined
    join_actor(id).unwrap();
}

#[test]
fn actor_join_can_be_called_multiple_times() {
    let handle = spawn_actor(|_inbox, _outbox| {});

    handle.join().unwrap();
    // Second join should also succeed (no-op)
    handle.join().unwrap();
}

#[test]
fn actor_echo_multiple_messages() {
    let handle = spawn_actor(|inbox, outbox| {
        for _ in 0..3 {
            if let Ok(msg) = inbox.recv() {
                outbox.send(msg).unwrap();
            }
        }
    });

    for i in 0..3 {
        handle.send(Message::Value(format!("msg{}", i))).unwrap();
        let reply = handle.recv().unwrap();
        assert!(matches!(reply, Message::Value(s) if s == format!("msg{}", i)));
    }
    handle.join().unwrap();
}

#[test]
fn message_debug_format() {
    let val_msg = Message::Value("test".to_string());
    let bytes_msg = Message::Bytes(vec![1, 2, 3]);

    // Just verify Debug works without panic
    let _ = format!("{:?}", val_msg);
    let _ = format!("{:?}", bytes_msg);
}

#[test]
fn message_clone() {
    let original = Message::Value("original".to_string());
    let cloned = original.clone();

    assert!(matches!(cloned, Message::Value(s) if s == "original"));

    let bytes_original = Message::Bytes(vec![10, 20, 30]);
    let bytes_cloned = bytes_original.clone();

    assert!(matches!(bytes_cloned, Message::Bytes(v) if v == vec![10, 20, 30]));
}

#[test]
fn actor_handle_debug_format() {
    let handle = spawn_actor(|_inbox, _outbox| {});

    // Verify Debug works
    let debug_str = format!("{:?}", handle);
    assert!(debug_str.contains("ActorHandle"));

    handle.join().unwrap();
}

#[test]
fn scheduler_reclaims_tables_after_sequential_spawn_join() {
    use crate::concurrency::{
        scheduler_has_active_or_mailbox, scheduler_has_finished_join, scheduler_stats,
    };

    let mut prev_id = 0usize;
    for _ in 0..200 {
        let handle = spawn_actor(|_inbox, _outbox| {});
        let id = handle.id();
        assert!(id > prev_id, "actor IDs must stay strictly monotonic (no ABA reuse)");
        prev_id = id;

        join_actor(id).unwrap();
        // Second join on already-reclaimed actor remains idempotent.
        join_actor(id).unwrap();
        // Sending to a finished actor must fail cleanly without misrouting.
        assert!(send_to(id, Message::Value("late".to_string())).is_err());

        assert!(
            !scheduler_has_active_or_mailbox(id),
            "scheduler leaked mailbox or active handle for joined actor {id}"
        );
        assert!(
            !scheduler_has_finished_join(id),
            "scheduler leaked finished_joins entry for joined actor {id}"
        );
        drop(handle);
    }

    let (_, _, finished_len) = scheduler_stats();
    assert!(finished_len <= 16, "finished_joins exceeded bound: {finished_len}");
}

#[test]
fn scheduler_reclaims_detached_actors_without_join() {
    use crate::concurrency::{
        scheduler_has_active_or_mailbox, scheduler_has_finished_join, scheduler_stats,
    };
    use std::sync::mpsc;

    const COUNT: usize = 80;
    let (done_tx, done_rx) = mpsc::channel();
    let mut ids = Vec::with_capacity(COUNT);

    for i in 0..COUNT {
        let tx = done_tx.clone();
        let handle = spawn_actor(move |_inbox, _outbox| {
            let _ = tx.send(i);
        });
        ids.push(handle.id());
        // Drop caller's handle immediately without ever calling join.
        drop(handle);
    }
    drop(done_tx);

    for _ in 0..COUNT {
        done_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    }

    // Wait briefly for the last thread's ExitGuard to complete on_actor_exit.
    let deadline = std::time::Instant::now() + Duration::from_secs(5);
    while ids.iter().any(|&id| scheduler_has_active_or_mailbox(id)) {
        assert!(
            std::time::Instant::now() < deadline,
            "detached actor entries were never reclaimed from scheduler"
        );
        std::thread::sleep(Duration::from_millis(5));
    }

    let remaining_finished = ids.iter().filter(|&&id| scheduler_has_finished_join(id)).count();
    assert!(
        remaining_finished <= 16,
        "detached actors exceeded finished_joins bound: {remaining_finished}"
    );
    let (_, _, finished_len) = scheduler_stats();
    assert!(finished_len <= 16, "finished_joins exceeded bound: {finished_len}");

    // Joining an already-evicted detached actor succeeds cleanly and sending fails.
    let oldest_id = ids[0];
    assert!(send_to(oldest_id, Message::Value("late".to_string())).is_err());
    join_actor(oldest_id).unwrap();
}

#[test]
fn scheduler_panicked_actor_reclaims_channels_and_reports_death_reason() {
    use crate::concurrency::{actor_death_reason, scheduler_has_active_or_mailbox};

    let handle = spawn_actor(|_inbox, _outbox| {
        panic!("actor boom reason");
    });
    let id = handle.id();
    drop(handle);

    let err = join_actor(id).expect_err("joining panicked actor must return Err");
    assert!(err.contains("actor boom reason"), "unexpected err: {err}");
    assert_eq!(actor_death_reason(id).as_deref(), Some("actor boom reason"));
    assert!(!scheduler_has_active_or_mailbox(id));

    // A second join on a panicked actor continues to report the death reason.
    let err2 = join_actor(id).expect_err("second join on panicked actor must return Err");
    assert!(err2.contains("actor boom reason"), "unexpected err2: {err2}");
}

#[test]
fn scheduler_concurrent_spawns_and_messaging_reclaim_cleanly() {
    use crate::concurrency::{scheduler_has_active_or_mailbox, scheduler_has_finished_join};

    let mut handles = Vec::new();
    for i in 0..32usize {
        let handle = spawn_actor(|inbox, outbox| {
            if let Ok(msg) = inbox.recv() {
                let _ = outbox.send(msg);
            }
        });
        let id = handle.id();
        send_to(id, Message::Value(format!("m{i}"))).unwrap();
        handles.push((i, id, handle));
    }

    for (i, id, handle) in handles {
        let reply = handle.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(matches!(reply, Message::Value(s) if s == format!("m{i}")));
        join_actor(id).unwrap();
        assert!(!scheduler_has_active_or_mailbox(id));
        assert!(!scheduler_has_finished_join(id));
    }
}
