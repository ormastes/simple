use super::*;

#[test]
fn effective_owner_matches_real_allocations_across_session_override() {
    assert_eq!(rt_allocation_owner_identity_v1(), 0);
    let session_id = rt_session_heap_begin();
    assert_ne!(session_id, 0);
    assert_eq!(rt_allocation_owner_identity_v1(), -i64::from(session_id));
    assert!(rt_transient_array_scope_begin());
    let module_id = rt_transient_array_scope_identity_v1();
    assert!(module_id > 0);
    let module_array = rt_array_new(0);
    assert_eq!(rt_allocation_owner_identity_v1(), module_id);
    TRANSIENT_HEAP_SCOPE.with(|scope| {
        assert!(scope.borrow().as_ref().unwrap().objects.contains(&module_array));
    });
    assert!(rt_session_alloc_begin());
    assert_eq!(rt_transient_array_scope_identity_v1(), module_id);
    assert_eq!(rt_transient_array_scope_state_v1(), 1);
    assert_eq!(rt_allocation_owner_identity_v1(), -i64::from(session_id));
    let session_array = rt_array_new(0);
    SESSION_HEAP.with(|session| {
        assert!(session.borrow().as_ref().unwrap().owned.contains(&(session_array.as_heap_ptr() as usize)));
    });
    assert!(rt_session_alloc_end());
    assert_eq!(rt_allocation_owner_identity_v1(), module_id);
    let younger = rt_array_new(0);
    TRANSIENT_HEAP_SCOPE.with(|scope| {
        assert!(scope.borrow().as_ref().unwrap().objects.contains(&younger));
    });
    assert!(rt_transient_array_scope_pause());
    assert_eq!(rt_transient_array_scope_identity_v1(), module_id);
    assert_eq!(rt_allocation_owner_identity_v1(), -i64::from(session_id));
    assert!(rt_transient_array_scope_end());
    assert_eq!(rt_allocation_owner_identity_v1(), -i64::from(session_id));
    assert!(rt_session_heap_end(session_id));
    assert_eq!(rt_allocation_owner_identity_v1(), 0);
}

#[test]
fn identity_tracks_real_scope_and_never_reuses_retired_id() {
    assert_eq!(rt_transient_array_scope_identity_v1(), 0);
    assert!(rt_transient_array_scope_begin());
    let first = rt_transient_array_scope_identity_v1();
    assert!(first > 0);
    assert!(!rt_transient_array_scope_begin());
    assert_eq!(rt_transient_array_scope_identity_v1(), first);
    let other = std::thread::spawn(|| {
        assert_eq!(rt_transient_array_scope_identity_v1(), 0);
        assert!(rt_transient_array_scope_begin());
        let id = rt_transient_array_scope_identity_v1();
        assert!(id > 0);
        assert!(rt_transient_array_scope_end());
        assert_eq!(rt_transient_array_scope_identity_v1(), 0);
        id
    }).join().unwrap();
    assert_ne!(other, first);
    assert_eq!(rt_transient_array_scope_identity_v1(), first);
    assert!(rt_transient_array_scope_pause());
    assert_eq!(rt_transient_array_scope_identity_v1(), first);
    assert!(!rt_transient_array_scope_begin());
    assert!(rt_transient_array_scope_end());
    assert_eq!(rt_transient_array_scope_identity_v1(), 0);
    assert!(rt_transient_array_scope_begin());
    assert!(rt_transient_array_scope_identity_v1() > first);
    assert!(rt_transient_array_scope_end());
}

#[test]
fn identity_exhaustion_retires_without_wrapping() {
    let counter = std::sync::atomic::AtomicU32::new(u32::MAX - 1);
    assert_eq!(next_transient_scope_identity(&counter), Some(u32::MAX - 1));
    assert_eq!(next_transient_scope_identity(&counter), Some(u32::MAX));
    assert_eq!(next_transient_scope_identity(&counter), None);
    assert_eq!(next_transient_scope_identity(&counter), None);
}

#[test]
fn state_query_tracks_actual_lifecycle_without_mutation() {
    assert_eq!(rt_transient_array_scope_state_v1(), 0);
    assert!(!rt_transient_array_scope_pause());
    assert!(!rt_transient_array_scope_end());
    assert_eq!(rt_transient_array_scope_state_v1(), 0);
    assert!(rt_transient_array_scope_begin());
    assert_eq!(rt_transient_array_scope_state_v1(), 1);
    assert!(!rt_transient_array_scope_begin());
    assert_eq!(rt_transient_array_scope_state_v1(), 1);
    assert!(rt_transient_array_scope_pause());
    assert_eq!(rt_transient_array_scope_state_v1(), 2);
    assert!(!rt_transient_array_scope_begin());
    assert_eq!(rt_transient_array_scope_state_v1(), 2);
    assert!(rt_transient_array_scope_end());
    assert_eq!(rt_transient_array_scope_state_v1(), 0);
    assert!(!rt_transient_array_scope_end());
    assert_eq!(rt_transient_array_scope_state_v1(), 0);
}

#[test]
fn query_uses_calling_thread_and_preserves_other_threads_scope() {
    assert_eq!(rt_transient_array_scope_state_v1(), 0);
    assert!(rt_transient_array_scope_begin());
    for main_state in [1, 2] {
        if main_state == 2 { assert!(rt_transient_array_scope_pause()); }
        std::thread::spawn(|| {
            // Another Rust TLS context cannot see or end the caller's scope.
            assert_eq!(rt_transient_array_scope_state_v1(), 0);
            assert!(!rt_transient_array_scope_pause());
            assert!(!rt_transient_array_scope_end());
            // Its real thread-local allocator permits an independent scope.
            assert!(rt_transient_array_scope_begin());
            assert_eq!(rt_transient_array_scope_state_v1(), 1);
            assert!(!rt_transient_array_scope_begin());
            assert_eq!(rt_transient_array_scope_state_v1(), 1);
            assert!(rt_transient_array_scope_pause());
            assert_eq!(rt_transient_array_scope_state_v1(), 2);
            assert!(rt_transient_array_scope_end());
            assert_eq!(rt_transient_array_scope_state_v1(), 0);
        }).join().unwrap();
        assert_eq!(rt_transient_array_scope_state_v1(), main_state);
    }
    assert!(rt_transient_array_scope_end());
    assert_eq!(rt_transient_array_scope_state_v1(), 0);
}

#[test]
fn promote_cost_is_proportional_to_reachable_not_scope_size() {
    // Many tracked objects, then many small promotions while paused: each
    // promotion must not rescan the whole scope (it was O(objects) twice per
    // call -- ~50% of a stage2 parse profile, 2026-10-24).
    assert!(rt_transient_array_scope_begin());
    let mut kept = Vec::new();
    for i in 0..200_000u64 {
        let array = rt_array_new(1);
        assert!(!array.is_nil());
        if i % 400 == 0 {
            kept.push(array);
        }
    }
    assert!(rt_transient_array_scope_pause());
    let started = std::time::Instant::now();
    for array in &kept {
        assert!(rt_transient_heap_promote(*array));
    }
    let elapsed = started.elapsed();
    // A promoted object is no longer scope owned: promoting it again is the
    // persistent no-op path.
    assert!(rt_transient_heap_promote(kept[0]));
    assert!(rt_transient_array_scope_end());
    // Promoted arrays survived scope end and are still valid.
    for array in &kept {
        assert!(rt_array_push(*array, RuntimeValue::from_int(7)));
        rt_array_free(*array);
    }
    eprintln!("promote_cost: {} promotions over 200000 tracked in {:?}", kept.len(), elapsed);
    assert!(elapsed < std::time::Duration::from_secs(2), "promotion rescans the scope: {:?}", elapsed);
}

#[test]
#[ignore]
fn zz_heap_registry_scaling_bench() {
    for threads in [1usize, 8, 40, 80] {
        let per = 2_000_000 / threads.max(1) * 1;
        let started = std::time::Instant::now();
        let handles: Vec<_> = (0..threads).map(|_| std::thread::spawn(move || {
            let mut keep = Vec::with_capacity(64);
            for i in 0..per {
                let a = rt_array_new(1);
                let _ = rt_array_push(a, RuntimeValue::from_int(i as i64));
                keep.push(a);
                if keep.len() == 64 { for a in keep.drain(..) { rt_array_free(a); } }
            }
            for a in keep.drain(..) { rt_array_free(a); }
        })).collect();
        for h in handles { h.join().unwrap(); }
        let el = started.elapsed();
        eprintln!("registry_bench threads={} total_ops=2000000 elapsed={:?} Mops/s={:.2}", threads, el, 2.0 / el.as_secs_f64());
    }
}

/// Scope-end cost vs registry size. Each scope registers the same `K`
/// objects; only the number of unrelated live registry entries (`n`)
/// changes. Run alone: `cargo test -p simple-runtime --lib
/// transient_scope_end_cost_vs_registry_size -- --ignored --nocapture
/// --test-threads=1`.
#[test]
#[ignore]
fn transient_scope_end_cost_vs_registry_size() {
    const K: usize = 200_000; // > 3 lock chunks
    let mut background: Vec<RuntimeValue> = Vec::new();
    for &n in &[1_000usize, 100_000, 1_000_000, 4_000_000] {
        while background.len() < n {
            background.push(rt_tuple_new(1));
        }
        let mut best = u128::MAX;
        for _ in 0..5 {
            assert!(rt_transient_array_scope_begin());
            for i in 0..K {
                match i % 4 {
                    0 => { rt_tuple_new(1); }
                    1 => { rt_array_new(0); }
                    2 => { let s = format!("transient scope bench {i}"); rt_string_new(s.as_ptr(), s.len() as u64); }
                    _ => { super::super::dict::rt_dict_new(0); }
                }
            }
            let t = std::time::Instant::now();
            assert!(rt_transient_array_scope_end());
            best = best.min(t.elapsed().as_micros());
        }
        println!("scope_end_cost registry_live={n} objects={K} best_us={best} ns_per_obj={}", best * 1000 / K as u128);
    }
    for value in background {
        rt_tuple_free(value);
    }
}

/// The batched scope end frees exactly what the per-object path freed:
/// every unpaused tracked kind, never a shared string, a paused allocation,
/// a promoted (escaping) graph, or an object already freed mid-scope.
#[test]
fn transient_scope_end_batch_frees_only_scope_owned_objects() {
    use super::super::heap::is_registered_heap_ptr;
    let live = |v: RuntimeValue| is_registered_heap_ptr(v.as_heap_ptr());
    assert!(rt_transient_array_scope_begin());
    let s = "batched scope end string";
    let string = rt_string_new(s.as_ptr(), s.len() as u64);
    let shared = rt_string_new(s.as_ptr(), s.len() as u64);
    mark_string_shared(shared);
    let array = rt_array_new(4);
    let tuple = rt_tuple_new(2);
    let dict = super::super::dict::rt_dict_new(4);
    let freed_early = rt_tuple_new(7);
    rt_tuple_free(freed_early);
    let escaping = rt_array_new(1);
    let child = rt_tuple_new(1);
    assert!(rt_array_push(escaping, child));
    assert!(rt_transient_array_scope_pause());
    let paused = rt_tuple_new(1);
    assert!(rt_transient_heap_promote(escaping));
    assert!(rt_transient_array_scope_end());

    // `freed_early` is not checked: a later allocation may legitimately reuse
    // its address. The duplicate-entry case is pinned deterministically below.
    for v in [string, array, tuple, dict] {
        assert!(!live(v));
    }
    for v in [shared, escaping, child, paused] {
        assert!(live(v));
    }
    assert_eq!(rt_array_get(escaping, 0).0, child.0);
    unsafe { (*shared.as_heap_ptr()).reserved &= !RT_STRING_FLAG_SHARED };
    assert_eq!(rt_string_free(shared), 1);
    rt_array_free(escaping);
    rt_tuple_free(child);
    rt_tuple_free(paused);
}

/// Closures keep the per-object path: an unpinned one is freed at scope end,
/// a pinned one is orphaned and freed by its last release. The generic arm
/// (Object/Enum/Int/Float boxes) is freed by the batch.
#[test]
fn transient_scope_end_batch_handles_closures_and_generic_boxes() {
    extern "C" fn closure_body() {}
    use super::super::heap::is_registered_heap_ptr;
    use super::super::objects::{rt_closure_new, rt_closure_release, rt_closure_retain, rt_enum_new, rt_object_new};
    let live = |v: RuntimeValue| is_registered_heap_ptr(v.as_heap_ptr());
    assert!(rt_transient_array_scope_begin());
    let body = closure_body as *const () as *const u8;
    let unpinned = rt_closure_new(body, 0);
    let pinned = rt_closure_new(body, 1);
    assert_eq!(rt_closure_retain(pinned), 1);
    let object = rt_object_new(7, 2);
    let enum_value = rt_enum_new(77, 3, RuntimeValue::NIL);
    let wide_int = RuntimeValue::from_int(i64::MAX);
    let float = RuntimeValue::from_float(0.125);
    let boxes = [object, enum_value, wide_int, float];
    assert!(boxes.iter().all(|v| v.is_heap() && live(*v)));
    assert!(rt_transient_array_scope_end());

    assert!(!live(unpinned));
    assert!(boxes.iter().all(|v| !live(*v)));
    assert!(live(pinned), "a pinned closure outlives its scope");
    assert_eq!(rt_closure_release(pinned), 1);
    assert!(!live(pinned), "its last release frees it");
}

/// A stale duplicate entry (an address freed and reallocated mid-scope is
/// tracked twice) is erased exactly once even when the two entries fall in
/// different lock chunks. The batch never frees: the caller deallocates only
/// after the last chunk, so the address cannot be recycled in between.
/// Chunks are per registry shard, so the filler is drawn from the target's
/// shard only (other allocations are freed again) to really span two chunks.
/// Ignored by default: it holds ~4.2M tuples (~300 MB) to fill one shard past a
/// 64K chunk, and that alloc/free storm races the process-global
/// `rt_heap_registry_count()` assertions in sibling tests. Run it alone:
/// `cargo test -p simple-runtime --lib transient_scope_end_batch_erases_cross_chunk_duplicate_once -- --ignored`
#[test]
#[ignore = "heavy (~4.2M tuples); run alone with --ignored"]
fn transient_scope_end_batch_erases_cross_chunk_duplicate_once() {
    use super::super::heap::{
        heap_registry_shard_index, is_registered_heap_ptr, unregister_heap_ptrs_batch, HEAP_UNREGISTER_BATCH_CHUNK,
    };
    let target = rt_tuple_new(3);
    let shard = heap_registry_shard_index(target.as_heap_ptr() as usize);
    let mut candidates = vec![target];
    let mut other_shards = Vec::new();
    while candidates.len() < HEAP_UNREGISTER_BATCH_CHUNK + 16 {
        let filler = rt_tuple_new(1);
        if heap_registry_shard_index(filler.as_heap_ptr() as usize) == shard {
            candidates.push(filler);
        } else {
            other_shards.push(filler);
        }
    }
    for filler in other_shards {
        rt_tuple_free(filler);
    }
    candidates.push(target);
    let mut erased = Vec::new();
    unregister_heap_ptrs_batch(&candidates, |_, _| true, &mut erased);
    assert_eq!(erased.len(), candidates.len() - 1, "the duplicate is skipped");
    assert_eq!(erased.iter().filter(|(ptr, _)| *ptr == target.as_heap_ptr()).count(), 1);
    assert!(!is_registered_heap_ptr(target.as_heap_ptr()));
    for (ptr, kind) in erased {
        unsafe { dealloc_erased_transient(ptr, kind) };
    }
}

fn scope_tracks_addr(addr: usize) -> bool {
    TRANSIENT_HEAP_SCOPE.with(|scope| {
        scope
            .borrow()
            .as_ref()
            .unwrap()
            .objects
            .iter()
            .any(|object| object.is_heap() && object.as_heap_ptr() as usize == addr)
    })
}

/// `rt_array_free` inside an open scope must erase the scope's entry. A stale
/// entry would let scope end free whatever object the allocator later puts at
/// that address, including one allocated while the scope is paused (which the
/// scope does not own). doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md
#[test]
fn array_free_inside_scope_untracks_so_scope_end_spares_a_paused_allocation() {
    assert!(rt_transient_array_scope_begin());
    let freed = rt_array_new(4);
    let freed_addr = freed.as_heap_ptr() as usize;
    assert!(scope_tracks_addr(freed_addr));
    rt_array_free(freed);
    assert!(!scope_tracks_addr(freed_addr), "freed array must leave the scope");

    assert!(rt_transient_array_scope_pause());
    // Allocated while paused: not scope-owned. The allocator normally hands
    // the just-freed header straight back, which is the hazardous reuse.
    let mut survivors = Vec::new();
    for i in 0..64 {
        let survivor = rt_array_new(4);
        assert!(rt_array_push(survivor, RuntimeValue::from_int(i)));
        survivors.push(survivor);
    }
    assert!(rt_transient_array_scope_end());
    for (i, survivor) in survivors.iter().enumerate() {
        assert!(
            super::super::heap::is_registered_heap_ptr(survivor.as_heap_ptr()),
            "paused allocation {i} was freed by scope end"
        );
        assert_eq!(rt_array_len(*survivor), 1);
        rt_array_free(*survivor);
    }
}

/// Far-back entries (outside the untrack scan window) are found through the
/// scope index, and a free of an array the scope never tracked is a no-op.
#[test]
fn array_free_untracks_an_old_scope_entry_and_ignores_untracked_arrays() {
    let outside = rt_array_new(1);
    assert!(rt_transient_array_scope_begin());
    let old = rt_array_new(1);
    let old_addr = old.as_heap_ptr() as usize;
    let mut younger = Vec::new();
    for _ in 0..(TRANSIENT_UNTRACK_WINDOW * 3) {
        younger.push(rt_array_new(1));
    }
    rt_array_free(old);
    assert!(!scope_tracks_addr(old_addr));
    rt_array_free(outside);
    for object in &younger {
        assert!(scope_tracks_addr(object.as_heap_ptr() as usize));
    }
    assert!(rt_transient_array_scope_end());
    for object in &younger {
        assert!(!super::super::heap::is_registered_heap_ptr(object.as_heap_ptr()));
    }
}

/// Same rule for a session: a freed array leaves `owned`, and session end
/// frees only what is still owned.
#[test]
fn array_free_inside_session_drops_ownership() {
    let session_id = rt_session_heap_begin();
    assert_ne!(session_id, 0);
    let freed = rt_array_new(4);
    let kept = rt_array_new(4);
    let freed_addr = freed.as_heap_ptr() as usize;
    let owns = |addr: usize| SESSION_HEAP.with(|session| session.borrow().as_ref().unwrap().owned.contains(&addr));
    assert!(owns(freed_addr));
    rt_array_free(freed);
    assert!(!owns(freed_addr), "freed array must leave the session");
    assert!(owns(kept.as_heap_ptr() as usize));
    assert!(rt_session_heap_end(session_id));
    assert!(!super::super::heap::is_registered_heap_ptr(kept.as_heap_ptr()));
}

/// A scope can list one address twice. The free must erase the old entry even
/// when a newer one sits inside the scan window.
#[test]
fn array_free_untracks_every_duplicate_entry() {
    assert!(rt_transient_array_scope_begin());
    let dup = rt_array_new(1);
    let dup_addr = dup.as_heap_ptr() as usize;
    let mut younger = Vec::new();
    for _ in 0..(TRANSIENT_UNTRACK_WINDOW * 2) {
        younger.push(rt_array_new(1));
    }
    TRANSIENT_HEAP_SCOPE.with(|scope| scope.borrow_mut().as_mut().unwrap().objects.push(dup));
    rt_array_free(dup);
    assert!(!scope_tracks_addr(dup_addr), "an older duplicate entry survived the free");
    assert!(rt_transient_array_scope_end());
    for object in &younger {
        assert!(!super::super::heap::is_registered_heap_ptr(object.as_heap_ptr()));
    }
}

/// `rt_tuple_new(0)` is the unit value: one immortal tuple, not a fresh
/// allocation a scope owns. It still prints as `()`, compares equal, and
/// survives `rt_tuple_free` and the end of the scope it was produced in.
/// Bug: doc/08_tracking/bug/unit_match_arm_allocates_tuple_2026-12-09.md.
#[test]
fn unit_tuple_is_shared_immortal_and_untracked() {
    assert!(rt_transient_array_scope_begin());
    let before = TRANSIENT_HEAP_SCOPE.with(|s| s.borrow().as_ref().map(|s| s.objects.len()).unwrap());
    let a = rt_tuple_new(0);
    let b = rt_tuple_new(0);
    let after = TRANSIENT_HEAP_SCOPE.with(|s| s.borrow().as_ref().map(|s| s.objects.len()).unwrap());
    assert_eq!(a.0, b.0, "every () is the same unit tuple");
    assert_eq!(after, before, "the unit tuple is never owned by a transient scope");
    assert_eq!(rt_tuple_len(a), 0);
    assert_eq!(crate::value::sffi::equality::rt_value_eq(a, b), 1);
    rt_tuple_free(a);
    assert!(rt_transient_array_scope_end());
    assert_eq!(rt_tuple_len(b), 0, "unit tuple outlives free and scope end");
    assert_eq!(rt_tuple_new(0).0, a.0);
    // A non-empty tuple is still a fresh, scope-owned allocation.
    let pair = rt_tuple_new(2);
    assert_ne!(pair.0, a.0);
    assert_eq!(rt_tuple_len(pair), 2);
    rt_tuple_free(pair);
}

/// A unit held by a container survives the container being promoted out of
/// its scope and the scope ending: promotion walks children, but only what
/// the scope owned is released, and the unit tuple was never owned.
#[test]
fn unit_tuple_inside_promoted_array_survives_scope_end() {
    let unit = rt_tuple_new(0);
    assert!(rt_transient_array_scope_begin());
    let kept = rt_array_new(2);
    assert!(rt_array_push(kept, unit));
    let dropped = rt_array_new(2);
    assert!(rt_array_push(dropped, rt_tuple_new(0)));
    assert!(rt_transient_array_scope_pause());
    assert!(rt_transient_heap_promote(kept));
    assert!(rt_transient_array_scope_end());
    assert_eq!(rt_tuple_len(unit), 0);
    assert_eq!(rt_tuple_new(0).0, unit.0);
    rt_array_free(kept);
    assert_eq!(rt_tuple_len(unit), 0);
}
