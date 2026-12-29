//! Twin of src/runtime/test/rt_rc_selfcheck.c (BSM P4).

use super::*;
use crate::value::heap::is_registered_heap_ptr;
use crate::value::{
    rt_array_new, rt_array_push, rt_dict_new, rt_dict_set, rt_string_new, rt_transient_array_scope_begin,
    rt_transient_array_scope_end,
};

fn s(text: &str) -> RuntimeValue {
    rt_string_new(text.as_ptr(), text.len() as u64)
}

fn live(value: RuntimeValue) -> bool {
    is_registered_heap_ptr(value.as_heap_ptr())
}

#[test]
fn share_retain_release_lifecycle() {
    let child = rt_array_new(0);
    let child_text = s("child-text");
    rt_array_push(child, child_text);
    assert!(rt_rc_share(child));
    assert_eq!(rt_rc_count(child), 1);
    let root = rt_array_new(0);
    let owned = s("owned-text");
    rt_array_push(root, owned);
    rt_array_push(root, child);
    assert!(rt_rc_retain(child), "root's edge retains child");
    assert!(rt_rc_share(root));
    assert_eq!(rt_rc_count(root), 1);
    assert!(rt_rc_share(root), "idempotent");
    assert_eq!(rt_rc_count(root), 1);
    assert!(rt_rc_retain(root));
    assert_eq!(rt_rc_count(root), 2);
    assert!(rt_rc_release(root));
    assert_eq!(rt_rc_count(root), 1);
    assert!(rt_rc_release(root));
    assert!(!live(root) && !live(owned), "root + owned child freed");
    assert!(live(child) && live(child_text), "rc child only released");
    assert_eq!(rt_rc_count(child), 1);
    assert!(rt_rc_release(child));
    assert!(!live(child) && !live(child_text));
}

#[test]
fn release_on_non_rc_refuses() {
    let plain = rt_array_new(0);
    let text = s("plain-text");
    rt_array_push(plain, text);
    assert!(!rt_rc_release(plain));
    assert!(!rt_rc_retain(plain));
    assert_eq!(rt_rc_count(plain), -1);
    assert!(!rt_rc_release(RuntimeValue::from_int(7)));
    assert!(live(plain) && live(text), "nothing freed");
}

#[test]
fn graph_bytes_matches_hand_computed_sum() {
    let g = rt_array_new(0); // capacity 4
    rt_array_push(g, s("abcd"));
    rt_array_push(g, s("efghij"));
    let g_rc = rt_array_new(0);
    rt_array_push(g_rc, s("never-counted"));
    assert!(rt_rc_share(g_rc));
    rt_array_push(g, g_rc);
    // RuntimeArray 32 + 4 slots * 8; RuntimeString size + len; rc child 0.
    let str_hdr = std::mem::size_of::<RuntimeString>() as i64;
    assert_eq!(rt_heap_graph_bytes(g), 64 + (str_hdr + 4) + (str_hdr + 6));
    assert_eq!(rt_heap_graph_bytes(RuntimeValue::from_int(1)), -1);
}

#[test]
fn share_inside_scope_moves_graph_out() {
    assert!(rt_transient_array_scope_begin());
    let scoped = rt_array_new(0);
    let text = s("scoped-text-value");
    rt_array_push(scoped, text);
    let unshared = rt_array_new(0);
    assert!(rt_rc_share(scoped));
    assert!(rt_transient_array_scope_end());
    assert!(!live(unshared), "scope end frees the unshared array");
    assert!(live(scoped) && live(text), "shared graph survives scope end");
    assert!(rt_rc_release(scoped));
    assert!(!live(scoped) && !live(text));
}

#[test]
fn cycle_check_refuses_self_containing_dict() {
    let d = rt_dict_new(0);
    rt_dict_set(d, s("self-key"), d);
    std::env::set_var("SIMPLE_RC_CYCLE_CHECK", "1");
    let refused = !rt_rc_share(d);
    let dag = rt_array_new(0);
    let leaf = rt_array_new(0);
    rt_array_push(dag, leaf);
    rt_array_push(dag, leaf);
    let dag_ok = rt_rc_share(dag);
    std::env::remove_var("SIMPLE_RC_CYCLE_CHECK");
    assert!(refused && rt_rc_count(d) == -1, "cyclic dict refused");
    assert!(dag_ok, "diamond DAG accepted");
    assert!(rt_rc_release(dag));
    assert!(!live(leaf));
}

#[test]
fn hundred_k_graph_share_release_linear() {
    let root = rt_array_new(0);
    let mut nodes = Vec::with_capacity(100_000);
    for i in 0..100_000 {
        let v = s(&format!("rc-node-{i:08}"));
        rt_array_push(root, v);
        nodes.push(v);
    }
    let t0 = std::time::Instant::now();
    assert!(rt_rc_share(root));
    let t1 = std::time::Instant::now();
    assert!(rt_rc_release(root));
    let t2 = std::time::Instant::now();
    assert!(!live(root));
    // Concurrent tests may re-register a freed address, so allow a sliver.
    let still_live = nodes.iter().filter(|v| live(**v)).count();
    assert!(still_live < 1000, "100k graph freed ({still_live} addresses live again)");
    eprintln!(
        "rc 100k: share={:?} release={:?} (100001 objects)",
        t1 - t0,
        t2 - t1
    );
}

/// Twin of `core_rc_root_node`: native code passes a string's interior data
/// pointer and an untagged array pointer to the rc entry points.
#[test]
fn root_forms_data_pointer_and_untagged_array() {
    use crate::value::collections::{rt_array_free, rt_string_data};
    let text = s("rc-data-pointer-text");
    let data = RuntimeValue::from_raw(rt_string_data(text) as u64);
    assert_eq!(rt_rc_share_fresh_value(data), 1, "data pointer is a fresh string root");
    assert_eq!(rt_rc_count(text), 1, "count lives on the string header");
    assert_eq!(rt_rc_retain_value(data), 1);
    assert_eq!(rt_rc_count(data), 2);
    assert_eq!(rt_rc_release_value(data), 1);
    assert!(live(text));
    assert_eq!(rt_rc_release_value(data), 1);
    assert!(!live(text), "last release through the data pointer frees the string");

    let array = rt_array_new(0);
    let untagged = RuntimeValue::from_raw(array.as_heap_ptr() as u64);
    assert_eq!(rt_rc_share_fresh_value(untagged), 1, "untagged array is a fresh root");
    assert_eq!(rt_rc_count(array), 1);
    assert!(rt_rc_retain(untagged));
    rt_array_free(untagged);
    assert!(live(array), "explicit free of an untagged rc root drops one count");
    assert_eq!(rt_rc_count(array), 1);
    assert_eq!(rt_rc_release_value(untagged), 1);
    assert!(!live(array));

    // Rejected like C: unregistered pointers, rodata, and odd tags.
    let lit = b"rodata literal\0";
    assert_eq!(rt_rc_share_fresh_value(RuntimeValue::from_raw(lit.as_ptr() as u64 & !7)), 0);
    assert_eq!(rt_rc_release_value(RuntimeValue::from_raw(0x1000)), 0);
    assert_eq!(rt_rc_retain_value(RuntimeValue::from_raw(42 << 3)), 0);
}

/// Native RC stage 3: a fresh enum box is an rc root that owns one count of
/// its payload; the box's last release frees the box and drops that count.
/// The explicit box frees refuse a rooted box. Twin of the enum case in
/// src/runtime/test/rt_rc_selfcheck.c.
#[test]
fn enum_box_root_releases_payload() {
    use crate::value::{rt_enum_box_free, rt_enum_new, rt_enum_release_fresh};
    let payload = rt_array_new(4);
    assert_eq!(rt_rc_share_fresh_value(payload), 1);
    let boxed = rt_enum_new(0, 0, payload);
    assert!(rt_rc_retain(payload), "the box takes one count of its payload");
    assert_eq!(rt_rc_share_fresh_value(boxed), 1, "fresh enum box is an rc root");
    assert_eq!(rt_rc_count(boxed), 1);
    assert_eq!(rt_enum_release_fresh(boxed), 0, "a rooted box is owned by its count");
    assert_eq!(rt_enum_box_free(boxed), 0);
    assert!(live(boxed));
    assert_eq!(rt_rc_release_value(payload), 1, "the creator drops its count");
    assert!(live(payload), "the box still holds the payload");
    assert_eq!(rt_rc_release_value(boxed), 1);
    assert!(!live(boxed), "last release frees the box");
    assert!(!live(payload), "and cascades into the payload");
}

#[test]
fn num_box_rc_dict_overwrite_aliasing_and_guards() {
    use crate::value::dict::{rt_dict_clear, rt_dict_copy, rt_dict_free, rt_dict_get, rt_dict_new, rt_dict_remove, rt_dict_set};
    use crate::value::objects::{rt_float_release_fresh, rt_option_release_local, rt_option_some};
    use crate::value::sffi::value_ops::{rt_value_as_float, rt_value_as_int_wide, rt_value_float, rt_value_int, rt_value_u64};

    // Immediates and non-number objects are rejected lock-free.
    assert_eq!(rt_num_box_rc_share_fresh(RuntimeValue::from_int(7)), 0);
    assert_eq!(rt_num_box_rc_retain(RuntimeValue::from_int(7)), 0);
    assert_eq!(rt_num_box_rc_release(RuntimeValue::from_int(7)), 0);

    // Dict overwrite loop frees replaced Float, WideInt, and UInt boxes.
    let d = rt_dict_new(8);
    let k1 = RuntimeValue::from_int(1);
    let k2 = RuntimeValue::from_int(2);
    let k3 = RuntimeValue::from_int(3);
    let mut prev_f = rt_value_float(0.5);
    assert_eq!(rt_num_box_rc_share_fresh(prev_f), 1);
    assert_eq!(rt_num_box_rc_share_fresh(prev_f), 0, "duplicate share refused");
    assert!(rt_dict_set(d, k1, prev_f));
    assert_eq!(rt_num_box_rc_release(prev_f), 1);
    assert!(live(prev_f));

    for i in 1..2000 {
        let next_f = rt_value_float(0.5 + i as f64);
        assert_eq!(rt_num_box_rc_share_fresh(next_f), 1);
        assert!(rt_dict_set(d, k1, next_f));
        assert_eq!(rt_num_box_rc_release(next_f), 1);
        assert!(!live(prev_f), "replaced float box must be freed");
        assert!(live(next_f));
        prev_f = next_f;
    }
    assert!((rt_value_as_float(rt_dict_get(d, k1)) - 1999.5).abs() < 1e-9);

    // Self-overwrite h[1] = h[1] must not UAF.
    let cur = rt_dict_get(d, k1);
    assert!(rt_dict_set(d, k1, cur));
    assert!(live(cur));
    assert!((rt_value_as_float(rt_dict_get(d, k1)) - 1999.5).abs() < 1e-9);

    // Aliased read survives overwrite.
    let saved = rt_dict_get(d, k1);
    assert_eq!(rt_num_box_rc_retain(saved), 1);
    let rep = rt_value_float(42.25);
    assert_eq!(rt_num_box_rc_share_fresh(rep), 1);
    assert!(rt_dict_set(d, k1, rep));
    assert_eq!(rt_num_box_rc_release(rep), 1);
    assert!(live(saved), "aliased box stays live across overwrite");
    assert!((rt_value_as_float(saved) - 1999.5).abs() < 1e-9);
    assert_eq!(rt_num_box_rc_release(saved), 1);
    assert!(!live(saved), "final alias release frees box");

    // Wide i64 and u64 boxes + double-free guards.
    let wide = rt_value_int(4_000_000_000_000_000_000i64);
    let bigu = rt_value_u64(0x9000_0000_0000_0000u64 as i64);
    assert_eq!(rt_num_box_rc_share_fresh(wide), 1);
    assert_eq!(rt_num_box_rc_share_fresh(bigu), 1);
    assert!(rt_dict_set(d, k2, wide));
    assert!(rt_dict_set(d, k3, bigu));
    assert_eq!(rt_num_box_rc_release(wide), 1);
    assert_eq!(rt_num_box_rc_release(bigu), 1);
    assert_eq!(rt_value_as_int_wide(rt_dict_get(d, k2)), 4_000_000_000_000_000_000i64);

    // Double-free guards: rt_float_release_fresh and rt_option_release_local refuse num-RC roots.
    assert_eq!(rt_float_release_fresh(rep), 0, "rt_float_release_fresh refuses num-rc root");
    assert!(live(rep));
    let opt = rt_option_some(wide);
    assert_eq!(rt_option_release_local(opt), 1);
    assert!(live(wide), "rt_option_release_local must not free num-rc-rooted wide int");

    // rt_dict_copy retains; rt_dict_remove transfers live value to caller; rt_dict_clear/free release.
    let copy = rt_dict_copy(d);
    assert!(rt_dict_clear(d));
    assert!(live(rep) && live(wide) && live(bigu), "copy retains entries after original clear");
    let removed = rt_dict_remove(copy, k2);
    assert!(live(removed), "rt_dict_remove transfers live value to caller");
    assert_eq!(rt_num_box_rc_release(removed), 1);
    assert!(!live(removed));
    rt_dict_free(copy);
    assert!(!live(rep) && !live(bigu), "rt_dict_free releases remaining entries");
    rt_dict_free(d);
}
