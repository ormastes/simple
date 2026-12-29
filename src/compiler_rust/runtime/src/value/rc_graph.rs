//! Object-graph refcount (Build Session Memory Model v1 §2 "RC shared",
//! §3 I5/I6/I8, §4; package P4). Twin of the `rt_rc_*` /
//! `rt_heap_graph_bytes` block in `src/runtime/runtime_native.c`.
//!
//! Ownership rule: every registered heap object is owned by exactly ONE of
//! {transient scope, session, rc root, process (untracked, rc 0)}.
//! `rt_rc_share(root)` makes the root an rc root (rc = 1) and claims its OWNED
//! graph: every node reachable from the root that is not itself an rc root
//! and not a `RT_STRING_FLAG_SHARED` cache string. Claimed nodes leave this
//! thread's transient scope list, so no scope end frees them. A sub-object
//! shared between two rc roots MUST itself be an rc root retained by each
//! parent. `rt_rc_release` reaching 0 frees the owned graph; an rc-root child
//! is RELEASED once per distinct child (not freed); a child still owned by the
//! live transient scope and a SHARED string are left alone. RC graphs are
//! acyclic (I5): `SIMPLE_RC_CYCLE_CHECK=1` makes share fail closed on a
//! back-edge.
//!
//! The count lives in a pointer-keyed side table (I6: `HeapHeader` and every
//! runtime layout are untouched). Only rc roots have a row.

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use super::collections::{
    rc_graph_children, rc_graph_free, rc_graph_scope_owns, rc_graph_scope_release, RuntimeArray, RuntimeString,
    RT_STRING_FLAG_SHARED,
};
use super::dict::RuntimeDict;
use super::heap::{registered_heap_type, HeapHeader, HeapObjectType, HeapPtrSet};
use super::RuntimeValue;

/// rc side table: header address -> count. Lock order: this mutex, then the
/// thread's transient scope, then the allocation registry (inside frees).
static RC_TABLE: Mutex<Option<HashMap<usize, u32>>> = Mutex::new(None);

/// Dedicated pointer-keyed side-table RC for boxed numeric leaves
/// (`HeapFloat`, `HeapInt`, `HeapUInt`). Isolated from `RC_TABLE` and
/// `SIMPLE_NATIVE_TEXT_RC`. Lock order: `RC_TABLE` -> `NUM_RC_TABLE` (never reversed).
static NUM_RC_TABLE: Mutex<Option<HashMap<usize, u32>>> = Mutex::new(None);
static NUM_RC_LEN: AtomicUsize = AtomicUsize::new(0);

fn with_table<R>(f: impl FnOnce(&mut HashMap<usize, u32>) -> R) -> R {
    let mut guard = RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    f(guard.get_or_insert_with(HashMap::new))
}

fn node_kind(value: RuntimeValue) -> Option<HeapObjectType> {
    registered_heap_type(value)
}

/// Root form for the `rt_rc_*` entry points, canonicalised to the tagged
/// heap value. Twin of `core_rc_root_node` in runtime_native.c: besides a
/// tagged registered object it accepts an UNTAGGED registered array pointer
/// and a string's interior data pointer (`rt_string_data`), which is how
/// native LLVM code carries most arrays and `text` values. Registry
/// membership is checked before any header read, so an arbitrary pointer
/// (rodata literal, raw buffer) is rejected without being dereferenced.
/// Graph child edges inside `collect` stay tagged-only, as in C.
pub(crate) fn rc_root(value: RuntimeValue) -> Option<(RuntimeValue, HeapObjectType)> {
    if let Some(kind) = registered_heap_type(value) {
        return Some((value, kind));
    }
    let w = value.to_raw();
    if w == 0 || w & super::tags::TAG_MASK != 0 {
        return None;
    }
    let array = RuntimeValue::from_raw(w | super::tags::TAG_HEAP);
    if registered_heap_type(array) == Some(HeapObjectType::Array) {
        return Some((array, HeapObjectType::Array));
    }
    let data_off = std::mem::size_of::<RuntimeString>() as u64;
    if w <= 0x10000 + data_off {
        return None;
    }
    let string = RuntimeValue::from_raw((w - data_off) | super::tags::TAG_HEAP);
    if registered_heap_type(string) == Some(HeapObjectType::String) {
        return Some((string, HeapObjectType::String));
    }
    None
}

fn addr(value: RuntimeValue) -> usize {
    value.as_heap_ptr() as usize
}

fn is_shared_string(value: RuntimeValue, kind: HeapObjectType) -> bool {
    kind == HeapObjectType::String && unsafe { (*value.as_heap_ptr()).reserved } & RT_STRING_FLAG_SHARED != 0
}

/// Root plus its owned non-rc descendants (BFS, deduplicated by address);
/// distinct rc-root children are returned separately and not descended.
/// `skip_scope_owned`: at release, a node still owned by the live transient
/// scope is not part of the graph. None when a node's header is corrupt.
fn collect(
    root: RuntimeValue,
    table: &HashMap<usize, u32>,
    skip_scope_owned: bool,
    seen: &mut HeapPtrSet<usize>,
) -> Option<(Vec<RuntimeValue>, Vec<RuntimeValue>)> {
    let mut owned = Vec::new();
    let mut rc_children = Vec::new();
    let mut rc_seen = HeapPtrSet::<usize>::default();
    if !seen.insert(addr(root)) {
        return Some((owned, rc_children));
    }
    owned.push(root);
    let mut i = 0;
    while i < owned.len() {
        for child in rc_graph_children(owned[i])? {
            let Some(kind) = node_kind(child) else { continue };
            let a = addr(child);
            if table.contains_key(&a) {
                if rc_seen.insert(a) {
                    rc_children.push(child);
                }
                continue;
            }
            if num_rc_is_rooted(child) {
                continue;
            }
            if is_shared_string(child, kind) || (skip_scope_owned && rc_graph_scope_owns(child)) {
                continue;
            }
            if seen.insert(a) {
                owned.push(child);
            }
        }
        i += 1;
    }
    Some((owned, rc_children))
}

/// Iterative DFS: true when a back-edge is reachable from `root`.
fn has_cycle(root: RuntimeValue) -> bool {
    // 1 = on the DFS stack, 2 = finished
    let mut color: HashMap<usize, u8> = HashMap::new();
    let mut stack: Vec<(RuntimeValue, Vec<RuntimeValue>, usize)> = Vec::new();
    color.insert(addr(root), 1);
    stack.push((root, rc_graph_children(root).unwrap_or_default(), 0));
    while let Some(frame) = stack.last_mut() {
        if frame.2 >= frame.1.len() {
            color.insert(addr(frame.0), 2);
            stack.pop();
            continue;
        }
        let child = frame.1[frame.2];
        frame.2 += 1;
        if node_kind(child).is_none() {
            continue;
        }
        match color.get(&addr(child)) {
            Some(1) => return true,
            Some(_) => continue,
            None => {
                color.insert(addr(child), 1);
                let kids = rc_graph_children(child).unwrap_or_default();
                stack.push((child, kids, 0));
            }
        }
    }
    false
}

fn node_bytes(value: RuntimeValue, kind: HeapObjectType) -> i64 {
    let ptr = value.as_heap_ptr();
    unsafe {
        match kind {
            HeapObjectType::String => {
                (std::mem::size_of::<RuntimeString>() as u64 + (*(ptr as *const RuntimeString)).len) as i64
            }
            HeapObjectType::Array => {
                let a = &*(ptr as *const RuntimeArray);
                let elem = if a.is_byte_packed() { 1 } else { 8 };
                let data = if a.data.is_null() { 0 } else { a.capacity * elem };
                (std::mem::size_of::<RuntimeArray>() as u64 + data) as i64
            }
            HeapObjectType::Dict => {
                let d = &*(ptr as *const RuntimeDict);
                let data = if d.data.is_null() { 0 } else { super::dict::dict_slots_bytes(d.capacity) as u64 };
                (std::mem::size_of::<RuntimeDict>() as u64 + data) as i64
            }
            _ => (*(ptr as *const HeapHeader)).size as i64,
        }
    }
}

/// Root becomes refcounted (rc = 1) and its owned graph leaves the transient
/// scope. Idempotent on an rc root. False for non-heap / unregistered /
/// SHARED-string roots, and with `SIMPLE_RC_CYCLE_CHECK=1` on a back-edge.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_rc_share(value: RuntimeValue) -> bool {
    let Some((value, kind)) = rc_root(value) else { return false };
    let mut guard = RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let table = guard.get_or_insert_with(HashMap::new);
    if table.contains_key(&addr(value)) {
        return true;
    }
    if num_rc_is_rooted(value) {
        return false;
    }
    if is_shared_string(value, kind) {
        return false;
    }
    if std::env::var("SIMPLE_RC_CYCLE_CHECK").is_ok_and(|v| v.starts_with('1')) && has_cycle(value) {
        return false;
    }
    let mut seen = HeapPtrSet::<usize>::default();
    let Some((owned, _)) = collect(value, table, false, &mut seen) else {
        return false;
    };
    let mut bits = HeapPtrSet::<u64>::default();
    bits.extend(owned.iter().map(|v| v.0));
    rc_graph_scope_release(&bits);
    table.insert(addr(value), 1);
    true
}

/// rc += 1; false if `value` is not an rc root.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_rc_retain(value: RuntimeValue) -> bool {
    let Some((value, _)) = rc_root(value) else { return false };
    with_table(|table| match table.get_mut(&addr(value)) {
        Some(rc) if *rc < u32::MAX => {
            *rc += 1;
            true
        }
        _ => false,
    })
}

/// rc -= 1; at 0 frees the owned graph and releases rc-root children.
/// False if `value` is not an rc root.
#[no_mangle]
pub extern "C" fn rt_rc_release(value: RuntimeValue) -> bool {
    let Some((value, _)) = rc_root(value) else { return false };
    let mut guard = RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let table = guard.get_or_insert_with(HashMap::new);
    let Some(rc) = table.get_mut(&addr(value)) else { return false };
    *rc -= 1;
    if *rc > 0 {
        return true;
    }
    table.remove(&addr(value));
    // Collect everything first, free after: no node is read after its free.
    let mut seen = HeapPtrSet::<usize>::default();
    let mut dead = Vec::new();
    let mut zero_roots = vec![value];
    let mut k = 0;
    while k < zero_roots.len() {
        // A corrupt header leaks the remainder rather than freeing it.
        let Some((owned, kids)) = collect(zero_roots[k], table, true, &mut seen) else { break };
        dead.extend(owned);
        for kid in kids {
            let a = addr(kid);
            if let Some(krc) = table.get_mut(&a) {
                *krc -= 1;
                if *krc == 0 {
                    table.remove(&a);
                    zero_roots.push(kid);
                }
            }
        }
        k += 1;
    }
    drop(guard);
    for node in dead {
        rc_graph_free(node);
    }
    true
}

/// Current count, or -1 if `value` is not an rc root.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_rc_count(value: RuntimeValue) -> i64 {
    let Some((value, _)) = rc_root(value) else { return -1 };
    with_table(|table| table.get(&addr(value)).map_or(-1, |rc| *rc as i64))
}

/// Bytes of the owned graph: headers + payload buffers (array data at
/// capacity * elem, dict slots at capacity * 16, string bytes); rc-root
/// children contribute 0. -1 for an invalid root.
#[no_mangle]
pub extern "C" fn rt_heap_graph_bytes(value: RuntimeValue) -> i64 {
    let Some((value, _)) = rc_root(value) else { return -1 };
    let guard = RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let empty = HashMap::new();
    let table = guard.as_ref().unwrap_or(&empty);
    let mut seen = HeapPtrSet::<usize>::default();
    let Some((owned, _)) = collect(value, table, false, &mut seen) else {
        return -1;
    };
    owned
        .into_iter()
        .filter_map(|v| node_kind(v).map(|k| node_bytes(v, k)))
        .sum()
}

#[cfg(test)]
#[path = "rc_graph_tests.rs"]
mod rc_graph_tests;

/// Explicit frees (`rt_string_free` / `rt_array_free`) consult the rc table:
/// an rc root is freed only by the holder dropping its LAST count, and its row
/// is removed first so a reused address never inherits a stale count. True
/// when the caller may free `value`; false when other counts remain (one is
/// dropped). Twin of `core_rc_explicit_free_admits` in runtime_native.c.
pub(crate) fn rc_explicit_free_admits(value: RuntimeValue) -> bool {
    with_table(|table| {
        let a = addr(value);
        match table.get_mut(&a) {
            Some(rc) if *rc > 1 => {
                *rc -= 1;
                false
            }
            Some(_) => {
                table.remove(&a);
                true
            }
            None => true,
        }
    })
}

/// Compiler-emitted retain (native LLVM `rc_retain_v1`): one word in and out.
/// Twin of `rt_rc_retain_value` in runtime_native.c.
#[no_mangle]
pub extern "C" fn rt_rc_retain_value(value: RuntimeValue) -> i64 {
    rt_rc_retain(value) as i64
}

/// Compiler-emitted release (native LLVM `rc_text_release_v1`). SHALLOW: at
/// count 0 frees the root and drops one count from each rc-root child
/// (cascading); a non-root child is never freed (it may have an uncounted
/// holder). Twin of `rt_rc_release_value` in runtime_native.c.
#[no_mangle]
pub extern "C" fn rt_rc_release_value(value: RuntimeValue) -> i64 {
    let Some((value, _)) = rc_root(value) else { return 0 };
    let mut guard = RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let table = guard.get_or_insert_with(HashMap::new);
    let Some(rc) = table.get_mut(&addr(value)) else { return 0 };
    *rc -= 1;
    if *rc > 0 {
        return 1;
    }
    table.remove(&addr(value));
    let mut dead = vec![value];
    let mut k = 0;
    while k < dead.len() {
        // A corrupt header leaks the remainder rather than freeing it.
        let Some(children) = rc_graph_children(dead[k]) else { break };
        for kid in children {
            let Some((kid, _)) = rc_root(kid) else { continue };
            let a = addr(kid);
            if let Some(krc) = table.get_mut(&a) {
                *krc -= 1;
                if *krc == 0 {
                    table.remove(&a);
                    dead.push(kid);
                }
            }
        }
        k += 1;
    }
    drop(guard);
    for node in dead {
        rc_graph_free(node);
    }
    1
}

/// Compiler-emitted birth of a proven-fresh runtime string: rc root with
/// count 1. Strings, arrays, tuples and (native RC stage 3) enum boxes, in
/// any `rc_root` form; an existing root is left alone. An enum box carrying a
/// raw f64 payload is refused (its release helpers free it directly). The C
/// twin also refuses unit-payload singletons and interned boxes; Rust never
/// shares a box, `rt_enum_new` always allocates. Twin of
/// `rt_rc_share_fresh_value` in runtime_native.c.
#[no_mangle]
pub extern "C" fn rt_rc_share_fresh_value(value: RuntimeValue) -> i64 {
    let Some((value, kind)) = rc_root(value) else { return 0 };
    match kind {
        HeapObjectType::String
        | HeapObjectType::Array
        | HeapObjectType::Tuple
        | HeapObjectType::Float
        | HeapObjectType::Int
        | HeapObjectType::UInt => {}
        HeapObjectType::Enum => {
            // SAFETY: rc_root checked the registry and the Enum header type.
            let flags = unsafe { (*value.as_heap_ptr()).reserved };
            if flags & super::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD != 0 {
                return 0;
            }
        }
        _ => return 0,
    }
    if num_rc_is_rooted(value) {
        return 0;
    }
    if with_table(|table| table.contains_key(&addr(value))) {
        return 0;
    }
    rt_rc_share(value) as i64
}

/// True when `value` is an rc root. Twin of `core_rc_is_rooted`.
pub(crate) fn rc_is_rooted(value: RuntimeValue) -> bool {
    if !value.is_heap() {
        return false;
    }
    with_table(|table| table.contains_key(&addr(value)))
}

/// True when `value` is tracked by the dedicated boxed-number RC side table.
/// Twin of `core_num_rc_is_rooted` in `src/runtime/runtime_native.c`.
pub(crate) fn num_rc_is_rooted(value: RuntimeValue) -> bool {
    if !value.is_heap() || NUM_RC_LEN.load(Ordering::Acquire) == 0 {
        return false;
    }
    let guard = NUM_RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    guard.as_ref().is_some_and(|table| table.contains_key(&addr(value)))
}

fn is_boxed_number_kind(kind: HeapObjectType) -> bool {
    matches!(kind, HeapObjectType::Float | HeapObjectType::Int | HeapObjectType::UInt)
}

/// Adopt a freshly boxed numeric leaf (`HeapFloat`, `HeapInt`, `HeapUInt`) into
/// the dedicated boxed-number RC side table with count 1 and evict it from any
/// live transient/session scope so scope end never double-frees it. Immediate
/// `TAG_INT` / non-heap values return 0 lock-free.
/// Twin of `rt_num_box_rc_share_fresh` in `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_num_box_rc_share_fresh(value: RuntimeValue) -> i64 {
    if !value.is_heap() {
        return 0;
    }
    let Some(kind) = registered_heap_type(value) else {
        return 0;
    };
    if !is_boxed_number_kind(kind) {
        return 0;
    }
    let a = addr(value);
    {
        // Obey documented lock order: RC_TABLE -> NUM_RC_TABLE (eliminates TOCTOU
        // between rc_is_rooted and NUM_RC_TABLE insertion).
        let rc_guard = RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
        if rc_guard.as_ref().is_some_and(|rc_table| rc_table.contains_key(&a)) {
            return 0;
        }
        let mut num_guard = NUM_RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
        let table = num_guard.get_or_insert_with(HashMap::new);
        if table.contains_key(&a) {
            return 0;
        }
        table.insert(a, 1);
        NUM_RC_LEN.store(table.len(), Ordering::Release);
    }
    let mut bits = HeapPtrSet::<u64>::default();
    bits.insert(value.0);
    rc_graph_scope_release(&bits);
    1
}

/// Increment the boxed-number RC count for `value`. Lock-free fast-path rejects
/// non-heap values and an empty side table; non-rooted / other heap kinds are
/// safe no-ops returning 0.
/// Twin of `rt_num_box_rc_retain` in `src/runtime/runtime_native.c`.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_num_box_rc_retain(value: RuntimeValue) -> i64 {
    if !value.is_heap() || NUM_RC_LEN.load(Ordering::Acquire) == 0 {
        return 0;
    }
    let a = addr(value);
    let mut guard = NUM_RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let Some(table) = guard.as_mut() else {
        return 0;
    };
    match table.get_mut(&a) {
        Some(rc) if *rc < u32::MAX => {
            if registered_heap_type(value).is_some_and(is_boxed_number_kind) {
                *rc += 1;
                1
            } else {
                0
            }
        }
        _ => 0,
    }
}

/// Decrement the boxed-number RC count for `value`; at 0, removes the side-table
/// row FIRST (so recycled addresses never inherit a stale count) and frees the
/// leaf box. Twin of `rt_num_box_rc_release` in `src/runtime/runtime_native.c`.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_num_box_rc_release(value: RuntimeValue) -> i64 {
    if !value.is_heap() || NUM_RC_LEN.load(Ordering::Acquire) == 0 {
        return 0;
    }
    let a = addr(value);
    let free_now = {
        let mut guard = NUM_RC_TABLE.lock().unwrap_or_else(|e| e.into_inner());
        let Some(table) = guard.as_mut() else {
            return 0;
        };
        let Some(rc) = table.get_mut(&a) else {
            return 0;
        };
        if !registered_heap_type(value).is_some_and(is_boxed_number_kind) {
            table.remove(&a);
            NUM_RC_LEN.store(table.len(), Ordering::Release);
            return 0;
        }
        *rc -= 1;
        if *rc > 0 {
            return 1;
        }
        table.remove(&a);
        NUM_RC_LEN.store(table.len(), Ordering::Release);
        true
    };
    if free_now {
        rc_graph_free(value);
    }
    1
}
