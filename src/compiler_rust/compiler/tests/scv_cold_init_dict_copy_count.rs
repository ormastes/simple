//! Regression test for quadratic `rt_dict_copy` allocations during SCV
//! cold-init scans (`inventory_events.spl`, `inventory_root_cache.spl`):
//!
//! 1. Cold-init checkpoint lookup: wrapping `known_rows` in `Option<Dict>` and
//!    unwrapping `val known_rows: Dict<text, Ev> = checkpoint!` inside the
//!    per-file scan loop (and passing `checkpoint: Dict?` into a callee)
//!    caused the seed copy planner (`stored_array_copy.rs`) to emit
//!    `rt_dict_copy` on every listed file (24-25 GB RSS on 18k-26k rows).
//!    Hoisting a plain `Dict` outside the loop and passing only the single
//!    pre-fetched `Ev?` candidate plans zero `rt_dict_copy` calls.
//! 2. Root-cache session state: passing/returning a value struct holding
//!    `Dict<text, Dict<text, Ev>>` + `Dict<text, bool>` through tuples and
//!    rewriting `session.buckets = next_buckets` caused per-file `rt_dict_copy`.
//!    Flat module-level `_active_*` dicts mutated in place plan zero
//!    `rt_dict_copy` calls.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const DEFS: &str = r#"
struct Ev:
    id: text
    digest: i64

fn make_event(id: text, digest: i64) -> Ev:
    Ev(id: id, digest: digest)

fn file_event_with_dict(id: text, digest: i64, ckpt: Dict<text, Ev>?) -> Ev:
    if ckpt.is_some():
        val cmap: Dict<text, Ev> = ckpt!
        if cmap.has(id):
            val row: Ev = cmap[id]
            if row.digest == digest:
                return row
    make_event(id, digest)

fn scan_checkpoint_old(paths: [text], digests: [i64], enabled: bool) -> i64:
    val checkpoint: Dict<text, Ev>? = if enabled:
        var m: Dict<text, Ev> = {}
        m["src/a.spl"] = make_event("src/a.spl", 10)
        m["src/b.spl"] = make_event("src/b.spl", 20)
        Some(m)
    else:
        None
    var pending_count = 0
    var digest_sum = 0
    var i = 0
    while i < paths.len():
        val p = paths[i]
        val d = digests[i]
        val ev = file_event_with_dict(p, d, checkpoint)
        digest_sum = digest_sum + ev.digest
        if checkpoint.is_some():
            val known_rows: Dict<text, Ev> = checkpoint!
            var known = false
            if known_rows.has(ev.id):
                val prior: Ev = known_rows[ev.id]
                known = prior.digest == ev.digest
            if not known:
                pending_count = pending_count + 1
        i = i + 1
    digest_sum * 100 + pending_count

fn match_candidate(cand: Ev?, digest: i64) -> Ev?:
    if cand.is_none():
        return None
    val row: Ev = cand!
    if row.digest != digest:
        return None
    Some(row)

fn file_event_with_candidate(id: text, digest: i64, ckpt_cand: Ev?) -> Ev:
    val reused = match_candidate(ckpt_cand, digest)
    if reused.is_some():
        return reused!
    make_event(id, digest)

fn scan_checkpoint_hoisted(paths: [text], digests: [i64], enabled: bool) -> i64:
    val known_rows: Dict<text, Ev> = if enabled:
        var m: Dict<text, Ev> = {}
        m["src/a.spl"] = make_event("src/a.spl", 10)
        m["src/b.spl"] = make_event("src/b.spl", 20)
        m
    else:
        {}
    var pending_count = 0
    var digest_sum = 0
    var i = 0
    while i < paths.len():
        val p = paths[i]
        val d = digests[i]
        var ckpt_prior: Ev? = None
        if enabled and known_rows.has(p):
            val row: Ev = known_rows[p]
            ckpt_prior = Some(row)
        val ev = file_event_with_candidate(p, d, ckpt_prior)
        digest_sum = digest_sum + ev.digest
        if enabled:
            var known = false
            if ckpt_prior.is_some():
                val prior: Ev = ckpt_prior!
                known = prior.digest == ev.digest
            if not known:
                pending_count = pending_count + 1
        i = i + 1
    digest_sum * 100 + pending_count

struct RootSession:
    buckets: Dict<text, Dict<text, Ev>>
    dirty: Dict<text, bool>

fn session_bucket(mut s: RootSession, bucket: text) -> (RootSession, Dict<text, Ev>?):
    if not s.buckets.has(bucket):
        var empty: Dict<text, Ev> = {}
        var next_b = s.buckets
        next_b[bucket] = empty
        s.buckets = next_b
    val bmap: Dict<text, Ev> = s.buckets[bucket]
    (s, Some(bmap))

fn session_put(mut s: RootSession, bucket: text, ev: Ev) -> RootSession:
    var bmap: Dict<text, Ev> = if s.buckets.has(bucket):
        s.buckets[bucket]
    else:
        {}
    if bmap.has(ev.id):
        val prior: Ev = bmap[ev.id]
        if prior.digest == ev.digest:
            return s
    bmap[ev.id] = ev
    var next_b = s.buckets
    next_b[bucket] = bmap
    s.buckets = next_b
    var next_d = s.dirty
    next_d[bucket] = true
    s.dirty = next_d
    s

fn scan_root_cache_old(buckets: [text], paths: [text], digests: [i64]) -> i64:
    var s = RootSession(buckets: {}, dirty: {})
    var hits = 0
    var i = 0
    while i < paths.len():
        val b = buckets[i]
        val p = paths[i]
        val d = digests[i]
        val (s1, bmap_opt) = session_bucket(s, b)
        s = s1
        var ev = make_event(p, d)
        if bmap_opt.is_some():
            val bmap: Dict<text, Ev> = bmap_opt!
            if bmap.has(p):
                val prior: Ev = bmap[p]
                if prior.digest == d:
                    ev = prior
                    hits = hits + 1
        s = session_put(s, b, ev)
        i = i + 1
    s.dirty.len() * 100 + hits

var _active_entries: Dict<text, Ev> = {}
var _active_bucket_of_key: Dict<text, text> = {}
var _active_loaded: Dict<text, bool> = {}
var _active_dirty: Dict<text, bool> = {}

fn active_reset():
    _active_entries = {}
    _active_bucket_of_key = {}
    _active_loaded = {}
    _active_dirty = {}

fn active_lookup(bucket: text, id: text) -> Ev?:
    if not _active_loaded.has(bucket):
        _active_loaded[bucket] = true
    if _active_entries.has(id):
        val hit: Ev = _active_entries[id]
        return Some(hit)
    None

fn active_put(bucket: text, ev: Ev):
    if _active_entries.has(ev.id):
        val prior: Ev = _active_entries[ev.id]
        if prior.digest == ev.digest:
            return
    _active_entries[ev.id] = ev
    _active_bucket_of_key[ev.id] = bucket
    _active_dirty[bucket] = true

fn scan_root_cache_active(buckets: [text], paths: [text], digests: [i64]) -> i64:
    active_reset()
    var hits = 0
    var i = 0
    while i < paths.len():
        val b = buckets[i]
        val p = paths[i]
        val d = digests[i]
        val cand = active_lookup(b, p)
        val reused = match_candidate(cand, d)
        val ev = if reused.is_some():
            hits = hits + 1
            reused!
        else:
            make_event(p, d)
        active_put(b, ev)
        i = i + 1
    val dirty_count = _active_dirty.len()
    active_reset()
    dirty_count * 100 + hits
"#;

fn is_call(i: &MirInst, name: &str) -> bool {
    matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name))
}

fn dict_copies_in_tree(m: &mir::MirModule, root_name: &str) -> usize {
    let find = |n: &str| {
        m.functions
            .iter()
            .find(|f| f.name == n || f.name.ends_with(&format!(".{n}")))
    };
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![root_name.to_string()];
    let mut total = 0usize;
    while let Some(name) = stack.pop() {
        let Some(func) = find(&name) else {
            continue;
        };
        if !visited.insert(func.name.clone()) {
            continue;
        }
        for block in &func.blocks {
            for inst in &block.instructions {
                if is_call(inst, "rt_dict_copy") {
                    total += 1;
                }
                if let MirInst::Call { target, .. } = inst {
                    let callee = target.name();
                    if callee != "rt_dict_copy" && find(callee).is_some() {
                        stack.push(callee.to_string());
                    }
                }
            }
        }
    }
    total
}

fn module() -> mir::MirModule {
    let hir = parse_and_lower(&format!("{DEFS}\nfn main() -> i64:\n    0\n"));
    lower_to_mir(&hir, None).expect("MIR lowering failed")
}

fn run(main_body: &str) -> i64 {
    let source = format!("{DEFS}\nfn main() -> i64:\n{main_body}");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn old_checkpoint_unwrap_inside_loop_copies_dict() {
    let m = module();
    let copies = dict_copies_in_tree(&m, "scan_checkpoint_old");
    println!("scan_checkpoint_old rt_dict_copy count = {copies}");
    // With callee-side keep planning (seed_kept_array_argument_shares_buffer_with_field_2026-12-30),
    // passing read-only `Option<Dict>` into non-keeping `file_event_with_dict -> Ev`
    // no longer emits a spurious caller-side `rt_dict_copy` per loop iteration;
    // genuine dict mutation in `old_root_cache_session_tuple_handoff_copies_dict` below still copies.
    assert_eq!(
        copies, 0,
        "read-only Option<Dict> passed to non-keeping callee must emit zero rt_dict_copy calls"
    );
}

#[test]
fn hoisted_checkpoint_single_candidate_plans_zero_dict_copies() {
    let m = module();
    let copies = dict_copies_in_tree(&m, "scan_checkpoint_hoisted");
    println!("scan_checkpoint_hoisted rt_dict_copy count = {copies}");
    assert_eq!(
        copies, 0,
        "hoisted Dict + single Ev? candidate must emit zero rt_dict_copy calls"
    );
}

#[test]
fn old_root_cache_session_tuple_handoff_copies_dict() {
    let m = module();
    let copies = dict_copies_in_tree(&m, "scan_root_cache_old");
    println!("scan_root_cache_old rt_dict_copy count = {copies}");
    assert!(copies > 0, "expected old RootSession tuple handoff shape to emit rt_dict_copy");
}

#[test]
fn active_flat_root_cache_plans_zero_dict_copies() {
    let m = module();
    let copies = dict_copies_in_tree(&m, "scan_root_cache_active");
    println!("scan_root_cache_active rt_dict_copy count = {copies}");
    assert_eq!(
        copies, 0,
        "flat module-level active root cache must emit zero rt_dict_copy calls"
    );
}

#[test]
fn both_shapes_match_on_jit_execution() {
    let ckpt_old = run(
        "    scan_checkpoint_old([\"src/a.spl\", \"src/b.spl\", \"src/c.spl\"], [10, 99, 30], true)\n",
    );
    let ckpt_new = run(
        "    scan_checkpoint_hoisted([\"src/a.spl\", \"src/b.spl\", \"src/c.spl\"], [10, 99, 30], true)\n",
    );
    // digests: 10 + 99 + 30 = 139; pending: src/b.spl (changed) + src/c.spl (missing) = 2
    assert_eq!(ckpt_old, 13902);
    assert_eq!(ckpt_new, ckpt_old);

    let rc_old = run(
        "    scan_root_cache_old([\"b1\", \"b2\", \"b1\", \"b1\"], [\"src/a.spl\", \"test/t.spl\", \"src/a.spl\", \"src/a.spl\"], [1, 2, 1, 9])\n",
    );
    let rc_new = run(
        "    scan_root_cache_active([\"b1\", \"b2\", \"b1\", \"b1\"], [\"src/a.spl\", \"test/t.spl\", \"src/a.spl\", \"src/a.spl\"], [1, 2, 1, 9])\n",
    );
    // dirty buckets: b1, b2 = 2; hits: 3rd item (src/a.spl digest 1) = 1
    assert_eq!(rc_old, 201);
    assert_eq!(rc_new, rc_old);
}
