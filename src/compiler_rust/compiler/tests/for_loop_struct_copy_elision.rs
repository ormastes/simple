//! Per-iteration `AggregateCopy` (`rt_alloc`) elision for struct loop bindings.
//!
//! Positive: a `for v in arr` binding, `.enumerate()` / typed-pair / dict-pair
//! destructured binding, or `val v = arr[i]` inside a loop whose every mention
//! is a scalar field read (never mutated, returned, bound, passed, captured,
//! or deferred, and whose source collection is not mutated after the bind)
//! reads the element in place with ZERO `AggregateCopy` instructions.
//!
//! Negative: assigning or field-writing the binding (`v.x = ...`), or calling
//! a method on it or its fields, keeps the private copy so value semantics
//! hold. Escape-only bindings do not get the per-iteration copy: a struct
//! dict key hashes by address, so a copied key that reaches `d[k]` misses.
//! The copy itself is a borrowed-fields copy that is never released
//! (tests/for_in_struct_copy_release_jit.rs).
//!
//! Bug: doc/08_tracking/bug/for_loop_struct_copy_per_iteration_alloc_2026-11-05.md

mod common;

use common::lower_to_mir;
use simple_compiler::mir::MirInst;

const SOURCE: &str = r#"
struct Inner:
    v: i64

    me bump():
        self.v = self.v + 1

struct Memo:
    x: i64
    y: i64
    inner: Inner

    me bump():
        self.x = self.x + 1

struct Bag:
    items: [i64]
    tag: i64

class Boxed:
    x: i64

struct Pt:
    x: i64

struct Grid:
    cells: [i64]
    pts: [Pt]

struct Holder:
    item: Any
    n: i64

fn take(m: Memo) -> i64:
    m.x

fn writer(m: Memo) -> i64:
    m.x = 5
    m.x

fn pos_plain_for_passes_to_writer(arr: [Memo]) -> i64:
    var sum = 0
    for v in arr:
        sum = sum + writer(v)
    sum

fn pos_plain_for_read_only(arr: [Memo]) -> i64:
    var sum = 0
    for v in arr:
        sum = sum + v.x + v.y
    sum

fn pos_plain_for_if_read(arr: [Memo]) -> i64:
    var sum = 0
    for v in arr:
        if v.x > 0:
            sum = sum + v.x
    sum

fn pos_nested_field_read_only(arr: [Memo]) -> i64:
    var sum = 0
    for v in arr:
        sum = sum + v.inner.v
    sum

fn pos_enumerate_read_only(arr: [Memo]) -> i64:
    var sum = 0
    for (i, v) in arr.enumerate():
        sum = sum + i + v.x
    sum

fn pos_typed_pairs_read_only(pairs: [(i64, Memo)]) -> i64:
    var sum = 0
    for (i, v) in pairs:
        sum = sum + i + v.x
    sum

fn pos_dict_pairs_read_only(d: Dict<i64, Memo>) -> i64:
    var sum = 0
    for (k, v) in d:
        sum = sum + k + v.x
    sum

fn pos_index_let_read_only(arr: [Memo]) -> i64:
    var sum = 0
    for i in 0..arr.len():
        val v = arr[i]
        sum = sum + v.x
    sum

fn pos_plain_for_index_key_write(arr: [Memo]) -> i64:
    var out = [0, 0, 0]
    for v in arr:
        out[v.x] = v.y
    out[0]

fn pos_plain_for_array_field_method(bags: [Bag]) -> i64:
    var n = 0
    for b in bags:
        n = n + b.items.len()
    n

fn pos_plain_for_array_field_index_write(grids: [Grid]) -> i64:
    var n = 0
    for g in grids:
        g.cells[0] = 7
        n = n + 1
    n

fn pos_plain_for_array_field_index_field_write(grids: [Grid]) -> i64:
    var n = 0
    for g in grids:
        g.pts[0].x = 7
        n = n + 1
    n

fn neg_plain_for_any_field_method(hs: [Holder]) -> i64:
    var n = 0
    for h in hs:
        h.item.poke()
        n = n + h.n
    n

fn neg_plain_for_field_write() -> i64:
    var arr = [Memo(x: 1, y: 2, inner: Inner(v: 0))]
    var sum = 0
    for v in arr:
        v.x = 99
        sum = sum + v.x
    sum

fn neg_plain_for_me_method() -> i64:
    var arr = [Memo(x: 1, y: 2, inner: Inner(v: 0))]
    var sum = 0
    for v in arr:
        v.bump()
        sum = sum + v.x
    sum

fn neg_plain_for_nested_me_method() -> i64:
    var arr = [Memo(x: 1, y: 2, inner: Inner(v: 0))]
    var sum = 0
    for v in arr:
        v.inner.bump()
        sum = sum + v.inner.v
    sum

fn neg_plain_for_returns_element(arr: [Memo]) -> Memo:
    for v in arr:
        if v.x > 1:
            return v
    arr[0]

fn neg_plain_for_binds_alias(arr: [Memo]) -> i64:
    var sum = 0
    for v in arr:
        val w = v
        sum = sum + w.x
    sum

fn neg_plain_for_passes_to_fn(arr: [Memo]) -> i64:
    var sum = 0
    for v in arr:
        sum = sum + take(v)
    sum

fn neg_plain_for_collection_mutated(mut arr: [Memo]) -> i64:
    var sum = 0
    for v in arr:
        arr[0].x = 5
        sum = sum + v.x
    sum

fn neg_plain_for_captured(arr: [Memo]) -> i64:
    var sum = 0
    for v in arr:
        val f = \x: v.x + x
        sum = sum + f(1)
    sum

fn neg_index_let_field_write(arr: [Memo]) -> i64:
    var sum = 0
    for i in 0..arr.len():
        var v = arr[i]
        v.x = 99
        sum = sum + v.x
    sum

fn neg_index_let_source_mutated_after(mut arr: [Memo]) -> i64:
    var sum = 0
    for i in 0..arr.len():
        val v = arr[i]
        arr[0].x = 5
        sum = sum + v.x
    sum

fn neg_enumerate_field_write() -> i64:
    var arr = [Memo(x: 1, y: 2, inner: Inner(v: 0))]
    var sum = 0
    for (i, v) in arr.enumerate():
        v.x = 99 + i
        sum = sum + v.x
    sum

fn class_element_never_copies(arr: [Boxed]) -> i64:
    var sum = 0
    for c in arr:
        sum = sum + c.x
    sum
"#;

fn aggregate_copies_in(func_name: &str) -> usize {
    let mut parser = simple_parser::Parser::new(SOURCE);
    let ast = parser.parse().expect("Failed to parse");
    // Lenient mode, as in `simple run` and `native-build`: `for v in arr: v.x = 99`
    // is admitted (with a W1006 warning) and must still copy `v` in MIR.
    let mut lowerer = simple_compiler::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    let hir = lowerer.lower_module(&ast).expect("Failed to lower to HIR");
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}");
    funcs[0]
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
        .count()
}

#[test]
fn read_only_non_escaping_struct_loop_bindings_elide_per_iteration_copy() {
    for name in [
        "pos_plain_for_read_only",
        "pos_plain_for_if_read",
        "pos_nested_field_read_only",
        "pos_enumerate_read_only",
        "pos_typed_pairs_read_only",
        "pos_dict_pairs_read_only",
        "pos_index_let_read_only",
        "class_element_never_copies",
        "pos_plain_for_index_key_write",
        "pos_plain_for_array_field_method",
        "pos_plain_for_array_field_index_write",
        "pos_plain_for_array_field_index_field_write",
    ] {
        assert_eq!(aggregate_copies_in(name), 0, "{name} must not emit AggregateCopy");
    }
}

#[test]
fn mutated_or_source_changing_struct_loop_bindings_keep_private_copy() {
    for name in [
        "neg_plain_for_field_write",
        "neg_plain_for_me_method",
        "neg_plain_for_nested_me_method",
        "neg_index_let_field_write",
        "neg_index_let_source_mutated_after",
        "neg_enumerate_field_write",
        "neg_plain_for_any_field_method",
    ] {
        assert!(aggregate_copies_in(name) >= 1, "{name} must keep AggregateCopy");
    }
}

/// A for-in binding that only escapes (returned, passed, captured,
/// or read while the collection is mutated) is not copied per iteration: a
/// copied struct key that reaches `d[k]`, here or in a caller it is returned
/// to, misses (struct keys hash by address). Both Stage 2 SEGVs were that miss.
/// Bug: doc/08_tracking/bug/seed_for_in_struct_copy_shallow_release_stage2_segv_2026-12-12.md
#[test]
fn escaping_only_struct_loop_bindings_skip_shallow_per_iteration_copy() {
    for name in [
        "neg_plain_for_passes_to_fn",
        "neg_plain_for_collection_mutated",
        "neg_plain_for_captured",
    ] {
        assert_eq!(aggregate_copies_in(name), 0, "{name} must not emit a per-iteration AggregateCopy");
    }
    // `neg_plain_for_returns_element` still skips the per-iteration loop-header
    // copy (non-matching iterations allocate 0 blocks) and copies only at the
    // two return exits (`return v` and fallback `arr[0]`;
    // seed_returned_struct_field_is_not_copied_2026-12-25).
    assert_eq!(
        aggregate_copies_in("neg_plain_for_returns_element"),
        2,
        "neg_plain_for_returns_element must copy only at its two return exits, never in the loop header"
    );
}

/// Passing an uncopied loop binding to a function that writes its non-`mut`
/// parameter keeps value semantics without a caller-side copy: the callee's
/// site-J entry copy (`site_j_keeps_entry_copy`) is kept because the callee
/// writes the parameter, so the source element is never written through.
#[test]
fn passing_loop_binding_to_writer_relies_on_callee_entry_copy() {
    assert_eq!(aggregate_copies_in("pos_plain_for_passes_to_writer"), 0, "caller makes no per-iteration copy");
    assert!(aggregate_copies_in("writer") >= 1, "a callee that writes its struct parameter keeps the entry copy");
}
