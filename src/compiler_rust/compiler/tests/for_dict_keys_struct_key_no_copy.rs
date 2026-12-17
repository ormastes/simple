//! `for k in d.keys()` over a struct-keyed Dict binds the dict's own key
//! block when `k` is never written through. Native struct dict keys hash and
//! compare by ADDRESS (runtime_native.c `rt_core_dict_hash`), so the
//! per-iteration `AggregateCopy` added by the loop copy-elision gate made
//! `d[k]` miss and read back nil: Stage 2 SIGSEGVed in
//! `mir_unproven_call_origin_sites_v1` on darwin arm64.
//!
//! A body that writes `k.id = ..` or calls a method on `k` keeps its private
//! copy (the write must not land in the dict's stored key).
//!
//! Bug: doc/08_tracking/bug/stage2_for_keys_struct_key_copy_misses_dict_2026-12-12.md

mod common;

use common::lower_to_mir;
use simple_compiler::mir::MirInst;

const SOURCE: &str = r#"
struct Key:
    id: i64

    me bump():
        self.id = 7

fn lookup_all(d: Dict<Key, i64>) -> i64:
    var total = 0
    for k in d.keys():
        total = total + d[k]
    total

fn writes_key(d: Dict<Key, i64>) -> i64:
    var total = 0
    for k in d.keys():
        k.id = 7
        total = total + k.id
    total

fn calls_key_method(d: Dict<Key, i64>) -> i64:
    var total = 0
    for k in d.keys():
        k.bump()
        total = total + k.id
    total

fn reorder_keys(keys: [Key]) -> [Key]:
    var out: [Key] = []
    var i = 0
    while i < keys.len():
        out.push(keys[i])
        i = i + 1
    out

fn push_index_mutates_src(keys: [Key]) -> i64:
    var out: [Key] = []
    out.push(keys[0])
    keys[0].id = 9
    out[0].id

fn push_index_mutates_dest(keys: [Key]) -> i64:
    var out: [Key] = []
    out.push(keys[0])
    out[0].id = 9
    keys[0].id

fn push_index_calls_method(keys: [Key]) -> i64:
    var out: [Key] = []
    out.push(keys[0])
    out[0].bump()
    keys[0].id
"#;

fn aggregate_copies_in(func_name: &str) -> usize {
    let mut parser = simple_parser::Parser::new(SOURCE);
    let ast = parser.parse().expect("Failed to parse");
    let mut lowerer = simple_compiler::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    let hir = lowerer.lower_module(&ast).expect("Failed to lower to HIR");
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}");
    funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
        .count()
}

#[test]
fn dict_keys_loop_var_is_not_copied_before_lookup() {
    assert_eq!(aggregate_copies_in("lookup_all"), 0);
}

#[test]
fn dict_keys_loop_var_written_through_keeps_its_copy() {
    for name in ["writes_key", "calls_key_method"] {
        assert!(aggregate_copies_in(name) >= 1, "{name} must keep AggregateCopy");
    }
}

#[test]
fn push_unmutated_struct_index_preserves_key_identity() {
    assert_eq!(aggregate_copies_in("reorder_keys"), 0);
}

#[test]
fn push_mutated_struct_index_keeps_its_copy() {
    for name in ["push_index_mutates_src", "push_index_mutates_dest", "push_index_calls_method"] {
        assert!(aggregate_copies_in(name) >= 1, "{name} must keep AggregateCopy");
    }
}
