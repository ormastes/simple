//! `xs[i] = v` with a u64 `i`: the index is a position, so the runtime gets it as
//! a plain tagged integer. In a u64 box (`rt_value_u64`) it was no position to
//! the C runtimes, and the store was lost without a word.

use super::common::compile_to_mir;
use crate::mir::function::MirModule;
use crate::mir::{CallTarget, MirInst};

fn calls(mir: &MirModule, name: &str) -> usize {
    mir.functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name)))
        .count()
}

const TYPES: &str = "struct One:\n    n: i64\n\nclass Two:\n    n: i64\n\nenum Three:\n    A\n    B(n: i64)\n\nclass Tab:\n    list: [One]\n\n    me put(i: u64):\n        self.list[i] = One(n: 7)\n\n";

#[test]
fn array_store_takes_every_integer_index_as_a_position() {
    for elem in ["One", "Two", "Three", "bool", "i32", "(i64, i64)", "[i64]", "One?", "text?"] {
        for index in ["u8", "u16", "u32", "u64", "usize", "i32", "i64"] {
            let source = format!("{TYPES}fn test(a: [{elem}], i: {index}, v: {elem}):\n    var xs = a\n    xs[i] = v\n");
            let mir = compile_to_mir(&source).unwrap_or_else(|err| panic!("[{elem}] at {index}: {err}"));
            assert_eq!(calls(&mir, "rt_index_set"), 2, "[{elem}] at {index}");
            assert_eq!(calls(&mir, "rt_value_u64"), 0, "[{elem}] at {index}");
        }
    }
}

#[test]
fn text_read_takes_a_u64_index_as_a_position() {
    let mir = compile_to_mir("fn test(s: text, i: u64) -> text:\n    s[i]\n").unwrap();
    assert_eq!(calls(&mir, "rt_value_u64"), 0);
}

#[test]
fn dict_store_keeps_the_exact_u64_key() {
    let mir = compile_to_mir("fn test(d: Dict<u64, bool>, k: u64):\n    var m = d\n    m[k] = true\n").unwrap();
    assert_eq!(calls(&mir, "rt_value_u64"), 1);
}

/// Every out-of-line u64 position is masked once (`position_of_index`), so that
/// `0 - 1` is past the end and not the last element. Inlined readers and stores
/// compare unsigned directly (`UnsignedLessThan`) and stamp `TypeId::U64` with
/// an identity `Cast` instead of emitting the 4-instruction mask.
/// Bug: seed_u64_index_costs_four_instructions_per_loop_turn_2026-12-24
#[test]
fn a_u64_index_never_counts_from_the_end() {
    let bounded = |source: &str| {
        let mir = compile_to_mir(source).unwrap();
        mir.functions
            .iter()
            .flat_map(|f| f.blocks.iter())
            .flat_map(|b| b.instructions.iter())
            .filter(|i| matches!(i, MirInst::ConstInt { value: 0x0F00_0000_0000_0000, .. }))
            .count()
    };
    let u64_stamps = |source: &str| {
        let mir = compile_to_mir(source).unwrap();
        mir.functions
            .iter()
            .flat_map(|f| f.blocks.iter())
            .flat_map(|b| b.instructions.iter())
            .filter(|i| {
                matches!(
                    i,
                    MirInst::Cast {
                        from_ty: crate::hir::TypeId::U64,
                        to_ty: crate::hir::TypeId::U64,
                        ..
                    }
                )
            })
            .count()
    };
    // Out-of-line stores (`i64`, `f64`, `bool`, `One`) keep `position_of_index`
    // for u64; inlined stores (`u8`, `u32`, `u64`, `text`) use unsigned bounds
    // checks directly (0 masks, 1 u64 stamp).
    for (elem, store_masks, read_masks) in [
        ("u8", 0, 0),
        ("u32", 0, 0),
        ("u64", 0, 0),
        ("i64", 1, 0),
        ("f64", 1, 1),
        ("bool", 1, 0),
        ("text", 0, 0),
        ("One", 1, 0),
    ] {
        for index in ["u64", "i64", "u32"] {
            let store = format!("struct One:\n    n: i64\n\nfn test(a: [{elem}], i: {index}, v: {elem}):\n    var xs = a\n    xs[i] = v\n");
            let want_store = if index == "u64" { store_masks } else { 0 };
            assert_eq!(bounded(&store), want_store, "store [{elem}] at {index}");
            if index == "u64" && store_masks == 0 {
                assert!(u64_stamps(&store) >= 1, "inlined store [{elem}] must stamp u64");
            }
            let read = format!("struct One:\n    n: i64\n\nfn test(xs: [{elem}], i: {index}) -> {elem}:\n    xs[i]\n");
            let want_read = if index == "u64" { read_masks } else { 0 };
            assert_eq!(bounded(&read), want_read, "read [{elem}] at {index}");
            if index == "u64" && read_masks == 0 {
                assert!(u64_stamps(&read) >= 1, "inlined read [{elem}] must stamp u64");
            }
        }
    }
    // Hot copy loops `dst[i] = src[i]` (`i: u64`) emit zero `position_of_index`
    // masks for inlined element lanes.
    for elem in ["u64", "u8", "u32", "text"] {
        let copy = format!(
            "fn copy(src: [{elem}], dst_in: [{elem}]):\n    var dst = dst_in\n    val n = src.len()\n    var i: u64 = 0\n    while i < n:\n        dst[i] = src[i]\n        i = i + 1\n"
        );
        assert_eq!(bounded(&copy), 0, "copy loop [{elem}] must emit 0 position_of_index masks");
    }
    assert_eq!(bounded("fn test(s: text, i: u64) -> text:\n    s[i]\n"), 1);
    assert_eq!(bounded("fn test(xs: [i64]) -> i64:\n    xs[1]\n"), 0);
    assert_eq!(bounded("fn test(xs: [f64]) -> f64:\n    xs[18446744073709551615u64]\n"), 1);
    assert_eq!(u64_stamps("fn test(xs: [i64]) -> i64:\n    xs[18446744073709551615u64]\n"), 1);
    // A loop condition bounds the index until the body changes it. Test on `[f64]`
    // (out-of-line reader `rt_typed_f64_at`), which still relies on the loop proof
    // to elide `position_of_index`.
    let walk = |body: &str| format!("fn test(xs: [f64]) -> f64:\n    val n = xs.len()\n    var i: u64 = 0\n    var sum = 0.0\n    while i < n:\n{body}    sum\n");
    assert_eq!(bounded(&walk("        sum = sum + xs[i]\n        i = i + 1\n")), 0);
    assert_eq!(bounded(&walk("        i = i - 1\n        sum = sum + xs[i]\n        i = i + 2\n")), 1);
    // `continue` goes back to the condition; an inner loop has its own index.
    assert_eq!(bounded(&walk("        if sum > 9.0:\n            i = i + 2\n            continue\n        sum = sum + xs[i]\n        i = i + 1\n")), 1);
    let inner = "        var j: u64 = 0\n        while j < n:\n            sum = sum + xs[j] + xs[i]\n            j = j + 1\n        i = i + 1\n";
    assert_eq!(bounded(&walk(inner)), 0);
    // The length changes in the body, on one path, or between `n` and the loop.
    assert_eq!(bounded(&walk("        sum = sum + xs[i]\n        n = 9\n        i = i + 1\n").replace("val n", "var n")), 1);
    let read = "        sum = sum + xs[i]\n        i = i + 1\n";
    assert_eq!(bounded(&walk(&format!("        xs.pop()\n{read}")).replace("test(xs: [f64]) -> f64:", "test(ys: [f64]) -> f64:\n    var xs = ys")), 1);
    let between = |stmt: &str| walk(read).replace("test(xs: [f64]) -> f64:", "test(ys: [f64], k: i64) -> f64:\n    var xs = ys").replace("val n = xs.len()\n", stmt);
    assert_eq!(bounded(&between("val n = xs.len()\n    val k2 = k + 1\n")), 0);
    assert_eq!(bounded(&between("val n = xs.len()\n    xs.pop()\n")), 1);
    assert_eq!(bounded(&between("val n = xs.len()\n    if k == 1:\n        xs.clear()\n")), 1);
    assert_eq!(bounded(&between("var n = 9\n    if k == 1:\n        n = xs.len()\n")), 1);
    let outer = "fn test(ys: [f64]) -> f64:\n    var xs = ys\n    val n = xs.len()\n    var sum = 0.0\n    for turn in 0..3:\n        var i: u64 = 0\n        while i < n:\n            sum = sum + xs[i]\n            i = i + 1\n        xs.pop()\n    sum\n";
    assert_eq!(bounded(outer), 1);
    assert_eq!(bounded(&walk("        if sum > 9.0:\n            i = i - 1\n        sum = sum + xs[i]\n        i = i + 1\n")), 1);
    assert_eq!(bounded("fn test(d: Dict<u64, i64>, k: u64) -> i64:\n    d[k]\n"), 0);
}

#[test]
fn array_store_refuses_an_index_that_is_no_position() {
    // A float index is already refused by HIR lowering.
    for index in ["bool", "text", "One", "Three"] {
        let source = format!("{TYPES}fn test(a: [One], i: {index}):\n    var xs = a\n    xs[i] = One(n: 1)\n");
        let err = compile_to_mir(&source).err().unwrap_or_else(|| panic!("index {index} is accepted"));
        assert!(format!("{err}").contains("must be an integer"), "index {index}: {err}");
    }
}
