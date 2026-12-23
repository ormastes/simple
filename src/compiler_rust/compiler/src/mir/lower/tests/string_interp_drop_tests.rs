//! MIR-shape pins for dropping compiler-created string temporaries of an
//! interpolation (`"k{i}_v"`) on the AOT lane (`lower_to_mir`), the same way
//! string `+` already does (`lowering_expr_ops.rs`, `left_fresh`/`right_fresh`).
//!
//! HIR lowers `"k{i}_v"` to `rt_string_concat(rt_string_concat("k",
//! rt_value_to_string(i)), "_v")`. Only the inner concat result and the
//! scalar conversion are fresh; named locals, fields, parameters, captures
//! and literals must never be dropped. A conversion of a value that may
//! already be text (`ANY`, `text?`, a generic `T`) is NOT fresh: the C
//! runtime's `rt_to_string` returns its argument unchanged for a string, so
//! dropping the "result" would free the caller's string.
//! Plan: doc/03_plan/runtime/memory_analysis/string_temporaries_reclaim.md #1.

use crate::hir;
use crate::hir::TypeId;
use crate::mir::lower::{lower_to_mir, lower_to_mir_jit};
use crate::mir::{MirInst, MirModule, VReg};
use simple_parser::Parser;
use std::collections::HashMap;

const PRELUDE: &str = "struct Holder:
    name: text
    n: i64

";

fn lower(body: &str, jit: bool) -> MirModule {
    let source = format!("{PRELUDE}{body}");
    let mut parser = Parser::new(&source);
    let ast = parser.parse().expect("parse failed");
    let hir_module = hir::lower(&ast).expect("hir lower failed");
    if jit {
        lower_to_mir_jit(&hir_module)
    } else {
        lower_to_mir(&hir_module)
    }
    .expect("source must lower to MIR")
}

/// Every string `Drop` in `function`, paired with the name of the call that
/// produced the dropped vreg (`None` when the vreg is not a call result, e.g.
/// a local load or a literal).
fn string_drops(mir: &MirModule, function: &str) -> Vec<Option<String>> {
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    let mut producer: HashMap<VReg, String> = HashMap::new();
    for inst in f.blocks.iter().flat_map(|b| &b.instructions) {
        if let MirInst::Call { dest: Some(d), target, .. } = inst {
            producer.insert(*d, target.name().to_string());
        }
    }
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|i| crate::mir::string_release_owner::released_string(i).map(|value| producer.get(&value).cloned()))
        .collect()
}

/// Every drop must target a compiler temporary: a concat result or a
/// conversion result. Anything else (a local, a field, a parameter, a
/// literal) is a wrong free.
fn assert_only_temporaries(drops: &[Option<String>]) {
    for d in drops {
        match d.as_deref() {
            Some("rt_string_concat")
            | Some("rt_value_to_string")
            | Some("rt_value_format_string")
            | Some("rt_raw_i64_to_string")
            | Some("rt_raw_u64_to_string")
            | Some("rt_raw_f32_to_string") => {}
            other => panic!("dropped a non-temporary string (producer {other:?}); drops = {drops:?}"),
        }
    }
}

fn count(drops: &[Option<String>], name: &str) -> usize {
    drops.iter().filter(|d| d.as_deref() == Some(name)).count()
}

/// Drops of a scalar-to-text conversion result, whichever runtime entry
/// point the lowering picked for it.
fn conversions(drops: &[Option<String>]) -> usize {
    count(drops, "rt_value_to_string")
        + count(drops, "rt_raw_i64_to_string")
        + count(drops, "rt_raw_u64_to_string")
        + count(drops, "rt_raw_f32_to_string")
}

#[test]
fn aot_interpolation_drops_scalar_conversion_and_inner_concat() {
    let mir = lower("fn f(i: i64) -> i64:\n    val t = \"k{i}_v\"\n    t.len()\n", false);
    let drops = string_drops(&mir, "f");
    assert_only_temporaries(&drops);
    assert_eq!(conversions(&drops), 1, "drops = {drops:?}");
    assert_eq!(count(&drops, "rt_string_concat"), 1, "drops = {drops:?}");
}

#[test]
fn aot_python_format_spec_is_literal_text_without_a_conversion() {
    let mir = lower("fn f(x: f64) -> i64:\n    val t = \"v={x:.2}!\"\n    t.len()\n", false);
    let drops = string_drops(&mir, "f");
    assert_only_temporaries(&drops);
    assert_eq!(count(&drops, "rt_value_format_string"), 0, "drops = {drops:?}");
    assert_eq!(conversions(&drops), 0, "drops = {drops:?}");
}

#[test]
fn f32_interpolation_drops_f32_conversion_and_concat() {
    for jit in [false, true] {
        let mir = lower("fn f(x: f32) -> text:\n    \"v={x}!\"\n", jit);
        let drops = string_drops(&mir, "f");
        assert_only_temporaries(&drops);
        assert_eq!(count(&drops, "rt_raw_f32_to_string"), 1, "jit={jit}: drops = {drops:?}");
        assert_eq!(count(&drops, "rt_value_to_string"), 0, "jit={jit}: drops = {drops:?}");
        assert_eq!(count(&drops, "rt_string_concat"), 1, "jit={jit}: drops = {drops:?}");
    }
}

#[test]
fn aot_interpolation_keeps_named_text_pieces() {
    // Parameter, field, local and closure-captured text pieces: only the
    // chain's own intermediate concats may be dropped.
    let src = "fn f(s: text, h: Holder) -> text:\n    val p = \"x\"\n    val g = \\: \"{p}-{s}\"\n    val r = \"{s}-{h.name}-{p}\"\n    r + g()\n";
    let mir = lower(src, false);
    let drops = string_drops(&mir, "f");
    assert_only_temporaries(&drops);
    assert_eq!(count(&drops, "rt_value_to_string"), 0, "drops = {drops:?}");
}

#[test]
fn aot_interpolation_keeps_possibly_text_conversions() {
    // `rt_to_string` is the identity on a string in the C runtime, so a
    // conversion of a union, optional or generic piece must not be freed.
    let src = "fn a(x: i64 | text) -> text:\n    \"a{x}b\"\n\nfn b(x: text?) -> text:\n    \"a{x}b\"\n\nfn c<T>(x: T) -> text:\n    \"a{x}b\"\n\nfn d(s: text, x: i64 | text) -> text:\n    s + \"{x}\"\n";
    let mir = lower(src, false);
    for f in ["a", "b", "c", "d"] {
        let drops = string_drops(&mir, f);
        assert_only_temporaries(&drops);
        assert_eq!(count(&drops, "rt_value_to_string"), 0, "fn {f}: drops = {drops:?}");
        assert_eq!(count(&drops, "rt_value_format_string"), 0, "fn {f}: drops = {drops:?}");
    }
}

#[test]
fn jit_lane_keeps_possibly_text_conversions_too() {
    let mir = lower("fn a(x: i64 | text) -> text:\n    \"a{x}b\"\n", true);
    let drops = string_drops(&mir, "a");
    assert_only_temporaries(&drops);
    assert_eq!(count(&drops, "rt_value_to_string"), 0, "drops = {drops:?}");
}

#[test]
fn aot_self_interpolation_accumulator_keeps_accumulator() {
    // `s = "{s}{i},"`: `s` itself is never dropped by the interpolation; the
    // builder rewrite (string_accum.rs) owns the accumulator.
    let src = "fn f(n: i64) -> text:\n    var s = \"\"\n    var i = 0\n    while i < n:\n        s = \"{s}{i},\"\n        i = i + 1\n    s\n";
    let mir = lower(src, false);
    let drops = string_drops(&mir, "f");
    assert_only_temporaries(&drops);
}
