//! Regression tests for deref-lvalue MIR lowering.
//!
//! `*ptr = value` had no arm in `lower_lvalue` (mir/lower/lowering_gpu.rs), so
//! it fell into the catch-all and failed with
//! `Unsupported HIR construct: complex lvalue: Deref(...)`. On the JIT path
//! that silently dropped the whole module to the interpreter, which is why no
//! value-asserting backend test caught it; a freestanding kernel (the riscv64
//! WM closure) has no interpreter to fall back to, so it was a hard
//! native-build failure there.
//!
//! These tests assert on the LOWERING RESULT, not on a runtime value, so they
//! are genuinely RED before the fix.
//!
//! See doc/08_tracking/bug/
//! deref_assign_after_multiline_call_parsed_as_multiply_2026-09-01.md.

use super::common::*;
use crate::mir::MirInst;

const DEREF_ASSIGN: &str = "\
fn store(p: rawptr<i64>, v: i64):
    *p = v
";

#[test]
fn deref_assignment_lowers_to_mir() {
    let result = compile_to_mir(DEREF_ASSIGN);
    match result {
        Ok(_) => {}
        Err(err) => panic!("deref assignment must lower to MIR, got: {:?}", err),
    }
}

#[test]
fn deref_assignment_emits_a_store() {
    let mir = compile_to_mir(DEREF_ASSIGN).expect("deref assignment must lower to MIR");
    let store = mir
        .functions
        .iter()
        .find(|f| f.name == "store")
        .expect("`store` function must be present in the lowered module");
    assert!(
        store
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|inst| matches!(inst, MirInst::Store { .. })),
        "`*p = v` must lower to a Store through the pointer's value"
    );
}

#[test]
fn deref_assignment_after_multiline_call_lowers_to_mir() {
    // The exact shape at src/os/kernel/arch/riscv64/interrupt.spl:347-350:
    // a call whose argument list spans lines, immediately followed by two
    // deref assignments. They are parenthesized, as in that file: since the
    // owner decision of 2026-11-29 a bare same-indent `*p = s` after an
    // expression line continues it as `compute(v) * p = s` and is rejected
    // (pinned by parser/src/multiline_shapes_test.rs). See
    // doc/08_tracking/bug/
    // parser_same_indent_leading_operator_continuation_2026-08-17.md.
    let src = "\
fn store2(p: rawptr<i64>, q: rawptr<i64>, v: i64):
    val s = compute(
        v)
    (*p) = s
    (*q) = s

fn control(p: rawptr<i64>, q: rawptr<i64>, v: i64):
    val s = compute(
        v)

fn compute(v: i64) -> i64:
    v
";
    let mir = match compile_to_mir(src) {
        Ok(mir) => mir,
        Err(err) => panic!("deref assignments after a multi-line call must lower to MIR, got: {:?}", err),
    };
    let stores_in = |name: &str| {
        mir.functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("`{name}` function must be present in the lowered module"))
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter(|inst| matches!(inst, MirInst::Store { .. }))
            .count()
    };
    // `control` is `store2` without the two deref assignments, so the
    // difference is exactly what they lowered to.
    assert_eq!(
        stores_in("store2"),
        stores_in("control") + 2,
        "`(*p) = s` and `(*q) = s` must each lower to a Store"
    );
}
