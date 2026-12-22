//! float_slot_assign_width_mismatch_2026-12-22: `acc = acc + 0.05` on an `f32`
//! slot has an F64 right side (f32 x f64 literal is f64). The `Assign`
//! lowering stored that value annotated with the VALUE's type, so LLVM wrote an
//! 8-byte double into a 4-byte `float` alloca (`acc` read -1.6e-20 and the
//! neighbouring stack slot was overwritten), and a module global was written
//! 8 bytes wide on Cranelift too (`G = G + 1.5` read 0.0). The width must be
//! converted in MIR, where every backend sees it.

use simple_compiler::hir::TypeId;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use std::collections::HashMap;

fn main_instructions(source: &str) -> Vec<mir::MirInst> {
    let ast = Parser::new(source).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let function = mir_module.functions.iter().find(|f| f.name == "t").expect("fn t");
    function.blocks.iter().flat_map(|b| b.instructions.clone()).collect()
}

/// Every float store whose value was produced by a `BinOp`/`Cast` this test can
/// type: the last write to the slot must be typed as the slot and fed by a cast.
fn last_store(insts: &[mir::MirInst]) -> (mir::VReg, TypeId) {
    insts
        .iter()
        .rev()
        .find_map(|inst| match inst {
            mir::MirInst::Store { value, ty, .. } | mir::MirInst::GlobalStore { value, ty, .. } => Some((*value, *ty)),
            _ => None,
        })
        .expect("a store")
}

fn casts(insts: &[mir::MirInst]) -> HashMap<mir::VReg, (TypeId, TypeId)> {
    insts
        .iter()
        .filter_map(|inst| match inst {
            mir::MirInst::Cast { dest, from_ty, to_ty, .. } => Some((*dest, (*from_ty, *to_ty))),
            _ => None,
        })
        .collect()
}

#[track_caller]
fn assert_converted(source: &str, from: TypeId, to: TypeId) {
    let insts = main_instructions(source);
    let (value, ty) = last_store(&insts);
    assert_eq!(ty, to, "the store is typed as the slot: {source}");
    assert_eq!(casts(&insts).get(&value), Some(&(from, to)), "the value is converted to the slot width: {source}");
}

#[test]
fn f64_value_assigned_to_f32_slot_is_narrowed_before_the_store() {
    assert_converted("fn t(h: f32):\n    var b: f32 = h\n    b = b + 1.5\n", TypeId::F64, TypeId::F32);
}

#[test]
fn f32_value_assigned_to_f64_slot_is_widened_before_the_store() {
    assert_converted("fn t(h: f32):\n    var d: f64 = 1.0\n    d = h\n", TypeId::F32, TypeId::F64);
}

#[test]
fn module_global_float_store_uses_the_global_width() {
    assert_converted("var G: f32 = 1.0\nfn t():\n    G = G + 1.5\n", TypeId::F64, TypeId::F32);
}

#[test]
fn same_width_float_assignment_adds_no_conversion() {
    let insts = main_instructions("fn t(h: f32):\n    var b: f32 = h\n    b = b + h\n");
    let (value, ty) = last_store(&insts);
    assert_eq!(ty, TypeId::F32);
    assert!(!casts(&insts).contains_key(&value), "no cast for f32 into f32: {insts:?}");
}
