//! Regression tests for seed compiler bugs fixed 2026-07-16/17:
//!
//! - 86e56ca7867 (hir/lower/expr/mod.rs): qualified `Result.Ok(x)` receivers
//!   route through static-member lowering, which MIR canonicalizes to
//!   `MirInst::ResultOk` even with no explicit `Result` type registration.
//! - d85059513a2 (mir/lower/lowering_expr_ops.rs `lower_short_circuit_logical`):
//!   `x and call()` / `x or call()` must lower to true branching MIR -- the
//!   right operand is only evaluated on the side of the branch that needs it,
//!   and the merge temp is I64 (not BOOL). `and~`/`or~` (AndSuspend/OrSuspend)
//!   keep the old eager (both-operands-always-evaluated) path.

use super::common::*;
use crate::hir::TypeId;
use crate::mir::function::MirFunction;
use crate::mir::{MirInst, Terminator};

/// Find the index of the first block containing a direct `Call` whose target
/// function name matches `name`.
fn block_index_with_call(func: &MirFunction, name: &str) -> Option<usize> {
    func.blocks.iter().position(|b| {
        b.instructions
            .iter()
            .any(|inst| matches!(inst, MirInst::Call { target, .. } if target.name() == name))
    })
}

fn has_call(func: &MirFunction, name: &str) -> bool {
    block_index_with_call(func, name).is_some()
}

fn has_exact_declared_call(func: &MirFunction, name: &str) -> bool {
    func.blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .any(|inst| match inst {
            MirInst::Call { target, .. } => target.name() == name,
            MirInst::MethodCallStatic { func_name, .. } => func_name == name,
            _ => false,
        })
}

#[test]
fn typed_dict_len_keeps_runtime_owner_and_single_receiver() {
    let source = include_str!("../../../../../../../test/fixtures/native/typed_dict_len/main.spl");
    let mir = compile_to_mir(source).expect("typed Dict length fixture must lower");
    for name in ["dict_len_sequence", "dict_len_field", "dict_len_alias_field", "dict_len_alias_local", "dict_len_parameter", "dict_len_receiver_once"] {
        let function = mir.functions.iter().find(|f| f.name == name).unwrap();
        assert!(has_call(function, "rt_dict_len"), "{name}: use the runtime Dict owner");
        assert!(!has_call(function, "rt_len"), "{name}: avoid generic length layout");
        assert!(function.blocks.iter().flat_map(|b| &b.instructions).all(|inst| {
            !matches!(inst, MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with(".len") || func_name.ends_with(".length"))
        }), "{name}: length must not enter nominal recovery");
    }
    let receiver = mir.functions.iter().find(|f| f.name == "dict_len_receiver_once").unwrap();
    let make_calls = receiver.blocks.iter().flat_map(|b| &b.instructions).filter(|inst| {
        matches!(inst, MirInst::Call { target, .. } if target.name() == "dict_len_make")
    }).count();
    assert_eq!(make_calls, 1, "evaluate the allocating receiver once");
    for (name, target) in [("dict_len_nominal", "NominalCounter.len"), ("dict_len_nominal_length", "NominalCounter.length")] {
        let function = mir.functions.iter().find(|f| f.name == name).unwrap();
        assert!(!has_call(function, "rt_dict_len"), "{name}: preserve nominal owner");
        assert!(has_exact_declared_call(function, target));
    }
}

#[test]
fn typed_dict_alias_field_membership_keeps_runtime_owner() {
    for method in ["has", "has_key", "contains", "contains_key"] {
        let source = format!(
            "type Registry = {{text: i64}}\ntype RegistryAlias = Registry\n\nclass Importer:\n    entries: Registry\n    alias_entries: RegistryAlias\n    fn probe(key: text) -> bool:\n        self.entries.{method}(key)\n    fn chain_probe(key: text) -> bool:\n        self.alias_entries.{method}(key)\n\nclass AdaptiveMap:\n    marker: i64\n    fn {method}(key: text) -> bool:\n        self.marker == 1\n\nfn custom(map: AdaptiveMap, key: text) -> bool:\n    map.{method}(key)\n"
        );
        let mut parser = simple_parser::Parser::new(&source);
        let ast = parser.parse().unwrap();
        let hir = crate::hir::lower(&ast).expect("lower alias declarations");
        let registry = hir.types.lookup("Registry").unwrap();
        assert_eq!(hir.types.lookup("RegistryAlias"), Some(registry));
        assert!(
            matches!(hir.types.get(registry), Some(crate::hir::HirType::Dict { key, value }) if *key == TypeId::STRING && *value == TypeId::I64)
        );
        let importer = hir.types.get(hir.types.lookup("Importer").unwrap()).unwrap();
        assert!(
            matches!(importer, crate::hir::HirType::Struct { fields, .. } if fields.iter().all(|(_, ty)| *ty == registry)),
            "alias fields must retain complete Dict key/value types: {importer:?}"
        );
        let mir = crate::mir::lower_to_mir(&hir).expect("typed Dict alias field must lower");
        for probe in mir.functions.iter().filter(|f| f.name.ends_with("probe")) {
            assert!(
                has_call(probe, "rt_contains"),
                "{method}: Dict membership must use runtime ABI"
            );
            assert!(
                probe
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .all(|inst| !matches!(inst, MirInst::MethodCallStatic { .. })),
                "{method}: Dict membership must not enter nominal method binding"
            );
        }
        assert_eq!(mir.functions.iter().filter(|f| f.name.ends_with("probe")).count(), 2);
        let custom = mir.functions.iter().find(|f| f.name == "custom").unwrap();
        assert!(
            !has_call(custom, "rt_contains"),
            "{method}: nominal receiver must retain its authored method"
        );
        assert!(has_exact_declared_call(custom, &format!("AdaptiveMap.{method}")));
    }
}

#[test]
fn typed_dict_membership_boxes_scalar_keys_once() {
    for (key_type, expected) in [("i64", "int"), ("f32", "raw"), ("f64", "raw"), ("bool", "bool")] {
        let source =
            format!("fn probe(map: Dict<{key_type}, i64>, key: {key_type}) -> bool:\n    map.contains_key(key)\n");
        let mir = compile_to_mir(&source).expect("typed scalar Dict membership must lower");
        let probe = mir.functions.iter().find(|f| f.name == "probe").unwrap();
        let mut boxes = 0;
        let mut contains = 0;
        for inst in probe.blocks.iter().flat_map(|b| &b.instructions) {
            match inst {
                MirInst::BoxInt { .. } => {
                    assert_eq!(expected, "int", "{key_type}: unexpected integer key conversion");
                    boxes += 1;
                }
                MirInst::BoxFloat { .. } => panic!("{key_type}: preserve baseline raw float key ABI"),
                MirInst::Call { target, .. } if target.name() == "rt_value_bool" => {
                    assert_eq!(expected, "bool", "{key_type}: unexpected Boolean key conversion");
                    boxes += 1;
                }
                MirInst::Call { target, args, .. } if target.name() == "rt_contains" => {
                    assert_eq!(args.len(), 2);
                    contains += 1;
                }
                _ => (),
            }
        }
        assert_eq!(boxes, usize::from(expected != "raw"), "{key_type}: preserve scalar key ABI");
        assert_eq!(contains, 1, "{key_type}: test membership once");
    }
}

#[test]
fn trait_typed_parameter_preserves_owner_for_virtual_dispatch() {
    let mir = compile_to_mir(
        "trait Gateway:\n    fn store() -> i64\n\nstruct Adapter:\n    value: i64\n\nimpl Gateway for Adapter:\n    fn store(self) -> i64: self.value\n\nfn consume(gateway: Gateway) -> i64:\n    gateway.store()\n",
    )
    .expect("trait-typed call must lower to MIR");
    let consume = mir
        .functions
        .iter()
        .find(|function| function.name == "consume")
        .unwrap();
    assert!(
        consume
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|instruction| matches!(instruction, MirInst::MethodCallVirtual { vtable_slot: 0, .. })),
        "authored Gateway type must survive its Any runtime alias and select vtable slot zero"
    );
    assert!(
        consume.blocks.iter().flat_map(|block| &block.instructions).all(
            |instruction| !matches!(instruction, MirInst::MethodCallStatic { func_name, .. } if func_name == "store")
        ),
        "trait call must not degrade to an unresolvable bare static method"
    );
}

#[test]
fn erased_filesystem_receiver_prefers_implemented_trait_slots() {
    let mir = compile_to_mir(
        "trait AUnimplementedIo:\n    fn open(path: text) -> i64\n    fn read(handle: i64, size: i64) -> i64\n    fn stat(path: text) -> i64\n\ntrait FileSystem:\n    fn open(path: text) -> i64\n    fn read(handle: i64, size: i64) -> i64\n    fn stat(path: text) -> i64\n\nstruct Fat32:\n    marker: i64\n\nimpl FileSystem for Fat32:\n    fn open(self, path: text) -> i64: 11\n    fn read(self, handle: i64, size: i64) -> i64: 22\n    fn stat(self, path: text) -> i64: 33\n\nfn probe(fs: Any) -> i64:\n    fs.open(\"/font.ttf\") + fs.read(1, 2) + fs.stat(\"/font.ttf\")\n",
    )
    .expect("filesystem-shaped erased dispatch must lower to MIR");
    let probe = mir.functions.iter().find(|function| function.name == "probe").unwrap();
    let slots: Vec<u32> = probe
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            MirInst::MethodCallVirtual { vtable_slot, .. } => Some(*vtable_slot),
            _ => None,
        })
        .collect();
    assert_eq!(slots, vec![0, 1, 2]);
    assert!(
        slots
            .iter()
            .all(|slot| *slot != crate::mir::DUCK_DISPATCH_UNSUPPORTED_SLOT),
        "implemented FileSystem methods must never lower to the duck-dispatch sentinel"
    );
}

#[test]
fn value_bound_unsafe_capability_does_not_become_global_load() {
    let mir = compile_to_mir(
        "@unsafe(reason: \"raw provider\", capabilities: [ffi])\nextern fn rt_probe() -> i64\nfn owner() -> i64:\n    val value = unsafe(capabilities: [ffi]):\n        rt_probe()\n    value\n",
    )
    .expect("value-bound unsafe owner must lower to MIR");
    let owner = mir.functions.iter().find(|function| function.name == "owner").unwrap();
    assert!(has_exact_declared_call(owner, "rt_probe"));
    assert!(owner.blocks.iter().flat_map(|block| &block.instructions).all(|instruction| {
        !matches!(instruction, MirInst::GlobalLoad { global_name, .. } if global_name == "unsafe" || global_name == "ffi")
    }));
}

#[test]
fn typed_text_bytes_does_not_bind_same_leaf_user_owner() {
    let source = include_str!("../../../../../../../test/fixtures/compiler/text_bytes_owner_collision.spl");
    let mir = compile_to_mir(source).expect("collision fixture must lower to MIR");
    let hash = mir
        .functions
        .iter()
        .find(|f| f.name == "hm_hash_text")
        .expect("hm_hash_text");
    assert!(
        has_call(hash, "rt_string_bytes"),
        "typed text.bytes must become rt_string_bytes"
    );
    assert!(
        !hash.blocks.iter().flat_map(|b| b.instructions.iter()).any(|inst| {
            matches!(inst, MirInst::Call { target, .. } if target.name().contains("PointerSize") || target.name().contains("UserType"))
        }),
        "text.bytes must have zero user-owner MIR callees"
    );

    for function_name in ["concatenated_text_bytes_len", "returned_text_bytes_len"] {
        let function = mir
            .functions
            .iter()
            .find(|f| f.name == function_name)
            .expect(function_name);
        assert!(
            has_call(function, "rt_string_bytes"),
            "{function_name} expression receiver must route to rt_string_bytes"
        );
        assert!(
            !function.blocks.iter().flat_map(|b| b.instructions.iter()).any(|inst| {
                matches!(inst, MirInst::Call { target, .. } if target.name().contains("PointerSize") || target.name().contains("UserType"))
            }),
            "{function_name} must have zero user-owner MIR callees"
        );
    }

    for (function_name, declared_owner) in [("user_bytes", "UserType.bytes"), ("pointer_bytes", "PointerSize.bytes")] {
        let function = mir
            .functions
            .iter()
            .find(|f| f.name == function_name)
            .expect(function_name);
        assert!(
            !has_call(function, "rt_string_bytes"),
            "{function_name} must retain custom bytes dispatch"
        );
        assert!(
            has_exact_declared_call(function, declared_owner),
            "{function_name} must emit exact declared owner {declared_owner}"
        );
    }

    let array_len = mir.functions.iter().find(|f| f.name == "array_len").expect("array_len");
    assert!(
        !has_call(array_len, "ArrayOwner__len"),
        "typed array.len must not bind the same-leaf custom owner"
    );
}

// =============================================================================
// #1: Result.Ok end-to-end MIR canonicalization (86e56ca7867)
// =============================================================================

#[test]
fn result_ok_canonicalizes_to_mir_result_ok_instruction() {
    let mir = compile_to_mir("fn make() -> i64:\n    val r = Result.Ok(1)\n    return 0\n").unwrap();
    let has_result_ok = mir
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .any(|i| matches!(i, MirInst::ResultOk { .. }));
    assert!(
        has_result_ok,
        "Result.Ok(1) must canonicalize to MirInst::ResultOk in MIR"
    );
}

// =============================================================================
// #6: short-circuit and/or default (non-coverage) MIR lowering (d85059513a2)
// =============================================================================

#[test]
fn short_circuit_and_evaluates_rhs_call_only_in_conditional_block() {
    let mir =
        compile_to_mir("fn call() -> bool:\n    return true\n\nfn test(x: bool) -> bool:\n    return x and call()\n")
            .unwrap();
    let func = mir.functions.iter().find(|f| f.name == "test").expect("test fn");

    // Entry block must branch (not eagerly fall through to the call).
    let entry = func.block(crate::mir::BlockId(0)).expect("entry block");
    assert!(
        matches!(entry.terminator, Terminator::Branch { .. }),
        "entry block must branch on `x`, got {:?}",
        entry.terminator
    );
    assert!(
        !has_call(func, "call") || block_index_with_call(func, "call") != Some(0),
        "call() must NOT be lowered unconditionally into the entry block"
    );
    let call_block = block_index_with_call(func, "call").expect("call() must appear somewhere in the function");
    assert_ne!(call_block, 0, "call() must live in a conditional (non-entry) block");

    // Merge temp local (__logical_*) must be typed I64, not BOOL.
    let logical_local = func
        .locals
        .iter()
        .find(|l| l.name.starts_with("__logical_"))
        .expect("expected a __logical_* merge temp local");
    assert_eq!(
        logical_local.ty,
        TypeId::I64,
        "short-circuit merge temp must be I64, not BOOL"
    );
}

#[test]
fn short_circuit_or_evaluates_rhs_call_only_in_conditional_block() {
    let mir =
        compile_to_mir("fn call() -> bool:\n    return true\n\nfn test(x: bool) -> bool:\n    return x or call()\n")
            .unwrap();
    let func = mir.functions.iter().find(|f| f.name == "test").expect("test fn");

    let entry = func.block(crate::mir::BlockId(0)).expect("entry block");
    assert!(
        matches!(entry.terminator, Terminator::Branch { .. }),
        "entry block must branch on `x`, got {:?}",
        entry.terminator
    );
    let call_block = block_index_with_call(func, "call").expect("call() must appear somewhere in the function");
    assert_ne!(call_block, 0, "call() must live in a conditional (non-entry) block");

    let logical_local = func
        .locals
        .iter()
        .find(|l| l.name.starts_with("__logical_"))
        .expect("expected a __logical_* merge temp local");
    assert_eq!(
        logical_local.ty,
        TypeId::I64,
        "short-circuit merge temp must be I64, not BOOL"
    );
}

/// Sibling: nested `a and (b or c())` -- the innermost call must still be
/// reachable only through conditional blocks, never the entry block.
#[test]
fn nested_and_or_short_circuit_keeps_innermost_call_conditional() {
    let mir = compile_to_mir(
        "fn c() -> bool:\n    return true\n\nfn test(a: bool, b: bool) -> bool:\n    return a and (b or c())\n",
    )
    .unwrap();
    let func = mir.functions.iter().find(|f| f.name == "test").expect("test fn");

    let entry = func.block(crate::mir::BlockId(0)).expect("entry block");
    assert!(
        matches!(entry.terminator, Terminator::Branch { .. }),
        "entry block must branch on `a`, got {:?}",
        entry.terminator
    );
    let call_block = block_index_with_call(func, "c").expect("c() must appear somewhere in the function");
    assert_ne!(
        call_block, 0,
        "c() must never be reachable unconditionally from the entry block"
    );

    // Both the outer (a and ...) and inner (b or c()) merges allocate their
    // own __logical_* temp, all I64.
    let logical_locals: Vec<_> = func
        .locals
        .iter()
        .filter(|l| l.name.starts_with("__logical_"))
        .collect();
    assert!(
        logical_locals.len() >= 2,
        "nested and/or must allocate a merge temp per short-circuit level, got {}",
        logical_locals.len()
    );
    for local in logical_locals {
        assert_eq!(local.ty, TypeId::I64, "every short-circuit merge temp must be I64");
    }
}

/// `and~`/`or~` (AndSuspend/OrSuspend, the suspension await-forms) must keep
/// the OLD eager path: both operands lowered unconditionally, no branch
/// introduced for this expression, call() reachable straight from the entry
/// block.
#[test]
fn and_suspend_keeps_eager_unconditional_evaluation() {
    let mir =
        compile_to_mir("fn call() -> bool:\n    return true\n\nfn test(x: bool) -> bool:\n    return x and~ call()\n")
            .unwrap();
    let func = mir.functions.iter().find(|f| f.name == "test").expect("test fn");

    let call_block = block_index_with_call(func, "call").expect("call() must appear somewhere in the function");
    assert_eq!(
        call_block, 0,
        "and~ (AndSuspend) must keep the eager path: call() unconditionally in the entry block"
    );
    assert!(
        func.locals.iter().all(|l| !l.name.starts_with("__logical_")),
        "and~ must not allocate a short-circuit merge temp (eager path has no branch/merge)"
    );
}

// ---------------------------------------------------------------------------
// std_math_abs_f64_returns_zero_2026-08-08
//
// A tail-position `if`/`else` STATEMENT merges its arms through an
// `__if_merge_*` temp local whose type was hardcoded `TypeId::I64`.
// `compile_store` reads that slot type, sees I64 where the arm produced an F64
// value, matches no coercion arm and falls through to `create_default` —
// `iconst(I64, 0)`. Every f64-returning function shaped like `math_abs`
// therefore returned 0.0 under the JIT/native lanes (the tree-walking
// interpreter, which does not use MIR, was correct).
// ---------------------------------------------------------------------------

fn if_merge_local_ty(func: &MirFunction) -> Option<TypeId> {
    func.locals
        .iter()
        .find(|l| l.name.starts_with("__if_merge_"))
        .map(|l| l.ty)
}

#[test]
fn tail_if_statement_merge_slot_is_f64_for_float_arms() {
    let mir = compile_to_mir("fn my_abs(x: f64) -> f64:\n    if x < 0.0:\n        -x\n    else:\n        x\n").unwrap();
    let func = mir.functions.iter().find(|f| f.name == "my_abs").expect("my_abs fn");

    assert_eq!(
        if_merge_local_ty(func),
        Some(TypeId::F64),
        "tail if/else with f64 arms must merge through an F64 slot; an I64 slot makes \
         compile_store zero the value (math_abs(-3.0) == 0.0)"
    );

    // Every Store/Load against that merge slot must agree with the slot type.
    for block in &func.blocks {
        for inst in &block.instructions {
            match inst {
                MirInst::Store { ty, .. } | MirInst::Load { ty, .. } => {
                    assert_ne!(
                        *ty,
                        TypeId::I64,
                        "no I64-typed merge access may survive in an all-f64 tail if/else"
                    );
                }
                _ => {}
            }
        }
    }
}

#[test]
fn tail_if_statement_merge_slot_stays_i64_for_int_arms() {
    let mir = compile_to_mir("fn my_abs_i(x: i64) -> i64:\n    if x < 0:\n        -x\n    else:\n        x\n").unwrap();
    let func = mir
        .functions
        .iter()
        .find(|f| f.name == "my_abs_i")
        .expect("my_abs_i fn");

    assert_eq!(
        if_merge_local_ty(func),
        Some(TypeId::I64),
        "non-float arms must keep the historical I64 merge slot — the fix is narrow on purpose"
    );
}

#[test]
fn tail_if_statement_merge_slot_stays_i64_for_text_arms() {
    let mir = compile_to_mir("fn pick(x: i64) -> text:\n    if x < 0:\n        \"neg\"\n    else:\n        \"pos\"\n")
        .unwrap();
    let func = mir.functions.iter().find(|f| f.name == "pick").expect("pick fn");

    assert_eq!(
        if_merge_local_ty(func),
        Some(TypeId::I64),
        "heap/text arms cross the merge as pointers in an I64 slot; that must not change"
    );
}

/// Float + integer-literal arms (`1.5` vs `2` in an f64 fn) merge as f64 with the
/// integer arm converted before its store; see
/// `doc/08_tracking/bug/tail_if_mixed_int_float_arms_lose_the_float_2026-09-06.md`.
#[test]
fn tail_if_statement_merge_slot_is_f64_when_float_and_int_arms_mix() {
    let mir = compile_to_mir("fn mixed(x: i64) -> f64:
    if x < 0:
        1.5
    else:
        2
").unwrap();
    let func = mir.functions.iter().find(|f| f.name == "mixed").expect("mixed fn");

    assert_eq!(if_merge_local_ty(func), Some(TypeId::F64), "float+int arms must merge as f64");
    let has_int_to_float_cast = func.blocks.iter().flat_map(|b| b.instructions.iter()).any(|i| {
        matches!(i, crate::mir::MirInst::Cast { to_ty: TypeId::F64, from_ty, .. } if *from_ty != TypeId::F64)
    });
    assert!(has_int_to_float_cast, "the integer arm must be converted to f64 before the merge store");
}

/// Bug: doc/08_tracking/bug/cranelift_f32_enum_payload_zero_2026-12-10.md
/// A tail `match` over an `f32` payload with an unsuffixed float literal (`0.5`,
/// typed `F64`) merges its arms as `F64` and widens the `F32` binding before the
/// merge store, instead of falling back to an `I64` slot that zeroes both arms.
#[test]
fn tail_match_merge_slot_widens_f32_payload_and_f64_literal_to_f64() {
    let mir = compile_to_mir(
        "enum E:\n    A(f32)\n    B\nfn pay(e: E) -> f32:\n    match e:\n        E.A(v): v\n        E.B: 0.5\n",
    )
    .unwrap();
    let func = mir.functions.iter().find(|f| f.name == "pay").expect("pay fn");

    assert_eq!(if_merge_local_ty(func), Some(TypeId::F64), "f32+f64 arms must merge as f64");
    let has_f32_to_f64_cast = func.blocks.iter().flat_map(|b| b.instructions.iter()).any(|i| {
        matches!(i, crate::mir::MirInst::Cast { to_ty: TypeId::F64, from_ty: TypeId::F32, .. })
    });
    assert!(has_f32_to_f64_cast, "the f32 arm must be widened to f64 before the merge store");
}

/// Same bug, three arms: the nested tail merge mixes `f32` and `f64`, so the
/// outer slot must see the nested slot's widened `F64` type (not `None`, which
/// left the outer slot `F32` and stored the nested `F64` merge into it).
#[test]
fn nested_tail_match_merge_slots_widen_mixed_f32_f64_to_f64() {
    for src in [
        "enum T:\n    A(f32)\n    C(f32)\n    B\nfn pick(t: T) -> f32:\n    match t:\n        T.A(v): v\n        T.C(w): w\n        T.B: 0.5\n",
        "enum T:\n    A(f32)\n    C(f32)\n    B\nfn pick(t: T) -> f32:\n    match t:\n        T.B: 0.5\n        T.A(v): v\n        T.C(w): w\n",
    ] {
        let mir = compile_to_mir(src).unwrap();
        let func = mir.functions.iter().find(|f| f.name == "pick").expect("pick fn");
        let merge_tys: Vec<TypeId> = func
            .locals
            .iter()
            .filter(|l| l.name.starts_with("__if_merge_"))
            .map(|l| l.ty)
            .collect();
        assert!(!merge_tys.is_empty(), "tail match must merge through __if_merge_ slots");
        assert!(
            merge_tys.iter().all(|t| matches!(*t, TypeId::F32 | TypeId::F64)),
            "every merge slot must stay float, got {merge_tys:?}"
        );
        assert_eq!(merge_tys[0], TypeId::F64, "outer merge slot must widen to f64, got {merge_tys:?}");
    }
}

#[test]
fn or_suspend_keeps_eager_unconditional_evaluation() {
    let mir =
        compile_to_mir("fn call() -> bool:\n    return true\n\nfn test(x: bool) -> bool:\n    return x or~ call()\n")
            .unwrap();
    let func = mir.functions.iter().find(|f| f.name == "test").expect("test fn");

    let call_block = block_index_with_call(func, "call").expect("call() must appear somewhere in the function");
    assert_eq!(
        call_block, 0,
        "or~ (OrSuspend) must keep the eager path: call() unconditionally in the entry block"
    );
    assert!(
        func.locals.iter().all(|l| !l.name.starts_with("__logical_")),
        "or~ must not allocate a short-circuit merge temp (eager path has no branch/merge)"
    );
}
/// `str(x!)` where `x: i64?` force-unwraps to a HIR-`ANY`-typed tagged
/// RuntimeValue (see `lower_try` in hir/lower/expr/control.rs). `lower_cast_expr`
/// only special-cased `is_native_scalar` sources for the to-STRING conversion,
/// so an ANY-typed source fell through to a plain `MirInst::Cast` -- a value
/// copy in codegen that reinterprets the tagged word as a raw STRING pointer,
/// corrupting it (rt_string_concat then reads len=-1 and returns NIL).
/// ANY must route through `emit_to_string` -> `rt_value_to_string`, exactly
/// like every other tagged-value producer.
/// See doc/08_tracking/bug/seed_jit_some_constructor_corrupts_value_2026-09-13.md
#[test]
fn str_of_force_unwrapped_nullable_scalar_routes_through_to_string() {
    let mir = compile_to_mir("fn describe() -> text:\n    val x: i64? = 42\n    return str(x!)\n")
        .expect("str(x!) on a nullable scalar must lower to MIR");
    let func = mir
        .functions
        .iter()
        .find(|f| f.name == "describe")
        .expect("describe fn");

    assert!(
        has_call(func, "rt_value_to_string"),
        "str(x!) on an ANY-typed force-unwrap must call rt_value_to_string, \
         not fall through to a raw MirInst::Cast"
    );
    assert!(
        func.blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .all(|inst| !matches!(inst, MirInst::Cast { to_ty, .. } if *to_ty == TypeId::STRING)),
        "an ANY-typed source must not lower str(...) to a bare value-copy Cast to STRING"
    );
}
// ---------------------------------------------------------------------------
// Flattened-unit cross-module same-named free functions.
// doc/08_tracking/bug/selective_use_leaks_same_named_fn_2026-09-13.md
//
// These build the flattened AST the way `pipeline::module_loader` does: each
// imported module's functions carry the owner attribute and each `use` leaves
// an import-binding marker const.
// ---------------------------------------------------------------------------

fn flattened_items(source: &str, owner: &str) -> Vec<simple_parser::Node> {
    let module = simple_parser::Parser::new(source).parse().expect("parse failed");
    module
        .items
        .into_iter()
        .map(|mut item| {
            if let simple_parser::Node::Function(function) = &mut item {
                crate::interpreter::tag_function_module_owner(function, owner);
            }
            item
        })
        .collect()
}

/// `flattened_items`, additionally tagging enum declarations with their owner
/// the way `pipeline::module_loader::tag_node_function_owners` does.
fn flattened_items_with_enums(source: &str, owner: &str) -> Vec<simple_parser::Node> {
    flattened_items(source, owner)
        .into_iter()
        .map(|mut item| {
            if let simple_parser::Node::Enum(definition) = &mut item {
                definition.attributes.push(simple_parser::ast::Attribute {
                    span: definition.span,
                    name: format!("{}{owner}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX),
                    value: None,
                    args: None,
                    named_args: None,
                });
            }
            item
        })
        .collect()
}

/// Two co-compiled modules each declare `enum Status` with DIFFERENT variants.
/// Each module's `Status.Variant` must resolve against its own declaration;
/// the bare-name registry used to keep only the last one, so the other
/// module failed with "unknown variant or method 'Ok' on enum Status".
#[test]
fn same_named_enums_of_different_modules_resolve_owner_exactly() {
    let srv = "srv.spl";
    let cli = "cli.spl";
    let mut items = vec![
        import_binding_marker("<entry>", "srv_from", srv, "srv_from"),
        import_binding_marker("<entry>", "cli_from", cli, "cli_from"),
    ];
    items.extend(flattened_items_with_enums(
        "enum Status:\n    Ok\n    NotFound\n\n\
         fn srv_from(code: i64) -> Status:\n    if code == 200:\n        return Status.Ok\n    Status.NotFound\n",
        srv,
    ));
    items.extend(flattened_items_with_enums(
        "enum Status:\n    OK\n    Created\n    Missing\n\n\
         fn cli_from(code: i64) -> Status:\n    if code == 200:\n        return Status.OK\n    Status.Missing\n",
        cli,
    ));
    // A third module reaches srv's enum only through `use srv.*`.
    items.push(import_binding_marker("<entry>", "glob_from", "globber.spl", "glob_from"));
    items.push(import_binding_marker("globber.spl", "*", srv, "*"));
    items.extend(flattened_items_with_enums(
        "fn glob_from() -> Status:\n    Status.NotFound\n",
        "globber.spl",
    ));
    let mir = lower_flattened_unit(items);

    let srv_enum = crate::interpreter::flatten_owner_mangled_name(srv, "Status");
    let glob_text = format!("{:?}", mir_fn(&mir, "glob_from"));
    assert!(
        glob_text.contains(&srv_enum),
        "glob importer must build variants of the single glob source's enum: {glob_text}"
    );
    let srv_text = format!("{:?}", mir_fn(&mir, "srv_from"));
    let cli_text = format!("{:?}", mir_fn(&mir, "cli_from"));
    assert!(
        srv_text.contains(&srv_enum),
        "srv_from must build variants of srv's own enum ({srv_enum}): {srv_text}"
    );
    assert!(
        !cli_text.contains(&srv_enum),
        "cli_from must not name srv's enum: {cli_text}"
    );
}

fn import_binding_marker(importer: &str, local: &str, source_owner: &str, source_name: &str) -> simple_parser::Node {
    simple_parser::Node::Const(simple_parser::ast::ConstStmt {
        span: simple_parser::token::Span::new(0, 0, 0, 0),
        name: format!(
            "{}{}:{importer}{}:{local}{}:{source_owner}{}:{source_name}",
            crate::interpreter::FLATTEN_IMPORT_BINDING_MARKER_PREFIX,
            importer.len(),
            local.len(),
            source_owner.len(),
            source_name.len()
        ),
        ty: None,
        value: simple_parser::ast::Expr::Nil,
        visibility: simple_parser::ast::Visibility::Private,
        attributes: vec![],
    })
}

fn lower_flattened_unit(items: Vec<simple_parser::Node>) -> crate::mir::function::MirModule {
    let mut module = simple_parser::Parser::new("fn flatten_entry_anchor() -> i64:\n    return 0\n")
        .parse()
        .expect("parse failed");
    module.items.extend(items);
    let hir_module = crate::hir::lower(&module).expect("hir lower failed");
    super::super::lower_to_mir(&hir_module).expect("mir lower failed")
}

fn mir_fn<'m>(mir: &'m crate::mir::function::MirModule, name: &str) -> &'m MirFunction {
    mir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| {
        panic!(
            "no MIR function `{name}`; have {:?}",
            mir.functions.iter().map(|f| &f.name).collect::<Vec<_>>()
        )
    })
}

/// `use provider.{helper}` must not let provider's same-named `http_get`
/// replace the consumer's own. Provider is placed LAST so plain bare-name
/// last-write-wins would pick provider's body: only owner resolution passes.
#[test]
fn selective_import_does_not_override_importers_same_named_function() {
    let consumer = "consumer.spl";
    let provider = "provider.spl";
    let mut items = vec![import_binding_marker(consumer, "helper", provider, "helper")];
    items.extend(flattened_items(
        "fn http_get(url: text) -> i64:\n    return 1\n\nfn build() -> i64:\n    return http_get(\"x\")\n",
        consumer,
    ));
    items.extend(flattened_items(
        "fn http_get(url: text) -> i64:\n    return 7\n\nfn helper() -> i64:\n    return 42\n",
        provider,
    ));
    let mir = lower_flattened_unit(items);

    let consumer_symbol = crate::interpreter::flatten_owner_mangled_name(consumer, "http_get");
    mir_fn(&mir, &consumer_symbol);
    mir_fn(&mir, "http_get");
    let build = mir_fn(&mir, "build");
    assert!(
        has_call(build, &consumer_symbol),
        "consumer's build() must call the consumer's own http_get ({consumer_symbol})"
    );
    assert!(
        !has_call(build, "http_get"),
        "consumer's build() must not call provider's bare-named http_get"
    );
}

/// Before the consumer's value body is lowered, only its scalar return type
/// is registered. The provider's later bare-name entry must not replace it.
#[test]
fn colliding_forward_and_recursive_calls_keep_resolved_return_type() {
    use crate::hir::{HirExprKind, HirStmt};

    let consumer = "consumer.spl";
    let provider = "provider.spl";
    let consumer_symbol = crate::interpreter::flatten_owner_mangled_name(consumer, "value");
    for (value_body, recursive) in [("\"consumer\"", false), ("value()", true)] {
        let source =
            format!("fn build() -> text:\n    return value()\n\nfn value() -> text:\n    return {value_body}\n");
        let mut module = simple_parser::Parser::new("fn flatten_entry_anchor() -> i64:\n    return 0\n")
            .parse()
            .expect("parse failed");
        module.items.extend(flattened_items(&source, consumer));
        module
            .items
            .extend(flattened_items("fn value() -> i64:\n    return 7\n", provider));
        let hir = crate::hir::lower(&module).expect("hir lower failed");
        let mut callers = vec!["build"];
        if recursive {
            callers.push(&consumer_symbol);
        }
        for caller in &callers {
            let function = hir.functions.iter().find(|f| f.name == *caller).expect("caller");
            let call = function
                .body
                .iter()
                .find_map(|stmt| match stmt {
                    HirStmt::Return(Some(expr)) => Some(expr),
                    _ => None,
                })
                .expect("return expression");
            assert_eq!(
                call.ty,
                TypeId::STRING,
                "{caller}'s call must retain the consumer's text return type"
            );
            match &call.kind {
                HirExprKind::Call { func, .. } => assert!(
                    matches!(&func.kind, HirExprKind::Global(symbol) if symbol == &consumer_symbol),
                    "{caller} must resolve to the consumer's value"
                ),
                other => panic!("expected a direct call, got {other:?}"),
            }
        }
        let mir = super::super::lower_to_mir(&hir).expect("mir lower failed");
        assert_eq!(mir_fn(&mir, "value").return_type, TypeId::I64);
        for caller in callers {
            assert!(has_call(mir_fn(&mir, caller), &consumer_symbol));
            assert!(!has_call(mir_fn(&mir, caller), "value"));
        }
    }
}

/// The old `http_client` shim shape: `use req.{add_header as req_add_header}`
/// next to the importer's own `fn add_header` used to lower to a self-call
/// (stack overflow). The alias must reach req's definition.
#[test]
fn import_alias_of_colliding_name_does_not_bind_importers_own_function() {
    let shim = "shim.spl";
    let req = "req.spl";
    let mut items = flattened_items("fn add_header(h: i64) -> i64:\n    return h + 1\n", req);
    items.push(import_binding_marker(shim, "req_add_header", req, "add_header"));
    items.extend(flattened_items(
        "fn add_header(h: i64) -> i64:\n    return req_add_header(h)\n",
        shim,
    ));
    let mir = lower_flattened_unit(items);

    let req_symbol = crate::interpreter::flatten_owner_mangled_name(req, "add_header");
    mir_fn(&mir, &req_symbol);
    let shim_add_header = mir_fn(&mir, "add_header");
    assert!(
        has_call(shim_add_header, &req_symbol),
        "the alias must call req's add_header ({req_symbol})"
    );
    assert!(
        !has_call(shim_add_header, "add_header"),
        "shim's add_header must not call itself through the alias"
    );
}

/// A VOID-typed (erased) receiver must not qualify a builtin-collection
/// method as `void.contains_key`: backend suffix recovery binds such a name to
/// an unrelated user method (`AdaptiveMap.contains_key` on a dict -> SEGV).
/// doc/08_tracking/bug/stage2_lower_trait_alias_dict_dispatch_segv_2026-10-24.md
#[test]
fn void_receiver_builtin_collection_method_is_not_void_qualified() {
    let mir = compile_to_mir(
        "class AdaptiveMap:\n    profile: i64\n\nimpl AdaptiveMap:\n    fn contains_key(key: text) -> bool:\n        self.profile > 0\n\nfn nothing():\n    pass\n\nfn probe() -> bool:\n    nothing().contains_key(\"x\")\n",
    )
    .expect("compile");
    let probe = mir.functions.iter().find(|f| f.name == "probe").expect("probe");
    let insts: Vec<_> = probe.blocks.iter().flat_map(|b| &b.instructions).collect();
    let dump = format!("{insts:?}");
    assert!(
        insts.iter().all(|i| !matches!(i, MirInst::MethodCallStatic { func_name, .. }
            if func_name.contains('.') && func_name.ends_with("contains_key"))),
        "erased receiver must stay bare: {dump}"
    );
}

/// Entry-module callers (untagged, no flatten owner) record their `use`
/// bindings under the `<entry>` importer. A bare call of a name defined by
/// several co-compiled modules with DIFFERENT return types must follow the
/// entry's own `use`, not the last-registered definition
/// (env_get_cocompiled_signature_collision_2026_10_31).
#[test]
fn entry_module_use_binding_selects_import_among_differing_signature_duplicates() {
    let text_mod = "mod_text.spl";
    let int_mod = "mod_int.spl";
    // int_mod is defined LAST, so bare-name last-write-wins picks it.
    for import_from in [text_mod, int_mod] {
        let ret = if import_from == text_mod { "text" } else { "i64" };
        let src = format!(
            "fn flatten_entry_anchor() -> i64:\n    return 0\n\nfn entry_caller() -> {ret}:\n    return env_get(\"x\")\n"
        );
        let mut module = simple_parser::Parser::new(&src).parse().expect("parse failed");
        module
            .items
            .push(import_binding_marker("<entry>", "env_get", import_from, "env_get"));
        module
            .items
            .extend(flattened_items("fn env_get(key: text) -> text:\n    return key\n", text_mod));
        module
            .items
            .extend(flattened_items("fn env_get(key: text) -> i64:\n    return 7\n", int_mod));
        let hir = crate::hir::lower(&module).expect("hir lower failed");
        let mir = super::super::lower_to_mir(&hir).expect("mir lower failed");
        let caller = mir_fn(&mir, "entry_caller");
        let text_symbol = crate::interpreter::flatten_owner_mangled_name(text_mod, "env_get");
        if import_from == text_mod {
            assert!(
                has_call(caller, &text_symbol),
                "entry importing env_get from {text_mod} must call {text_symbol}"
            );
            assert!(!has_call(caller, "env_get"), "must not call the last-registered bare env_get");
        } else {
            assert!(has_call(caller, "env_get"), "entry importing from {int_mod} keeps the bare symbol");
            assert!(!has_call(caller, &text_symbol), "must not call {text_mod}'s env_get");
        }
    }
}

/// Seed-5f (#4950): `Iterator.collect<C: FromIterator>` and const-generic
/// collections (`FixedVec<T, const N>`, `StaticVec<T, const N>`) with
/// `[T.default(); N]` and `vec:` field names must specialize through HIR->MIR
/// via `$__spec_*` functions for both explicit `<C>` and `let` target types.
#[test]
fn iterator_collect_specializes_const_generic_and_vec_field_in_mir() {
    let mir = compile_to_mir(
        r#"trait Iterator:
    type Item
    fn next() -> Option<Self.Item>
    fn collect<C: FromIterator<Self.Item>>(self) -> C:
        return C.from_iter(self)

trait FromIterator<T>:
    fn from_iter<I: Iterator<Item=T>>(iter: I) -> Self

struct FixedVec<T, const N: u64>:
    data: [T; N]
    len: u64

impl FixedVec<T, const N: u64>:
    static fn new() -> FixedVec<T, N>:
        return FixedVec { data: [T.default(); N], len: 0 }

    me push(self, value: T) -> bool:
        if self.len >= N:
            return false
        self.data[self.len] = value
        self.len = self.len + 1
        return true

struct FixedVecIter<T, const N: u64>:
    vec: FixedVec<T, N>
    index: u64

impl Iterator for FixedVecIter<T, const N: u64>:
    type Item = T
    me next() -> Option<Self.Item>:
        if self.index < self.vec.len:
            val item = self.vec.data[self.index]
            self.index = self.index + 1
            return Some(item)
        return None

impl FromIterator<T> for FixedVec<T, const N: u64>:
    fn from_iter<I: Iterator<Item=T>>(iter: I) -> Self:
        var result = FixedVec.new()
        loop:
            match iter.next():
                case Some(item):
                    if not result.push(item):
                        break
                case None:
                    break
        return result

struct RangeStep:
    cur: i64
    end: i64

impl Iterator for RangeStep:
    type Item = i64
    me next() -> Option<Self.Item>:
        if self.cur < self.end:
            val v = self.cur
            self.cur = self.cur + 1
            return Some(v)
        return None

fn probe() -> i64:
    val explicit_fv = RangeStep(cur: 0, end: 5).collect<FixedVec<i64, 4>>()
    val inferred_fv: FixedVec<i64, 3> = RangeStep(cur: 1, end: 3).collect()
    return explicit_fv.len + inferred_fv.len
"#,
    )
    .expect("compile_to_mir should specialize Iterator.collect and FixedVec<T, N>");

    let spec_names: Vec<&str> = mir
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .filter(|name| name.contains("$__spec_"))
        .collect();
    assert!(
        !spec_names.is_empty(),
        "expected specialized $__spec_ functions in MIR, got: {:?}",
        mir.functions.iter().map(|f| &f.name).collect::<Vec<_>>()
    );
    assert!(
        spec_names.iter().any(|n| n.contains("collect$__spec_")),
        "expected collect specialization in {spec_names:?}"
    );
    assert!(
        spec_names.iter().any(|n| n.contains("from_iter$__spec_")),
        "expected from_iter specialization in {spec_names:?}"
    );

    let probe = mir_fn(&mir, "probe");
    let calls: Vec<String> = probe
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|inst| match inst {
            MirInst::Call { target, .. } => Some(target.name().to_string()),
            MirInst::MethodCallStatic { func_name, .. } => Some(func_name.clone()),
            _ => None,
        })
        .collect();
    let collect_calls: Vec<&String> = calls.iter().filter(|n| n.contains("collect$__spec_")).collect();
    assert!(
        collect_calls.len() == 2 && collect_calls[0] != collect_calls[1],
        "probe should call two distinct specialized collect instances (explicit & inferred): {calls:?}"
    );
    let new_specs: Vec<_> = mir
        .functions
        .iter()
        .filter(|f| f.name.contains("FixedVec.new$__spec_"))
        .collect();
    assert!(
        new_specs.len() >= 2,
        "expected distinct FixedVec.new specializations for N=4 and N=3: {spec_names:?}"
    );
}

/// Seed-5f (#4950): Primitive and fixed-array `.default()` lower to typed
/// constants / zero-filled array initialization without unresolved calls.
#[test]
fn primitive_and_fixed_array_default_lower_in_mir() {
    let mir = compile_to_mir(
        r#"fn probe() -> i64:
    val a = i64.default()
    val b = [i64; 4].default()
    if bool.default():
        return a + 1
    return a + b[0] + b[3]
"#,
    )
    .expect("compile_to_mir should lower i64.default(), bool.default(), [i64; 4].default()");

    let probe = mir_fn(&mir, "probe");
    assert!(
        !has_call(probe, "default") && !has_call(probe, "i64.default"),
        "primitive .default() should lower without dynamic dispatch"
    );
}

#[test]
fn unannotated_to_u64_result_ok_and_option_some_box_payload() {
    let mir = compile_to_mir(
        r#"fn get_u32(x: u32) -> u32:
    x

fn make_res(x: u32) -> Result<u64, text>:
    val n = get_u32(x).to_u64()
    Ok(n)

fn make_opt(x: u32) -> Option<u64>:
    val n = get_u32(x).to_u64()
    Some(n)

fn consume(x: u32) -> Result<u64, text>:
    val packet_length = make_res(x)?
    Ok(packet_length)
"#,
    )
    .expect("compile_to_mir should lower unannotated to_u64() Result<u64, text> and Option<u64>");

    let make_res = mir_fn(&mir, "make_res");
    let make_opt = mir_fn(&mir, "make_opt");
    let consume = mir_fn(&mir, "consume");

    let has_u64_box_or_int_box = |f: &MirFunction| {
        f.blocks.iter().flat_map(|b| &b.instructions).any(|inst| match inst {
            MirInst::Call { target, .. } => target.name() == "rt_value_u64",
            MirInst::BoxInt { .. } => true,
            _ => false,
        })
    };
    let has_result_ok = |f: &MirFunction| {
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .any(|inst| matches!(inst, MirInst::ResultOk { .. }))
    };
    let has_option_some = |f: &MirFunction| {
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .any(|inst| matches!(inst, MirInst::OptionSome { .. }))
    };

    assert!(
        has_call(make_res, "rt_value_u64"),
        "unannotated val n = x.to_u64(); Ok(n) must box via rt_value_u64, blocks: {:?}",
        make_res.blocks
    );
    assert!(has_result_ok(make_res), "make_res must emit MirInst::ResultOk");
    assert!(
        has_call(make_opt, "rt_value_u64"),
        "unannotated val n = x.to_u64(); Some(n) must box via rt_value_u64, blocks: {:?}",
        make_opt.blocks
    );
    assert!(has_option_some(make_opt), "make_opt must emit MirInst::OptionSome");
    assert!(
        has_call(consume, "rt_value_as_u64") && has_u64_box_or_int_box(consume),
        "consume ? + Ok(packet_length) must unbox u64 and re-box, blocks: {:?}",
        consume.blocks
    );
}

#[test]
fn value_struct_exists_check_emits_zero_aggregate_copy() {
    let source = r#"
struct Sub:
    a: i64
    b: i64
    c: i64

struct Big:
    s: text
    n: i64
    sub: Sub
    opt: Sub?

fn check_param_eq_none(x: Big) -> bool:
    x.? == None

fn check_param_ne_none(x: Big) -> bool:
    x.? != None

fn check_param_cond(x: Big) -> bool:
    if x.?:
        true
    else:
        false

fn check_field_eq_none(x: Big) -> bool:
    x.sub.? == None

fn check_index_eq_none(xs: [Big], i: i64) -> bool:
    xs[i].? == None

fn check_index_ne_none(xs: [Big], i: i64) -> bool:
    xs[i].? != None

fn check_opt_param_eq_none(x: Big?) -> bool:
    x.? == None
"#;
    let mir = compile_to_mir(source).expect("value-struct exists-check source must lower");
    for name in [
        "check_param_eq_none",
        "check_param_ne_none",
        "check_param_cond",
        "check_field_eq_none",
        "check_index_eq_none",
        "check_index_ne_none",
        "check_opt_param_eq_none",
    ] {
        let f = mir_fn(&mir, name);
        let copies = f
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, MirInst::AggregateCopy { .. }))
            .count();
        assert_eq!(
            copies, 0,
            "{name} must emit 0 AggregateCopy instructions, got {copies}; blocks: {:?}",
            f.blocks
        );
        assert!(
            has_call(f, "rt_is_present"),
            "{name} must probe presence via rt_is_present; blocks: {:?}",
            f.blocks
        );
    }
}

#[test]
fn unused_generic_trait_default_from_iter_omits_unresolved_array_from_iter_in_mir() {
    let mir = compile_to_mir(
        r#"trait IterLike:
    type Item
    me next() -> Option<Self.Item>
    fn collect<C: FromIterLike<Self.Item>>(self) -> C:
        return C.from_iter(self)

trait FromIterLike<T>:
    fn from_iter<I: IterLike<Item=T>>(iter: I) -> Self

struct One:
    n: i64

impl IterLike for One:
    type Item = i64
    me next() -> Option<Self.Item>:
        return None

fn main():
    val x = One(n: 1)
    val _ = x.next()
"#,
    )
    .expect("compile_to_mir should omit unspecialized One.collect template");

    assert!(
        !mir.functions.iter().any(|f| has_call(f, "array.from_iter")),
        "unspecialized generic trait default must not emit array.from_iter call: {:?}",
        mir.functions.iter().map(|f| &f.name).collect::<Vec<_>>()
    );
    assert!(
        !mir.vtable_impls
            .iter()
            .any(|(_, _, _, slots, _)| slots.iter().flatten().any(|s| s == "One.collect")),
        "unspecialized generic trait default must not populate vtable slot: {:?}",
        mir.vtable_impls
    );
}

#[test]
fn extern_fn_bound_to_local_has_function_type_and_lowers_indirect_call() {
    let mir = compile_to_mir(
        r#"extern fn rt_file_exists(path: text) -> bool

fn probe(p: text) -> bool:
    val f = rt_file_exists
    return f(p)
"#,
    )
    .expect("val f = rt_file_exists; f(p) must lower cleanly through HIR and MIR");

    let probe = mir_fn(&mir, "probe");
    let loaded_ty = probe
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .find_map(|inst| match inst {
            MirInst::GlobalLoad { global_name, ty, .. } if global_name == "rt_file_exists" => Some(*ty),
            _ => None,
        })
        .expect("probe must emit GlobalLoad for rt_file_exists");
    assert!(
        matches!(
            mir.type_registry.get(loaded_ty),
            Some(crate::hir::HirType::Function { params, ret })
                if params.as_slice() == [crate::hir::TypeId::STRING] && *ret == crate::hir::TypeId::BOOL
        ),
        "expected fn(text) -> bool for rt_file_exists GlobalLoad, got {:?}",
        mir.type_registry.get(loaded_ty)
    );
    assert!(
        probe
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .any(|inst| matches!(inst, MirInst::IndirectCall { .. })),
        "probe must emit IndirectCall for f(p)"
    );
}
