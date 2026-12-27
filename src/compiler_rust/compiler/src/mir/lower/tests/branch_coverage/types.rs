//! Type coverage tests for MIR lowering
//!
//! Tests for tuple, array, union, unit types, index dispatch/unboxing, and type boxing.

use super::super::common::*;
use super::helpers::*;
use crate::hir::{self, BinOp};
use crate::mir::lower::MirLowerer;
use crate::mir::function::MirFunction;
use crate::mir::{CallTarget, MirInst, Terminator};
use simple_parser::Parser;

// =============================================================================
// Tuple element boxing (lowering_expr.rs lines 585-598)
// =============================================================================

#[test]
fn tuple_with_mixed_types() {
    let mir = compile_to_mir("fn test():\n    val t = (3.14, 42)\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BoxFloat { .. })));
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BoxInt { .. })));
    assert!(has_inst(&mir, |i| matches!(i, MirInst::TupleLit { .. })));
}

// =============================================================================
// Array element boxing (lowering_expr.rs lines 640-653)
// =============================================================================

#[test]
fn array_float_element_boxing() {
    // `[f32]`: a `[f64]` literal bound to a `[f64]` slot is packed, not boxed.
    let mir = compile_to_mir("fn test():\n    val arr = [1.5f32, 2.5f32]\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BoxFloat { .. })));
}

#[test]
fn array_int_element_boxing() {
    let mir = compile_to_mir("fn test():\n    val arr = [10, 20]\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BoxInt { .. })));
}

#[test]
fn array_empty() {
    let mir = compile_to_mir("fn test():\n    val arr = []\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::ArrayLit { .. })));
}

#[test]
fn bootstrap_parity_array_destructuring_recursively_assigns_nested_lvalues() {
    let source = include_str!("../../../../../../../../test/fixtures/compiler/array_destructuring_assignment.spl");
    let mir = compile_to_mir(source).expect("array-pattern assignments must lower to MIR");

    for (function_name, expected_gets) in [("single", 1), ("pair", 2), ("nested", 6)] {
        let function = mir
            .functions
            .iter()
            .find(|function| function.name == function_name)
            .expect(function_name);
        let count_call = |name: &str| {
            function
                .blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .filter(|inst| matches!(inst, MirInst::Call { target, .. } if target == &CallTarget::from_name(name)))
                .count()
        };
        assert_eq!(count_call("rt_array_get"), expected_gets);
        assert_eq!(
            count_call("rt_array_copy") + count_call("rt_array_new") + count_call("rt_array_with_capacity"),
            0,
            "{function_name} destructuring must not allocate or copy an aggregate"
        );
    }
}

#[test]
fn bootstrap_parity_array_destructuring_rejects_excessive_nesting() {
    use crate::mir::instructions::VReg;
    use crate::mir::lower::lowering_stmt::MAX_ARRAY_DESTRUCTURING_DEPTH;

    let mut lowerer = MirLowerer::new();
    let err = lowerer
        .lower_array_destructuring_assign(&[], VReg(0), MAX_ARRAY_DESTRUCTURING_DEPTH + 1)
        .unwrap_err();
    assert!(format!("{err:?}").contains("array destructuring nesting exceeds"));
}

// =============================================================================
// Tuple index vs array index dispatch (lowering_expr.rs line 870)
// =============================================================================

#[test]
fn tuple_index_dispatch() {
    let mir = compile_to_mir("fn test() -> i64:\n    val t = (10, 32)\n    return t[0] + t[1]\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_tuple_get"))
    }));
}

#[test]
fn labeled_tuple_field_access_dispatches_to_tuple_get() {
    let mir =
        compile_to_mir("fn test() -> i64:\n    val t = (left: 10, right: 32)\n    return t.left + t.right\n").unwrap();
    let tuple_gets = count_inst(
        &mir,
        |i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_tuple_get")),
    );
    assert_eq!(tuple_gets, 2);
}

#[test]
fn labeled_tuple_numeric_access_dispatches_to_tuple_get() {
    let mir = compile_to_mir("fn test() -> i64:\n    val t = (left: 10, right: 32)\n    return t[0] + t[1]\n").unwrap();
    let tuple_gets = count_inst(
        &mir,
        |i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_tuple_get")),
    );
    assert_eq!(tuple_gets, 2);
}

#[test]
fn i64_word_lane_off_emits_no_word_lane_symbols() {
    // Freestanding/WASM runtimes do not define rt_typed_words_i64_*.
    let mut parser = simple_parser::Parser::new("fn test():\n    var arr = [10, 20]\n    arr[0] = 5\n    val x = arr[1]\n");
    let ast = parser.parse().expect("parse failed");
    let hir_module = crate::hir::lower(&ast).expect("hir lower failed");
    let off = crate::mir::lower_to_mir_with_word_lane(&hir_module, false).unwrap();
    let on = crate::mir::lower_to_mir_with_word_lane(&hir_module, true).unwrap();
    let word_lane = |i: &MirInst| {
        matches!(i, MirInst::Call { target, .. }
            if target == &CallTarget::from_name("rt_typed_words_i64_at") || target == &CallTarget::from_name("rt_typed_words_i64_set"))
    };
    assert!(has_inst(&on, word_lane), "default lowering uses the lane");
    assert!(!has_inst(&off, word_lane), "word lane disabled must not reference it");
}

#[test]
fn array_index_dispatch() {
    // `[i64]` reads go through the layout-aware signed accessor and `[f64]`
    // reads through the packed-f64 accessor; neither uses rt_index_get.
    let mir = compile_to_mir("fn test():\n    val arr = [10, 20]\n    val x = arr[0]\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_i64_at"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_index_get"))
    }));
    let mir = compile_to_mir("fn test():\n    val arr: [f64] = [10.0, 20.0]\n    val x = arr[0]\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_f64_at"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_index_get"))
    }));
}

#[test]
fn u8_array_index_uses_byte_fast_path() {
    let mir = compile_to_mir("fn test() -> u8:\n    val arr: [u8] = [10, 20]\n    return arr[0]\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_bytes_u8_at"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_index_get"))
    }));
}

#[test]
fn u32_array_index_uses_word_fast_path() {
    let mir = compile_to_mir("fn test() -> u32:\n    val arr: [u32] = [10, 20]\n    return arr[1]\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_u32_at"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_index_get"))
    }));
}

#[test]
fn u32_array_parameter_index_decodes_runtime_words() {
    let mir = compile_to_mir("fn test(arr: [u32]) -> u32:\n    return arr[1]\n").unwrap();
    let instructions: Vec<_> = mir
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instructions)
        .collect();
    let (raw_result, receiver) = instructions
        .iter()
        .find_map(|inst| match inst {
            MirInst::Call {
                dest: Some(dest),
                target,
                args,
            } if target == &CallTarget::from_name("rt_typed_words_u32_at") => {
                args.first().map(|receiver| (*dest, *receiver))
            }
            _ => None,
        })
        .expect("typed u32 read must receive the array parameter");
    let receiver_addr = instructions
        .iter()
        .find_map(|inst| match inst {
            MirInst::Load { dest, addr, .. } if *dest == receiver => Some(*addr),
            _ => None,
        })
        .expect("typed u32 receiver must load from a local");
    assert!(instructions
        .iter()
        .any(|inst| matches!(inst, MirInst::LocalAddr { dest, local_index: 0 } if *dest == receiver_addr)));
    let narrowed = instructions
        .iter()
        .find_map(|inst| match inst {
            MirInst::UnitNarrow {
                dest,
                value,
                from_bits: 64,
                to_bits: 32,
                signed: false,
                ..
            } if *value == raw_result => Some(*dest),
            _ => None,
        })
        .expect("typed u32 result must narrow to unsigned 32-bit");
    assert!(mir
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .any(|block| matches!(block.terminator, Terminator::Return(Some(value)) if value == narrowed)));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. }
            if target == &CallTarget::from_name("rt_array_get")
                || target == &CallTarget::from_name("rt_index_get"))
    }));
}

#[test]
fn dynamic_u32_array_repeat_boxes_value() {
    let mir =
        compile_to_mir("fn test(count: i64) -> u32:\n    val arr: [u32] = [0xffffffffu32; count]\n    return arr[0]\n")
            .unwrap();
    let boxed = mir
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instructions)
        .find_map(|inst| match inst {
            MirInst::BoxInt { dest, .. } => Some(*dest),
            _ => None,
        })
        .expect("dynamic u32 repeat must box its value");
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, args, .. }
            if target == &CallTarget::from_name("rt_array_repeat") && args.first() == Some(&boxed))
    }));
}

#[test]
fn u64_array_index_uses_word_fast_path() {
    let mir = compile_to_mir(
        "fn test() -> u64:\n    var arr: [u64] = []\n    var first: u64 = 10\n    var second: u64 = 20\n    arr.push(first)\n    arr.push(second)\n    return arr[1]\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_u64_at"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_index_get"))
    }));
}

#[test]
fn dead_capacity_array_push_is_elided_but_value_is_lowered() {
    let mir = compile_to_mir(
        "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn value() -> u64:\n    return 7u64\n\nfn test():\n    val length: u64 = 4u64\n    var index: u64 = 0u64\n    while index < length:\n        var arr: [u64] = rt_array_new_with_cap(length)\n        arr.push(value())\n        index = index + 1u64\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("value"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_new_with_cap"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_u64_push"))
    }));
}

#[test]
fn u64_capacity_array_call_lowers_to_packed_constructor() {
    let mir = compile_to_mir(
        "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test() -> [u64]:\n    return rt_array_new_with_cap(4u64)\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_new_with_cap_u64"))
    }));
}

// =============================================================================
// Index result unboxing (lowering_expr.rs lines 938, 945)
// =============================================================================

#[test]
fn index_int_unboxing() {
    // `[i64]` reads need no unbox (the signed lane returns the raw word); a
    // narrower integer element still decodes the tagged slot.
    let mir = compile_to_mir("fn test() -> i32:\n    val arr: [i32] = [10, 20, 42]\n    return arr[2]\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::UnboxInt { .. })));
}

/// `fn f(v: any) -> bool: v` must decode the tagged value: a boxed FALSE is a
/// non-zero word and read as true under the JIT when returned raw
/// (llm_caret claude_cli `_json_bool` printed `ERROR: <reply>`).
#[test]
fn any_to_bool_return_and_local_unboxing() {
    let is_truthy_call =
        |i: &MirInst| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_value_truthy"));
    let ret = compile_to_mir("fn test(v: any) -> bool:\n    v\n").unwrap();
    assert!(has_inst(&ret, is_truthy_call));
    let local = compile_to_mir("fn test(v: any) -> bool:\n    val b: bool = v\n    b\n").unwrap();
    assert!(has_inst(&local, is_truthy_call));
    // The exact `_json_bool` shape: tagged else-branch into a bool if-merge slot.
    let merged = compile_to_mir("fn test(v: any?) -> bool:\n    if v == nil: false else: v\n").unwrap();
    assert!(has_inst(&merged, is_truthy_call));
}

/// Branch / `and` / `or` / `not` / `while` on an `ANY` value must decode it:
/// a tagged FALSE or NIL is a non-zero word, so `if pair.second:` on a
/// generic `Pair<_, bool>` was always taken under the JIT (h1_client's
/// `read.second or closed.is_err()` failed every https fetch).
#[test]
fn any_condition_decodes_truthiness() {
    let is_truthy_call =
        |i: &MirInst| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_value_truthy"));
    for src in [
        "fn test(v: any) -> i64:\n    if v:\n        return 1\n    0\n",
        "fn test(v: any) -> i64:\n    var n = 0\n    while v and n < 3:\n        n = n + 1\n    n\n",
        "fn test(v: any) -> i64:\n    if false or v:\n        return 1\n    0\n",
        "fn test(v: any) -> i64:\n    if not v:\n        return 1\n    0\n",
        "fn test(v: any) -> i64:\n    if v: 1 else: 0\n",
    ] {
        let mir = compile_to_mir(src).unwrap();
        assert!(has_inst(&mir, is_truthy_call), "missing rt_value_truthy for:\n{src}");
    }
    // A typed bool condition stays a raw word test.
    let typed = compile_to_mir("fn test(v: bool) -> i64:\n    if v and not v:\n        return 1\n    0\n").unwrap();
    assert!(!has_inst(&typed, is_truthy_call));
}

/// Pushing an `ANY` element into a `[u8]` must route through generic
/// `rt_array_push` (never raw `rt_typed_bytes_u8_push`), so tagged integers
/// (including boxed `u64`) decode to their low byte and non-integers trap
/// instead of writing garbage address/tag bytes.
/// Bug: seed_u8_list_takes_non_integer_without_stopping_2026-12-25
#[test]
fn any_push_into_u8_array_is_decoded() {
    let mir = compile_to_mir(
        "fn test(xs: [Any]) -> [u8]:\n    var out: [u8] = []\n    out.push(xs[0])\n    out\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_push"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_bytes_u8_push"))
    }));
    // Typed integer pushes still take the raw byte fast path.
    let typed = compile_to_mir(
        "fn test(b: u8) -> [u8]:\n    var out: [u8] = []\n    out.push(b)\n    out\n",
    )
    .unwrap();
    assert!(has_inst(&typed, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_bytes_u8_push"))
    }));
}

/// `text * int` and `int * text` are repetition, not a native multiply on the
/// string pointer (JIT `"x" * 4000` had len -1).
#[test]
fn text_times_int_lowers_to_string_repeat() {
    let is_repeat =
        |i: &MirInst| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_string_repeat"));
    for src in [
        "fn test(n: i64) -> text:\n    \"x\" * n\n",
        "fn test(n: i64) -> text:\n    n * \"ab\"\n",
        "fn test(n: i32) -> text:\n    \"-\" * n\n",
    ] {
        let mir = compile_to_mir(src).unwrap();
        assert!(has_inst(&mir, is_repeat), "missing rt_string_repeat for:\n{src}");
    }
    let num = compile_to_mir("fn test(a: i64, b: i64) -> i64:\n    a * b\n").unwrap();
    assert!(!has_inst(&num, is_repeat));
}

#[test]
fn index_float_unboxing() {
    // `[f32]`: a `[f64]` read is a raw double from the packed lane.
    let mir = compile_to_mir("fn test() -> f32:\n    val arr = [1.5f32, 2.5f32]\n    return arr[0]\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::UnboxFloat { .. })));
}

// =============================================================================
// Unit types (lowering_types.rs lines 19-48)
// =============================================================================

#[test]
fn unit_type_basic() {
    // Standalone unit: `unit Name: BaseType as suffix`
    let result = compile_to_mir("unit UserId: i64 as uid\n\nfn test() -> i64:\n    return 42\n");
    if let Ok(mir) = result {
        assert!(!mir.functions.is_empty());
    }
}

#[test]
fn unit_type_with_repr_and_constraint() {
    // Register UnitType with range constraints in HIR module type registry,
    // then lower to MIR to exercise lowering_types.rs paths
    let source = "fn test() -> i64:\n    return 42\n";
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse");
    let mut hir_module = hir::lower(&ast).expect("hir lower");

    // Register our unit type in the module's type registry
    hir_module.types.register(hir::HirType::UnitType {
        name: "Percent".to_string(),
        repr: hir::TypeId::I64,
        bits: 64,
        signedness: hir::Signedness::Signed,
        is_float: false,
        constraints: hir::HirUnitConstraints {
            range: Some((0, 100)),
            overflow: hir::HirOverflowBehavior::Checked,
        },
    });

    let mir = crate::mir::lower::lower_to_mir(&hir_module).unwrap();
    assert!(!mir.functions.is_empty());
}

#[test]
fn unit_bound_check_emit_direct() {
    // Directly test emit_unit_bound_check by constructing MirLowerer with a UnitType registry
    use crate::mir::instructions::BlockId;

    let mut registry = hir::TypeRegistry::new();
    let unit_ty = registry.register(hir::HirType::UnitType {
        name: "Score".to_string(),
        repr: hir::TypeId::I64,
        bits: 64,
        signedness: hir::Signedness::Signed,
        is_float: false,
        constraints: hir::HirUnitConstraints {
            range: Some((0, 100)),
            overflow: hir::HirOverflowBehavior::Saturate,
        },
    });

    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);

    // Begin a function so we have a valid state
    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block(); // block 0
    lowerer.begin_function(func, "test", false).unwrap();

    // Get a VReg to use as the value
    let vreg = lowerer.with_func(|func, _| func.new_vreg()).unwrap();

    // Call emit_unit_bound_check — this should emit UnitBoundCheck instruction
    lowerer.emit_unit_bound_check(unit_ty, vreg).unwrap();

    // Verify UnitBoundCheck was emitted
    let func_result = lowerer.end_function().unwrap();
    let has_bound_check = func_result.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|i| matches!(i, MirInst::UnitBoundCheck { .. }))
    });
    assert!(has_bound_check, "expected UnitBoundCheck instruction");
}

#[test]
fn unit_bound_check_no_range() {
    // UnitType without range constraints should NOT emit UnitBoundCheck

    let mut registry = hir::TypeRegistry::new();
    let unit_ty = registry.register(hir::HirType::UnitType {
        name: "Tag".to_string(),
        repr: hir::TypeId::I64,
        bits: 64,
        signedness: hir::Signedness::Signed,
        is_float: false,
        constraints: hir::HirUnitConstraints {
            range: None,
            overflow: hir::HirOverflowBehavior::Default,
        },
    });

    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);
    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "test", false).unwrap();

    let vreg = lowerer.with_func(|func, _| func.new_vreg()).unwrap();
    lowerer.emit_unit_bound_check(unit_ty, vreg).unwrap();

    let func_result = lowerer.end_function().unwrap();
    let has_bound_check = func_result.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|i| matches!(i, MirInst::UnitBoundCheck { .. }))
    });
    assert!(!has_bound_check, "should NOT emit UnitBoundCheck when no range");
}

#[test]
fn union_wrap_emit_direct() {
    // Directly test emit_union_wrap_if_needed

    let mut registry = hir::TypeRegistry::new();
    let i64_ty = hir::TypeId::I64;
    let str_ty = hir::TypeId::STRING;
    let union_ty = registry.register(hir::HirType::Union {
        variants: vec![i64_ty, str_ty],
    });

    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);
    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "test", false).unwrap();

    let vreg = lowerer.with_func(|func, _| func.new_vreg()).unwrap();

    // Wrap i64 into union (should produce UnionWrap)
    let wrapped = lowerer.emit_union_wrap_if_needed(union_ty, i64_ty, vreg).unwrap();
    assert_ne!(wrapped, vreg, "expected new VReg from UnionWrap");

    let func_result = lowerer.end_function().unwrap();
    let has_union_wrap = func_result
        .blocks
        .iter()
        .any(|b| b.instructions.iter().any(|i| matches!(i, MirInst::UnionWrap { .. })));
    assert!(has_union_wrap, "expected UnionWrap instruction");
}

#[test]
fn union_wrap_not_needed() {
    // When value type is not in union variants, no wrap needed

    let mut registry = hir::TypeRegistry::new();
    let union_ty = registry.register(hir::HirType::Union {
        variants: vec![hir::TypeId::I64, hir::TypeId::STRING],
    });

    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);
    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "test", false).unwrap();

    let vreg = lowerer.with_func(|func, _| func.new_vreg()).unwrap();

    // Try wrapping f64 (not in union) — should return same vreg
    let result = lowerer
        .emit_union_wrap_if_needed(union_ty, hir::TypeId::F64, vreg)
        .unwrap();
    assert_eq!(result, vreg, "non-variant type should return same vreg");

    lowerer.end_function().unwrap();
}

#[test]
fn union_wrap_non_union_type() {
    // When target type is not a Union at all, no wrap needed

    let registry = hir::TypeRegistry::new();
    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);
    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "test", false).unwrap();

    let vreg = lowerer.with_func(|func, _| func.new_vreg()).unwrap();

    // Target is i64 (not a union) — should return same vreg
    let result = lowerer
        .emit_union_wrap_if_needed(hir::TypeId::I64, hir::TypeId::I64, vreg)
        .unwrap();
    assert_eq!(result, vreg);

    lowerer.end_function().unwrap();
}

// --- lowering_types.rs ? branches ---

#[test]
fn union_wrap_idle_lowerer() {
    // with_func fails in Idle state -> covers ? on line 33
    let mut lowerer = MirLowerer::new();
    let mut registry = hir::TypeRegistry::new();
    let union_ty = registry.register(hir::HirType::Union {
        variants: vec![hir::TypeId::I64, hir::TypeId::STRING],
    });
    lowerer.type_registry = Some(&registry);
    let result = lowerer.emit_union_wrap_if_needed(union_ty, hir::TypeId::I64, crate::mir::instructions::VReg(0));
    assert!(result.is_err());
}

#[test]
fn unit_bound_check_idle_lowerer() {
    // with_func fails in Idle state -> covers ? on line 59
    let mut lowerer = MirLowerer::new();
    let mut registry = hir::TypeRegistry::new();
    let unit_ty = registry.register(hir::HirType::UnitType {
        name: "Pct".to_string(),
        repr: hir::TypeId::I64,
        bits: 64,
        signedness: hir::Signedness::Signed,
        is_float: false,
        constraints: hir::HirUnitConstraints {
            range: Some((0, 100)),
            overflow: hir::HirOverflowBehavior::Checked,
        },
    });
    lowerer.type_registry = Some(&registry);
    let result = lowerer.emit_unit_bound_check(unit_ty, crate::mir::instructions::VReg(0));
    assert!(result.is_err());
}

// --- lowering_types.rs: registry=None and type-not-found branches ---

#[test]
fn union_wrap_no_registry() {
    let mut lowerer = gpu_lowerer_setup();
    // type_registry is None -> returns value unchanged
    let result =
        lowerer.emit_union_wrap_if_needed(hir::TypeId::I64, hir::TypeId::I64, crate::mir::instructions::VReg(0));
    assert!(result.is_ok());
    assert_eq!(result.unwrap(), crate::mir::instructions::VReg(0));
    lowerer.end_function().unwrap();
}

#[test]
fn unit_bound_check_no_registry() {
    let mut lowerer = gpu_lowerer_setup();
    // type_registry is None -> no-op
    let result = lowerer.emit_unit_bound_check(hir::TypeId::I64, crate::mir::instructions::VReg(0));
    assert!(result.is_ok());
    lowerer.end_function().unwrap();
}

#[test]
fn unit_bound_check_type_not_found() {
    let mut lowerer = gpu_lowerer_setup();
    let registry = hir::TypeRegistry::new();
    let registry_ref: &'static hir::TypeRegistry = Box::leak(Box::new(registry));
    lowerer.type_registry = Some(registry_ref);
    // TypeId(999) doesn't exist in registry
    let result = lowerer.emit_unit_bound_check(hir::TypeId(999), crate::mir::instructions::VReg(0));
    assert!(result.is_ok());
    lowerer.end_function().unwrap();
}

#[test]
fn union_wrap_type_not_found() {
    let mut lowerer = gpu_lowerer_setup();
    let registry = hir::TypeRegistry::new();
    let registry_ref: &'static hir::TypeRegistry = Box::leak(Box::new(registry));
    lowerer.type_registry = Some(registry_ref);
    let result =
        lowerer.emit_union_wrap_if_needed(hir::TypeId(999), hir::TypeId::I64, crate::mir::instructions::VReg(0));
    assert!(result.is_ok());
    assert_eq!(result.unwrap(), crate::mir::instructions::VReg(0));
    lowerer.end_function().unwrap();
}

// =============================================================================
// Undeclared enum variant in a Global ident must NOT be fabricated
// (sibling of the `E.no_such()` call-path guard in lowering_expr_call.rs).
// =============================================================================

#[test]
fn global_undeclared_enum_variant_is_rejected() {
    let mut registry = hir::TypeRegistry::new();
    registry.register_named(
        "Color".to_string(),
        hir::HirType::Enum {
            name: "Color".to_string(),
            variants: vec![("Red".to_string(), None), ("Green".to_string(), None)],
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: Default::default(),
        },
    );

    for name in ["Color::Nope", "Color.Nope"] {
        let mut lowerer = MirLowerer::new();
        lowerer.type_registry = Some(&registry);
        let mut func = MirFunction::new(
            "t".to_string(),
            hir::TypeId::I64,
            simple_parser::ast::Visibility::Private,
        );
        func.new_block();
        lowerer.begin_function(func, "t", false).unwrap();
        let expr = hir::HirExpr {
            kind: hir::HirExprKind::Global(name.to_string()),
            ty: hir::TypeId::I64,
        };
        let result = lowerer.lower_expr(&expr);
        assert!(
            result.is_err(),
            "{name}: undeclared variant of a known enum must not lower to an EnumUnit"
        );
    }
}

#[test]
fn global_declared_enum_variant_still_lowers() {
    let mut registry = hir::TypeRegistry::new();
    registry.register_named(
        "Color".to_string(),
        hir::HirType::Enum {
            name: "Color".to_string(),
            variants: vec![("Red".to_string(), None)],
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: Default::default(),
        },
    );

    // Declared variant, plus an entirely unresolved head: both stay permissive so
    // cross-module registry metadata loss cannot fail an otherwise-valid build.
    for name in ["Color::Red", "Effect::Compute"] {
        let mut lowerer = MirLowerer::new();
        lowerer.type_registry = Some(&registry);
        let mut func = MirFunction::new(
            "t".to_string(),
            hir::TypeId::I64,
            simple_parser::ast::Visibility::Private,
        );
        func.new_block();
        lowerer.begin_function(func, "t", false).unwrap();
        let expr = hir::HirExpr {
            kind: hir::HirExprKind::Global(name.to_string()),
            ty: hir::TypeId::I64,
        };
        assert!(lowerer.lower_expr(&expr).is_ok(), "{name} must still lower");
        let done = lowerer.end_function().unwrap();
        assert!(
            done.blocks
                .iter()
                .any(|b| b.instructions.iter().any(|i| matches!(i, MirInst::EnumUnit { .. }))),
            "{name} must emit EnumUnit"
        );
    }
}

#[test]
fn global_enum_variant_uses_resolved_type_when_bare_names_collide() {
    let mut registry = hir::TypeRegistry::new();
    let scoped_http_method = registry.register_named(
        "HttpMethod".to_string(),
        hir::HirType::Enum {
            name: "HttpMethod".to_string(),
            variants: vec![("Get".to_string(), None), ("Post".to_string(), None)],
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: Default::default(),
        },
    );
    let global_bare_name_winner = registry.register_named(
        "HttpMethod".to_string(),
        hir::HirType::Enum {
            name: "HttpMethod".to_string(),
            variants: vec![("GET".to_string(), None), ("POST".to_string(), None)],
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: Default::default(),
        },
    );
    assert_eq!(registry.lookup("HttpMethod"), Some(global_bare_name_winner));

    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);
    let mut func = MirFunction::new(
        "t".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "t", false).unwrap();

    let valid_scoped_variant = hir::HirExpr {
        kind: hir::HirExprKind::Global("HttpMethod::Get".to_string()),
        ty: scoped_http_method,
    };
    assert!(
        lowerer.lower_expr(&valid_scoped_variant).is_ok(),
        "the HIR-resolved enum must win over an unrelated last-wins bare-name entry"
    );

    let wrong_for_scoped_enum = hir::HirExpr {
        kind: hir::HirExprKind::Global("HttpMethod::GET".to_string()),
        ty: scoped_http_method,
    };
    let error = lowerer.lower_expr(&wrong_for_scoped_enum).unwrap_err().to_string();
    assert!(error.contains("unknown variant or method 'GET' on enum HttpMethod"));
    assert!(error.contains("declared variants: Get, Post"));
}
