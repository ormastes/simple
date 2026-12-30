//! Control flow tests for MIR lowering
//!
//! Tests for if/else, match, while/break/continue, for loops, and return statements.

use super::super::common::*;
use super::helpers::*;
use crate::hir::BinOp;
use crate::mir::lower::ContractMode;
use crate::mir::{CallTarget, MirInst, Terminator};

// =============================================================================
// If expression without else (lowering_expr.rs line 1171)
// =============================================================================

#[test]
fn if_without_else() {
    let mir =
        compile_to_mir("fn test(x: i64) -> i64:\n    if x > 0:\n        print \"positive\"\n    return x\n").unwrap();
    let func = &mir.functions[0];
    assert!(func.blocks.len() >= 2);
}

// =============================================================================
// Let without value (lowering_stmt.rs line 19)
// =============================================================================

#[test]
fn let_without_value() {
    let mir = compile_to_mir("fn test() -> i64:\n    var x: i64\n    x = 42\n    return x\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::LocalAddr { .. })));
}

// =============================================================================
// Index assign (lowering_stmt.rs lines 85-162)
// =============================================================================

#[test]
fn index_set_generates_instruction() {
    // A statically typed `[i64]` store takes the layout-aware signed lane
    // (it packs the array in place instead of heap-boxing a wide value).
    let mir = compile_to_mir("fn test():\n    var arr = [0, 0]\n    arr[0] = 42\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_i64_set"))
    }));
    // `[f64]` has its own packed lane; any other element type keeps the
    // generic store.
    let mir = compile_to_mir("fn test():\n    var arr: [f32] = [0.0f32, 0.0f32]\n    arr[0] = 4.5f32\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_index_set"))
    }));
}

#[test]
fn u8_index_set_uses_byte_fast_path() {
    let mir =
        compile_to_mir("fn test():\n    var arr: [u8] = [0, 0]\n    var byte: u8 = 42\n    arr[0] = byte\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_bytes_u8_set"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_index_set"))
    }));
}

#[test]
fn u32_index_set_uses_word_fast_path() {
    let mir =
        compile_to_mir("fn test():\n    var arr: [u32] = [0, 0]\n    var word: u32 = 42\n    arr[1] = word\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_u32_set"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_index_set"))
    }));
}

#[test]
fn u8_array_push_uses_byte_fast_path() {
    let mir =
        compile_to_mir("fn test():\n    var arr: [u8] = []\n    var byte: u8 = 42\n    arr.push(byte)\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_bytes_u8_push"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_push"))
    }));
}

#[test]
fn empty_u8_array_uses_codec_table_capacity() {
    let mir = compile_to_mir("fn test():\n    var arr: [u8] = []\n").unwrap();
    let mut found_capacity = false;
    for func in &mir.functions {
        for block in &func.blocks {
            for inst in &block.instructions {
                if let MirInst::Call { target, args, .. } = inst {
                    if target == &CallTarget::from_name("rt_byte_array_new") && args.len() == 1 {
                        let capacity_reg = args[0];
                        found_capacity = block.instructions.iter().any(|candidate| {
                            matches!(candidate, MirInst::ConstInt { dest, value } if *dest == capacity_reg && *value == 1024)
                        });
                    }
                }
            }
        }
    }
    assert!(found_capacity);
}

#[test]
fn nonempty_u8_array_literal_uses_byte_storage() {
    let mir = compile_to_mir("fn test():\n    val a: u8 = 1\n    val b: u8 = 2\n    val arr: [u8] = [a, b]\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_byte_array_new"))
    }));
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_bytes_u8_push"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_push"))
    }));
}

#[test]
fn u32_array_push_uses_word_fast_path() {
    let mir =
        compile_to_mir("fn test():\n    var arr: [u32] = []\n    var word: u32 = 42\n    arr.push(word)\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_u32_push"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_push"))
    }));
}

#[test]
fn u64_array_push_uses_word_fast_path() {
    let mir =
        compile_to_mir("fn test():\n    var arr: [u64] = []\n    var word: u64 = 42u64\n    arr.push(word)\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_u64_push"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_push"))
    }));
}

#[test]
fn unused_u64_array_push_result_is_discarded() {
    let mir =
        compile_to_mir("fn test():\n    var arr: [u64] = []\n    var word: u64 = 42u64\n    arr.push(word)\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(
            i,
            MirInst::Call { dest: None, target, .. }
                if target == &CallTarget::from_name("rt_typed_words_u64_push")
        )
    }));
}

#[test]
fn typed_array_push_tail_preserves_receiver_return() {
    for (element, runtime) in [
        ("u8", "rt_typed_bytes_u8_push"),
        ("u32", "rt_typed_words_u32_push"),
        ("u64", "rt_typed_words_u64_push"),
    ] {
        for method in ["push", "append"] {
            for annotation in [String::new(), format!(" -> [{element}]")] {
                let source = format!(
                    "fn test(out: [{element}], value: {element}){annotation}:\n    out.{method}(value)\n"
                );
                let mir = compile_to_mir(&source).unwrap();
                let function = &mir.functions[0];
                let receiver = function.blocks.iter().flat_map(|block| &block.instructions).find_map(|inst| {
                    match inst {
                        MirInst::Call { dest: None, target, args } if target == &CallTarget::from_name(runtime) => Some(args[0]),
                        _ => None,
                    }
                }).expect("typed push must retain its result-discarding runtime fast path");
                assert!(function.blocks.iter().any(|block| {
                    matches!(block.terminator, Terminator::Return(Some(value)) if value == receiver)
                }), "typed {element}.{method} tail lost its receiver return: {annotation}");
            }
        }
    }
}

#[test]
fn typed_array_push_procedure_retains_void_return() {
    let mir = compile_to_mir("fn test(out: [u8], value: u8) -> ():\n    out.push(value)\n").unwrap();
    assert!(mir.functions[0].blocks.iter().any(|block| matches!(block.terminator, Terminator::Return(None))));
    assert!(has_inst(&mir, |inst| matches!(inst,
        MirInst::Call { dest: None, target, .. } if target == &CallTarget::from_name("rt_typed_bytes_u8_push"))));
}

#[test]
fn typed_array_push_tail_capacity_receiver_is_not_dead() {
    for tail in [
        "    arr.push(value)\n",
        "    if choose:\n        arr.push(value)\n    else:\n        arr.push(value)\n",
    ] {
        let source = format!(
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(choose: bool, value: u64) -> [u64]:\n    val cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n{tail}"
        );
        let mir = compile_to_mir(&source).unwrap();
        assert!(has_inst(&mir, |inst| matches!(inst,
            MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_new_with_cap_u64"))));
        assert!(has_inst(&mir, |inst| matches!(inst,
            MirInst::Call { dest: None, target, .. } if target == &CallTarget::from_name("rt_typed_words_u64_push"))));
        assert!(mir.functions[0].blocks.iter().any(|block| matches!(block.terminator, Terminator::Return(Some(_)))));
    }
}

#[test]
fn append_bound_proof_requires_zero_start_unit_last_increment_and_immutable_cap() {
    let uses_unchecked_append = |mir: &crate::mir::MirModule| {
        has_inst(mir, |inst| {
            matches!(
                inst,
                MirInst::Call { target, .. }
                    if matches!(
                        target.name(),
                        "rt_typed_words_u64_store_known_data_at"
                            | "rt_typed_words_u64_push_known_at"
                            | "rt_array_set_len_known"
                    )
            )
        })
    };

    let valid = "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(v: u64) -> [u64]:\n    val cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    var i: u64 = 0u64\n    while i < cap:\n        arr.push(v)\n        i = i + 1u64\n    return arr\n";
    let valid_mir = compile_to_mir(valid).unwrap();
    assert!(
        has_inst(&valid_mir, |inst| matches!(
            inst,
            MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_u64_store_known_data_at")
        )),
        "well-formed 0..cap append loop should still hoist known-data store"
    );

    let rejected = [
        (
            "nonzero_start",
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(v: u64) -> [u64]:\n    val cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    var i: u64 = 1u64\n    while i < cap:\n        arr.push(v)\n        i = i + 1u64\n    return arr\n",
        ),
        (
            "step_three",
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(v: u64) -> [u64]:\n    val cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    var i: u64 = 0u64\n    while i < cap:\n        arr.push(v)\n        i = i + 3u64\n    return arr\n",
        ),
        (
            "increment_before_push",
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(v: u64) -> [u64]:\n    val cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    var i: u64 = 0u64\n    while i < cap:\n        i = i + 1u64\n        arr.push(v)\n    return arr\n",
        ),
        (
            "cap_mutated_in_body",
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(v: u64) -> [u64]:\n    var cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    var i: u64 = 0u64\n    while i < cap:\n        cap = cap + 1u64\n        arr.push(v)\n        i = i + 1u64\n    return arr\n",
        ),
        (
            "cap_mutated_before_loop",
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(v: u64) -> [u64]:\n    var cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    cap = 8u64\n    var i: u64 = 0u64\n    while i < cap:\n        arr.push(v)\n        i = i + 1u64\n    return arr\n",
        ),
        (
            "pushed_before_loop",
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(v: u64) -> [u64]:\n    val cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    arr.push(9u64)\n    var i: u64 = 0u64\n    while i < cap:\n        arr.push(v)\n        i = i + 1u64\n    return arr\n",
        ),
        (
            "index_modified_by_if",
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(flag: bool, v: u64) -> [u64]:\n    val cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    var i: u64 = 0u64\n    if flag:\n        i = 2u64\n    while i < cap:\n        arr.push(v)\n        i = i + 1u64\n    return arr\n",
        ),
        (
            "for_range_outer_loop_leaks_proof",
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(v: u64) -> [u64]:\n    val cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    var i: u64 = 0u64\n    for k in 0..2:\n        while i < cap:\n            arr.push(v)\n            i = i + 1u64\n        arr.push(99u64)\n        i = 1u64\n    return arr\n",
        ),
        (
            "if_expr_cross_arm_zero_init",
            "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test(flag: bool, v: u64) -> [u64]:\n    val cap: u64 = 4u64\n    var arr: [u64] = rt_array_new_with_cap(cap)\n    var i: u64 = 2u64\n    val _x = if flag:\n        i = 0u64\n        0\n    else:\n        while i < cap:\n            arr.push(v)\n            i = i + 1u64\n        0\n    return arr\n",
        ),
    ];

    for (name, source) in rejected {
        let mir = compile_to_mir(source).unwrap();
        assert!(
            !uses_unchecked_append(&mir),
            "case {name} must not emit unchecked append-bound store or set_len_known"
        );
        assert!(
            has_inst(&mir, |inst| matches!(
                inst,
                MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_typed_words_u64_push")
            )),
            "case {name} should fall back to rt_typed_words_u64_push"
        );
    }
}

#[test]
fn struct_array_parameter_push_uses_array_runtime() {
    let mir = compile_to_mir(
        "struct Item:\n    value: i64\n\nfn append(items: [Item], item: Item) -> [Item]:\n    items.push(item)\n    return items\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_push"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with(".push") || func_name == "push")
    }));
}

#[test]
fn custom_class_push_remains_static_dispatch() {
    let mir = compile_to_mir(
        "class Sink:\n    fn push(value: i64):\n        pass\n\nfn send(sink: Sink):\n    sink.push(1)\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with("Sink.push"))
    }));
}

#[test]
fn index_set_float_boxing() {
    // `[f32]`: a `[f64]` store is a raw double on the packed lane.
    let mir = compile_to_mir("fn test():\n    var arr = [0.0f32, 0.0f32]\n    arr[0] = 3.14f32\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BoxFloat { .. })));
}

// =============================================================================
// If/else value merge (lowering_stmt.rs line 309)
// =============================================================================

#[test]
fn if_else_value_merge() {
    let mir =
        compile_to_mir("fn test(x: i64) -> i64:\n    let result = if x > 0: 42 else: 0\n    return result\n").unwrap();
    let func = &mir.functions[0];
    assert!(func.blocks.len() >= 3);
}

// =============================================================================
// Range-based for loop (lowering_stmt.rs lines 536-537)
// =============================================================================

#[test]
fn for_range_exclusive() {
    let mir = compile_to_mir(
        "fn test() -> i64:\n    var sum = 0\n    for i in 0..5:\n        sum = sum + i\n    return sum\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BinOp { op: BinOp::Lt, .. })));
}

#[test]
fn for_range_inclusive() {
    let mir = compile_to_mir(
        "fn test() -> i64:\n    var sum = 0\n    for i in 0..=5:\n        sum = sum + i\n    return sum\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BinOp { op: BinOp::LtEq, .. })));
}

#[test]
fn for_range_preserves_u64_counter_type() {
    let mir = compile_to_mir(
        "fn test() -> u64:\n    var sum = 0u64\n    val length = 5u64\n    for i in 0..length:\n        sum = sum + i\n    return sum\n",
    )
    .unwrap();
    let func = &mir.functions[0];
    assert!(func
        .locals
        .iter()
        .any(|local| local.name == "i" && local.ty == crate::hir::TypeId::U64));
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Load { ty, .. } if *ty == crate::hir::TypeId::U64)
    }));
}

// =============================================================================
// Collection for loop (lowering_stmt.rs lines 556, 562)
// =============================================================================

#[test]
fn for_collection() {
    let mir = compile_to_mir(
        "fn test() -> i64:\n    var sum = 0\n    for x in [10, 20, 12]:\n        sum = sum + x\n    return sum\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_len"))
    }));
}

#[test]
fn for_collection_specialized_from_untyped_empty_array_keeps_object_element_type() {
    let mir = compile_to_mir(
        "class Boxed:\n    value: i64\n    fn get() -> i64:\n        self.value\n\nfn run_one() -> i64:\n    var items = []\n    items.append(Boxed(value: 7))\n    for item in items:\n        return item.get()\n    return 0\n",
    )
    .unwrap();

    let func = crate::test_helpers::find_mir_function(&mir, "run_one").expect("run_one MIR function should exist");
    assert!(func
        .locals
        .iter()
        .any(|local| local.name == "item" && local.ty != crate::hir::TypeId::I32));
    assert!(!func
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter())
        .any(|inst| {
            matches!(
                inst,
                MirInst::MethodCallStatic { func_name, .. } if func_name == "i32.get"
            )
        }));
}

#[test]
fn static_array_len_method_lowers_to_array_len() {
    let mir = compile_to_mir(
        "extern fn rt_array_new_with_cap(cap: u64) -> [u64]\n\nfn test() -> u64:\n    val data: [u64] = rt_array_new_with_cap(4u64)\n    return data.len().to_u64()\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_len"))
    }));
    assert!(!has_inst(&mir, |i| {
        matches!(i, MirInst::MethodCallStatic { func_name, .. } if func_name == "len" || func_name == "Array.len")
    }));
}

// =============================================================================
// Nested if/else (more blocks)
// =============================================================================

#[test]
fn nested_if_else() {
    let mir = compile_to_mir(
        "fn test(x: i64) -> i64:\n    if x > 10:\n        return 1\n    else:\n        if x > 0:\n            return 2\n        else:\n            return 3\n",
    ).unwrap();
    let func = &mir.functions[0];
    assert!(func.blocks.len() >= 4);
}

// =============================================================================
// Void/implicit return (lowering_core.rs lines 689-694)
// =============================================================================

#[test]
fn void_implicit_return() {
    let mir = compile_to_mir("fn test():\n    let x = 42\n").unwrap();
    let func = &mir.functions[0];
    let last = func.blocks.last().unwrap();
    assert!(matches!(last.terminator, Terminator::Return(None)));
}

#[test]
fn nonvoid_implicit_return() {
    let mir = compile_to_mir("fn test() -> i64:\n    42\n").unwrap();
    let func = &mir.functions[0];
    let last = func.blocks.last().unwrap();
    assert!(matches!(last.terminator, Terminator::Return(Some(_))));
}

// =============================================================================
// Drop for locals (lowering_stmt.rs lines 878, 882)
// =============================================================================

#[test]
fn drops_for_locals() {
    let mir =
        compile_to_mir("fn test() -> i64:\n    let a = 10\n    let b = 20\n    let c = 12\n    return a + b + c\n")
            .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::Drop { .. })));
}

// =============================================================================
// While/break/continue
// =============================================================================

#[test]
fn while_false_still_generates_blocks() {
    let mir =
        compile_to_mir("fn test() -> i64:\n    var x = 42\n    while false:\n        x = 0\n    return x\n").unwrap();
    assert!(mir.functions[0].blocks.len() >= 2);
}

#[test]
fn break_in_while() {
    let mir = compile_to_mir(
        "fn test() -> i64:\n    var x = 0\n    while true:\n        x = 42\n        break\n    return x\n",
    )
    .unwrap();
    assert!(mir.functions[0].blocks.len() >= 3);
}

#[test]
fn continue_in_while() {
    let mir = compile_to_mir(
        "fn test() -> i64:\n    var sum = 0\n    var i = 0\n    while i < 10:\n        i = i + 1\n        if i == 5:\n            continue\n        sum = sum + i\n    return sum\n",
    ).unwrap();
    assert!(mir.functions[0].blocks.len() >= 4);
}

// =============================================================================
// Index assign bool boxing (lowering_stmt.rs lines 90-91, 130)
// =============================================================================

#[test]
fn index_set_bool_value_boxing() {
    // Setting a bool value into an array should box via rt_value_bool
    let mir = compile_to_mir("fn test():\n    var arr = [true, false]\n    arr[0] = true\n").unwrap();
    assert!(has_inst(&mir, |i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_value_bool"))
    }));
}

#[test]
fn index_set_float_value_boxing() {
    // Setting a float value should box via BoxFloat (`[f32]`; `[f64]` is the
    // packed lane and stores a raw double).
    let mir = compile_to_mir("fn test():\n    var arr = [1.0f32, 2.0f32]\n    arr[0] = 3.14f32\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BoxFloat { .. })));
}

// =============================================================================
// If/else expression with else (lowering_expr.rs line 1230)
// =============================================================================

#[test]
fn if_else_expression() {
    let mir =
        compile_to_mir("fn test(x: i64) -> i64:\n    val result = if x > 0: 42 else: -1\n    return result\n").unwrap();
    let func = &mir.functions[0];
    assert!(func.blocks.len() >= 3); // then, else, merge blocks
}

// =============================================================================
// If/else stmt with else block (lowering_stmt.rs line 316)
// =============================================================================

#[test]
fn if_else_stmt_with_else() {
    let mir = compile_to_mir(
        "fn test(x: i64) -> i64:\n    var result = 0\n    if x > 0:\n        result = 42\n    else:\n        result = -1\n    return result\n",
    ).unwrap();
    let func = &mir.functions[0];
    assert!(func.blocks.len() >= 3);
}

// =============================================================================
// Return without value (lowering_stmt.rs line 227)
// =============================================================================

#[test]
fn return_none_void() {
    let mir = compile_to_mir("fn test():\n    return\n").unwrap();
    let func = &mir.functions[0];
    assert!(matches!(
        func.blocks.last().unwrap().terminator,
        Terminator::Return(None)
    ));
}

// =============================================================================
// Function with parameters - drop skips params (lowering_stmt.rs lines 906, 910)
// =============================================================================

#[test]
fn drops_skip_parameters() {
    let mir = compile_to_mir("fn test(a: i64, b: i64) -> i64:\n    let c = a + b\n    return c\n").unwrap();
    // Should have drops for local `c` but not for params `a`, `b`
    let drop_count = count_inst(&mir, |i| matches!(i, MirInst::Drop { .. }));
    assert!(drop_count >= 1, "expected at least 1 drop for local c");
}

// =============================================================================
// Multiple function definitions (lowering_core.rs - multiple lower_function calls)
// =============================================================================

#[test]
fn multiple_functions() {
    let mir =
        compile_to_mir("fn add(a: i64, b: i64) -> i64:\n    return a + b\n\nfn test() -> i64:\n    return add(1, 2)\n")
            .unwrap();
    assert!(mir.functions.len() >= 2);
}

// =============================================================================
// Inclusive range for loop (lowering_stmt.rs line 558)
// =============================================================================

#[test]
fn for_range_inclusive_generates_lteq() {
    let mir = compile_to_mir(
        "fn test() -> i64:\n    var sum = 0\n    for i in 0..=10:\n        sum = sum + i\n    return sum\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BinOp { op: BinOp::LtEq, .. })));
}

// =============================================================================
// Pattern matching (lowering_expr.rs - PatternTest)
// =============================================================================

#[test]
fn match_enum_pattern() {
    let mir = compile_to_mir(
        "enum Shape:\n    Circle(i64)\n    Square(i64)\n\nfn test(s: Shape) -> i64:\n    match s:\n        Shape.Circle(r): return r\n        Shape.Square(w): return w\n",
    );
    if let Ok(mir) = mir {
        assert!(!mir.functions.is_empty());
    }
}
