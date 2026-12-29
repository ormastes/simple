//! Basic MIR lowering tests

use super::common::*;
use crate::hir::{BinOp, HirType};
use crate::mir::{BlockId, MirInst, Terminator};

#[test]
fn test_lower_simple_return() {
    let mir = compile_to_mir("fn test() -> i64:\n    return 42\n").unwrap();

    assert_eq!(mir.functions.len(), 1);
    let func = &mir.functions[0];
    assert_eq!(func.name, "test");

    let entry = func.block(BlockId(0)).unwrap();
    assert!(!entry.instructions.is_empty());
    assert!(matches!(entry.terminator, Terminator::Return(Some(_))));
}

#[test]
fn test_lower_preserves_labeled_tuple_type_registry() {
    let mir = compile_to_mir("fn pair() -> (left: i64, right: bool):\n    return (left: 7, right: true)\n").unwrap();

    let func = &mir.functions[0];
    let return_type = func.return_type;
    let Some(HirType::LabeledTuple(fields)) = mir.type_registry.get(return_type) else {
        panic!("expected labeled tuple return type in MIR type registry");
    };

    assert_eq!(fields.len(), 2);
    assert_eq!(fields[0], ("left".to_string(), crate::hir::TypeId::I64));
    assert_eq!(fields[1], ("right".to_string(), crate::hir::TypeId::BOOL));
}

#[test]
fn test_lower_binary_op() {
    let mir = compile_to_mir("fn add(a: i64, b: i64) -> i64:\n    return a + b\n").unwrap();

    let func = &mir.functions[0];
    let entry = func.block(BlockId(0)).unwrap();

    // Should have: load a, load b, add, return
    assert!(entry
        .instructions
        .iter()
        .any(|i| matches!(i, MirInst::BinOp { op: BinOp::Add, .. })));
}

#[test]
fn typed_text_equality_uses_representation_aware_runtime_call() {
    let mir = compile_to_mir(
        r#"
fn typed_eq(left: text, right: text) -> bool:
    return left == right

fn typed_ne(left: text, right: text) -> bool:
    return left != right

fn any_eq(left: Any, right: Any) -> bool:
    return left == right

fn numeric_eq(left: i64, right: i64) -> bool:
    return left == right

fn text_identity(left: text, right: text) -> bool:
    return left is right
"#,
    )
    .unwrap();

    let instructions = |name: &str| {
        mir.functions
            .iter()
            .find(|function| function.name.contains(name))
            .unwrap_or_else(|| panic!("missing function {name}"))
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .collect::<Vec<_>>()
    };

    let typed_eq = instructions("typed_eq");
    assert!(typed_eq.iter().any(|inst| matches!(
        inst,
        MirInst::Call { target, .. } if target.name() == "rt_text_eq_any"
    )));
    assert!(!typed_eq.iter().any(|inst| matches!(inst, MirInst::BinOp { op: BinOp::Eq, .. })));

    let typed_ne = instructions("typed_ne");
    let equality_result = typed_ne
        .iter()
        .find_map(|inst| match inst {
            MirInst::Call { dest: Some(dest), target, .. } if target.name() == "rt_text_eq_any" => Some(*dest),
            _ => None,
        })
        .expect("text != calls rt_text_eq_any");
    let one_result = typed_ne
        .iter()
        .find_map(|inst| match inst {
            MirInst::ConstInt { dest, value: 1 } => Some(*dest),
            _ => None,
        })
        .expect("text != materializes the 1 bit used to invert equality");
    assert!(typed_ne.iter().any(|inst| matches!(
        inst,
        MirInst::BinOp { op: BinOp::BitXor, left, right, .. }
            if *left == equality_result && *right == one_result
    )));

    let any_eq = instructions("any_eq");
    assert!(any_eq.iter().any(|inst| matches!(
        inst,
        MirInst::Call { target, .. } if target.name() == "rt_native_eq"
    )));
    assert!(!any_eq.iter().any(|inst| matches!(
        inst,
        MirInst::Call { target, .. } if target.name() == "rt_text_eq_any"
    )));

    let numeric_eq = instructions("numeric_eq");
    assert!(numeric_eq.iter().any(|inst| matches!(inst, MirInst::BinOp { op: BinOp::Eq, .. })));
    assert!(!numeric_eq.iter().any(|inst| matches!(
        inst,
        MirInst::Call { target, .. } if target.name() == "rt_text_eq_any"
    )));

    let identity = instructions("text_identity");
    assert!(identity.iter().any(|inst| matches!(inst, MirInst::BinOp { op: BinOp::Is, .. })));
    assert!(!identity.iter().any(|inst| matches!(
        inst,
        MirInst::Call { target, .. } if target.name() == "rt_text_eq_any"
    )));
}

#[test]
fn test_lower_array_add_to_runtime_concat() {
    let mir = compile_to_mir(
        "fn append(callbacks: [fn() -> i64], cb: fn() -> i64) -> [fn() -> i64]:\n    return callbacks + [cb]\n",
    )
    .unwrap();

    let func = &mir.functions[0];
    let entry = func.block(BlockId(0)).unwrap();

    assert!(entry.instructions.iter().any(|i| matches!(
        i,
        MirInst::Call {
            target,
            ..
        } if target.name() == "rt_array_concat"
    )));
    assert!(!entry
        .instructions
        .iter()
        .any(|i| matches!(i, MirInst::BinOp { op: BinOp::Add, .. })));
}

#[test]
fn test_lower_bitfield_field_read_write() {
    let mir = compile_to_mir(
        r#"
bitfield Rv32Instruction(u32):
    opcode: 7
    rd: 5
    funct3: 3
    rs1: 5
    rs2: 5
    funct7: 7

fn bitfield_rw(raw: u32, next_rd: i64) -> i64:
    var inst = Rv32Instruction.new(raw)
    val old_rd = inst.rd
    inst.rd = next_rd
    return old_rd
"#,
    )
    .unwrap();

    let func = &mir.functions[0];
    let ops: Vec<_> = func.blocks.iter().flat_map(|block| block.instructions.iter()).collect();

    assert!(ops
        .iter()
        .any(|i| matches!(i, MirInst::BinOp { op: BinOp::BitAnd, .. })));
    assert!(ops.iter().any(|i| matches!(
        i,
        MirInst::BinOp {
            op: BinOp::ShiftRight,
            ..
        }
    )));
    assert!(ops.iter().any(|i| matches!(
        i,
        MirInst::BinOp {
            op: BinOp::ShiftLeft,
            ..
        }
    )));
    assert!(ops.iter().any(|i| matches!(i, MirInst::BinOp { op: BinOp::BitOr, .. })));
}

#[test]
fn test_lower_if_statement() {
    let mir = compile_to_mir(
        "fn max(a: i64, b: i64) -> i64:\n    if a > b:\n        return a\n    else:\n        return b\n",
    )
    .unwrap();

    let func = &mir.functions[0];
    // Should have multiple blocks: entry, then, else, merge
    assert!(func.blocks.len() >= 3);

    let entry = func.block(BlockId(0)).unwrap();
    assert!(matches!(entry.terminator, Terminator::Branch { .. }));
}

#[test]
fn test_lower_while_loop() {
    let mir =
        compile_to_mir("fn count() -> i64:\n    var x: i64 = 0\n    while x < 10:\n        x = x + 1\n    return x\n")
            .unwrap();

    let func = &mir.functions[0];
    // Should have: entry, condition, body, exit blocks
    assert!(func.blocks.len() >= 4);
}

#[test]
fn test_lower_local_variable() {
    let mir = compile_to_mir("fn test() -> i64:\n    let x: i64 = 5\n    return x\n").unwrap();

    let func = &mir.functions[0];
    let entry = func.block(BlockId(0)).unwrap();

    // Should have LocalAddr and Store for the let
    assert!(entry
        .instructions
        .iter()
        .any(|i| matches!(i, MirInst::LocalAddr { .. })));
    assert!(entry.instructions.iter().any(|i| matches!(i, MirInst::Store { .. })));
}

#[test]
fn test_for_loop_var_binds_newest_shadowed_local() {
    // Regression: stage4 10th-site (b). A `for arg in ...` after an earlier
    // `val arg = ...` (HIR appends a SECOND local named "arg") must store the
    // element into the NEWEST "arg" local — the one the body's Local(idx)
    // reads — not the stale first match. Before the fix the element store
    // targeted the old slot and the loop body saw nil
    // ("✗ 1 error(s) found in 1 of 0 file(s)" from check.spl).
    let src = "fn collide() -> i64:\n    val items = [\"a\", \"b\"]\n    var joined = \"\"\n    if true:\n        val arg = \"stale\"\n        joined = arg\n    for arg in items:\n        joined = joined + arg\n    return joined.len()\n";
    let mir = compile_to_mir(src).unwrap();

    let func = mir
        .functions
        .iter()
        .find(|f| f.name.contains("collide"))
        .expect("collide fn");
    let num_params = func.params.len();

    // There must be (at least) two locals named "arg" — the stale val and
    // the loop variable appended by HIR lowering.
    let arg_indices: Vec<usize> = func
        .locals
        .iter()
        .enumerate()
        .filter(|(_, l)| l.name == "arg")
        .map(|(i, _)| num_params + i)
        .collect();
    assert!(
        arg_indices.len() >= 2,
        "expected duplicate 'arg' locals, got {:?}",
        arg_indices
    );
    let newest_arg = *arg_indices.last().unwrap();

    // Collect every local index that receives a Store (via LocalAddr-derived
    // addresses) anywhere in the function.
    let mut stored_locals = std::collections::HashSet::new();
    for block in &func.blocks {
        let mut addr_to_local = std::collections::HashMap::new();
        for inst in &block.instructions {
            match inst {
                MirInst::LocalAddr { dest, local_index } => {
                    addr_to_local.insert(*dest, *local_index);
                }
                MirInst::Store { addr, .. } => {
                    if let Some(local) = addr_to_local.get(addr) {
                        stored_locals.insert(*local);
                    }
                }
                _ => {}
            }
        }
    }

    assert!(
        stored_locals.contains(&newest_arg),
        "for-loop element store must target the newest 'arg' local {} (stored: {:?})",
        newest_arg,
        stored_locals
    );
}

/// Bug: seed_narrow_return_value_not_wrapped_when_used_directly_2026-12-23
/// Both explicit `return` and implicit tail returns for narrow integer return
/// types (`u8`, `i32`, etc.) must emit `MirInst::Cast` to the declared return
/// type before `Terminator::Return`.
#[test]
fn narrow_int_return_emits_cast_for_explicit_and_implicit_returns() {
    let source = "\
fn r8(a: i64) -> u8:
    val wide = a + 1
    return wide

fn r32(a: i64) -> i32:
    a * 2
";
    let mir = compile_to_mir(source).unwrap();

    for (fname, expected_ty) in [("r8", crate::hir::TypeId::U8), ("r32", crate::hir::TypeId::I32)] {
        let func = mir
            .functions
            .iter()
            .find(|f| f.name == fname)
            .unwrap_or_else(|| panic!("missing {fname}"));
        let has_narrow_return_cast = func.blocks.iter().any(|block| {
            let Terminator::Return(Some(ret_reg)) = block.terminator else {
                return false;
            };
            block.instructions.iter().any(|inst| {
                matches!(
                    inst,
                    MirInst::Cast { dest, to_ty, .. } if *dest == ret_reg && *to_ty == expected_ty
                )
            })
        });
        assert!(
            has_narrow_return_cast,
            "{fname} must emit MirInst::Cast to {expected_ty:?} feeding Terminator::Return: {:?}",
            func.blocks
        );
    }
}
