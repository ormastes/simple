// Core instruction compilation helpers: binary operations, builtin I/O, and interpreter calls.

use cranelift_codegen::ir::{
    condcodes::{FloatCC, IntCC},
    types, InstBuilder, MemFlags,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;

use crate::hir::{BinOp, TypeId};
use crate::mir::VReg;

use super::helpers::{
    adapted_call, call_runtime_1, call_runtime_1_void, call_runtime_2, call_runtime_2_void, call_runtime_3,
    call_runtime_4, create_string_constant, declare_named_bytes, emit_runtime_error_report, jit_reports_runtime_errors,
};
use super::methods;
use super::{InstrContext, InstrResult};

/// Look up whether a VReg holds a signed integer.
///
/// Returns:
/// - `Some(true)` for signed integer types (`i8`, `i16`, `i32`, `i64`).
/// - `Some(false)` for unsigned integer types (`u8`, `u16`, `u32`, `u64`).
/// - `None` if the VReg has no entry in `vreg_types` (unknown), or the
///   stored type is not an integer (bool, floats, structs, strings, etc.).
///
/// Part of FR-DRIVER-0002a infrastructure. Consumers (FR-DRIVER-0002b) will
/// dispatch on this to pick `sshr`/`ushr` and `sextend`/`uextend`. In this
/// track the helper exists but is intentionally not wired into any call site.
pub fn vreg_is_signed<M: Module>(ctx: &InstrContext<'_, M>, v: VReg) -> Option<bool> {
    let ty = ctx.vreg_types.get(&v).copied()?;
    match ty {
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 => Some(true),
        TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 => Some(false),
        _ => None,
    }
}

fn vreg_is_native_equality_scalar<M: Module>(ctx: &InstrContext<'_, M>, v: VReg) -> bool {
    matches!(
        ctx.vreg_types.get(&v).copied(),
        Some(
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::BOOL
        )
    )
}

/// Use the tag-aware ordering runtime only when the source type explicitly
/// says an operand is `Any`. A missing VReg type is not `Any`: call results
/// such as `ast_module_decl_count_get()` can be raw i64 values whose MIR type
/// was not threaded into this backend. Passing raw counts like 2 or 98 to
/// `rt_native_cmp` can make the runtime misread their low bits as a legacy
/// inline-float tag; this mirrors LLVM's ordering_needs_dynamic_cmp rule.
fn ordering_needs_dynamic_cmp(lhs: Option<TypeId>, rhs: Option<TypeId>) -> bool {
    let numeric = |ty: Option<TypeId>| {
        matches!(
            ty,
            Some(
                TypeId::BOOL
                    | TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::CHAR
                    | TypeId::NIL
            )
        )
    };
    (lhs == Some(TypeId::ANY) || rhs == Some(TypeId::ANY)) && !numeric(lhs) && !numeric(rhs)
}

fn interp_call_returns_f64(func_name: &str) -> bool {
    matches!(
        func_name,
        "rt_torch_torchtensor_sum"
            | "rt_torch_torchtensor_norm"
            | "rt_torch_torchtensor_det"
            | "rt_torch_torchtensor_mean"
            | "rt_torch_torchtensor_max"
            | "rt_torch_torchtensor_min"
            | "rt_torch_torchtensor_std"
            | "rt_torch_torchtensor_var"
            | "rt_torch_nn_mse_loss"
            | "rt_torch_nn_cross_entropy"
            | "rt_torch_nn_binary_cross_entropy"
            | "rt_torch_nn_nll_loss"
    )
}

fn interp_call_keeps_boxed_result(func_name: &str) -> bool {
    matches!(func_name, "rt_torch_torchtensor_shape")
}

fn vreg_is_text<M: Module>(ctx: &InstrContext<'_, M>, v: VReg) -> bool {
    matches!(ctx.vreg_types.get(&v).copied(), Some(TypeId::STRING))
}

fn compile_text_eq_with_identity_fast_path<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    lhs: cranelift_codegen::ir::Value,
    rhs: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    call_runtime_2(ctx, builder, "rt_string_eq", lhs, rhs)
}

/// Ensure a value is i64, extending smaller integer types and bitcasting floats if needed.
/// This is necessary because some values (e.g., from SFFI functions returning i32 or
/// float constants) may not be i64 even though runtime functions expect i64.
///
/// Uses `uextend` (zero-extend) for backward compatibility with the pre-FR-0002b
/// behavior — most non-shift call sites are widening runtime / SFFI return values
/// where zero-extending is either correct or indistinguishable.
fn ensure_i64(builder: &mut FunctionBuilder, val: cranelift_codegen::ir::Value) -> cranelift_codegen::ir::Value {
    ensure_i64_typed(builder, val, None)
}

/// Ensure a value is i64, picking `sextend`/`uextend` based on signedness hint.
///
/// FR-DRIVER-0002b: when `signed` is:
/// - `Some(true)`  → emit `sextend` (preserves sign bit of narrow signed ints).
/// - `Some(false)` → emit `uextend` (preserves magnitude of narrow unsigned ints).
/// - `None`        → emit `uextend` (backward-compat default).
///
/// Consumers that have a VReg in scope should call this via `ensure_i64_vreg` so
/// the signedness flows directly from `vreg_types`.
fn ensure_i64_typed(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    signed: Option<bool>,
) -> cranelift_codegen::ir::Value {
    let val_type = builder.func.dfg.value_type(val);
    match val_type {
        types::I8 | types::I16 | types::I32 => {
            if signed == Some(true) {
                builder.ins().sextend(types::I64, val)
            } else {
                builder.ins().uextend(types::I64, val)
            }
        }
        types::F64 => builder
            .ins()
            .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), val),
        types::F32 => {
            let promoted = builder.ins().fpromote(types::F64, val);
            builder
                .ins()
                .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), promoted)
        }
        _ => val,
    }
}

/// VReg-aware `ensure_i64`: looks up signedness from `vreg_types` and dispatches
/// between `sextend` and `uextend`. Shift-right LHS path uses `default_signed=true`
/// (Simple's integer types default signed); other callers pass `false` to preserve
/// the existing uextend-when-unknown behavior.
fn ensure_i64_vreg<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    vreg: VReg,
    default_signed: bool,
) -> cranelift_codegen::ir::Value {
    let signed = vreg_is_signed(ctx, vreg).or(Some(default_signed));
    ensure_i64_typed(builder, val, signed)
}

/// Convert an integer Cranelift value to a floating-point value (`F32` or `F64`),
/// widening narrow integers with the right extension (`sextend` for signed,
/// `uextend` for unsigned or unknown) and emitting `fcvt_from_uint` when the
/// operand is statically unsigned (`Some(false)`), else `fcvt_from_sint`.
pub(crate) fn int_to_float(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    target_float: cranelift_codegen::ir::Type,
    signed: Option<bool>,
) -> cranelift_codegen::ir::Value {
    let wide = ensure_i64_typed(builder, val, signed);
    if signed == Some(false) {
        builder.ins().fcvt_from_uint(target_float, wide)
    } else {
        builder.ins().fcvt_from_sint(target_float, wide)
    }
}

/// Coerce both operands to matching types for binary operations.
/// If either is float, convert the other to float too (honoring unsigned
/// integers via `fcvt_from_uint` and narrow signed integers via `sextend`).
/// When `widen_f32_for_int` is true (comparisons `==`, `!=`, `<`, `<=`, `>`,
/// `>=`), an `f32` paired with an integer is widened to `f64` (exact for every
/// `f32`) and the integer converts to `f64` rather than narrowing the integer
/// to 24-bit `f32` precision, matching the interpreter's `numeric_float_equality`
/// and ordering rules. If both are int, ensure both are i64.
fn coerce_binop_operands(
    builder: &mut FunctionBuilder,
    lhs: cranelift_codegen::ir::Value,
    rhs: cranelift_codegen::ir::Value,
    lhs_signed: Option<bool>,
    rhs_signed: Option<bool>,
    widen_f32_for_int: bool,
) -> (cranelift_codegen::ir::Value, cranelift_codegen::ir::Value, bool) {
    let lhs_type = builder.func.dfg.value_type(lhs);
    let rhs_type = builder.func.dfg.value_type(rhs);
    let lhs_is_float = lhs_type == types::F32 || lhs_type == types::F64;
    let rhs_is_float = rhs_type == types::F32 || rhs_type == types::F64;

    if lhs_is_float && rhs_is_float {
        // Both float - promote F32 to F64 if mismatched
        let (l, r) = if lhs_type == types::F32 && rhs_type == types::F64 {
            (builder.ins().fpromote(types::F64, lhs), rhs)
        } else if lhs_type == types::F64 && rhs_type == types::F32 {
            (lhs, builder.ins().fpromote(types::F64, rhs))
        } else {
            (lhs, rhs)
        };
        (l, r, true)
    } else if lhs_is_float && !rhs_is_float {
        // lhs float, rhs int - convert rhs to float
        if lhs_type == types::F32 && widen_f32_for_int {
            let lhs_f64 = builder.ins().fpromote(types::F64, lhs);
            let rhs_f64 = int_to_float(builder, rhs, types::F64, rhs_signed);
            (lhs_f64, rhs_f64, true)
        } else {
            let target_float = if lhs_type == types::F32 { types::F32 } else { types::F64 };
            let rhs_f = int_to_float(builder, rhs, target_float, rhs_signed);
            (lhs, rhs_f, true)
        }
    } else if !lhs_is_float && rhs_is_float {
        // lhs int, rhs float - convert lhs to float
        if rhs_type == types::F32 && widen_f32_for_int {
            let lhs_f64 = int_to_float(builder, lhs, types::F64, lhs_signed);
            let rhs_f64 = builder.ins().fpromote(types::F64, rhs);
            (lhs_f64, rhs_f64, true)
        } else {
            let target_float = if rhs_type == types::F32 { types::F32 } else { types::F64 };
            let lhs_f = int_to_float(builder, lhs, target_float, lhs_signed);
            (lhs_f, rhs, true)
        }
    } else {
        // Both int - ensure both are i64
        (ensure_i64(builder, lhs), ensure_i64(builder, rhs), false)
    }
}

/// Division and remainder use unsigned `udiv`/`urem` only when at least one
/// operand is `u64` (does not fit in `i64`) or both operands are statically
/// unsigned (`u8`/`u16`/`u32` pairs). Every narrow unsigned value (`u8`,
/// `u16`, `u32`) fits in `i64`, so beside any signed operand it widens by
/// value and divides signed in 64 bits.
/// Bug: doc/08_tracking/bug/seed_narrow_unsigned_beside_i64_divides_unsigned_2026-12-26.md
pub(crate) fn div_mod_is_unsigned(lhs_ty: Option<TypeId>, rhs_ty: Option<TypeId>) -> bool {
    let is_u64 = |ty: Option<TypeId>| ty == Some(TypeId::U64);
    let is_unsigned = |ty: Option<TypeId>| matches!(ty, Some(TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64));
    is_u64(lhs_ty) || is_u64(rhs_ty) || (is_unsigned(lhs_ty) && is_unsigned(rhs_ty))
}

/// `+ - *` whose static result type is u8/u16/u32 wraps modulo 2^width at the
/// operation, not only at a typed store (matches the interpreter). The HIR types
/// a binary op as its left operand, so the dest vreg type is the result width.
/// The right operand must be the same narrow type, or an in-range integer
/// literal; a wider non-literal operand (`b * s`, `s: i64`) or an out-of-range
/// literal widens instead, as in the interpreter
/// (`u8_times_wider_int_widens_spec`).
pub(crate) fn wrap_narrow_unsigned_arith<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    op: BinOp,
    dest: VReg,
    right: VReg,
    rhs: cranelift_codegen::ir::Value,
    val: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) || builder.func.dfg.value_type(val) != types::I64 {
        return val;
    }
    let dest_ty = ctx.vreg_types.get(&dest).copied();
    let mask: i64 = match dest_ty {
        Some(TypeId::U8) => 0xFF,
        Some(TypeId::U16) => 0xFFFF,
        Some(TypeId::U32) => 0xFFFF_FFFF,
        _ => return val,
    };
    let same_width = ctx.vreg_types.get(&right).copied() == dest_ty;
    let in_range_literal = || {
        let dfg = &builder.func.dfg;
        match dfg.value_def(rhs).inst().map(|i| dfg.insts[i]) {
            Some(cranelift_codegen::ir::InstructionData::UnaryImm {
                opcode: cranelift_codegen::ir::Opcode::Iconst,
                imm,
            }) => {
                let n: i64 = imm.into();
                (0..=mask).contains(&n)
            }
            _ => false,
        }
    };
    if same_width || in_range_literal() {
        builder.ins().band_imm(val, mask)
    } else {
        val
    }
}

/// The vregs of `func` that hold an integer literal: the dest of a `ConstInt`
/// or a `Copy` of one (an inlined `-> u64` body returns its literal through a
/// copy). A vreg with any other definition is left out. Keyed on MIR, not on
/// Cranelift `iconst`, because a local read in the same block hands back its
/// defining value. `Neg` is not followed: `-1` is a signed value, and an
/// inlined `a: i64` parameter bound to it must take the mixed-sign path.
pub(crate) fn literal_int_vregs(func: &crate::mir::MirFunction) -> std::collections::HashSet<VReg> {
    use crate::mir::MirInst;
    let mut literal = std::collections::HashSet::new();
    let mut other = std::collections::HashSet::new();
    let mut copies: Vec<(VReg, VReg)> = Vec::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            match inst {
                MirInst::ConstInt { dest, .. } => {
                    literal.insert(*dest);
                }
                MirInst::Copy { dest, src } => copies.push((*dest, *src)),
                _ => other.extend(inst.defs()),
            }
        }
    }
    // A vreg with any non-literal definition is out before copies spread.
    literal.retain(|v| !other.contains(v));
    // A copy can come before the definition it reads in block order.
    loop {
        let before = literal.len();
        for (dest, src) in &copies {
            if literal.contains(src) {
                literal.insert(*dest);
            }
        }
        if literal.len() == before {
            break;
        }
    }
    for (dest, src) in &copies {
        if !literal.contains(src) {
            other.insert(*dest);
        }
    }
    literal.retain(|v| !other.contains(v));
    literal
}

/// `==` / `!=` of a non-literal signed integer and an unsigned one compare by
/// value: a negative signed side equals no unsigned value, even when the bit
/// patterns match (`-1 == 18446744073709551615u64` is false).
/// Bug: doc/08_tracking/bug/selfhosted_u64_divide_and_order_signed_2026-12-23.md
fn compile_mixed_sign_equality<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    is_eq: bool,
    pre_lhs: cranelift_codegen::ir::Value,
    pre_rhs: cranelift_codegen::ir::Value,
    left_vreg: VReg,
    right_vreg: VReg,
) -> Option<cranelift_codegen::ir::Value> {
    let lhs_signed = vreg_is_signed(ctx, left_vreg);
    let rhs_signed = vreg_is_signed(ctx, right_vreg);
    let signed_lhs = lhs_signed == Some(true) && rhs_signed == Some(false) && !ctx.literal_vregs.contains(&left_vreg);
    let signed_rhs = lhs_signed == Some(false) && rhs_signed == Some(true) && !ctx.literal_vregs.contains(&right_vreg);
    if !(signed_lhs || signed_rhs) {
        return None;
    }
    let lhs = ensure_i64_typed(builder, pre_lhs, Some(signed_lhs));
    let rhs = ensure_i64_typed(builder, pre_rhs, Some(signed_rhs));
    let signed_side = if signed_lhs { lhs } else { rhs };
    let cmp_i8 = if is_eq {
        let same = builder.ins().icmp(IntCC::Equal, lhs, rhs);
        let non_neg = builder.ins().icmp_imm(IntCC::SignedGreaterThanOrEqual, signed_side, 0);
        builder.ins().band(non_neg, same)
    } else {
        let differ = builder.ins().icmp(IntCC::NotEqual, lhs, rhs);
        let neg = builder.ins().icmp_imm(IntCC::SignedLessThan, signed_side, 0);
        builder.ins().bor(neg, differ)
    };
    Some(ensure_i64(builder, cmp_i8))
}

pub(crate) fn compile_binop<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    op: BinOp,
    lhs: cranelift_codegen::ir::Value,
    rhs: cranelift_codegen::ir::Value,
    left_vreg: VReg,
    right_vreg: VReg,
) -> InstrResult<cranelift_codegen::ir::Value> {
    // FR-DRIVER-0002b: capture signedness from the LHS VReg *before* coercion
    // may widen/promote the value. Only the LHS signedness matters for picking
    // sshr vs ushr and sextend vs uextend on shift operations — the RHS is a
    // non-negative shift count and always widens uextend.
    let lhs_signed = vreg_is_signed(ctx, left_vreg);
    let rhs_signed = vreg_is_signed(ctx, right_vreg);
    let unsigned_divide = div_mod_is_unsigned(
        ctx.vreg_types.get(&left_vreg).copied(),
        ctx.vreg_types.get(&right_vreg).copied(),
    );

    // A cross-block f64 operand is carried through an i64-typed Cranelift
    // Variable (cross-block VRegs are declared i64; `def_var` bitcasts f64->i64
    // to fit). When such a value reaches a binop it arrives as a Cranelift I64
    // value, so `coerce_binop_operands` — which infers float-ness from the
    // Cranelift value type — would misclassify it as an integer and emit
    // integer `iadd`/`imul`/… on the raw f64 bits (garbage; e.g. `a + b` on two
    // f64 params returned 0). `vreg_types` (built from MIR) still records the
    // true F64 type, so reinterpret the bits back to f64 here before coercion.
    let reinterpret_f64 = |builder: &mut FunctionBuilder, v: cranelift_codegen::ir::Value, vreg: VReg| {
        // F32 included: cross-block f32 values are carried as the bit pattern
        // of their PROMOTED f64 (see ensure_i64), so the same bitcast applies.
        if matches!(
            ctx.vreg_types.get(&vreg).copied(),
            Some(TypeId::F64) | Some(TypeId::F32)
        ) && builder.func.dfg.value_type(v) == types::I64
        {
            builder
                .ins()
                .bitcast(types::F64, cranelift_codegen::ir::MemFlags::new(), v)
        } else {
            v
        }
    };
    let lhs = reinterpret_f64(builder, lhs, left_vreg);
    let rhs = reinterpret_f64(builder, rhs, right_vreg);

    // FR-DRIVER-0002b: preserve the pre-coerce Values so the ShiftRight arm
    // can re-widen with the right extension. `coerce_binop_operands` calls
    // `ensure_i64` which unconditionally `uextend`s narrow ints; for a signed
    // i32 `-16`, that clears the sign bit before `sshr` ever runs, giving
    // `2147483640` instead of `-8`. Routing ShiftRight around the coerce
    // preserves the narrow original so `ensure_i64_typed(..., Some(true))`
    // can emit `sextend`.
    let pre_lhs = lhs;
    let pre_rhs = rhs;
    let pre_lhs_is_int = !matches!(builder.func.dfg.value_type(pre_lhs), types::F32 | types::F64);
    let pre_rhs_is_int = !matches!(builder.func.dfg.value_type(pre_rhs), types::F32 | types::F64);

    // Coerce operands to matching types (handles mixed int/float)
    let is_comparison = matches!(
        op,
        BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq
    );
    let (lhs, rhs, is_float) = coerce_binop_operands(builder, lhs, rhs, lhs_signed, rhs_signed, is_comparison);
    // JIR (`__jir_s*`) functions already guard every integer `BinOp::Div` and
    // `BinOp::Mod` with `trap_if_equal(b, 0, TRAP_DIV_BY_ZERO)` in MIR, so a
    // second Cranelift zero-divisor branch + `rt_trap_div_zero` call is dead.
    let jir_prechecked_div = ctx.func.name.starts_with("__jir_s");
    // Sandboxed module: a zero integer divisor leaves the sandbox with a trap
    // code instead of raising #DE (SIGFPE/SIGILL) in the host process.
    if !is_float
        && !jir_prechecked_div
        && matches!(op, BinOp::Div | BinOp::Mod)
        && crate::codegen::jit_sandbox::sandbox_state_addr(ctx.func).is_some()
    {
        let flush_fuel = (!ctx.sandbox_regfuel_body)
            .then(|| {
                ctx.sandbox_fuel_var
                    .and_then(|fv| crate::codegen::jit_sandbox::sandbox_state_addr(ctx.func).map(|sa| (sa, fv)))
            })
            .flatten();
        crate::codegen::jit_sandbox::emit_div_zero_guard_with_fuel(
            builder,
            ctx.module.isa().default_call_conv(),
            rhs,
            flush_fuel,
        );
    } else if !is_float
        && !jir_prechecked_div
        && matches!(op, BinOp::Div | BinOp::Mod)
        && (jit_reports_runtime_errors(ctx)
            || (!ctx.baremetal && ctx.runtime_funcs.contains_key(crate::codegen::closure_abi::PINNED_GETTER)))
    {
        // Only verified C capsules register PINNED_GETTER. A declared trap import alone
        // does not imply a linked runtime. Keep standalone objects runtime-free.
        // A zero divisor is a runtime error, as on the interpreter. Without
        // the check aarch64 `sdiv`/`udiv` answer 0 and the program runs on,
        // and a divisor folded to a constant 0 traps with SIGILL.
        // Bug: doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md
        let trap_block = builder.create_block();
        let ok_block = builder.create_block();
        builder.set_cold_block(trap_block);
        let is_zero = builder.ins().icmp_imm(IntCC::Equal, rhs, 0);
        builder.ins().brif(is_zero, trap_block, &[], ok_block, &[]);
        builder.switch_to_block(trap_block);
        builder.seal_block(trap_block);
        let is_modulo = builder.ins().iconst(types::I64, i64::from(op == BinOp::Mod));
        if emit_runtime_error_report(ctx, builder, "rt_trap_div_zero", &[is_modulo]) {
            builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(15));
        }
        builder.switch_to_block(ok_block);
        builder.seal_block(ok_block);
    }
    let lhs_type = builder.func.dfg.value_type(lhs);

    let val = match op {
        BinOp::Add => {
            if is_float {
                builder.ins().fadd(lhs, rhs)
            } else {
                builder.ins().iadd(lhs, rhs)
            }
        }
        BinOp::Sub => {
            if is_float {
                builder.ins().fsub(lhs, rhs)
            } else {
                builder.ins().isub(lhs, rhs)
            }
        }
        BinOp::Mul => {
            if is_float {
                builder.ins().fmul(lhs, rhs)
            } else {
                builder.ins().imul(lhs, rhs)
            }
        }
        BinOp::Div => {
            if is_float {
                builder.ins().fdiv(lhs, rhs)
            } else {
                let li = if pre_lhs_is_int {
                    ensure_i64_typed(builder, pre_lhs, lhs_signed)
                } else {
                    lhs
                };
                let ri = if pre_rhs_is_int {
                    ensure_i64_typed(builder, pre_rhs, rhs_signed)
                } else {
                    rhs
                };
                if unsigned_divide {
                    builder.ins().udiv(li, ri)
                } else {
                    // INT64_MIN / -1 overflows the signed quotient. x86 `idiv`
                    // raises #DE for it, so a bare `sdiv` here killed the process
                    // with SIGFPE (rc 136) while the interpreter wrapped to
                    // INT64_MIN. Wrapping is this language's documented integer
                    // rule -- `0 - INT64_MIN` and `INT64_MIN.abs()` already wrap on
                    // BOTH engines -- so the JIT was the wrong one. Divide by 1
                    // instead and negate, which wraps identically. Division by ZERO
                    // is deliberately left alone: it still traps, as before.
                    let ty = builder.func.dfg.value_type(li);
                    let is_neg_one = builder.ins().icmp_imm(IntCC::Equal, ri, -1);
                    let one = builder.ins().iconst(ty, 1);
                    let safe_rhs = builder.ins().select(is_neg_one, one, ri);
                    let quotient = builder.ins().sdiv(li, safe_rhs);
                    let negated = builder.ins().ineg(li);
                    builder.ins().select(is_neg_one, negated, quotient)
                }
            }
        }
        BinOp::Mod => {
            if is_float {
                // Float modulo: a - trunc(a/b) * b (truncated remainder, matching C fmod / interpreter / LLVM)
                let div = builder.ins().fdiv(lhs, rhs);
                let truncated = builder.ins().trunc(div);
                let prod = builder.ins().fmul(truncated, rhs);
                builder.ins().fsub(lhs, prod)
            } else {
                let li = if pre_lhs_is_int {
                    ensure_i64_typed(builder, pre_lhs, lhs_signed)
                } else {
                    lhs
                };
                let ri = if pre_rhs_is_int {
                    ensure_i64_typed(builder, pre_rhs, rhs_signed)
                } else {
                    rhs
                };
                if unsigned_divide {
                    builder.ins().urem(li, ri)
                } else {
                    // Same #DE as Div above: `INT64_MIN % -1` faults on x86
                    // even though its mathematical answer, 0, is representable.
                    // `x % -1 == 0` for every x, so select it directly.
                    let ty = builder.func.dfg.value_type(li);
                    let is_neg_one = builder.ins().icmp_imm(IntCC::Equal, ri, -1);
                    let one = builder.ins().iconst(ty, 1);
                    let safe_rhs = builder.ins().select(is_neg_one, one, ri);
                    let remainder = builder.ins().srem(li, safe_rhs);
                    let zero = builder.ins().iconst(ty, 0);
                    builder.ins().select(is_neg_one, zero, remainder)
                }
            }
        }
        BinOp::BitAnd => {
            // Bitwise ops need integer operands
            let li = ensure_i64(builder, lhs);
            let ri = ensure_i64(builder, rhs);
            builder.ins().band(li, ri)
        }
        BinOp::BitOr => {
            let li = ensure_i64(builder, lhs);
            let ri = ensure_i64(builder, rhs);
            builder.ins().bor(li, ri)
        }
        BinOp::BitXor => {
            let li = ensure_i64(builder, lhs);
            let ri = ensure_i64(builder, rhs);
            builder.ins().bxor(li, ri)
        }
        BinOp::ShiftLeft => {
            let li = ensure_i64(builder, lhs);
            let ri = ensure_i64(builder, rhs);
            builder.ins().ishl(li, ri)
        }
        BinOp::ShiftRight => {
            // FR-DRIVER-0002b: dispatch sshr / ushr by LHS signedness.
            //
            // - Signed LHS (i8/i16/i32/i64, or unknown — Simple integers default
            //   signed): widen via `sextend` to preserve the sign bit into i64,
            //   then emit `sshr` (arithmetic shift right).
            // - Unsigned LHS (u8/u16/u32/u64): widen via `uextend` (zero-fill
            //   top bits) and emit `ushr` (logical shift right) so high-bit-set
            //   values (e.g. `0x80000000u32 >> 1`) do not leak the sign bit
            //   from an implicit `sshr`.
            //
            // The shift count (RHS) is always widened via `uextend` — shift
            // counts are non-negative.
            //
            // We widen from the *pre-coerce* values to preserve the narrow
            // original so `sextend` still sees the sign bit. After
            // `coerce_binop_operands`, `lhs` has already been `uextend`ed.
            let use_signed = lhs_signed.unwrap_or(true);
            if std::env::var("FR_DRIVER_0002B_TRACE").is_ok() {
                let lhs_ty = ctx.vreg_types.get(&left_vreg).copied();
                eprintln!(
                    "[shr-dispatch] left_vreg={:?} vreg_ty={:?} lhs_signed={:?} use_signed={}",
                    left_vreg, lhs_ty, lhs_signed, use_signed
                );
            }
            let li = if pre_lhs_is_int {
                ensure_i64_typed(builder, pre_lhs, Some(use_signed))
            } else {
                lhs
            };
            let ri = if pre_rhs_is_int {
                ensure_i64_typed(builder, pre_rhs, Some(false))
            } else {
                rhs
            };
            if use_signed {
                builder.ins().sshr(li, ri)
            } else {
                builder.ins().ushr(li, ri)
            }
        }
        BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq => {
            if is_float {
                // Use native float comparison
                let cc = match op {
                    BinOp::Lt => FloatCC::LessThan,
                    BinOp::Gt => FloatCC::GreaterThan,
                    BinOp::LtEq => FloatCC::LessThanOrEqual,
                    BinOp::GtEq => FloatCC::GreaterThanOrEqual,
                    _ => unreachable!(),
                };
                let cmp_i8 = builder.ins().fcmp(cc, lhs, rhs);
                ensure_i64(builder, cmp_i8)
            } else if vreg_is_text(ctx, left_vreg) || vreg_is_text(ctx, right_vreg) {
                // P0 fix (2026-07-22): text ordering compare. Mirrors the
                // vreg_is_text fast path BinOp::Eq already has just below
                // (compile_text_eq_with_identity_fast_path / rt_string_eq) --
                // previously only Eq/NotEq special-cased text operands here;
                // Lt/Gt/LtEq/GtEq fell straight into the raw-integer icmp arm
                // below, comparing string HANDLE/pointer values instead of
                // content (e.g. `"foo" < "bar"` was address-dependent, not
                // alphabetical). rt_text_cmp_any (runtime_native.c) returns a
                // strcmp-style signed result; compare that against 0 with the
                // requested predicate. See
                // doc/08_tracking/bug/sspec_test_path_false_green_undercount_2026-07-20.md.
                //
                // P0 follow-up (2026-08-01): the guard was `&&`, so it only
                // fired when BOTH vregs were statically TypeId::STRING. A
                // runtime-produced text (e.g. a `.substring()` result, whose
                // vreg type is not threaded) made the guard fail and dropped
                // the whole comparison back into the raw-pointer icmp arm --
                // reintroducing exactly the address-ordering defect this arm
                // exists to prevent, silently and only under the JIT. Simple
                // is statically typed, so one side being known text is enough
                // to prove the comparison is a text comparison; rt_text_cmp_any
                // normalizes tagged-or-raw on both sides anyway. See
                // doc/08_tracking/bug/jit_text_ordering_pointer_compare_2026-08-01.md.
                let cmp = call_runtime_2(ctx, builder, "rt_text_cmp_any", lhs, rhs);
                let zero = builder.ins().iconst(types::I64, 0);
                let cc = match op {
                    BinOp::Lt => IntCC::SignedLessThan,
                    BinOp::Gt => IntCC::SignedGreaterThan,
                    BinOp::LtEq => IntCC::SignedLessThanOrEqual,
                    BinOp::GtEq => IntCC::SignedGreaterThanOrEqual,
                    _ => unreachable!(),
                };
                let cmp_i8 = builder.ins().icmp(cc, cmp, zero);
                ensure_i64(builder, cmp_i8)
            } else if ordering_needs_dynamic_cmp(
                ctx.vreg_types.get(&left_vreg).copied(),
                ctx.vreg_types.get(&right_vreg).copied(),
            ) {
                // Explicitly typed Any values need tag-aware ordering when
                // neither operand is proven numeric. Missing VReg type
                // metadata is not Any: call results can be raw i64 values
                // whose types were not threaded to this backend. Sending
                // those raw values through rt_native_cmp can misread low bits
                // as a legacy inline-float tag. This dispatch rule matches the
                // LLVM backend's ordering_needs_dynamic_cmp contract.
                // rt_native_cmp returns a strcmp-style signed result for
                // dynamic string/value ordering.
                let cmp = call_runtime_2(ctx, builder, "rt_native_cmp", lhs, rhs);
                let zero = builder.ins().iconst(types::I64, 0);
                let cc = match op {
                    BinOp::Lt => IntCC::SignedLessThan,
                    BinOp::Gt => IntCC::SignedGreaterThan,
                    BinOp::LtEq => IntCC::SignedLessThanOrEqual,
                    BinOp::GtEq => IntCC::SignedGreaterThanOrEqual,
                    _ => unreachable!(),
                };
                let cmp_i8 = builder.ins().icmp(cc, cmp, zero);
                ensure_i64(builder, cmp_i8)
            } else {
                // Native integer comparison. Works correctly for raw untagged
                // integers (which is what native codegen uses). String ordering
                // via < > operators is handled by the vreg_is_text arm above.
                let rhs_signed = vreg_is_signed(ctx, right_vreg);
                let use_unsigned = lhs_signed == Some(false) || rhs_signed == Some(false);
                // selfhosted_u64_divide_and_order_signed_2026-12-23: a signed
                // value against an unsigned one (`a: i64 < b: u64`) must order
                // by value, not by bit pattern: a negative signed side is below
                // every unsigned value. An integer literal is typed i64 but
                // stands for a u64 beside one (`x < 18446744073709551615`), so
                // only a non-literal signed operand (literal_int_vregs) takes
                // this path.
                let mixed_signed_lhs =
                    lhs_signed == Some(true) && rhs_signed == Some(false) && !ctx.literal_vregs.contains(&left_vreg);
                let mixed_signed_rhs =
                    lhs_signed == Some(false) && rhs_signed == Some(true) && !ctx.literal_vregs.contains(&right_vreg);
                if mixed_signed_lhs || mixed_signed_rhs {
                    let lhs = ensure_i64_typed(builder, pre_lhs, Some(mixed_signed_lhs));
                    let rhs = ensure_i64_typed(builder, pre_rhs, Some(mixed_signed_rhs));
                    let ucc = match op {
                        BinOp::Lt => IntCC::UnsignedLessThan,
                        BinOp::Gt => IntCC::UnsignedGreaterThan,
                        BinOp::LtEq => IntCC::UnsignedLessThanOrEqual,
                        BinOp::GtEq => IntCC::UnsignedGreaterThanOrEqual,
                        _ => unreachable!(),
                    };
                    let ucmp = builder.ins().icmp(ucc, lhs, rhs);
                    let signed_side = if mixed_signed_lhs { lhs } else { rhs };
                    // A negative signed operand is below every unsigned value:
                    // true when that makes the comparison hold (`s < u`,
                    // `s <= u`, `u > s`, `u >= s`), false when it makes it fail.
                    let holds_if_signed_negative = matches!(
                        (op, mixed_signed_lhs),
                        (BinOp::Lt | BinOp::LtEq, true) | (BinOp::Gt | BinOp::GtEq, false)
                    );
                    let cmp_i8 = if holds_if_signed_negative {
                        // negative signed side => comparison holds
                        let neg = builder.ins().icmp_imm(IntCC::SignedLessThan, signed_side, 0);
                        builder.ins().bor(neg, ucmp)
                    } else {
                        // negative signed side => comparison fails
                        let non_neg = builder.ins().icmp_imm(IntCC::SignedGreaterThanOrEqual, signed_side, 0);
                        builder.ins().band(non_neg, ucmp)
                    };
                    return Ok(ensure_i64(builder, cmp_i8));
                }
                let lhs = ensure_i64_typed(builder, pre_lhs, Some(!use_unsigned));
                let rhs = ensure_i64_typed(builder, pre_rhs, Some(!use_unsigned));
                let cc = match (op, use_unsigned) {
                    (BinOp::Lt, true) => IntCC::UnsignedLessThan,
                    (BinOp::Gt, true) => IntCC::UnsignedGreaterThan,
                    (BinOp::LtEq, true) => IntCC::UnsignedLessThanOrEqual,
                    (BinOp::GtEq, true) => IntCC::UnsignedGreaterThanOrEqual,
                    (BinOp::Lt, false) => IntCC::SignedLessThan,
                    (BinOp::Gt, false) => IntCC::SignedGreaterThan,
                    (BinOp::LtEq, false) => IntCC::SignedLessThanOrEqual,
                    (BinOp::GtEq, false) => IntCC::SignedGreaterThanOrEqual,
                    _ => unreachable!(),
                };
                let cmp_i8 = builder.ins().icmp(cc, lhs, rhs);
                ensure_i64(builder, cmp_i8)
            }
        }
        BinOp::Eq => {
            if is_float {
                // Use native float equality
                let cmp_i8 = builder.ins().fcmp(FloatCC::Equal, lhs, rhs);
                ensure_i64(builder, cmp_i8)
            } else if vreg_is_text(ctx, left_vreg) && vreg_is_text(ctx, right_vreg) {
                compile_text_eq_with_identity_fast_path(ctx, builder, lhs, rhs)
            } else if vreg_is_native_equality_scalar(ctx, left_vreg) && vreg_is_native_equality_scalar(ctx, right_vreg)
            {
                if let Some(cmp) =
                    compile_mixed_sign_equality(ctx, builder, true, pre_lhs, pre_rhs, left_vreg, right_vreg)
                {
                    cmp
                } else {
                    let use_unsigned =
                        vreg_is_signed(ctx, left_vreg) == Some(false) || vreg_is_signed(ctx, right_vreg) == Some(false);
                    let lhs = ensure_i64_typed(builder, lhs, Some(!use_unsigned));
                    let rhs = ensure_i64_typed(builder, rhs, Some(!use_unsigned));
                    let cmp_i8 = builder.ins().icmp(IntCC::Equal, lhs, rhs);
                    ensure_i64(builder, cmp_i8)
                }
            } else {
                // Use rt_native_eq for safe equality of native codegen values.
                // Handles both raw untagged integers (icmp fast path) and
                // tagged heap strings (content comparison via rt_value_eq).
                call_runtime_2(ctx, builder, "rt_native_eq", lhs, rhs)
            }
        }
        BinOp::NotEq => {
            if is_float {
                // Use native float inequality
                let cmp_i8 = builder.ins().fcmp(FloatCC::NotEqual, lhs, rhs);
                ensure_i64(builder, cmp_i8)
            } else if vreg_is_text(ctx, left_vreg) && vreg_is_text(ctx, right_vreg) {
                let eq = compile_text_eq_with_identity_fast_path(ctx, builder, lhs, rhs);
                let zero = builder.ins().iconst(types::I64, 0);
                let neq = builder.ins().icmp(IntCC::Equal, eq, zero);
                ensure_i64(builder, neq)
            } else if vreg_is_native_equality_scalar(ctx, left_vreg) && vreg_is_native_equality_scalar(ctx, right_vreg)
            {
                if let Some(cmp) =
                    compile_mixed_sign_equality(ctx, builder, false, pre_lhs, pre_rhs, left_vreg, right_vreg)
                {
                    cmp
                } else {
                    let use_unsigned =
                        vreg_is_signed(ctx, left_vreg) == Some(false) || vreg_is_signed(ctx, right_vreg) == Some(false);
                    let lhs = ensure_i64_typed(builder, lhs, Some(!use_unsigned));
                    let rhs = ensure_i64_typed(builder, rhs, Some(!use_unsigned));
                    let cmp_i8 = builder.ins().icmp(IntCC::NotEqual, lhs, rhs);
                    ensure_i64(builder, cmp_i8)
                }
            } else {
                // Use rt_native_neq for safe inequality of native codegen values.
                call_runtime_2(ctx, builder, "rt_native_neq", lhs, rhs)
            }
        }
        BinOp::Is => {
            // Identity comparison - bitcast floats to i64 for bit-level equality
            let li = ensure_i64(builder, lhs);
            let ri = ensure_i64(builder, rhs);
            let result = builder.ins().icmp(IntCC::Equal, li, ri);
            ensure_i64(builder, result)
        }
        BinOp::In | BinOp::NotIn => {
            // The membership needle MUST be boxed exactly the way `.contains()`
            // boxes it (see instr/methods.rs, the `("Array", "contains")` arm):
            // `rt_contains` compares array elements with `rt_value_eq` against a
            // tagged `RuntimeValue`, and looks a dict key up by its tagged hash.
            // Passing the raw i64 here made every non-heap needle miss, so
            // `2 in [1, 2, 3]` and `1 in {1: 10}` returned FALSE for a present
            // member while `nums.contains(2)` returned true.
            //
            // Use the PRE-COERCE operands: `coerce_binop_operands` promotes the
            // other side to float when either side is float, which would turn
            // the collection pointer into an f64 for `2.5 in floats`.
            let needle_pre = if pre_lhs_is_int {
                ensure_i64_typed(builder, pre_lhs, lhs_signed)
            } else {
                pre_lhs
            };
            let needle = methods::wrap_value(ctx, builder, left_vreg, needle_pre);
            let collection = ensure_i64(builder, pre_rhs);
            let contains_raw = call_runtime_2(ctx, builder, "rt_contains", collection, needle);
            let result = ensure_i64(builder, contains_raw);
            if matches!(op, BinOp::NotIn) {
                // Negate the same way `BinOp::NotEq` does (icmp against zero),
                // not with `bxor(result, 1)`: `rt_contains` returns a u8 whose
                // upper return-register bits are not guaranteed clear, so xor
                // could leave a value that is neither 0 nor 1.
                let zero = builder.ins().iconst(types::I64, 0);
                let negated = builder.ins().icmp(IntCC::Equal, result, zero);
                ensure_i64(builder, negated)
            } else {
                result
            }
        }
        BinOp::And | BinOp::AndSuspend => {
            let lhs_bool = if is_float {
                let zero_f = if lhs_type == types::F32 {
                    builder.ins().f32const(0.0)
                } else {
                    builder.ins().f64const(0.0)
                };
                builder.ins().fcmp(FloatCC::NotEqual, lhs, zero_f)
            } else {
                builder.ins().icmp_imm(IntCC::NotEqual, lhs, 0)
            };
            let rhs_type = builder.func.dfg.value_type(rhs);
            let rhs_is_float = rhs_type == types::F32 || rhs_type == types::F64;
            let rhs_bool = if rhs_is_float {
                let zero_f = if rhs_type == types::F32 {
                    builder.ins().f32const(0.0)
                } else {
                    builder.ins().f64const(0.0)
                };
                builder.ins().fcmp(FloatCC::NotEqual, rhs, zero_f)
            } else {
                builder.ins().icmp_imm(IntCC::NotEqual, rhs, 0)
            };
            let result = builder.ins().band(lhs_bool, rhs_bool);
            ensure_i64(builder, result)
        }
        BinOp::Or | BinOp::OrSuspend => {
            let lhs_bool = if is_float {
                let zero_f = if lhs_type == types::F32 {
                    builder.ins().f32const(0.0)
                } else {
                    builder.ins().f64const(0.0)
                };
                builder.ins().fcmp(FloatCC::NotEqual, lhs, zero_f)
            } else {
                builder.ins().icmp_imm(IntCC::NotEqual, lhs, 0)
            };
            let rhs_type = builder.func.dfg.value_type(rhs);
            let rhs_is_float = rhs_type == types::F32 || rhs_type == types::F64;
            let rhs_bool = if rhs_is_float {
                let zero_f = if rhs_type == types::F32 {
                    builder.ins().f32const(0.0)
                } else {
                    builder.ins().f64const(0.0)
                };
                builder.ins().fcmp(FloatCC::NotEqual, rhs, zero_f)
            } else {
                builder.ins().icmp_imm(IntCC::NotEqual, rhs, 0)
            };
            let result = builder.ins().bor(lhs_bool, rhs_bool);
            ensure_i64(builder, result)
        }
        BinOp::Pow => {
            if is_float {
                // Float power via libm pow (rt_math_pow, real f64 ABI). The old
                // integer-exponent fmul loop truncated fractional exponents:
                // `x ** 0.5` compiled to x**0 == 1.0 (broke math_sqrt under JIT).
                let rhs_type = builder.func.dfg.value_type(rhs);
                let lhs_f64 = if lhs_type == types::F32 {
                    builder.ins().fpromote(types::F64, lhs)
                } else {
                    lhs
                };
                let rhs_f64 = if rhs_type == types::F32 {
                    builder.ins().fpromote(types::F64, rhs)
                } else if rhs_type.is_float() {
                    rhs
                } else {
                    int_to_float(builder, rhs, types::F64, rhs_signed)
                };
                let res = call_runtime_2(ctx, builder, "rt_math_pow", lhs_f64, rhs_f64);
                if lhs_type == types::F32 {
                    builder.ins().fdemote(types::F32, res)
                } else {
                    res
                }
            } else {
                let unsigned_exp = vreg_is_signed(ctx, right_vreg) == Some(false);
                if !ctx.fam_arrays && !unsigned_exp {
                    // A negative integer exponent is a runtime error, as on the
                    // interpreter; the loop below used to run zero times and
                    // answer 1. Sandboxed modules leave through `before_fatal`.
                    let neg_block = builder.create_block();
                    let pow_entry = builder.create_block();
                    builder.set_cold_block(neg_block);
                    let is_neg = builder.ins().icmp_imm(IntCC::SignedLessThan, rhs, 0);
                    builder.ins().brif(is_neg, neg_block, &[], pow_entry, &[]);
                    builder.switch_to_block(neg_block);
                    builder.seal_block(neg_block);
                    if emit_runtime_error_report(ctx, builder, "rt_trap_negative_exponent", &[]) {
                        builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(15));
                    }
                    builder.switch_to_block(pow_entry);
                    builder.seal_block(pow_entry);
                }
                // By squaring: at most 64 rounds, wrapping like the interpreter.
                let loop_header = builder.create_block();
                let loop_body = builder.create_block();
                let loop_exit = builder.create_block();

                builder.append_block_param(loop_header, types::I64);
                builder.append_block_param(loop_header, types::I64);
                builder.append_block_param(loop_header, types::I64);
                builder.append_block_param(loop_exit, types::I64);

                let one = builder.ins().iconst(types::I64, 1);
                builder.ins().jump(loop_header, &[one, lhs, rhs]);

                builder.switch_to_block(loop_header);
                let result_param = builder.block_params(loop_header)[0];
                let square_param = builder.block_params(loop_header)[1];
                let exp_param = builder.block_params(loop_header)[2];
                let more = if unsigned_exp {
                    IntCC::NotEqual
                } else {
                    IntCC::SignedGreaterThan
                };
                let cond = builder.ins().icmp_imm(more, exp_param, 0);
                builder.ins().brif(cond, loop_body, &[], loop_exit, &[result_param]);
                builder.seal_block(loop_body);
                builder.seal_block(loop_exit);

                builder.switch_to_block(loop_body);
                let odd = builder.ins().band_imm(exp_param, 1);
                let product = builder.ins().imul(result_param, square_param);
                let new_result = builder.ins().select(odd, product, result_param);
                let new_square = builder.ins().imul(square_param, square_param);
                let new_exp = builder.ins().ushr_imm(exp_param, 1);
                builder.ins().jump(loop_header, &[new_result, new_square, new_exp]);
                builder.seal_block(loop_header);

                builder.switch_to_block(loop_exit);
                builder.block_params(loop_exit)[0]
            }
        }
        BinOp::MatMul => {
            // Matrix multiplication (@) - Simple Math #1930-#1939
            // Codegen requires runtime library support for dynamic array operations
            // Use interpreter mode (default) for full matrix multiplication support
            return Err(
                "Matrix multiplication (@) requires runtime library, use interpreter mode (already implemented)"
                    .to_string(),
            );
        }
        BinOp::PipeForward => {
            // Pipe forward requires function call at runtime
            return Err("Pipe forward (|>) requires interpreter mode for function dispatch".to_string());
        }
        BinOp::Parallel => {
            // Parallel execution requires async runtime
            return Err("Parallel operator (//) requires interpreter mode for concurrent execution".to_string());
        }
        BinOp::Compose => {
            // Function composition (>>) should be desugared to lambda before codegen
            return Err("Compose operator (>>) should be desugared before native codegen".to_string());
        }
        BinOp::LayerConnect => {
            // Layer connect (~>) requires ML runtime
            return Err("Layer connect operator (~>) requires ML runtime support".to_string());
        }
    };
    if !is_float {
        if let Some((narrow_ty, signed)) = narrow_arith_width(ctx, builder, op, pre_lhs, pre_rhs, left_vreg, right_vreg)
        {
            let reduced = builder.ins().ireduce(narrow_ty, val);
            return Ok(if signed {
                builder.ins().sextend(types::I64, reduced)
            } else {
                builder.ins().uextend(types::I64, reduced)
            });
        }
    }
    Ok(val)
}

/// Declared width a narrow integer `+ - * / ** <<` must wrap to, as
/// `(cranelift type, signed)`, or `None` to keep the i64 result.
///
/// Every integer op above is computed in i64, so a narrow result only wrapped
/// when it happened to pass through a narrowing `Store` into a typed local:
/// `val n = m + 1` wrapped while `(k - 1).to_text()` did not
/// (`i32::MIN - 1` printed `-2147483649`). This mirrors the interpreter's
/// static-width rule (`interpreter/expr/ops.rs::static_int_width`): both
/// operands share one narrow width, or one is narrow and the other is an
/// untyped literal (an `iconst` here). For unsigned widths the literal must
/// also fit, as in `uint_arith_wrap_width` (`18u8 * 65536` stays wide).
/// doc/08_tracking/bug/seed_i32_overflow_interp_vs_jit_divergence_2026-11-05.md
fn narrow_arith_width<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &FunctionBuilder,
    op: BinOp,
    lhs: cranelift_codegen::ir::Value,
    rhs: cranelift_codegen::ir::Value,
    left_vreg: VReg,
    right_vreg: VReg,
) -> Option<(cranelift_codegen::ir::Type, bool)> {
    let width_of = |vreg: VReg| -> Option<(cranelift_codegen::ir::Type, bool, u32)> {
        match ctx.vreg_types.get(&vreg).copied()? {
            TypeId::I8 => Some((types::I8, true, 8)),
            TypeId::I16 => Some((types::I16, true, 16)),
            TypeId::I32 => Some((types::I32, true, 32)),
            TypeId::U8 => Some((types::I8, false, 8)),
            TypeId::U16 => Some((types::I16, false, 16)),
            TypeId::U32 => Some((types::I32, false, 32)),
            _ => None,
        }
    };
    let literal = |v: cranelift_codegen::ir::Value| -> Option<i64> {
        let dfg = &builder.func.dfg;
        let cranelift_codegen::ir::ValueDef::Result(inst, _) = dfg.value_def(v) else {
            return None;
        };
        match dfg.insts[inst] {
            cranelift_codegen::ir::InstructionData::UnaryImm {
                opcode: cranelift_codegen::ir::Opcode::Iconst,
                imm,
            } => Some(imm.bits()),
            _ => None,
        }
    };
    let (narrow, other_vreg, other_value) = match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Pow => match (width_of(left_vreg), width_of(right_vreg)) {
            (Some(l), Some(r)) => return (l == r).then_some((l.0, l.1)),
            (Some(l), None) => (l, right_vreg, rhs),
            (None, Some(r)) => (r, left_vreg, lhs),
            (None, None) => return None,
        },
        // A shift has the type of its left operand; the count is any int.
        // HIR types `u8 << n` and `u16 << n` as i64 (`b0 << 8 | b1`), so those
        // keep the i64 result.
        BinOp::ShiftLeft => {
            return width_of(left_vreg)
                .filter(|&(_, signed, bits)| signed || bits == 32)
                .map(|(ty, signed, _)| (ty, signed))
        }
        _ => return None,
    };
    let (ty, signed, bits) = narrow;
    if !matches!(ctx.vreg_types.get(&other_vreg).copied(), None | Some(TypeId::I64)) {
        return None;
    }
    let imm = literal(other_value)?;
    if !signed && !(imm >= 0 && (imm as u64) < (1u64 << bits)) {
        return None;
    }
    Some((ty, signed))
}

/// Compile built-in I/O function calls (print, println, eprint, eprintln, etc.)
/// Returns Some(result_value) if the function was handled, None if not a built-in I/O function.
pub(crate) fn compile_builtin_io_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    args: &[VReg],
    _dest: &Option<VReg>,
) -> InstrResult<Option<cranelift_codegen::ir::Value>> {
    match func_name {
        "input" | "spl_input" => {
            // Read a line from stdin
            let read_fn = "rt_read_stdin_line";
            if let Some(&func_id) = ctx.runtime_funcs.get(read_fn) {
                let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
                let call = adapted_call(builder, func_ref, &[]);
                let result = builder.inst_results(call)[0];
                return Ok(Some(result));
            }
            let nil = builder.ins().iconst(types::I64, 0);
            Ok(Some(nil))
        }
        "int" | "i64" => {
            // Convert string to integer: calls rt_string_to_int_lenient (returns
            // raw i64), then re-box as RuntimeValue via rt_value_int. Task #118:
            // the generic int(x) builtin is a TOTAL, non-erroring, leading-digit
            // -prefix parse ("4.2" -> 4, "abc"/"" -> 0) — distinct from the
            // stricter whole-string rt_string_to_int used by .to_int()/.parse_int().
            if args.is_empty() {
                let zero = builder.ins().iconst(types::I64, 0);
                return Ok(Some(zero));
            }
            let arg_val = match ctx.vreg_values.get(&args[0]) {
                Some(&v) => v,
                None => builder.ins().iconst(types::I64, 0),
            };
            // Call rt_string_to_int_lenient to get raw i64
            if let Some(&to_int_id) = ctx.runtime_funcs.get("rt_string_to_int_lenient") {
                let to_int_ref = ctx.module.declare_func_in_func(to_int_id, builder.func);
                let call = adapted_call(builder, to_int_ref, &[arg_val]);
                let raw_int = builder.inst_results(call)[0];
                // Re-box as RuntimeValue via rt_value_int
                if let Some(&value_int_id) = ctx.runtime_funcs.get("rt_value_int") {
                    let value_int_ref = ctx.module.declare_func_in_func(value_int_id, builder.func);
                    let call2 = adapted_call(builder, value_int_ref, &[raw_int]);
                    let result = builder.inst_results(call2)[0];
                    return Ok(Some(result));
                }
                return Ok(Some(raw_int));
            }
            let zero = builder.ins().iconst(types::I64, 0);
            Ok(Some(zero))
        }
        "str" | "to_string" | "to_text" => {
            // Convert value to string: calls rt_to_string directly.
            // Arguments should already be RuntimeValues (tagged ints, heap strings, etc.)
            if args.is_empty() {
                let nil = builder.ins().iconst(types::I64, 0);
                return Ok(Some(nil));
            }
            let arg_val = match ctx.vreg_values.get(&args[0]) {
                Some(&v) => v,
                None => builder.ins().iconst(types::I64, 0),
            };
            if let Some(&to_str_id) = ctx.runtime_funcs.get("rt_to_string") {
                let to_str_ref = ctx.module.declare_func_in_func(to_str_id, builder.func);
                let call = adapted_call(builder, to_str_ref, &[arg_val]);
                let result = builder.inst_results(call)[0];
                return Ok(Some(result));
            }
            let nil = builder.ins().iconst(types::I64, 0);
            Ok(Some(nil))
        }
        "print" | "println" | "eprint" | "eprintln" | "print_raw" | "eprint_raw" | "spl_print" | "spl_println"
        | "spl_eprint" | "spl_eprintln" | "spl_print_raw" | "spl_eprint_raw" => {
            // Determine which runtime function to use
            // Note: In Simple, 'print' adds a newline (Python 3 convention)
            // print_raw prints without newline
            // Accepts both bare names and spl_ prefixed names (safe symbol exports).
            let (print_value_fn, print_str_fn) = match func_name {
                "print" | "spl_print" => ("rt_println_value", "rt_println_str"),
                "println" | "spl_println" => ("rt_println_value", "rt_println_str"),
                "print_raw" | "spl_print_raw" => ("rt_print_value", "rt_print_str"),
                // `eprint` appends a newline like `print` (interpreter
                // `interpreter_extern/io/print.rs::eprint`); `eprint_raw` does not.
                "eprint" | "spl_eprint" => ("rt_eprintln_value", "rt_eprintln_str"),
                "eprintln" | "spl_eprintln" => ("rt_eprintln_value", "rt_eprintln_str"),
                "eprint_raw" | "spl_eprint_raw" => ("rt_eprint_value", "rt_eprint_str"),
                _ => unreachable!(),
            };

            // For each argument, call the appropriate print function
            for (i, arg) in args.iter().enumerate() {
                // Add space between arguments (except first)
                if i > 0 {
                    // Print a space separator
                    let space_data_id = declare_named_bytes(ctx, b" ")?;
                    let space_gv = ctx.module.declare_data_in_func(space_data_id, builder.func);
                    let space_ptr = builder.ins().global_value(types::I64, space_gv);
                    let space_len = builder.ins().iconst(types::I64, 1);

                    // Use the base print_str function (not println) for space separator
                    let base_str_fn = match func_name {
                        "print" | "spl_print" => "rt_print_str",
                        "println" | "spl_println" => "rt_print_str",
                        "eprint" | "spl_eprint" | "eprintln" | "spl_eprintln" => "rt_eprint_str",
                        _ => print_str_fn,
                    };
                    call_runtime_2_void(ctx, builder, base_str_fn, space_ptr, space_len);
                }

                // Print the argument value using rt_print_value / rt_println_value
                // For the last arg of print/println/eprintln, use the ln variant
                let is_last = i == args.len() - 1;
                let fn_to_use = if is_last
                    && matches!(
                        func_name,
                        "print"
                            | "println"
                            | "eprint"
                            | "eprintln"
                            | "spl_print"
                            | "spl_println"
                            | "spl_eprint"
                            | "spl_eprintln"
                    ) {
                    print_value_fn
                } else {
                    // Use non-newline variant for intermediate args
                    match func_name {
                        "print" | "spl_print" => "rt_print_value",
                        "println" | "spl_println" => "rt_print_value",
                        "eprint" | "spl_eprint" | "eprintln" | "spl_eprintln" => "rt_eprint_value",
                        _ => print_value_fn,
                    }
                };

                let arg_val = match ctx.vreg_values.get(arg) {
                    Some(&v) => v,
                    None => return Err(format!("print: arg vreg {:?} not found", arg)),
                };
                call_runtime_1_void(ctx, builder, fn_to_use, arg_val);
            }

            // Handle empty print (just prints nothing or newline)
            if args.is_empty()
                && matches!(
                    func_name,
                    "print"
                        | "println"
                        | "eprint"
                        | "eprintln"
                        | "spl_print"
                        | "spl_println"
                        | "spl_eprint"
                        | "spl_eprintln"
                )
            {
                // Print just a newline
                let newline_data_id = declare_named_bytes(ctx, b"\n")?;
                let newline_gv = ctx.module.declare_data_in_func(newline_data_id, builder.func);
                let newline_ptr = builder.ins().global_value(types::I64, newline_gv);
                let newline_len = builder.ins().iconst(types::I64, 1);

                let base_str_fn = if matches!(func_name, "print" | "println" | "spl_print" | "spl_println") {
                    "rt_print_str"
                } else {
                    "rt_eprint_str"
                };
                call_runtime_2_void(ctx, builder, base_str_fn, newline_ptr, newline_len);
            }

            // Return nil (0) for void functions
            let nil = builder.ins().iconst(types::I64, 0);
            Ok(Some(nil))
        }
        // Not a built-in I/O function
        _ => Ok(None),
    }
}

pub(crate) fn compile_interp_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    func_name: &str,
    args: &[VReg],
    boxed_result: bool,
) -> InstrResult<()> {
    let argc = builder.ins().iconst(types::I64, args.len() as i64);
    let argv = if args.is_empty() {
        builder.ins().iconst(types::I64, 0)
    } else {
        let byte_len = builder.ins().iconst(types::I64, (args.len() * 8) as i64);
        call_runtime_1(ctx, builder, "rt_alloc", byte_len)
    };

    for (index, arg) in args.iter().enumerate() {
        let mut arg_val = match ctx.vreg_values.get(arg) {
            Some(&v) => v,
            None => return Err(format!("interp_call: arg vreg {:?} not found", arg)),
        };
        match ctx.vreg_types.get(arg).copied() {
            Some(TypeId::BOOL) => {
                arg_val = call_runtime_1(ctx, builder, "rt_value_bool", arg_val);
            }
            Some(TypeId::I8 | TypeId::I16 | TypeId::I32) => {
                if builder.func.dfg.value_type(arg_val) != types::I64 {
                    arg_val = builder.ins().sextend(types::I64, arg_val);
                }
                arg_val = call_runtime_1(ctx, builder, "rt_value_int", arg_val);
            }
            Some(TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::CHAR) => {
                if builder.func.dfg.value_type(arg_val) != types::I64 {
                    arg_val = builder.ins().uextend(types::I64, arg_val);
                }
                arg_val = call_runtime_1(ctx, builder, "rt_value_int", arg_val);
            }
            Some(TypeId::I64 | TypeId::U64) => {
                arg_val = call_runtime_1(ctx, builder, "rt_value_int", arg_val);
            }
            Some(TypeId::F32 | TypeId::F64) => {
                if builder.func.dfg.value_type(arg_val) == types::F32 {
                    arg_val = builder.ins().fpromote(types::F64, arg_val);
                }
                arg_val = call_runtime_1(ctx, builder, "rt_value_float", arg_val);
            }
            _ => {}
        }
        builder.ins().store(MemFlags::new(), arg_val, argv, (index * 8) as i32);
    }

    let (name_ptr, name_len) = create_string_constant(ctx, builder, func_name)?;

    let result = call_runtime_4(ctx, builder, "rt_interp_call", name_ptr, name_len, argc, argv);

    if let Some(d) = dest {
        // rt_interp_call returns a boxed RuntimeValue. Extern declarations
        // routed here by the hybrid transform (JIT-unresolvable rt_*/spl_*
        // symbols, e.g. rt_torch_cuda_available() -> bool in a torch-less
        // build) have raw scalar/handle destinations, so unbox — otherwise a
        // NaN-boxed `false` reads as truthy in compiled conditions. Call
        // dests carry no entry in vreg_types, so the SFFI naming convention
        // is the reliable signal here.
        //
        // EXCEPTION: when the callee's declared return type is a heap/composite
        // value (tuple/text/array — `boxed_result`), unboxing to a raw i64
        // strips the NaN-box tag and corrupts the downstream `rt_tuple_get` /
        // `rt_string_*` reads. Keep those boxed so compiled consumers (e.g.
        // `val (a,b,c) = rt_http_request(...)`) read them correctly. Scalar
        // returns keep the historical unbox unchanged.
        let runtime_only = func_name.strip_prefix(crate::mir::hybrid::RUNTIME_ONLY_BRIDGE_PREFIX);
        let func_name = runtime_only.unwrap_or(func_name);
        let is_extern_bridge = runtime_only.is_some() || func_name.starts_with("rt_") || func_name.starts_with("spl_");
        // Direct Win64 ABI externs (GetProcessHeap/HeapAlloc/CreateProcessW/...)
        // carry no rt_/spl_ prefix but declare raw scalar i64 destinations
        // (pointers/DWORDs) exactly like the rt_*/spl_ bridge family. Without
        // this their InterpCall result stays a boxed RuntimeValue and JIT'd
        // callers read the tagged word as a raw pointer (segfaulted inside
        // RtlAllocateHeap when path_identity.spl passed the boxed GetProcessHeap
        // result into HeapAlloc).
        #[cfg(windows)]
        let is_extern_bridge =
            is_extern_bridge || crate::interpreter::interpreter_extern::windows_abi::is_supported_name(func_name);
        let keep_boxed_result = boxed_result || interp_call_keeps_boxed_result(func_name);
        let value = if !keep_boxed_result
            && (ctx.vreg_types.get(d).copied() == Some(TypeId::F64) || interp_call_returns_f64(func_name))
        {
            call_runtime_1(ctx, builder, "rt_value_as_float", result)
        } else if !keep_boxed_result && ctx.vreg_types.get(d).copied() == Some(TypeId::F32) {
            let wide = call_runtime_1(ctx, builder, "rt_value_as_float", result);
            builder.ins().fdemote(types::F32, wide)
        } else if !keep_boxed_result && (is_extern_bridge || vreg_is_native_equality_scalar(ctx, *d)) {
            call_runtime_1(ctx, builder, "rt_value_raw_i64", result)
        } else {
            result
        };
        ctx.vreg_values.insert(*d, value);
    }
    Ok(())
}

#[cfg(test)]
mod ordering_dispatch_tests {
    use super::{coerce_binop_operands, div_mod_is_unsigned, int_to_float, ordering_needs_dynamic_cmp};
    use crate::hir::TypeId;
    use cranelift_codegen::ir::{types, AbiParam, Function, InstBuilder, Signature};
    use cranelift_codegen::isa::CallConv;
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

    #[test]
    fn only_explicit_any_selects_tag_aware_ordering_for_untyped_values() {
        assert!(ordering_needs_dynamic_cmp(Some(TypeId::ANY), None));
        assert!(ordering_needs_dynamic_cmp(Some(TypeId::ANY), Some(TypeId::ANY)));
        assert!(!ordering_needs_dynamic_cmp(None, Some(TypeId::I64)));
        assert!(!ordering_needs_dynamic_cmp(Some(TypeId::I64), None));
        assert!(!ordering_needs_dynamic_cmp(None, None));
        assert!(!ordering_needs_dynamic_cmp(Some(TypeId::ANY), Some(TypeId::I64)));
    }

    #[test]
    fn div_mod_narrow_unsigned_beside_signed_uses_signed_64bit() {
        // Narrow unsigned beside signed widens by value and divides signed.
        assert!(!div_mod_is_unsigned(Some(TypeId::I64), Some(TypeId::U32)));
        assert!(!div_mod_is_unsigned(Some(TypeId::U32), Some(TypeId::I64)));
        assert!(!div_mod_is_unsigned(Some(TypeId::I64), Some(TypeId::U16)));
        assert!(!div_mod_is_unsigned(Some(TypeId::U16), Some(TypeId::I64)));
        assert!(!div_mod_is_unsigned(Some(TypeId::I64), Some(TypeId::U8)));
        assert!(!div_mod_is_unsigned(Some(TypeId::U8), Some(TypeId::I64)));
        assert!(!div_mod_is_unsigned(Some(TypeId::I32), Some(TypeId::U32)));
        assert!(!div_mod_is_unsigned(Some(TypeId::U32), Some(TypeId::I32)));
        assert!(!div_mod_is_unsigned(Some(TypeId::I64), Some(TypeId::I64)));
        assert!(!div_mod_is_unsigned(None, Some(TypeId::U32)));

        // Both unsigned or either side u64 stays unsigned.
        assert!(div_mod_is_unsigned(Some(TypeId::U32), Some(TypeId::U32)));
        assert!(div_mod_is_unsigned(Some(TypeId::U8), Some(TypeId::U16)));
        assert!(div_mod_is_unsigned(Some(TypeId::U64), Some(TypeId::U64)));
        assert!(div_mod_is_unsigned(Some(TypeId::U64), Some(TypeId::I64)));
        assert!(div_mod_is_unsigned(Some(TypeId::I64), Some(TypeId::U64)));
        assert!(div_mod_is_unsigned(Some(TypeId::U64), Some(TypeId::U8)));
        assert!(div_mod_is_unsigned(Some(TypeId::U8), Some(TypeId::U64)));
    }

    fn build_coerce_clif(
        lhs_ty: types::Type,
        rhs_ty: types::Type,
        lhs_signed: Option<bool>,
        rhs_signed: Option<bool>,
        widen_f32_for_int: bool,
    ) -> String {
        let mut sig = Signature::new(CallConv::SystemV);
        sig.params.push(AbiParam::new(lhs_ty));
        sig.params.push(AbiParam::new(rhs_ty));
        sig.returns.push(AbiParam::new(types::F64));
        let mut func = Function::with_name_signature(cranelift_codegen::ir::UserFuncName::user(0, 0), sig);
        let mut fb_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut func, &mut fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let lhs = builder.block_params(entry)[0];
        let rhs = builder.block_params(entry)[1];
        let (l, r, is_float) = coerce_binop_operands(&mut builder, lhs, rhs, lhs_signed, rhs_signed, widen_f32_for_int);
        assert!(is_float);
        let sum = builder.ins().fadd(l, r);
        let ret = if builder.func.dfg.value_type(sum) == types::F32 {
            builder.ins().fpromote(types::F64, sum)
        } else {
            sum
        };
        builder.ins().return_(&[ret]);
        builder.finalize();
        func.display().to_string()
    }

    #[test]
    fn coerce_binop_u64_beside_float_emits_fcvt_from_uint() {
        let clif_fu = build_coerce_clif(types::F64, types::I64, None, Some(false), false);
        assert!(clif_fu.contains("fcvt_from_uint"), "expected fcvt_from_uint:\n{clif_fu}");
        assert!(
            !clif_fu.contains("fcvt_from_sint"),
            "unexpected fcvt_from_sint:\n{clif_fu}"
        );

        let clif_uf = build_coerce_clif(types::I64, types::F64, Some(false), None, false);
        assert!(clif_uf.contains("fcvt_from_uint"), "expected fcvt_from_uint:\n{clif_uf}");
        assert!(
            !clif_uf.contains("fcvt_from_sint"),
            "unexpected fcvt_from_sint:\n{clif_uf}"
        );

        let clif_f32u = build_coerce_clif(types::F32, types::I64, None, Some(false), false);
        assert!(
            clif_f32u.contains("fcvt_from_uint.f32"),
            "expected fcvt_from_uint.f32:\n{clif_f32u}"
        );
    }

    #[test]
    fn coerce_binop_int_f32_comparison_widens_both_to_f64() {
        let clif_if32 = build_coerce_clif(types::I64, types::F32, Some(true), None, true);
        assert!(clif_if32.contains("fpromote.f64"), "expected fpromote.f64:\n{clif_if32}");
        assert!(
            clif_if32.contains("fcvt_from_sint.f64"),
            "expected fcvt_from_sint.f64:\n{clif_if32}"
        );
        assert!(
            !clif_if32.contains("fcvt_from_sint.f32"),
            "must not narrow i64 to f32 for comparison:\n{clif_if32}"
        );

        let clif_f32u64 = build_coerce_clif(types::F32, types::I64, None, Some(false), true);
        assert!(clif_f32u64.contains("fpromote.f64"), "expected fpromote.f64:\n{clif_f32u64}");
        assert!(
            clif_f32u64.contains("fcvt_from_uint.f64"),
            "expected fcvt_from_uint.f64:\n{clif_f32u64}"
        );
    }

    #[test]
    fn coerce_binop_narrow_signed_int_beside_float_sextends_and_uses_sint() {
        let clif = build_coerce_clif(types::I32, types::F64, Some(true), None, false);
        assert!(clif.contains("sextend.i64"), "expected sextend.i64:\n{clif}");
        assert!(clif.contains("fcvt_from_sint"), "expected fcvt_from_sint:\n{clif}");
        assert!(!clif.contains("fcvt_from_uint"), "unexpected fcvt_from_uint:\n{clif}");
    }

    #[test]
    fn int_to_float_dispatches_signedness_for_pow_and_calls() {
        let mut sig = Signature::new(CallConv::SystemV);
        sig.params.push(AbiParam::new(types::I64));
        sig.returns.push(AbiParam::new(types::F64));
        let mut func = Function::with_name_signature(cranelift_codegen::ir::UserFuncName::user(0, 1), sig);
        let mut fb_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut func, &mut fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let p = builder.block_params(entry)[0];
        let u = int_to_float(&mut builder, p, types::F64, Some(false));
        builder.ins().return_(&[u]);
        builder.finalize();
        let clif = func.display().to_string();
        assert!(clif.contains("fcvt_from_uint.f64"), "expected fcvt_from_uint:\n{clif}");
        assert!(!clif.contains("fcvt_from_sint"), "unexpected fcvt_from_sint:\n{clif}");
    }
}
