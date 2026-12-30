/// LLVM function compilation - main compile_function implementation
///
/// This module orchestrates MIR function compilation to LLVM IR by dispatching
/// instructions to specialized helper methods organized by category.
use super::LlvmBackend;
use crate::error::CompileError;
use crate::mir::MirFunction;

#[cfg(feature = "llvm")]
use inkwell::builder::Builder;
#[cfg(feature = "llvm")]
use inkwell::module::Module;
#[cfg(feature = "llvm")]
use inkwell::types::BasicTypeEnum;
#[cfg(feature = "llvm")]
use inkwell::InlineAsmDialect;

mod calls;
mod casts;
pub(in crate::codegen::llvm) use casts::{float_receiver_owner, int_cast_method_target};
mod collections;
mod consts;
mod memory;
mod inline_asm;
mod objects;

/// Type alias for vreg map
#[cfg(feature = "llvm")]
type VRegMap = std::collections::HashMap<crate::mir::VReg, inkwell::values::BasicValueEnum<'static>>;

#[cfg(feature = "llvm")]
type VRegTypes = std::collections::HashMap<crate::mir::VReg, crate::hir::TypeId>;

/// Fallback VRegMap when LLVM is not enabled
#[cfg(not(feature = "llvm"))]
type VRegMap = std::collections::HashMap<crate::mir::VReg, ()>;

/// The writers that lowering emits for the assignment `a[i] = v`.
#[cfg(feature = "llvm")]
fn is_index_store(name: &str, arg_count: usize) -> bool {
    arg_count == 3
        && matches!(
            name,
            "rt_index_set"
                | "rt_array_set_text"
                | "rt_typed_bytes_u8_set"
                | "rt_typed_f64_set"
                | "rt_typed_words_u32_set"
                | "rt_typed_words_u64_set"
                | "rt_typed_words_i64_set"
        )
}

#[cfg(feature = "llvm")]
fn unit_bits_to_type_id(bits: u8, signed: bool) -> Option<crate::hir::TypeId> {
    use crate::hir::TypeId;

    match (bits, signed) {
        (8, true) => Some(TypeId::I8),
        (16, true) => Some(TypeId::I16),
        (32, true) => Some(TypeId::I32),
        (64, true) => Some(TypeId::I64),
        (8, false) => Some(TypeId::U8),
        (16, false) => Some(TypeId::U16),
        (32, false) => Some(TypeId::U32),
        (64, false) => Some(TypeId::U64),
        _ => None,
    }
}

#[cfg(feature = "llvm")]
/// Result type of a MIR `BinOp` for the vreg type map. HIR types a binop as its
/// LEFT operand, so `k * 0.5` (int left, float right) came out I64 although
/// `compile_binop` promotes that mix to a float op: the f64 result was then
/// stored as bits in an i64 slot, and the next binop reloaded it and `sitofp`'d
/// the bits (`w * s + 1.0` = 4609434218613702656.0). An arithmetic op whose
/// left operand is an integer and right operand a float has the float type, the
/// type `compile_binop`'s mixed arm produces.
/// doc/08_tracking/bug/llvm_f64_to_int_returns_ieee_bits_2026-12-09.md
fn binop_result_type(
    op: crate::hir::BinOp,
    lhs_ty: Option<crate::hir::TypeId>,
    rhs_ty: Option<crate::hir::TypeId>,
) -> Option<crate::hir::TypeId> {
    use crate::hir::{BinOp, TypeId};

    let is_int = |ty: Option<TypeId>| {
        matches!(
            ty,
            Some(
                TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
            )
        )
    };
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod | BinOp::Pow
            if is_int(lhs_ty) && matches!(rhs_ty, Some(TypeId::F32 | TypeId::F64)) =>
        {
            rhs_ty
        }
        // `compile_binop` widens an f32 x f64 pair to f64 (`fmix_ext_*`), so
        // the result is F64 in either operand order, never the left's F32.
        // BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210.
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod | BinOp::Pow
            if matches!(
                (lhs_ty, rhs_ty),
                (Some(TypeId::F32), Some(TypeId::F64)) | (Some(TypeId::F64), Some(TypeId::F32))
            ) =>
        {
            Some(TypeId::F64)
        }
        BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::LtEq | BinOp::Gt | BinOp::GtEq => Some(TypeId::BOOL),
        BinOp::Is | BinOp::In | BinOp::NotIn => Some(TypeId::BOOL),
        BinOp::And | BinOp::Or | BinOp::AndSuspend | BinOp::OrSuspend => Some(TypeId::BOOL),
        // As HIR types it: `(b << 8) + 1` of a u8 is an i64.
        BinOp::ShiftLeft if matches!(lhs_ty, Some(TypeId::U8 | TypeId::U16)) => Some(TypeId::I64),
        _ => lhs_ty,
    }
}

/// Source-level spelling of a primitive `TypeId`, used to disambiguate method
/// symbols that share a leaf name but differ in receiver type (`f64.to_f32` vs
/// `i64.to_f32`). Returns `None` for aggregate/user types, whose `TypeId` is an
/// interned index and carries no spelling here.
#[cfg(feature = "llvm")]
fn primitive_type_symbol_name(ty: crate::hir::TypeId) -> Option<&'static str> {
    use crate::hir::TypeId;

    Some(match ty {
        TypeId::BOOL => "bool",
        TypeId::I8 => "i8",
        TypeId::I16 => "i16",
        TypeId::I32 => "i32",
        TypeId::I64 => "i64",
        TypeId::U8 => "u8",
        TypeId::U16 => "u16",
        TypeId::U32 => "u32",
        TypeId::U64 => "u64",
        TypeId::F32 => "f32",
        TypeId::F64 => "f64",
        TypeId::STRING => "string",
        TypeId::CHAR => "char",
        _ => return None,
    })
}

/// The receiver-blind LLVM method table may use the collection helper only for
/// an erased receiver. Exact/import user targets are resolved before this gate;
/// owner suffix scans are deliberately excluded because they can capture an
/// unrelated `Owner.set` and turn the method lookup into an O(calls×functions)
/// walk.
#[cfg(feature = "llvm")]
fn uses_erased_collection_set_fallback(
    receiver_ty: Option<crate::hir::TypeId>,
    method: &str,
    arg_count: usize,
) -> bool {
    method == "set"
        && arg_count == 2
        && matches!(receiver_ty, None | Some(crate::hir::TypeId::ANY))
}

#[cfg(feature = "llvm")]
fn build_vreg_types(
    func: &MirFunction,
    function_return_types: &std::collections::HashMap<String, crate::hir::TypeId>,
) -> VRegTypes {
    use crate::hir::{TypeId, UnaryOp};
    use crate::mir::MirInst;

    let mut types_map = VRegTypes::new();

    // Seed VReg(i) with param i's type ONLY when no instruction defines that
    // VReg. MIR that reaches params through their locals (LocalAddr + Load)
    // reuses v0/v1/... as ordinary temps; seeding them unconditionally left a
    // LocalAddr dest (a pointer; no arm below) typed F64, so its spill slot was
    // `double`, the address was unusable, and the Load through it lowered to
    // `0.0`. Any function with >= 2 f64 params read its first param as 0.0 and
    // LLVM folded the resulting poison branch to `unreachable` -> `int3`
    // (the stage-2 test runner's `system_exceeds_threshold(f64, f64)`: exit
    // 133 after exactly 20 specs on Windows, 2026-09-25).
    let defined: std::collections::HashSet<crate::mir::VReg> = func
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter().flat_map(|inst| inst.defs()))
        .collect();
    for (i, param) in func.params.iter().enumerate() {
        let vreg = crate::mir::VReg(i as u32);
        if !defined.contains(&vreg) {
            types_map.insert(vreg, param.ty);
        }
    }

    for block in &func.blocks {
        for inst in &block.instructions {
            match inst {
                MirInst::ConstInt { dest, .. } => {
                    types_map.insert(*dest, TypeId::I64);
                }
                MirInst::ConstString { dest, .. } => {
                    types_map.insert(*dest, TypeId::STRING);
                }
                MirInst::ConstFloat { dest, .. } => {
                    types_map.insert(*dest, TypeId::F64);
                }
                MirInst::ConstBool { dest, .. } => {
                    types_map.insert(*dest, TypeId::BOOL);
                }
                MirInst::Copy { dest, src } => {
                    if let Some(&ty) = types_map.get(src) {
                        types_map.insert(*dest, ty);
                    }
                }
                MirInst::BinOp { dest, op, left, right } => {
                    if let Some(ty) =
                        binop_result_type(*op, types_map.get(left).copied(), types_map.get(right).copied())
                    {
                        types_map.insert(*dest, ty);
                    }
                }
                MirInst::UnaryOp { dest, op, operand } => {
                    let ty = match op {
                        UnaryOp::Not => Some(TypeId::BOOL),
                        _ => types_map.get(operand).copied(),
                    };
                    if let Some(ty) = ty {
                        types_map.insert(*dest, ty);
                    }
                }
                MirInst::Cast { dest, to_ty, .. } => {
                    types_map.insert(*dest, *to_ty);
                }
                MirInst::Load { dest, ty, .. } | MirInst::GlobalLoad { dest, ty, .. } => {
                    types_map.insert(*dest, *ty);
                }
                MirInst::GcAlloc { dest, ty } => {
                    types_map.insert(*dest, *ty);
                }
                MirInst::StructInit { dest, type_id, .. } => {
                    types_map.insert(*dest, *type_id);
                }
                MirInst::FieldGet { dest, field_type, .. } => {
                    types_map.insert(*dest, *field_type);
                }
                MirInst::Call {
                    dest: Some(dest),
                    target,
                    ..
                } => {
                    if let Some(ty) = function_return_types.get(target.name()) {
                        types_map.insert(*dest, *ty);
                    } else if target.name() == "rt_typed_f64_at" {
                        // Raw double from the packed `[f64]` accessor.
                        types_map.insert(*dest, TypeId::F64);
                    } else if target.name() == "rt_struct_type_id" {
                        // Raw i64 type id: the erased-receiver owner compares
                        // must stay inline icmps, not rt_native_eq calls.
                        types_map.insert(*dest, TypeId::I64);
                    }
                }
                MirInst::Call { dest: None, .. } => {}
                // Instance-method calls had NO arm here at all, so a
                // user-defined `fn getf(..) -> f64` left its dest VReg untyped
                // and float binops lowered to INTEGER ops on the IEEE-754 bits
                // (see the matching fix + full write-up in instr/body.rs).
                // `MethodCallStatic` carries no `return_type` field (unlike
                // `MethodCallVirtual` / `IndirectCall` just below), so the type
                // has to be recovered from `function_return_types`, which MIR
                // keys by the same `"Class.method"` name the instruction uses.
                MirInst::MethodCallStatic {
                    dest: Some(dest),
                    func_name,
                    receiver,
                    args,
                } => {
                    // char_at returns a one-character text value. Preserve this
                    // proof for the following bare ord() without treating an
                    // unknown receiver as text.
                    let dotted = func_name.replace("_dot_", ".");
                    if args.len() == 1
                        && (matches!(dotted.as_str(), "str.char_at" | "text.char_at" | "String.char_at" | "string.char_at")
                            || (dotted == "char_at" && types_map.get(receiver) == Some(&TypeId::STRING)))
                    {
                        types_map.insert(*dest, TypeId::STRING);
                    }
                    if let Some(ty) = function_return_types.get(func_name.as_str()) {
                        if matches!(ty, &TypeId::F64 | &TypeId::F32) {
                            types_map.insert(*dest, *ty);
                        }
                    } else if args.is_empty() {
                        let dotted = func_name.replace("_dot_", ".");
                        // Builtin casts produce an unboxed float even when no
                        // user-function return signature exists. Consumers
                        // such as comparisons must retain that carrier type.
                        match dotted.rsplit('.').next() {
                            Some("to_float" | "to_f64") => { types_map.insert(*dest, TypeId::F64); }
                            Some("to_f32") => { types_map.insert(*dest, TypeId::F32); }
                            Some("to_u64") => { types_map.insert(*dest, TypeId::U64); }
                            _ => {}
                        }
                        if dotted.rsplit('.').next().is_some_and(|m| {
                            super::super::scalar_float_methods::is_native_unary(m)
                                || super::super::scalar_float_methods::rt_math_unary(m).is_some()
                        }) {
                            if let Some(ty @ (TypeId::F32 | TypeId::F64)) = types_map.get(receiver).copied() {
                                types_map.insert(*dest, ty);
                            }
                        }
                    } else if args.len() == 1
                        && dotted.rsplit('.').next().is_some_and(|m| {
                            super::super::scalar_float_methods::rt_math_binary(m).is_some()
                        })
                    {
                        // The receiver is separate from the single RHS. Keep the
                        // result in a float slot so a typed store never converts
                        // the runtime word's bits as a signed integer.
                        if let Some(ty @ (TypeId::F32 | TypeId::F64)) = types_map.get(receiver).copied() {
                            types_map.insert(*dest, ty);
                        }
                    }
                }
                MirInst::IndirectCall {
                    dest: Some(dest),
                    return_type,
                    ..
                }
                | MirInst::MethodCallVirtual {
                    dest: Some(dest),
                    return_type,
                    ..
                } => {
                    types_map.insert(*dest, *return_type);
                }
                MirInst::IndirectCall { dest: None, .. } | MirInst::MethodCallVirtual { dest: None, .. } => {}
                MirInst::UnitWiden {
                    dest, to_bits, signed, ..
                }
                | MirInst::UnitNarrow {
                    dest, to_bits, signed, ..
                } => {
                    if let Some(ty) = unit_bits_to_type_id(*to_bits, *signed) {
                        types_map.insert(*dest, ty);
                    }
                }
                MirInst::UnitSaturate { dest, .. } => {
                    types_map.insert(*dest, TypeId::I64);
                }
                MirInst::BoxInt { dest, .. } => {
                    // BoxInt produces a tagged RuntimeValue, not a raw i64
                    // (mirrors instr/body.rs), so erased-index / membership
                    // boxing helpers and nested BoxInt never double-box it.
                    types_map.insert(*dest, TypeId::ANY);
                }
                MirInst::UnboxInt { dest, .. } => {
                    types_map.insert(*dest, TypeId::I64);
                }
                // BoxFloat produces a tagged RuntimeValue (a heap float box),
                // exactly like BoxInt above. Typing it F64 spilled the box
                // pointer as a `double`, and an ANY closure argument then
                // boxed that "float" a second time (`conv_cast(-8.7)` = 0).
                MirInst::BoxFloat { dest, .. } => {
                    types_map.insert(*dest, TypeId::ANY);
                }
                MirInst::UnboxFloat { dest, .. } => {
                    types_map.insert(*dest, TypeId::F64);
                }
                _ => {}
            }
        }
    }

    types_map
}

#[cfg(feature = "llvm")]
fn vreg_is_signed(vreg_types: &VRegTypes, v: crate::mir::VReg) -> Option<bool> {
    use crate::hir::TypeId;

    match vreg_types.get(&v).copied()? {
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 => Some(true),
        TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 => Some(false),
        _ => None,
    }
}

#[cfg(feature = "llvm")]
fn implicit_local_param_slots(func: &MirFunction) -> usize {
    use crate::mir::MirInst;

    let declared_slots = func.params.len() + func.locals.len();
    let mut max_local_index = None;
    for block in &func.blocks {
        for inst in &block.instructions {
            if let MirInst::LocalAddr { local_index, .. } = inst {
                max_local_index = Some(max_local_index.map_or(*local_index, |cur: usize| cur.max(*local_index)));
            }
        }
    }

    match max_local_index {
        Some(max_idx) if max_idx + 1 > declared_slots => (max_idx + 1) - declared_slots,
        _ => 0,
    }
}

/// True when runtime call argument `arg_idx` (0 = receiver), whose vreg has
/// static type `arg_ty`, must be boxed via `build_wrap_membership_needle`
/// before the call. `rt_contains` takes a tagged needle of any primitive type.
/// `rt_get` takes a tagged INT index (C and Rust `rt_get`: `(idx & 7) == INT`,
/// then `idx >> 3`), so only an int is boxed, matching Cranelift's
/// `box_dict_key` `key_is_int` gate: dict float keys are stored raw, and
/// boxing an f64 key made an erased-receiver `d.get(x)` miss
/// (doc/08_tracking/bug/seed_native_text_array_get_index1_none_2026-12-09.md).
pub(in crate::codegen::llvm) fn llvm_rt_arg_is_tagged_value(
    rt_name: &str,
    arg_idx: usize,
    arg_ty: Option<crate::hir::TypeId>,
) -> bool {
    use crate::hir::TypeId;
    if arg_idx != 1 {
        return false;
    }
    match rt_name {
        "rt_contains" => true,
        "rt_get" | "rt_dict_remove" | "rt_collection_remove" => matches!(
            arg_ty,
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
            )
        ),
        _ => false,
    }
}

/// `Array.get` (either `.` or `_dot_` spelling) is the SAME operation as
/// `Array.at` (owner decision 2026-11-09, mir/lower/lowering_expr_method.rs):
/// route it to `rt_at`, whose index is a RAW i64 in both runtimes. That needs
/// no boxing at all, so it does not depend on the LLVM vreg type map, which
/// leaves runtime-call results such as `rt_array_len` / `rt_typed_words_i64_at`
/// untyped (`xs.get(xs.len() - 1)` read element 1 through `rt_get`).
pub(in crate::codegen::llvm) fn llvm_get_owner_is_array(func_name: &str) -> bool {
    let dotted = func_name.replace("_dot_", ".");
    matches!(dotted.rsplit_once('.').map(|(owner, _)| owner), Some("Array" | "array"))
}

impl LlvmBackend {
    /// Lower `needle in collection` / `needle not in collection` through
    /// `rt_contains`, mirroring Cranelift (codegen/instr/core.rs BinOp::In).
    /// The generic integer binop path used to return the needle itself for
    /// `In`/`NotIn`, so `9 in {7: 1}` was truthy (9) and a present key's
    /// result was its key value, not 1
    /// (doc/08_tracking/bug/db/seed_llvm_in_operator_result_is_wrong_bool_2026-12-24.sdn).
    /// The needle is boxed exactly like `.contains(x)`; the u8 result (i1 or
    /// i8 depending on which declaration the module saw first; anything wider
    /// is truncated to its low byte) is compared against zero, so stray upper
    /// return-register bits cannot leak, and the MIR bool is a raw 0/1.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn build_membership_binop(
        &self,
        negate: bool,
        needle_vreg: crate::mir::VReg,
        needle: inkwell::values::BasicValueEnum<'static>,
        collection: inkwell::values::BasicValueEnum<'static>,
        vreg_types: &VRegTypes,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        use inkwell::IntPredicate;
        let i64_type = self.runtime_int_type();
        let needle = self.build_wrap_membership_needle(needle_vreg, needle, vreg_types, builder, module)?;
        let needle = self.coerce_value_to_type(needle, Some(i64_type.into()), builder)?;
        let collection = self.coerce_value_to_type(collection, Some(i64_type.into()), builder)?;
        let bool_type = self.context_ref().bool_type();
        let func = module.get_function("rt_contains").unwrap_or_else(|| {
            let fn_type = bool_type.fn_type(&[i64_type.into(), i64_type.into()], false);
            module.add_function("rt_contains", fn_type, None)
        });
        let call = builder
            .build_call(func, &[collection.into(), needle.into()], "in_contains")
            .map_err(|e| crate::error::factory::llvm_build_failed("rt_contains", &e))?;
        let raw = call
            .try_as_basic_value()
            .basic()
            .map(|v| v.into_int_value())
            .unwrap_or_else(|| bool_type.const_zero());
        let i8_type = self.context_ref().i8_type();
        let low = if raw.get_type().get_bit_width() > 8 {
            builder
                .build_int_truncate(raw, i8_type, "in_low_byte")
                .map_err(|e| crate::error::factory::llvm_build_failed("trunc", &e))?
        } else {
            raw
        };
        let pred = if negate { IntPredicate::EQ } else { IntPredicate::NE };
        let cond = builder
            .build_int_compare(pred, low, low.get_type().const_zero(), "in_bool")
            .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
        let result = builder
            .build_int_z_extend(cond, i64_type, "in_result")
            .map_err(|e| crate::error::factory::llvm_build_failed("bool zero extend", &e))?;
        Ok(result.into())
    }

    /// Box a membership-test needle (`.contains(x)` / `.has(k)` / `x in c`) so
    /// an int/bool/float key compares equal to what the tagged store path
    /// recorded (dict/array stores box keys/elements via `rt_value_*`, i.e.
    /// `k<<3|tag`). Without this, `rt_contains` receives a RAW i64 and the
    /// membership answer is wrong in BOTH directions (raw `k` never matches
    /// stored `k<<3`; raw `k<<3` falsely matches stored `k`).
    /// Mirrors the Cranelift `wrap_value` gate (codegen/instr/methods.rs):
    /// wrap ONLY when the vreg is statically a raw primitive; anything unknown
    /// or heap-typed (text, arrays, already-boxed values) passes through
    /// untouched, so double-boxing is impossible.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn build_wrap_membership_needle(
        &self,
        vreg: crate::mir::VReg,
        val: inkwell::values::BasicValueEnum<'static>,
        vreg_types: &VRegTypes,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        use crate::hir::TypeId;
        let i64_type = self.runtime_int_type();
        let helper_name = match vreg_types.get(&vreg).copied() {
            Some(TypeId::BOOL) => "rt_value_bool",
            Some(
                TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64,
            ) => "rt_value_int",
            Some(TypeId::F32 | TypeId::F64) => {
                return Ok(self.build_box_float_value(val, builder, module)?.into());
            }
            _ => return Ok(val),
        };
        let arg = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = module
            .get_function(helper_name)
            .unwrap_or_else(|| module.add_function(helper_name, fn_type, None));
        let call = builder
            .build_call(func, &[arg.into()], "wrap_needle")
            .map_err(|e| crate::error::factory::llvm_build_failed("wrap membership needle", &e))?;
        Ok(call
            .try_as_basic_value()
            .basic()
            .unwrap_or_else(|| i64_type.const_int(0, false).into()))
    }

    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn build_box_float_value(
        &self,
        val: inkwell::values::BasicValueEnum<'static>,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<inkwell::values::IntValue<'static>, CompileError> {
        let rv_type = self.runtime_int_type();
        let rv_width = rv_type.get_bit_width();

        // 64-bit RuntimeValue: heap-box through `rt_value_float`, like
        // Cranelift's BoxFloat. The old inline `(bits >> 3) << 3 | TAG_FLOAT`
        // zeroed the low 3 mantissa bits, so every float that crossed into a
        // RuntimeValue (an interpolated `{x}`, a container element) lost
        // precision: `0.1 + 0.2` printed 0.2999999999999998, `2 ** 0.5`
        // 1.414213562373094. An integer word here is the f64's bits.
        // doc/08_tracking/bug/llvm_integer_pow_returns_base_2026-12-09.md
        let f64_type = self.context_ref().f64_type();
        let f64_val = match val {
            _ if rv_width == 64 && !val.is_float_value() => {
                let bits = self
                    .coerce_value_to_type(val, Some(rv_type.into()), builder)?
                    .into_int_value();
                builder
                    .build_bit_cast(bits, f64_type, "box_bits")
                    .map_err(|e| crate::error::factory::llvm_build_failed("bitcast", &e))?
                    .into_float_value()
            }
            inkwell::values::BasicValueEnum::FloatValue(fv) if fv.get_type() == f64_type => fv,
            inkwell::values::BasicValueEnum::FloatValue(fv) => builder
                .build_float_ext(fv, f64_type, "box_fext")
                .map_err(|e| crate::error::factory::llvm_build_failed("float_ext", &e))?,
            inkwell::values::BasicValueEnum::IntValue(iv) => builder
                .build_signed_int_to_float(iv, f64_type, "box_sitofp")
                .map_err(|e| crate::error::factory::llvm_build_failed("int_to_float", &e))?,
            inkwell::values::BasicValueEnum::PointerValue(pv) => {
                let iv = builder
                    .build_ptr_to_int(pv, rv_type, "box_ptrtoint")
                    .map_err(|e| crate::error::factory::llvm_build_failed("ptr_to_int", &e))?;
                builder
                    .build_signed_int_to_float(iv, f64_type, "box_ptr_sitofp")
                    .map_err(|e| crate::error::factory::llvm_build_failed("int_to_float", &e))?
            }
            _ => f64_type.const_zero(),
        };

        let fn_type = rv_type.fn_type(&[f64_type.into()], false);
        let func = module
            .get_function("rt_value_float")
            .unwrap_or_else(|| module.add_function("rt_value_float", fn_type, None));
        let call = builder
            .build_call(func, &[f64_val.into()], "rt_value_float")
            .map_err(|e| crate::error::factory::llvm_build_failed("call rt_value_float", &e))?;
        let ret = call
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| CompileError::semantic("rt_value_float returned no value".to_string()))?
            .into_int_value();
        Ok(ret)
    }

    #[cfg(feature = "llvm")]
    /// Shared tag-aware integer extraction for legacy and trait dispatch.
    pub(in crate::codegen::llvm) fn build_unbox_int_value(
        &self,
        val: inkwell::values::BasicValueEnum<'static>,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        let i64_type = self.runtime_int_type();
        let int_val = self
            .coerce_value_to_type(val, Some(i64_type.into()), builder)?
            .into_int_value();
        if i64_type.get_bit_width() == 64 {
            // Required, not optional, once BoxInt can produce a
            // wide heap box: such a value carries TAG_HEAP and the
            // select chain below would take the passthrough arm and
            // return a raw POINTER as if it were the integer.
            // `rt_value_unbox_int` is a total, tag-aware decode (wide
            // box -> value, TAG_INT -> >>3, tagged bools -> 1/0,
            // anything else verbatim), so it subsumes the whole chain.
            let fn_type = i64_type.fn_type(&[i64_type.into()], false);
            let func = module
                .get_function("rt_value_unbox_int")
                .unwrap_or_else(|| module.add_function("rt_value_unbox_int", fn_type, None));
            let call = builder
                .build_call(func, &[int_val.into()], "unbox_int")
                .map_err(|e| crate::error::factory::llvm_build_failed("unbox_int call", &e))?;
            let unboxed = call.try_as_basic_value().basic().ok_or_else(|| {
                crate::error::factory::llvm_build_failed(
                    "unbox_int call",
                    &"rt_value_unbox_int returned void",
                )
            })?;
            return Ok(unboxed);
        }
        let shifted = builder
            .build_right_shift(int_val, i64_type.const_int(3, false), true, "unbox_int")
            .map_err(|e| crate::error::factory::llvm_build_failed("unbox_int shift", &e))?;
        let tag = builder
            .build_and(int_val, i64_type.const_int(7, false), "unbox_tag")
            .map_err(|e| crate::error::factory::llvm_build_failed("unbox tag", &e))?;
        let is_int = builder
            .build_int_compare(
                inkwell::IntPredicate::EQ,
                tag,
                i64_type.const_zero(),
                "unbox_is_int",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("unbox int test", &e))?;
        let is_true = builder
            .build_int_compare(
                inkwell::IntPredicate::EQ,
                int_val,
                i64_type.const_int(11, false),
                "unbox_is_true",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("unbox true test", &e))?;
        let is_false = builder
            .build_int_compare(
                inkwell::IntPredicate::EQ,
                int_val,
                i64_type.const_int(19, false),
                "unbox_is_false",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("unbox false test", &e))?;
        let is_bool = builder
            .build_or(is_true, is_false, "unbox_is_bool")
            .map_err(|e| crate::error::factory::llvm_build_failed("unbox bool test", &e))?;
        let raw_bool = builder
            .build_int_z_extend(is_true, i64_type, "unbox_bool")
            .map_err(|e| crate::error::factory::llvm_build_failed("unbox bool", &e))?;
        let int_or_value = builder
            .build_select(is_int, shifted, int_val, "unbox_int_or_value")
            .map_err(|e| crate::error::factory::llvm_build_failed("unbox integer", &e))?
            .into_int_value();
        let unboxed = builder
            .build_select(is_bool, raw_bool, int_or_value, "unbox_scalar")
            .map_err(|e| crate::error::factory::llvm_build_failed("unbox scalar", &e))?;
        Ok(unboxed)
    }

    /// `a[i] = v` whose writer answered false: outside an array that is the
    /// runtime error of the read `a[i]`; a receiver that is not an array keeps
    /// the writer's own rule. Twin: Cranelift's `report_dropped_index_store`.
    /// Bug: seed_jit_drops_out_of_range_write_remove_insert_2026-12-23
    #[cfg(feature = "llvm")]
    fn report_dropped_index_store(
        &self,
        stored: inkwell::values::BasicValueEnum<'static>,
        args: &[crate::mir::VReg],
        index_is_tagged: bool,
        vreg_map: &VRegMap,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<(), CompileError> {
        let failed = |what: &str, e: &dyn std::fmt::Display| crate::error::factory::llvm_build_failed(what, e);
        let word = self.runtime_int_type();
        let byte = self.context_ref().i8_type();
        let function = builder
            .get_insert_block()
            .and_then(|block| block.get_parent())
            .ok_or_else(|| failed("index store", &"builder is not inside a function"))?;
        let [dropped, heap, report, done] = ["store_dropped", "store_heap", "store_oob", "store_done"]
            .map(|name| self.context_ref().append_basic_block(function, name));
        let stored = stored.into_int_value();
        let is_dropped = builder
            .build_int_compare(inkwell::IntPredicate::EQ, stored, stored.get_type().const_zero(), "store_is_dropped")
            .map_err(|e| failed("icmp", &e))?;
        builder
            .build_conditional_branch(is_dropped, dropped, done)
            .map_err(|e| failed("br", &e))?;

        builder.position_at_end(dropped);
        let array = self
            .coerce_value_to_type(self.get_vreg(&args[0], vreg_map)?, Some(word.into()), builder)?
            .into_int_value();
        let index = self
            .coerce_value_to_type(self.get_vreg(&args[1], vreg_map)?, Some(word.into()), builder)?
            .into_int_value();
        let tag = builder
            .build_and(array, word.const_int(7, false), "store_tag")
            .map_err(|e| failed("and", &e))?;
        let is_heap = builder
            .build_int_compare(inkwell::IntPredicate::EQ, tag, word.const_int(1, false), "store_is_heap")
            .map_err(|e| failed("icmp", &e))?;
        builder
            .build_conditional_branch(is_heap, heap, done)
            .map_err(|e| failed("br", &e))?;

        builder.position_at_end(heap);
        let header = builder
            .build_and(array, word.const_int(!7u64, false), "store_header")
            .map_err(|e| failed("and", &e))?;
        let header = builder
            .build_int_to_ptr(header, self.context_ref().ptr_type(inkwell::AddressSpace::default()), "store_ptr")
            .map_err(|e| failed("inttoptr", &e))?;
        let object_type = builder
            .build_load(byte, header, "store_object_type")
            .map_err(|e| failed("load", &e))?
            .into_int_value();
        let is_array = builder
            .build_int_compare(inkwell::IntPredicate::EQ, object_type, byte.const_int(2, false), "store_is_array")
            .map_err(|e| failed("icmp", &e))?;
        builder
            .build_conditional_branch(is_array, report, done)
            .map_err(|e| failed("br", &e))?;

        builder.position_at_end(report);
        let index: inkwell::values::BasicMetadataValueEnum = if index_is_tagged {
            let untag = module.get_function("rt_value_unbox_int").unwrap_or_else(|| {
                module.add_function("rt_value_unbox_int", word.fn_type(&[word.into()], false), None)
            });
            builder
                .build_call(untag, &[index.into()], "store_index")
                .map_err(|e| failed("rt_value_unbox_int", &e))?
                .try_as_basic_value()
                .basic()
                .ok_or_else(|| failed("rt_value_unbox_int", &"returned no value"))?
                .into()
        } else {
            index.into()
        };
        let trap = module.get_function("rt_trap_index_oob").unwrap_or_else(|| {
            let fn_type = self.context_ref().void_type().fn_type(&[word.into(), word.into()], false);
            module.add_function("rt_trap_index_oob", fn_type, None)
        });
        builder
            .build_call(trap, &[array.into(), index], "")
            .map_err(|e| failed("rt_trap_index_oob", &e))?;
        builder.build_unreachable().map_err(|e| failed("unreachable", &e))?;

        builder.position_at_end(done);
        Ok(())
    }

    /// Packed `[f64]` accessors (`rt_typed_f64_at/_set/_push`) pass and return
    /// a raw `double`. The generic runtime-call path declares every non-narrow
    /// parameter and result as a word, which would put the double in an
    /// integer register, so these three are declared and called here with
    /// their exact C signatures. Returns `false` for any other callee.
    #[cfg(feature = "llvm")]
    fn compile_typed_f64_array_call(
        &self,
        dest: Option<crate::mir::VReg>,
        name: &str,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<bool, CompileError> {
        let double_arg = match (name, args.len()) {
            ("rt_typed_f64_at", 2) => None,
            ("rt_typed_f64_set", 3) => Some(2),
            ("rt_typed_f64_push", 2) => Some(1),
            _ => return Ok(false),
        };
        let word_type = self.runtime_int_type();
        let f64_type = self.context_ref().f64_type();
        let mut param_types: Vec<inkwell::types::BasicMetadataTypeEnum> = Vec::with_capacity(args.len());
        let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let val = self.get_vreg(arg, vreg_map)?;
            if Some(i) == double_arg {
                let double = match val {
                    inkwell::values::BasicValueEnum::FloatValue(fv) if fv.get_type() == f64_type => fv,
                    inkwell::values::BasicValueEnum::FloatValue(fv) => builder
                        .build_float_ext(fv, f64_type, "f64_lane_fext")
                        .map_err(|e| crate::error::factory::llvm_build_failed("float_ext", &e))?,
                    other => self
                        .coerce_value_to_type(other, Some(f64_type.into()), builder)?
                        .into_float_value(),
                };
                param_types.push(f64_type.into());
                arg_vals.push(double.into());
            } else {
                let word = self.coerce_value_to_type(val, Some(word_type.into()), builder)?;
                param_types.push(word_type.into());
                arg_vals.push(word.into());
            }
        }
        let fn_type = if double_arg.is_none() {
            f64_type.fn_type(&param_types, false)
        } else {
            self.context_ref().i8_type().fn_type(&param_types, false)
        };
        let func = module
            .get_function(name)
            .unwrap_or_else(|| module.add_function(name, fn_type, None));
        let result = builder
            .build_call(func, &arg_vals, name)
            .map_err(|e| crate::error::factory::llvm_build_failed(name, &e))?
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| CompileError::semantic(format!("{name} returned no value")))?;
        if let Some(dest) = dest {
            let value = if double_arg.is_none() {
                result
            } else {
                builder
                    .build_int_z_extend(result.into_int_value(), word_type, "f64_lane_ok")
                    .map_err(|e| crate::error::factory::llvm_build_failed("zext", &e))?
                    .into()
            };
            vreg_map.insert(dest, value);
        }
        Ok(true)
    }

    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn build_unbox_float_value(
        &self,
        val: inkwell::values::BasicValueEnum<'static>,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<inkwell::values::FloatValue<'static>, CompileError> {
        let rv_type = self.runtime_int_type();
        let f64_type = self.context_ref().f64_type();
        let f32_type = self.context_ref().f32_type();

        // Mirror Cranelift's `MirInst::UnboxFloat` (`codegen/instr/mod.rs`):
        // preserve already-unboxed floats directly, and carry the tagged nil
        // word (3) through as `f64::from_bits(3)` instead of letting
        // `rt_value_as_float(NIL)` collapse it to `0.0` (which made empty
        // `[f64].first() ?? 7.0` yield `0.0` and `if val x = [].last()` take
        // the present branch; seed_llvm_empty_float_accessor_present_2026-12-24).
        if let inkwell::values::BasicValueEnum::FloatValue(fv) = val {
            if fv.get_type() == f32_type {
                return builder
                    .build_float_ext(fv, f64_type, "unbox_fext")
                    .map_err(|e| crate::error::factory::llvm_build_failed("unbox float ext", &e));
            }
            return Ok(fv);
        }

        let int_val = self
            .coerce_value_to_type(val, Some(rv_type.into()), builder)?
            .into_int_value();
        // `rt_value_as_float` reads both the heap box `build_box_float_value`
        // makes and a legacy inline TAG_FLOAT word, losslessly (Cranelift's
        // UnboxFloat). `rt_unbox_float` never existed.
        let fn_type = f64_type.fn_type(&[rv_type.into()], false);
        let func = module
            .get_function("rt_value_as_float")
            .unwrap_or_else(|| module.add_function("rt_value_as_float", fn_type, None));
        let call = builder
            .build_call(func, &[int_val.into()], "rt_value_as_float")
            .map_err(|e| crate::error::factory::llvm_build_failed("call rt_value_as_float", &e))?;
        let unboxed = call
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| CompileError::semantic("rt_value_as_float returned no value".to_string()))?
            .into_float_value();
        let nil_i = rv_type.const_int(3, false);
        let is_nil = builder
            .build_int_compare(inkwell::IntPredicate::EQ, int_val, nil_i, "unbox_f_is_nil")
            .map_err(|e| crate::error::factory::llvm_build_failed("icmp unbox float nil", &e))?;
        let nil_f = f64_type.const_float(f64::from_bits(3));
        Ok(builder
            .build_select(is_nil, nil_f, unboxed, "unbox_f_nil_keep")
            .map_err(|e| crate::error::factory::llvm_build_failed("select unbox float nil", &e))?
            .into_float_value())
    }

    /// Emit one raw `asm { }` block as an LLVM inline-asm call
    /// (design A.3 text contract + A.4 clobber lowering, see `raw_asm.rs`).
    #[cfg(feature = "llvm")]
    fn emit_raw_asm_block(
        &self,
        instructions: &[String],
        constraints: &str,
        dialect: crate::hir::AsmDialect,
        builder: &inkwell::builder::Builder<'static>,
    ) -> Result<(), CompileError> {
        let fn_type = self.context_ref().void_type().fn_type(&[], false);
        let asm = self.context_ref().create_inline_asm(
            fn_type,
            super::raw_asm::raw_asm_template(instructions),
            constraints.to_string(),
            true,
            false,
            Some(match dialect {
                crate::hir::AsmDialect::Default | crate::hir::AsmDialect::Att => InlineAsmDialect::ATT,
                crate::hir::AsmDialect::Intel => InlineAsmDialect::Intel,
            }),
            false,
        );
        builder
            .build_indirect_call(fn_type, asm, &[], "")
            .map_err(|e| crate::error::factory::llvm_build_failed("inline_asm", &e))?;
        Ok(())
    }

    /// Design A.2 `@naked`: the body MUST be exactly one raw `asm { }` block.
    /// Nothing else is materialised — no vreg/local allocas, no parameter
    /// spills, no `ret`; the block is followed by `unreachable` so LLVM
    /// synthesises no epilogue (the survey measured a trailing `c3` + `int3`
    /// padding with the plain path, fatal for stubs ending in jmp/iret/mret).
    #[cfg(feature = "llvm")]
    fn compile_naked_function(
        &self,
        func: &MirFunction,
        function: inkwell::values::FunctionValue<'static>,
        builder: &inkwell::builder::Builder<'static>,
    ) -> Result<(), CompileError> {
        let entry = self.context_ref().append_basic_block(function, "naked_entry");
        builder.position_at_end(entry);
        let mut asm_blocks = 0usize;
        for block in &func.blocks {
            for inst in &block.instructions {
                match inst {
                    crate::mir::MirInst::InlineAsm {
                        dialect,
                        instructions,
                        constraints,
                        inputs,
                        outputs,
                        ..
                    } => {
                        // A `@naked` body owns the whole register file, so it
                        // must not bind operands or declare clobbers. Under
                        // the landed MIR shape the clobber list has already
                        // been folded into the constraint string, so anything
                        // beyond the implicit `~{memory}` is a violation.
                        let declared: Vec<&str> = constraints
                            .split(',')
                            .filter(|c| !c.is_empty() && *c != "~{memory}")
                            .collect();
                        if !declared.is_empty() || !inputs.is_empty() || !outputs.is_empty() {
                            return Err(CompileError::Codegen(format!(
                                "E-NAKED-CLOBBER: `{}` is @naked; its raw asm block must not carry clobbers(...) \
                                 or bound operands (the whole register file belongs to the author), found `{}`",
                                func.name, constraints
                            )));
                        }
                        self.emit_raw_asm_block(instructions, "~{memory}", *dialect, builder)?;
                        asm_blocks += 1;
                    }
                    other => {
                        return Err(CompileError::Codegen(format!(
                            "E-NAKED-BODY: `{}` is @naked; its body must be exactly one raw asm block, found {:?}",
                            func.name, other
                        )));
                    }
                }
            }
            match &block.terminator {
                crate::mir::Terminator::Return(None) | crate::mir::Terminator::Unreachable => {}
                other => {
                    return Err(CompileError::Codegen(format!(
                        "E-NAKED-BODY: `{}` is @naked; control flow other than fall-through is not allowed, found {:?}",
                        func.name, other
                    )));
                }
            }
        }
        if asm_blocks != 1 {
            return Err(CompileError::Codegen(format!(
                "E-NAKED-BODY: `{}` is @naked; its body must be exactly one raw asm block, found {asm_blocks}",
                func.name
            )));
        }
        builder
            .build_unreachable()
            .map_err(|e| crate::error::factory::llvm_build_failed("naked_unreachable", &e))?;
        Ok(())
    }

    /// LLVM type to use when spilling/reloading a vreg to/from its
    /// per-instruction cross-block alloca.
    ///
    /// `compile_function` spills EVERY vreg's value to its own alloca after
    /// the defining instruction and reloads it before the next use (a naive
    /// SSA-without-liveness scheme; see `vreg_map.clear()` after each
    /// instruction below). Every one of those reload/store sites used to
    /// hardcode `self.runtime_int_type()` (i64 on 64-bit targets), which is
    /// correct for the general tagged-RuntimeValue ABI but WRONG for a plain
    /// unboxed `f64`/`f32` vreg: the round trip bitcasts the double to i64 on
    /// store (bit-exact) but then reloads it as a bare `IntValue` with no
    /// cast back, so the very next instruction sees an integer holding the
    /// double's raw bits instead of a float. `compile_binop` dispatches on
    /// the LLVM value's actual kind (`IntValue` vs `FloatValue`), so it took
    /// the INTEGER add path and summed the two doubles' bit patterns.
    ///
    /// Measured before this fix (`zz_sum.spl`, `var x = 1.5; print(x + 2.5)`,
    /// native `core-c-bootstrap`, `aarch64-apple-darwin`): `x` reloaded as
    /// `IntValue(0x3ff8000000000000)` (bits of 1.5), the literal `2.5` as
    /// `IntValue(0x4004000000000000)`, `BinOp::Add` computed
    /// `0x3ff8000000000000 + 0x4004000000000000 = 0x7ffc000000000000`, and
    /// the program printed `NaN`. Using the vreg's real type (via
    /// `vreg_types`) for every spill/reload site below, the same program
    /// prints `4`, and `dotp([1.0,2.0],[3.0,4.0])` prints `11`, both matching
    /// the interpreter.
    #[cfg(feature = "llvm")]
    fn native_slot_type(
        &self,
        vreg_types: &VRegTypes,
        vreg: &crate::mir::VReg,
    ) -> inkwell::types::BasicTypeEnum<'static> {
        use crate::hir::TypeId as T;
        match vreg_types.get(vreg).copied() {
            Some(T::F64) => self.context_ref().f64_type().into(),
            Some(T::F32) => self.context_ref().f32_type().into(),
            _ => self.runtime_int_type().into(),
        }
    }

    /// Compile a MIR function to LLVM IR (feature-gated)
    #[cfg(feature = "llvm")]
    pub fn compile_function(&self, func: &MirFunction) -> Result<(), CompileError> {
        use crate::hir::TypeId;
        use std::collections::HashMap;
        use std::collections::HashSet;

        let dump_filter = std::env::var("SIMPLE_DUMP_IR_FILTER").ok();
        let should_dump = std::env::var("SIMPLE_DUMP_IR").is_ok()
            && dump_filter
                .as_deref()
                .map(|needle| func.name.contains(needle))
                .unwrap_or_else(|| func.name.contains("native_build"));

        // `@volatile` / `@no_reorder` memory-order mode for this function
        // (read by compile_load / compile_store / compile_inline_asm).
        self.mem_order_mode
            .set(inline_asm::mem_order_mode_for(&func.attributes));

        // Debug: dump MIR for selected functions when SIMPLE_DUMP_IR is set.
        if should_dump {
            eprintln!("=== MIR for {} ===", func.name);
            eprintln!(
                "  params: {:?}",
                func.params.iter().map(|p| (&p.name, &p.ty)).collect::<Vec<_>>()
            );
            eprintln!(
                "  locals: {:?}",
                func.locals.iter().map(|l| (&l.name, &l.ty)).collect::<Vec<_>>()
            );
            for block in &func.blocks {
                eprintln!("  block {}:", block.id.0);
                for inst in &block.instructions {
                    eprintln!("    {:?}", inst);
                }
                eprintln!("    terminator: {:?}", block.terminator);
            }
            eprintln!("=== END MIR ===");
        }

        let module = self.module.borrow();
        let module = module
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;

        let builder = self.builder.borrow();
        let builder = builder
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_builder_not_created)?;

        let resolved_name = if func.blocks.is_empty() {
            self.use_map
                .get(&func.name)
                .or_else(|| self.import_map.get(&func.name))
                .map(|s| s.as_str())
                .unwrap_or(&func.name)
        } else {
            func.name.as_str()
        };

        // Get the function that was forward-declared in the compile() pass
        // If it doesn't exist, create it (for backwards compatibility)
        let function = module.get_function(resolved_name).unwrap_or_else(|| {
            let i64_type = self.runtime_int_type();
            let implicit_slots = implicit_local_param_slots(func);
            let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
                std::iter::repeat_n(i64_type.into(), implicit_slots)
                    .chain(func.params.iter().map(|_| i64_type.into()))
                    .collect();
            let fn_type = i64_type.fn_type(&param_types, false);
            module.add_function(resolved_name, fn_type, None)
        });

        // Design A.2 `@naked`: no allocas, no prologue, no epilogue, no `ret`.
        if func.attributes.iter().any(|attr| attr == "naked") {
            return self.compile_naked_function(func, function, builder);
        }

        // Create basic blocks for each MIR block
        let mut llvm_blocks = HashMap::new();
        for block in &func.blocks {
            let bb = self
                .context_ref()
                .append_basic_block(function, &format!("bb{}", block.id.0));
            llvm_blocks.insert(block.id, bb);
        }

        // Map virtual registers to LLVM values (used within each block)
        let mut vreg_map: VRegMap = HashMap::new();
        let function_return_types = self.function_return_types.borrow();
        let vreg_types = build_vreg_types(func, &function_return_types);
        *self.literal_vregs.borrow_mut() = crate::codegen::instr::core::literal_int_vregs(func);

        // ======================================================================
        // Pre-allocate allocas for ALL vregs at the entry block.
        // This enables correct SSA form across basic blocks: values are stored
        // to allocas when defined and loaded when used in other blocks.
        // LLVM's mem2reg pass will optimize these back to SSA with phi nodes.
        // ======================================================================
        let mut vreg_allocas: HashMap<crate::mir::VReg, inkwell::values::PointerValue<'static>> = HashMap::new();

        // Collect all vregs used in this function
        let mut all_vregs = HashSet::new();
        for (i, _) in func.params.iter().enumerate() {
            all_vregs.insert(crate::mir::VReg(i as u32));
        }
        for block in &func.blocks {
            for inst in &block.instructions {
                for d in inst.defs() {
                    all_vregs.insert(d);
                }
                for u in inst.uses() {
                    all_vregs.insert(u);
                }
            }
            match &block.terminator {
                crate::mir::Terminator::Return(Some(v)) => {
                    all_vregs.insert(*v);
                }
                crate::mir::Terminator::Branch { cond, .. } => {
                    all_vregs.insert(*cond);
                }
                crate::mir::Terminator::Switch { discriminant, .. } => {
                    all_vregs.insert(*discriminant);
                }
                _ => {}
            }
        }

        // Allocate stack space for parameters and locals at the entry block
        let mut local_allocas: HashMap<usize, inkwell::values::PointerValue<'static>> = HashMap::new();
        if !func.blocks.is_empty() {
            let entry_bb = llvm_blocks[&func.blocks[0].id];
            builder.position_at_end(entry_bb);

            let implicit_slots = implicit_local_param_slots(func);

            for slot in 0..implicit_slots {
                let alloca = builder
                    .build_alloca(self.runtime_int_type(), &format!("implicit_local_{slot}"))
                    .map_err(|e| crate::error::factory::llvm_build_failed("implicit param alloca", &e))?;
                local_allocas.insert(slot, alloca);
            }

            // Create allocas for parameters (index 0..param_count)
            for (i, param) in func.params.iter().enumerate() {
                let param_ty = self.llvm_type(&param.ty)?;
                let alloca = builder
                    .build_alloca(param_ty, &param.name)
                    .map_err(|e| crate::error::factory::llvm_build_failed("param alloca", &e))?;
                local_allocas.insert(implicit_slots + i, alloca);
            }

            // Create allocas for locals (index param_count..param_count+local_count)
            let param_count = implicit_slots + func.params.len();
            for (i, local) in func.locals.iter().enumerate() {
                let local_ty = self.llvm_type(&local.ty)?;
                let alloca = builder
                    .build_alloca(local_ty, &local.name)
                    .map_err(|e| crate::error::factory::llvm_build_failed("local alloca", &e))?;
                local_allocas.insert(param_count + i, alloca);
            }

            // Create allocas for all vregs (for cross-block SSA correctness)
            let i64_type = self.runtime_int_type();
            for vreg in &all_vregs {
                let alloca = builder
                    .build_alloca(i64_type, &format!("v{}", vreg.0))
                    .map_err(|e| crate::error::factory::llvm_build_failed("vreg alloca", &e))?;
                // Initialize to zero
                let _ = builder.build_store(alloca, i64_type.const_int(0, false));
                vreg_allocas.insert(*vreg, alloca);
            }

            // Store parameter values into their local allocas
            for i in 0..implicit_slots {
                if let Some(llvm_param) = function.get_nth_param(i as u32) {
                    if let Some(&alloca) = local_allocas.get(&i) {
                        builder
                            .build_store(alloca, llvm_param)
                            .map_err(|e| crate::error::factory::llvm_build_failed("store implicit param", &e))?;
                    }
                }
            }
            for (i, param) in func.params.iter().enumerate() {
                let llvm_index = implicit_slots + i;
                if let Some(llvm_param) = function.get_nth_param(llvm_index as u32) {
                    // An `f32` parameter arrives as a 64-bit word holding the
                    // f64-widened bits; its slots are read back as `float`.
                    let llvm_param = if param.ty == TypeId::F32 {
                        self.f32_word_to_float(llvm_param, builder)?
                    } else {
                        llvm_param
                    };
                    if let Some(&alloca) = local_allocas.get(&llvm_index) {
                        builder
                            .build_store(alloca, llvm_param)
                            .map_err(|e| crate::error::factory::llvm_build_failed("store param", &e))?;
                    }
                    // Also store param to vreg alloca
                    let vreg = crate::mir::VReg(i as u32);
                    if let Some(&va) = vreg_allocas.get(&vreg) {
                        let _ = builder.build_store(va, llvm_param);
                    }
                }
            }

            if let Some(meta) = func
                .outlined_bodies
                .values()
                .find(|meta| meta.is_lambda && !meta.lambda_capture_local_indices.is_empty())
            {
                if let Some(ctx_param) = function.get_nth_param(0) {
                    let rv_type = self.runtime_int_type();
                    let ctx_rv = self.coerce_value_to_type(ctx_param.into(), Some(rv_type.into()), builder)?;
                    let get_capture = self.declare_rt_closure_get_capture(module);

                    for (capture_index, local_index) in meta.lambda_capture_local_indices.iter().enumerate() {
                        let Some(&alloca) = local_allocas.get(local_index) else {
                            continue;
                        };
                        let idx_rv = rv_type.const_int(capture_index as u64, false);
                        let cap_call = builder
                            .build_call(get_capture, &[ctx_rv.into(), idx_rv.into()], "lambda_capture")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_closure_get_capture", &e))?;
                        let loaded = cap_call.try_as_basic_value().basic().ok_or_else(|| {
                            crate::error::factory::llvm_build_failed(
                                "rt_closure_get_capture",
                                &"rt_closure_get_capture returned void",
                            )
                        })?;
                        // An `f32` local is read back as `float`; its capture
                        // word holds the f64-widened bits.
                        let declared_slots = implicit_local_param_slots(func) + func.params.len();
                        let local_ty = if *local_index >= declared_slots {
                            func.locals.get(*local_index - declared_slots).map(|l| l.ty)
                        } else {
                            local_index
                                .checked_sub(implicit_local_param_slots(func))
                                .and_then(|i| func.params.get(i))
                                .map(|p| p.ty)
                        };
                        let loaded = if local_ty == Some(TypeId::F32) {
                            self.f32_word_to_float(loaded, builder)?
                        } else {
                            loaded
                        };
                        builder
                            .build_store(alloca, loaded)
                            .map_err(|e| crate::error::factory::llvm_build_failed("store lambda capture", &e))?;
                    }
                }
            }
        }

        // Map function parameters to virtual registers
        for (i, _param) in func.params.iter().enumerate() {
            let implicit_slots = implicit_local_param_slots(func);
            if let Some(llvm_param) = function.get_nth_param((implicit_slots + i) as u32) {
                vreg_map.insert(crate::mir::VReg(i as u32), llvm_param.into());
            }
        }

        let is_entry_block_id = func.blocks.first().map(|b| b.id);

        // Compile each block
        for block in &func.blocks {
            let bb = llvm_blocks[&block.id];
            builder.position_at_end(bb);

            // Rebuild the visible SSA state from allocas at every block boundary.
            // Leaving stale non-live values from a previous block in vreg_map can
            // feed the wrong receiver/operand into later calls.
            vreg_map.clear();

            // At the start of each block, reload the vregs that are live-in to
            // that block. For the entry block, seed parameter vregs.
            if Some(block.id) == is_entry_block_id {
                for (i, _param) in func.params.iter().enumerate() {
                    let vreg = crate::mir::VReg(i as u32);
                    let slot_type = self.native_slot_type(&vreg_types, &vreg);
                    if let Some(&alloca) = vreg_allocas.get(&vreg) {
                        if let Ok(val) = builder.build_load(slot_type, alloca, &format!("v{}", vreg.0)) {
                            vreg_map.insert(vreg, val);
                        }
                    }
                }
            } else {
                vreg_map.clear();

                // Compute vregs used before their first local definition.
                let mut seen_defs = HashSet::new();
                let mut live_in = HashSet::new();
                for inst in &block.instructions {
                    for u in inst.uses() {
                        if !seen_defs.contains(&u) {
                            live_in.insert(u);
                        }
                    }
                    for d in inst.defs() {
                        seen_defs.insert(d);
                    }
                }
                match &block.terminator {
                    crate::mir::Terminator::Return(Some(v)) => {
                        if !seen_defs.contains(v) {
                            live_in.insert(*v);
                        }
                    }
                    crate::mir::Terminator::Branch { cond, .. } => {
                        if !seen_defs.contains(cond) {
                            live_in.insert(*cond);
                        }
                    }
                    crate::mir::Terminator::Switch { discriminant, .. } => {
                        if !seen_defs.contains(discriminant) {
                            live_in.insert(*discriminant);
                        }
                    }
                    _ => {}
                }

                // Load only live-in vregs from allocas
                for vreg in &live_in {
                    let slot_type = self.native_slot_type(&vreg_types, vreg);
                    if let Some(&alloca) = vreg_allocas.get(vreg) {
                        if let Ok(val) = builder.build_load(slot_type, alloca, &format!("v{}", vreg.0)) {
                            vreg_map.insert(*vreg, val);
                        }
                    }
                }
            }

            // Emit coverage counter increment if coverage is enabled
            if self.coverage_enabled {
                self.emit_coverage_counter(module, builder, &func.name, block.id.0)?;
            }

            // Compile each instruction by dispatching to helper methods
            for inst in &block.instructions {
                for used in inst.uses() {
                    if vreg_map.contains_key(&used) {
                        continue;
                    }
                    let slot_type = self.native_slot_type(&vreg_types, &used);
                    if let Some(&alloca) = vreg_allocas.get(&used) {
                        if let Ok(val) = builder.build_load(slot_type, alloca, &format!("v{}", used.0)) {
                            vreg_map.insert(used, val);
                        }
                    }
                }

                self.compile_instruction(inst, &mut vreg_map, &local_allocas, &vreg_types, builder, module)?;

                // Store any newly defined vreg to its alloca (for cross-block access)
                for d in inst.defs() {
                    if let (Some(&alloca), Some(&val)) = (vreg_allocas.get(&d), vreg_map.get(&d)) {
                        let slot_type = self.native_slot_type(&vreg_types, &d);
                        // An `f32` vreg defined by a runtime word (a call
                        // result) decodes the word's f64-widened bits.
                        let slot_val = if vreg_types.get(&d) == Some(&TypeId::F32) {
                            self.f32_word_to_float(val, builder).unwrap_or(val)
                        } else {
                            self.coerce_value_to_type(val, Some(slot_type), builder)
                                .unwrap_or(val)
                        };
                        let _ = builder.build_store(alloca, slot_val);
                    }
                }

                vreg_map.clear();
            }

            // Compile terminator
            match &block.terminator {
                crate::mir::Terminator::Return(Some(v)) => {
                    if !vreg_map.contains_key(v) {
                        let slot_type = self.native_slot_type(&vreg_types, v);
                        if let Some(&alloca) = vreg_allocas.get(v) {
                            if let Ok(val) = builder.build_load(slot_type, alloca, &format!("v{}", v.0)) {
                                vreg_map.insert(*v, val);
                            }
                        }
                    }
                }
                crate::mir::Terminator::Branch { cond, .. } => {
                    if !vreg_map.contains_key(cond) {
                        let slot_type = self.native_slot_type(&vreg_types, cond);
                        if let Some(&alloca) = vreg_allocas.get(cond) {
                            if let Ok(val) = builder.build_load(slot_type, alloca, &format!("v{}", cond.0)) {
                                vreg_map.insert(*cond, val);
                            }
                        }
                    }
                }
                crate::mir::Terminator::Switch { discriminant, .. } => {
                    if !vreg_map.contains_key(discriminant) {
                        let slot_type = self.native_slot_type(&vreg_types, discriminant);
                        if let Some(&alloca) = vreg_allocas.get(discriminant) {
                            if let Ok(val) = builder.build_load(slot_type, alloca, &format!("v{}", discriminant.0)) {
                                vreg_map.insert(*discriminant, val);
                            }
                        }
                    }
                }
                _ => {}
            }
            self.compile_terminator(&block.terminator, func.return_type, &llvm_blocks, &vreg_map, builder)?;
        }

        // Debug: dump LLVM IR to file for selected functions.
        if should_dump {
            let ir_path = format!(
                "/tmp/llvm_ir_{}.ll",
                func.name.replace(|c: char| !c.is_alphanumeric(), "_")
            );
            if let Err(e) = module.print_to_file(&ir_path) {
                eprintln!("Warning: could not dump LLVM IR to {}: {}", ir_path, e);
            } else {
                eprintln!("Dumped LLVM IR for {} to {}", func.name, ir_path);
            }
        }

        Ok(())
    }

    /// Compile a single MIR instruction by dispatching to category-specific helpers
    #[cfg(feature = "llvm")]
    fn compile_instruction(
        &self,
        inst: &crate::mir::MirInst,
        vreg_map: &mut VRegMap,
        local_allocas: &std::collections::HashMap<usize, inkwell::values::PointerValue<'static>>,
        vreg_types: &VRegTypes,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<(), CompileError> {
        use crate::mir::MirInst;

        match inst {
            // Constants
            MirInst::ConstInt { dest, value } => {
                self.compile_const_int(*dest, *value, vreg_map)?;
            }
            MirInst::ConstBool { dest, value } => {
                self.compile_const_bool(*dest, *value, vreg_map)?;
            }
            MirInst::ConstFloat { dest, value } => {
                self.compile_const_float(*dest, *value, vreg_map)?;
            }
            MirInst::ConstString { dest, value } => {
                self.compile_const_string(*dest, value, vreg_map, module)?;
            }
            MirInst::ConstSymbol { dest, value } => {
                self.compile_const_symbol(*dest, value, vreg_map, module)?;
            }

            // Arithmetic & basic ops (delegates to existing methods)
            MirInst::Copy { dest, src } => {
                if let Some(val) = vreg_map.get(src) {
                    vreg_map.insert(*dest, *val);
                } else {
                    // Source vreg undefined — insert default i64(0) to prevent cascade failures
                    let default_val = self.runtime_int_type().const_int(0, false);
                    vreg_map.insert(*dest, default_val.into());
                }
            }
            MirInst::AggregateCopy {
                dest,
                src,
                byte_size,
                type_name,
                owner_has_vtable,
                deep_fields,
            } => {
                // FIXED (was sj-segv-2026-08-27 TODO): `owner_has_vtable` is
                // now resolved by `qualify_native_struct_layouts` from
                // `type_name`, exactly like `FieldGet`/`FieldSet` already do —
                // no separate name->vtable lookup needed in this scope. See
                // doc/08_tracking/bug/sj_segv_struct_param_field_extract_2026-08-27.md
                // and doc/08_tracking/bug/windows_msvc_stage2_compilerconfig_by_value_return_corruption_2026-08-31.md
                self.compile_aggregate_copy(
                    *dest,
                    *src,
                    *byte_size,
                    type_name.as_deref(),
                    *owner_has_vtable,
                    deep_fields,
                    vreg_map,
                    builder,
                )?;
            }
            MirInst::BinOp { dest, op, left, right }
                if matches!(op, crate::hir::BinOp::In | crate::hir::BinOp::NotIn) =>
            {
                let left_val = self.get_vreg(left, vreg_map)?;
                let right_val = self.get_vreg(right, vreg_map)?;
                let result = self.build_membership_binop(
                    matches!(op, crate::hir::BinOp::NotIn),
                    *left,
                    left_val,
                    right_val,
                    vreg_types,
                    builder,
                    module,
                )?;
                vreg_map.insert(*dest, result);
            }
            MirInst::BinOp { dest, op, left, right } => {
                let left_val = self.get_vreg(left, vreg_map)?;
                let right_val = self.get_vreg(right, vreg_map)?;
                let mut lhs_ty = vreg_types.get(left).copied();
                let mut rhs_ty = vreg_types.get(right).copied();
                // An integer literal is typed i64 but stands for a value of
                // the unsigned type beside it (`x < 18446744073709551615`).
                let is_literal = |v| self.literal_vregs.borrow().contains(v);
                if vreg_is_signed(vreg_types, *left) == Some(false) && is_literal(right) {
                    rhs_ty = lhs_ty;
                } else if vreg_is_signed(vreg_types, *right) == Some(false) && is_literal(left) {
                    lhs_ty = rhs_ty;
                }
                let result = self.compile_binop(
                    *op,
                    left_val,
                    right_val,
                    builder,
                    module,
                    vreg_is_signed(vreg_types, *left),
                    lhs_ty,
                    rhs_ty,
                )?;
                vreg_map.insert(*dest, result);
            }
            MirInst::UnaryOp { dest, op, operand } => {
                let operand_val = self.get_vreg(operand, vreg_map)?;
                let result = self.compile_unaryop(*op, operand_val, vreg_types.get(operand).copied(), builder)?;
                vreg_map.insert(*dest, result);
            }
            MirInst::Cast {
                dest,
                source,
                from_ty,
                to_ty,
            } => {
                let source_val = self.get_vreg(source, vreg_map)?;
                let result = self.compile_cast(source_val, from_ty, to_ty, builder, module)?;
                vreg_map.insert(*dest, result);
            }

            // Memory
            MirInst::Load { dest, addr, ty } => {
                self.compile_load(*dest, *addr, ty, vreg_map, builder)?;
            }
            MirInst::Store { addr, value, ty } => {
                self.compile_store(*addr, *value, ty, vreg_map, builder)?;
            }
            MirInst::GcAlloc { dest, ty } => {
                self.compile_gc_alloc(*dest, ty, vreg_map, builder)?;
            }
            MirInst::LocalAddr { dest, local_index } => {
                if let Some(alloca) = local_allocas.get(local_index) {
                    vreg_map.insert(*dest, (*alloca).into());
                } else {
                    // Unknown local index — create a temporary alloca as fallback
                    let i64_type = self.runtime_int_type();
                    let alloca = builder
                        .build_alloca(i64_type, &format!("local_{}", local_index))
                        .map_err(|e| crate::error::factory::llvm_build_failed("alloca", &e))?;
                    vreg_map.insert(*dest, alloca.into());
                }
            }

            // Collections
            MirInst::ArrayLit { dest, elements } => {
                self.compile_array_lit(*dest, elements, vreg_map, builder, module)?;
            }
            MirInst::TupleLit { dest, elements } => {
                self.compile_tuple_lit(*dest, elements, vreg_map, builder, module)?;
            }
            MirInst::DictLit { dest, keys, values } => {
                self.compile_dict_lit(*dest, keys, values, vreg_map, builder, module)?;
            }
            MirInst::IndexGet {
                dest,
                collection,
                index,
            } => {
                self.compile_index_get(*dest, *collection, *index, vreg_map, builder, module)?;
            }
            MirInst::IndexSet {
                collection,
                index,
                value,
            } => {
                self.compile_index_set(*collection, *index, *value, vreg_map, builder, module)?;
            }
            MirInst::SliceOp {
                dest,
                collection,
                start,
                end,
                step,
            } => {
                self.compile_slice_op(*dest, *collection, *start, *end, *step, vreg_map, builder, module)?;
            }

            // Calls
            MirInst::Call { dest, target, args } => {
                // `a[i] = v`: ask the writer for its answer.
                let stored = (dest.is_none() && self.jit_runtime_errors && is_index_store(target.name(), args.len()))
                    .then_some(crate::mir::VReg(u32::MAX));
                let dest = dest.or(stored);
                if !self.compile_typed_f64_array_call(dest, target.name(), args, vreg_map, builder, module)? {
                    self.compile_call(dest, target, args, vreg_map, vreg_types, builder, module)?;
                }
                if let Some(stored) = stored.and_then(|reg| vreg_map.remove(&reg)) {
                    let index_is_tagged = target.name() == "rt_index_set";
                    self.report_dropped_index_store(stored, args, index_is_tagged, vreg_map, builder, module)?;
                }
            }
            MirInst::InlineAsm {
                dialect,
                instructions,
                volatile,
                constraints,
                inputs,
                outputs,
            } => {
                self.compile_inline_asm(instructions, *dialect, *volatile, constraints, inputs, outputs, vreg_map, builder)?;
                self.emit_no_reorder_fence(builder)?;
            }
            MirInst::IndirectCall {
                dest,
                callee,
                param_types,
                return_type,
                args,
                ..
            } => {
                self.compile_indirect_call(*dest, *callee, param_types, return_type, args, vreg_map, builder, module)?;
            }
            MirInst::InterpCall {
                dest, func_name, args, ..
            } => {
                self.compile_interp_call(*dest, func_name, args, vreg_map, vreg_types, builder, module)?;
            }
            MirInst::InterpEval { dest, expr_index } => {
                self.compile_interp_eval(*dest, *expr_index as usize, vreg_map, builder, module)?;
            }

            // Objects
            MirInst::StructInit {
                dest,
                struct_name,
                struct_size,
                vtable_symbol,
                field_offsets,
                field_types,
                field_values,
                ..
            } => {
                self.compile_struct_init(
                    *dest,
                    struct_name.as_deref(),
                    *struct_size,
                    vtable_symbol.as_deref(),
                    field_offsets,
                    field_types,
                    field_values,
                    vreg_map,
                    builder,
                )?;
            }
            MirInst::FieldGet {
                dest,
                object,
                byte_offset,
                field_type,
                owner_has_vtable,
                ..
            } => {
                self.compile_field_get(
                    *dest,
                    *object,
                    *byte_offset + u32::from(owner_has_vtable == &Some(true)) * 8,
                    field_type,
                    vreg_map,
                    builder,
                )?;
            }
            MirInst::FieldSet {
                object,
                byte_offset,
                field_type,
                value,
                owner_has_vtable,
                ..
            } => {
                self.compile_field_set(
                    *object,
                    *byte_offset + u32::from(owner_has_vtable == &Some(true)) * 8,
                    field_type,
                    *value,
                    vreg_map,
                    builder,
                )?;
            }
            MirInst::ClosureCreate {
                dest,
                func_name,
                closure_size,
                capture_offsets,
                capture_types,
                captures,
                lambda_params: _,
                body_block: _,
                return_type: _,
            } => {
                self.compile_closure_create(
                    *dest,
                    func_name,
                    *closure_size,
                    capture_offsets,
                    capture_types,
                    captures,
                    vreg_map,
                    builder,
                    module,
                )?;
            }

            // GPU instructions (delegates to gpu_instructions.rs)
            MirInst::GpuGlobalId { dest, dim } => {
                let result = self.compile_gpu_global_id(*dim, builder, module)?;
                vreg_map.insert(*dest, result);
            }
            MirInst::GpuLocalId { dest, dim } => {
                let result = self.compile_gpu_local_id(*dim, builder, module)?;
                vreg_map.insert(*dest, result);
            }
            MirInst::GpuGroupId { dest, dim } => {
                let result = self.compile_gpu_group_id(*dim, builder, module)?;
                vreg_map.insert(*dest, result);
            }
            MirInst::GpuGlobalSize { dest, dim } => {
                let result = self.compile_gpu_global_size(*dim, builder, module)?;
                vreg_map.insert(*dest, result);
            }
            MirInst::GpuLocalSize { dest, dim } => {
                let result = self.compile_gpu_local_size(*dim, builder, module)?;
                vreg_map.insert(*dest, result);
            }
            MirInst::GpuNumGroups { dest, dim } => {
                let result = self.compile_gpu_num_groups(*dim, builder, module)?;
                vreg_map.insert(*dest, result);
            }
            MirInst::GpuBarrier => {
                self.compile_gpu_barrier(builder, module)?;
            }
            MirInst::GpuMemFence { scope } => {
                self.compile_gpu_mem_fence(*scope, builder, module)?;
            }
            MirInst::GpuAtomic { dest, op, ptr, value } => {
                let ptr_val = self.get_vreg(ptr, vreg_map)?;
                let value_val = self.get_vreg(value, vreg_map)?;
                let result = self.compile_gpu_atomic(*op, ptr_val, value_val, builder, module)?;
                vreg_map.insert(*dest, result);
            }
            MirInst::GpuAtomicCmpXchg {
                dest,
                ptr,
                expected,
                desired,
            } => {
                let ptr_val = self.get_vreg(ptr, vreg_map)?;
                let expected_val = self.get_vreg(expected, vreg_map)?;
                let desired_val = self.get_vreg(desired, vreg_map)?;
                let result = self.compile_gpu_atomic_cmpxchg(ptr_val, expected_val, desired_val, builder, module)?;
                vreg_map.insert(*dest, result);
            }
            MirInst::GpuSharedAlloc { dest, size, .. } => {
                let result = self.compile_gpu_shared_alloc(*size, builder, module)?;
                vreg_map.insert(*dest, result);
            }

            // GPU memory load/store (not used in LLVM AOT path — stub)
            MirInst::GpuLoadF64 { dest, .. } | MirInst::GpuLoadI64 { dest, .. } => {
                let default_val = self.runtime_int_type().const_int(0, false);
                vreg_map.insert(*dest, default_val.into());
            }
            MirInst::GpuStoreF64 { .. } | MirInst::GpuStoreI64 { .. } => {}

            // =====================================================================
            // Unsupported instruction categories
            // =====================================================================

            // SIMD instructions supported by the LLVM runtime-delegating emitter.
            #[cfg(feature = "llvm")]
            MirInst::VecLit { .. }
            | MirInst::VecSum { .. }
            | MirInst::VecProduct { .. }
            | MirInst::VecMin { .. }
            | MirInst::VecMax { .. }
            | MirInst::VecAll { .. }
            | MirInst::VecAny { .. }
            | MirInst::VecExtract { .. }
            | MirInst::VecWith { .. }
            | MirInst::VecSqrt { .. }
            | MirInst::VecAbs { .. }
            | MirInst::VecFloor { .. }
            | MirInst::VecCeil { .. }
            | MirInst::VecRound { .. }
            | MirInst::VecShuffle { .. }
            | MirInst::VecBlend { .. }
            | MirInst::VecSelect { .. }
            | MirInst::VecLoad { .. }
            | MirInst::VecStore { .. }
            | MirInst::VecGather { .. }
            | MirInst::VecScatter { .. }
            | MirInst::VecFma { .. }
            | MirInst::VecRecip { .. }
            | MirInst::VecMaskedLoad { .. }
            | MirInst::VecMaskedStore { .. }
            | MirInst::VecMinVec { .. }
            | MirInst::VecMaxVec { .. }
            | MirInst::VecClamp { .. } => {
                self.compile_emitter_simd_instruction(inst, vreg_map, local_allocas, builder, module)?;
            }

            // Non-LLVM builds keep the historical SIMD placeholder behavior.
            #[cfg(not(feature = "llvm"))]
            MirInst::VecLit { dest, .. }
            | MirInst::VecSum { dest, .. }
            | MirInst::VecProduct { dest, .. }
            | MirInst::VecMin { dest, .. }
            | MirInst::VecMax { dest, .. }
            | MirInst::VecAll { dest, .. }
            | MirInst::VecAny { dest, .. }
            | MirInst::VecExtract { dest, .. }
            | MirInst::VecWith { dest, .. }
            | MirInst::VecSqrt { dest, .. }
            | MirInst::VecAbs { dest, .. }
            | MirInst::VecFloor { dest, .. }
            | MirInst::VecCeil { dest, .. }
            | MirInst::VecRound { dest, .. }
            | MirInst::VecShuffle { dest, .. }
            | MirInst::VecBlend { dest, .. }
            | MirInst::VecSelect { dest, .. }
            | MirInst::VecLoad { dest, .. }
            | MirInst::VecGather { dest, .. }
            | MirInst::VecFma { dest, .. }
            | MirInst::VecRecip { dest, .. }
            | MirInst::VecMaskedLoad { dest, .. }
            | MirInst::VecMinVec { dest, .. }
            | MirInst::VecMaxVec { dest, .. }
            | MirInst::VecClamp { dest, .. } => {
                let default_val = self.runtime_int_type().const_int(0, false);
                vreg_map.insert(*dest, default_val.into());
            }

            #[cfg(not(feature = "llvm"))]
            MirInst::VecStore { .. } | MirInst::VecScatter { .. } | MirInst::VecMaskedStore { .. } => {}

            // Pointer instructions (not yet implemented — insert default dest values)
            MirInst::PointerNew { dest, .. }
            | MirInst::PointerRef { dest, .. }
            | MirInst::PointerDeref { dest, .. } => {
                let default_val = self.runtime_int_type().const_int(0, false);
                vreg_map.insert(*dest, default_val.into());
            }

            // Memory safety instructions
            MirInst::Drop { value, ty } => {
                let helper = if *ty == crate::hir::TypeId::STRING {
                    Some("rt_string_free")
                } else if !crate::codegen::instr::is_drop_scalar_type(*ty) {
                    Some("rt_rc_release")
                } else {
                    None
                };
                if let Some(helper) = helper {
                    if let Some(&val) = vreg_map.get(value) {
                        if matches!(val, inkwell::values::BasicValueEnum::IntValue(_)) {
                            let i64_type = self.runtime_int_type();
                            let fn_val = module.get_function(helper).unwrap_or_else(|| {
                                let ret_type = if helper == "rt_string_free" {
                                    i64_type
                                } else {
                                    self.context_ref().i8_type()
                                };
                                module.add_function(helper, ret_type.fn_type(&[i64_type.into()], false), None)
                            });
                            builder
                                .build_call(fn_val, &[val.into()], helper)
                                .map_err(|e| crate::error::factory::llvm_build_failed(helper, &e))?;
                        }
                    }
                }
            }
            MirInst::EndScope { .. } => {}

            // Pattern matching
            MirInst::PatternTest { dest, subject, pattern } => {
                let i64_type = self.runtime_int_type();
                let subject_val = self.get_vreg_val(subject, vreg_map, i64_type);
                let result = match pattern {
                    crate::mir::MirPattern::Wildcard | crate::mir::MirPattern::Binding(_) => {
                        i64_type.const_int(1, false)
                    }
                    crate::mir::MirPattern::Literal(lit) => match lit {
                        crate::mir::MirLiteral::Int(n) => {
                            let lit_val = i64_type.const_int(*n as u64, false);
                            let cmp = builder
                                .build_int_compare(
                                    inkwell::IntPredicate::EQ,
                                    subject_val.into_int_value(),
                                    lit_val,
                                    "pat_int_eq",
                                )
                                .map_err(|e| format!("pattern icmp: {e}"))?;
                            builder
                                .build_int_z_extend(cmp, i64_type, "pat_ext")
                                .map_err(|e| format!("pattern zext: {e}"))?
                        }
                        crate::mir::MirLiteral::Bool(b) => {
                            let lit_val = i64_type.const_int(if *b { 1 } else { 0 }, false);
                            let cmp = builder
                                .build_int_compare(
                                    inkwell::IntPredicate::EQ,
                                    subject_val.into_int_value(),
                                    lit_val,
                                    "pat_bool_eq",
                                )
                                .map_err(|e| format!("pattern icmp: {e}"))?;
                            builder
                                .build_int_z_extend(cmp, i64_type, "pat_ext")
                                .map_err(|e| format!("pattern zext: {e}"))?
                        }
                        crate::mir::MirLiteral::Nil => {
                            let nil_val = i64_type.const_int(3, false); // TAG_SPECIAL | NIL
                            let cmp = builder
                                .build_int_compare(
                                    inkwell::IntPredicate::EQ,
                                    subject_val.into_int_value(),
                                    nil_val,
                                    "pat_nil_eq",
                                )
                                .map_err(|e| format!("pattern icmp: {e}"))?;
                            builder
                                .build_int_z_extend(cmp, i64_type, "pat_ext")
                                .map_err(|e| format!("pattern zext: {e}"))?
                        }
                        crate::mir::MirLiteral::String(s) => {
                            // Create string constant and compare with rt_string_eq
                            let bytes = s.as_bytes();
                            let global_val = self.context_ref().const_string(bytes, false);
                            let global = module.add_global(global_val.get_type(), None, "pat_str_const");
                            global.set_initializer(&global_val);
                            global.set_constant(true);
                            let str_ptr = builder
                                .build_pointer_cast(
                                    global.as_pointer_value(),
                                    self.context_ref().ptr_type(inkwell::AddressSpace::default()),
                                    "str_ptr",
                                )
                                .map_err(|e| format!("pattern str ptr: {e}"))?;
                            let str_len = i64_type.const_int(bytes.len() as u64, false);
                            // rt_string_new_literal(ptr, len) -> RuntimeValue.
                            // Interned: this pattern test re-executes per match
                            // evaluation; per-eval rt_string_new leaked one
                            // registered string per execution on the no-GC tier.
                            let rt_string_new = self.declare_rt_string_new_literal(module);
                            let lit_str = builder
                                .build_call(rt_string_new, &[str_ptr.into(), str_len.into()], "lit_str")
                                .map_err(|e| format!("pattern string_new: {e}"))?
                                .try_as_basic_value()
                                .basic()
                                .unwrap_or_else(|| i64_type.const_int(0, false).into());
                            // rt_string_eq(a, b) -> i64
                            let rt_string_eq = module.get_function("rt_string_eq").unwrap_or_else(|| {
                                let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                                module.add_function("rt_string_eq", fn_type, None)
                            });
                            builder
                                .build_call(rt_string_eq, &[subject_val.into(), lit_str.into()], "pat_str_eq")
                                .map_err(|e| format!("pattern string_eq: {e}"))?
                                .try_as_basic_value()
                                .basic()
                                .unwrap_or_else(|| i64_type.const_int(0, false).into())
                                .into_int_value()
                        }
                        crate::mir::MirLiteral::Float(f) => {
                            let lit_bits = f.to_bits() as u64;
                            let lit_val = i64_type.const_int(lit_bits, false);
                            let cmp = builder
                                .build_int_compare(
                                    inkwell::IntPredicate::EQ,
                                    subject_val.into_int_value(),
                                    lit_val,
                                    "pat_float_eq",
                                )
                                .map_err(|e| format!("pattern icmp: {e}"))?;
                            builder
                                .build_int_z_extend(cmp, i64_type, "pat_ext")
                                .map_err(|e| format!("pattern zext: {e}"))?
                        }
                    },
                    crate::mir::MirPattern::Variant {
                        enum_name, discriminant, ..
                    } => {
                        // Runtime type and discriminant must both match.
                        let rt_enum_disc = module.get_function("rt_enum_discriminant").unwrap_or_else(|| {
                            let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                            module.add_function("rt_enum_discriminant", fn_type, None)
                        });
                        let disc = builder
                            .build_call(rt_enum_disc, &[subject_val.into()], "disc")
                            .map_err(|e| format!("pattern disc: {e}"))?
                            .try_as_basic_value()
                            .basic()
                            .unwrap_or_else(|| i64_type.const_int(0, false).into())
                            .into_int_value();
                        let rt_enum_id = module.get_function("rt_enum_id").unwrap_or_else(|| {
                            let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                            module.add_function("rt_enum_id", fn_type, None)
                        });
                        let enum_id = builder
                            .build_call(rt_enum_id, &[subject_val.into()], "enum_id")
                            .map_err(|e| format!("pattern enum id: {e}"))?
                            .try_as_basic_value()
                            .basic()
                            .unwrap_or_else(|| i64_type.const_int(u64::MAX, false).into())
                            .into_int_value();
                        // Owning enum's declared index from MIR (#6953).
                        let expected = u64::from(*discriminant);
                        let expected_val = i64_type.const_int(expected, false);
                        let disc_cmp = builder
                            .build_int_compare(inkwell::IntPredicate::EQ, disc, expected_val, "pat_var_eq")
                            .map_err(|e| format!("pattern var icmp: {e}"))?;
                        let expected_id = i64_type.const_int(
                            u64::from(crate::codegen::shared::enum_runtime_type_id(enum_name)),
                            false,
                        );
                        let id_cmp = builder
                            .build_int_compare(inkwell::IntPredicate::EQ, enum_id, expected_id, "pat_enum_eq")
                            .map_err(|e| format!("pattern enum id icmp: {e}"))?;
                        let cmp = builder
                            .build_and(disc_cmp, id_cmp, "pat_enum_variant_eq")
                            .map_err(|e| format!("pattern enum and: {e}"))?;
                        builder
                            .build_int_z_extend(cmp, i64_type, "pat_ext")
                            .map_err(|e| format!("pattern zext: {e}"))?
                    }
                    _ => {
                        // Struct/tuple/other: always match (destructuring handled by PatternBind)
                        i64_type.const_int(1, false)
                    }
                };
                vreg_map.insert(*dest, result.into());
            }

            MirInst::PatternBind { dest, subject, binding } => {
                let i64_type = self.runtime_int_type();
                let subject_val = self.get_vreg_val(subject, vreg_map, i64_type);
                let mut result = if binding.path.is_empty() {
                    subject_val
                } else {
                    // Apply binding path steps
                    let mut current = subject_val;
                    for step in &binding.path {
                        match step {
                            crate::mir::BindingStep::EnumPayload => {
                                let rt_enum_payload = module.get_function("rt_enum_payload").unwrap_or_else(|| {
                                    let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                                    module.add_function("rt_enum_payload", fn_type, None)
                                });
                                current = builder
                                    .build_call(rt_enum_payload, &[current.into()], "payload")
                                    .map_err(|e| format!("pattern bind payload: {e}"))?
                                    .try_as_basic_value()
                                    .basic()
                                    .unwrap_or_else(|| i64_type.const_int(0, false).into());
                            }
                            crate::mir::BindingStep::TupleIndex(idx) => {
                                let rt_tuple_get = module.get_function("rt_tuple_get").unwrap_or_else(|| {
                                    let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                                    module.add_function("rt_tuple_get", fn_type, None)
                                });
                                let idx_val = i64_type.const_int(*idx as u64, false);
                                current = builder
                                    .build_call(rt_tuple_get, &[current.into(), idx_val.into()], "tuple_el")
                                    .map_err(|e| format!("pattern bind tuple: {e}"))?
                                    .try_as_basic_value()
                                    .basic()
                                    .unwrap_or_else(|| i64_type.const_int(0, false).into());
                            }
                            crate::mir::BindingStep::FieldName(_) => {
                                // Field access on struct — subject is already a pointer
                                // For now, pass through (field offset not available in FieldName)
                            }
                        }
                    }
                    current
                };
                if vreg_types.get(dest).copied() == Some(crate::hir::TypeId::U64) {
                    let raw_fn = module.get_function("rt_value_as_u64").unwrap_or_else(|| {
                        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                        module.add_function("rt_value_as_u64", fn_type, None)
                    });
                    result = builder
                        .build_call(raw_fn, &[result.into()], "u64_payload")
                        .map_err(|e| CompileError::Semantic(format!("u64 payload call: {e}")))?
                        .try_as_basic_value()
                        .basic()
                        .unwrap_or(result);
                }
                vreg_map.insert(*dest, result);
            }

            // Enum instructions
            MirInst::EnumDiscriminant { dest, value } => {
                let i64_t = self.runtime_int_type();
                let val = vreg_map
                    .get(value)
                    .copied()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                let rt_fn = module.get_function("rt_enum_discriminant").unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i64_t.into()], false);
                    module.add_function("rt_enum_discriminant", fn_type, None)
                });
                let result = builder
                    .build_call(rt_fn, &[val.into()], "disc")
                    .map_err(|e| CompileError::Semantic(format!("enum disc call: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }
            MirInst::EnumPayload { dest, value } => {
                let i64_t = self.runtime_int_type();
                let val = vreg_map
                    .get(value)
                    .copied()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                let rt_fn = module.get_function("rt_enum_payload").unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i64_t.into()], false);
                    module.add_function("rt_enum_payload", fn_type, None)
                });
                let result = builder
                    .build_call(rt_fn, &[val.into()], "payload")
                    .map_err(|e| CompileError::Semantic(format!("enum payload call: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }
            MirInst::EnumUnit {
                dest,
                enum_name,
                variant_name,
                discriminant,
            } => {
                // rt_enum_new(enum_id: u32, discriminant: u32, payload: RuntimeValue) -> RuntimeValue
                let i64_t = self.runtime_int_type();
                let i32_t = self.context_ref().i32_type();
                let disc = *discriminant;
                let ctor = crate::codegen::shared::enum_constructor_symbol(enum_name, variant_name);
                let rt_fn = module.get_function(ctor).unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i32_t.into(), i32_t.into(), i64_t.into()], false);
                    module.add_function(ctor, fn_type, None)
                });
                let enum_id_val = i32_t.const_int(
                    u64::from(crate::codegen::shared::enum_runtime_type_id(enum_name)),
                    false,
                );
                let disc_val = i32_t.const_int(disc as u64, false);
                // NIL = 3 (TAG_SPECIAL=0b011 | SPECIAL_NIL=0)
                let nil_val = i64_t.const_int(3, false);
                let result = builder
                    .build_call(
                        rt_fn,
                        &[enum_id_val.into(), disc_val.into(), nil_val.into()],
                        "enum_unit",
                    )
                    .map_err(|e| CompileError::Semantic(format!("enum unit call: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }
            MirInst::EnumWith {
                dest,
                enum_name,
                variant_name,
                discriminant,
                payload,
            } => {
                let i64_t = self.runtime_int_type();
                let i32_t = self.context_ref().i32_type();
                let disc = *discriminant;
                let enum_id_val = i32_t.const_int(
                    u64::from(crate::codegen::shared::enum_runtime_type_id(enum_name)),
                    false,
                );
                let disc_val = i32_t.const_int(disc as u64, false);
                let raw_payload = vreg_map
                    .get(payload)
                    .copied()
                    .unwrap_or_else(|| i64_t.const_int(3, false).into());
                let raw_f64 = !self.target.is_baremetal()
                    && !self.target.is_wasm()
                    && (raw_payload.is_float_value()
                        || matches!(
                            vreg_types.get(payload).copied(),
                            Some(crate::hir::TypeId::F64 | crate::hir::TypeId::F32)
                        ));
                let ctor = crate::codegen::shared::enum_constructor_symbol_with_raw_f64(
                    enum_name,
                    variant_name,
                    raw_f64,
                );
                let rt_fn = module.get_function(ctor).unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i32_t.into(), i32_t.into(), i64_t.into()], false);
                    module.add_function(ctor, fn_type, None)
                });
                let payload_val = self.coerce_value_to_type(raw_payload, Some(i64_t.into()), builder)?;
                let result = builder
                    .build_call(
                        rt_fn,
                        &[enum_id_val.into(), disc_val.into(), payload_val.into()],
                        "enum_with",
                    )
                    .map_err(|e| CompileError::Semantic(format!("enum with call: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }
            // Union instructions — use same enum runtime functions
            MirInst::UnionDiscriminant { dest, value } => {
                let i64_t = self.runtime_int_type();
                let val = vreg_map
                    .get(value)
                    .copied()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                let rt_fn = module.get_function("rt_enum_discriminant").unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i64_t.into()], false);
                    module.add_function("rt_enum_discriminant", fn_type, None)
                });
                let result = builder
                    .build_call(rt_fn, &[val.into()], "union_disc")
                    .map_err(|e| CompileError::Semantic(format!("union disc call: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }
            MirInst::UnionPayload { dest, value, .. } => {
                let i64_t = self.runtime_int_type();
                let val = vreg_map
                    .get(value)
                    .copied()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                let rt_fn = module.get_function("rt_enum_payload").unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i64_t.into()], false);
                    module.add_function("rt_enum_payload", fn_type, None)
                });
                let result = builder
                    .build_call(rt_fn, &[val.into()], "union_payload")
                    .map_err(|e| CompileError::Semantic(format!("union payload call: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }
            MirInst::UnionWrap {
                dest,
                value,
                type_index,
            } => {
                let i64_t = self.runtime_int_type();
                let i32_t = self.context_ref().i32_type();
                let rt_fn = module.get_function("rt_enum_new").unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i32_t.into(), i32_t.into(), i64_t.into()], false);
                    module.add_function("rt_enum_new", fn_type, None)
                });
                let enum_id_val = i32_t.const_int(*type_index as u64, false);
                let disc_val = i32_t.const_int(0, false);
                let val = vreg_map
                    .get(value)
                    .copied()
                    .unwrap_or_else(|| i64_t.const_int(3, false).into());
                let result = builder
                    .build_call(rt_fn, &[enum_id_val.into(), disc_val.into(), val.into()], "union_wrap")
                    .map_err(|e| CompileError::Semantic(format!("union wrap call: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }

            // Async/Actor instructions (interpreter-only — insert default dest values)
            MirInst::FutureCreate { dest, .. }
            | MirInst::Await { dest, .. }
            | MirInst::ActorSpawn { dest, .. }
            | MirInst::ActorRecv { dest, .. }
            | MirInst::ActorJoin { dest, .. }
            | MirInst::GeneratorCreate { dest, .. }
            | MirInst::GeneratorNext { dest, .. } => {
                let default_val = self.runtime_int_type().const_int(0, false);
                vreg_map.insert(*dest, default_val.into());
            }
            // A Yield must suspend a generator and preserve its yielded value.
            // Until LLVM has that lowering, fail closed even when a caller
            // bypasses the native-build generator compilability gate.
            MirInst::Yield { .. } => {
                return Err(CompileError::Codegen(
                    "generators unsupported on LLVM backend: Yield requires generator lowering".to_string(),
                ));
            }
            // Async instructions without dest vreg
            MirInst::ActorSend { .. } | MirInst::ActorReply { .. } => {}

            // Error handling instructions — use rt_enum_new for proper enum representation
            MirInst::OptionSome { dest, value } => {
                let i64_t = self.runtime_int_type();
                let i32_t = self.context_ref().i32_type();
                let raw_val = self.get_vreg(value, vreg_map)?;
                let result = if raw_val.is_float_value() {
                    let f64_t = self.context_ref().f64_type();
                    let fval = raw_val.into_float_value();
                    let f64_val = if fval.get_type() != f64_t {
                        builder
                            .build_float_ext(fval, f64_t, "opt_fext")
                            .map_err(|e| CompileError::Semantic(format!("option float ext: {e}")))?
                    } else {
                        fval
                    };
                    let pack_fn = module.get_function("rt_option_float_pack").unwrap_or_else(|| {
                        let fn_type = i64_t.fn_type(&[i64_t.into(), i64_t.into(), f64_t.into()], false);
                        module.add_function("rt_option_float_pack", fn_type, None)
                    });
                    builder
                        .build_call(
                            pack_fn,
                            &[
                                i64_t.const_zero().into(),
                                i64_t.const_int(1, false).into(),
                                f64_val.into(),
                            ],
                            "opt_some_f64",
                        )
                        .map_err(|e| CompileError::Semantic(format!("option some f64: {e}")))?
                        .try_as_basic_value()
                        .basic()
                        .unwrap_or_else(|| i64_t.const_int(0, false).into())
                } else {
                    let disc = {
                        simple_runtime::value::hash_variant_discriminant("Some") as u32
                    };
                    let rt_fn = module.get_function("rt_enum_new").unwrap_or_else(|| {
                        let fn_type = i64_t.fn_type(&[i32_t.into(), i32_t.into(), i64_t.into()], false);
                        module.add_function("rt_enum_new", fn_type, None)
                    });
                    let val = self.coerce_value_to_type(raw_val, Some(i64_t.into()), builder)?;
                    builder
                        .build_call(
                            rt_fn,
                            &[
                                i32_t.const_int(1, false).into(),
                                i32_t.const_int(disc as u64, false).into(),
                                val.into(),
                            ],
                            "opt_some",
                        )
                        .map_err(|e| CompileError::Semantic(format!("option some: {e}")))?
                        .try_as_basic_value()
                        .basic()
                        .unwrap_or_else(|| i64_t.const_int(0, false).into())
                };
                vreg_map.insert(*dest, result);
            }
            MirInst::OptionNone { dest } => {
                let i64_t = self.runtime_int_type();
                let i32_t = self.context_ref().i32_type();
                let disc = {
                    simple_runtime::value::hash_variant_discriminant("None") as u32
                };
                let rt_fn = module.get_function("rt_enum_new").unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i32_t.into(), i32_t.into(), i64_t.into()], false);
                    module.add_function("rt_enum_new", fn_type, None)
                });
                let nil_val = i64_t.const_int(3, false); // NIL = 3
                let result = builder
                    .build_call(
                        rt_fn,
                        &[
                            i32_t.const_int(1, false).into(),
                            i32_t.const_int(disc as u64, false).into(),
                            nil_val.into(),
                        ],
                        "opt_none",
                    )
                    .map_err(|e| CompileError::Semantic(format!("option none: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }
            MirInst::ResultOk { dest, value } => {
                let i64_t = self.runtime_int_type();
                let i32_t = self.context_ref().i32_type();
                let disc = {
                    simple_runtime::value::hash_variant_discriminant("Ok") as u32
                };
                let raw_val = self.get_vreg(value, vreg_map)?;
                let raw_f64 = !self.target.is_baremetal()
                    && !self.target.is_wasm()
                    && (raw_val.is_float_value()
                        || matches!(
                            vreg_types.get(value).copied(),
                            Some(crate::hir::TypeId::F64 | crate::hir::TypeId::F32)
                        ));
                let ctor = if raw_f64 { "rt_enum_new_raw_f64" } else { "rt_enum_new" };
                let rt_fn = module.get_function(ctor).unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i32_t.into(), i32_t.into(), i64_t.into()], false);
                    module.add_function(ctor, fn_type, None)
                });
                let val = self.coerce_value_to_type(raw_val, Some(i64_t.into()), builder)?;
                let result = builder
                    .build_call(
                        rt_fn,
                        &[
                            i32_t.const_int(0, false).into(),
                            i32_t.const_int(disc as u64, false).into(),
                            val.into(),
                        ],
                        "res_ok",
                    )
                    .map_err(|e| CompileError::Semantic(format!("result ok: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }
            MirInst::ResultErr { dest, value } => {
                let i64_t = self.runtime_int_type();
                let i32_t = self.context_ref().i32_type();
                let disc = {
                    simple_runtime::value::hash_variant_discriminant("Err") as u32
                };
                let raw_val = self.get_vreg(value, vreg_map)?;
                let raw_f64 = !self.target.is_baremetal()
                    && !self.target.is_wasm()
                    && (raw_val.is_float_value()
                        || matches!(
                            vreg_types.get(value).copied(),
                            Some(crate::hir::TypeId::F64 | crate::hir::TypeId::F32)
                        ));
                let ctor = if raw_f64 { "rt_enum_new_raw_f64" } else { "rt_enum_new" };
                let rt_fn = module.get_function(ctor).unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i32_t.into(), i32_t.into(), i64_t.into()], false);
                    module.add_function(ctor, fn_type, None)
                });
                let val = self.coerce_value_to_type(raw_val, Some(i64_t.into()), builder)?;
                let result = builder
                    .build_call(
                        rt_fn,
                        &[
                            i32_t.const_int(0, false).into(),
                            i32_t.const_int(disc as u64, false).into(),
                            val.into(),
                        ],
                        "res_err",
                    )
                    .map_err(|e| CompileError::Semantic(format!("result err: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }
            MirInst::TryUnwrap {
                dest,
                value,
                error_block: _,
                error_dest: _,
            } => {
                let i64_t = self.runtime_int_type();
                // Extract payload from Result/Option enum
                let val = vreg_map
                    .get(value)
                    .copied()
                    .unwrap_or_else(|| i64_t.const_int(3, false).into());
                let rt_fn = module.get_function("rt_enum_payload").unwrap_or_else(|| {
                    let fn_type = i64_t.fn_type(&[i64_t.into()], false);
                    module.add_function("rt_enum_payload", fn_type, None)
                });
                let result = builder
                    .build_call(rt_fn, &[val.into()], "try_unwrap")
                    .map_err(|e| CompileError::Semantic(format!("try unwrap: {e}")))?
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_t.const_int(0, false).into());
                vreg_map.insert(*dest, result);
            }

            // Contract instructions (not yet implemented)
            MirInst::ContractCheck { .. } => {}
            MirInst::ContractOldCapture { dest, .. } => {
                let default_val = self.runtime_int_type().const_int(0, false);
                vreg_map.insert(*dest, default_val.into());
            }

            // Coverage instrumentation (not yet implemented)
            MirInst::DecisionProbe { .. } | MirInst::ConditionProbe { .. } | MirInst::PathProbe { .. } => {
                // Coverage instrumentation not yet implemented
            }

            MirInst::UnitBoundCheck { .. } => {}
            MirInst::UnitWiden { dest, value, .. } => {
                let val = self.get_vreg(value, vreg_map)?;
                vreg_map.insert(*dest, val);
            }
            MirInst::UnitNarrow {
                dest,
                value,
                to_bits,
                signed,
                overflow,
                ..
            } => {
                let val = self
                    .coerce_value_to_type(
                        self.get_vreg(value, vreg_map)?,
                        Some(self.runtime_int_type().into()),
                        builder,
                    )?
                    .into_int_value();
                let narrowed = match overflow {
                    crate::mir::UnitOverflowBehavior::Wrap => {
                        if *to_bits >= 64 {
                            val
                        } else {
                            let mask = (1u64 << *to_bits) - 1;
                            builder
                                .build_and(val, self.runtime_int_type().const_int(mask, false), "unit_wrap")
                                .map_err(|e| crate::error::factory::llvm_build_failed("unit wrap", &e))?
                        }
                    }
                    crate::mir::UnitOverflowBehavior::Saturate => {
                        let (min, max) = if *signed {
                            if *to_bits >= 64 {
                                (i64::MIN, i64::MAX)
                            } else {
                                (-(1i64 << (*to_bits - 1)), (1i64 << (*to_bits - 1)) - 1)
                            }
                        } else if *to_bits >= 63 {
                            (0, i64::MAX)
                        } else {
                            (0, (1i64 << *to_bits) - 1)
                        };
                        let min_v = self.runtime_int_type().const_int(min as u64, true);
                        let max_v = self.runtime_int_type().const_int(max as u64, true);
                        let gt_max = builder
                            .build_int_compare(inkwell::IntPredicate::SGT, val, max_v, "unit_gt_max")
                            .map_err(|e| crate::error::factory::llvm_build_failed("unit gt max", &e))?;
                        let clamped_high = builder
                            .build_select(gt_max, max_v, val, "unit_clamp_high")
                            .map_err(|e| crate::error::factory::llvm_build_failed("unit clamp high", &e))?
                            .into_int_value();
                        let lt_min = builder
                            .build_int_compare(inkwell::IntPredicate::SLT, clamped_high, min_v, "unit_lt_min")
                            .map_err(|e| crate::error::factory::llvm_build_failed("unit lt min", &e))?;
                        builder
                            .build_select(lt_min, min_v, clamped_high, "unit_clamp")
                            .map_err(|e| crate::error::factory::llvm_build_failed("unit clamp", &e))?
                            .into_int_value()
                    }
                    crate::mir::UnitOverflowBehavior::Default | crate::mir::UnitOverflowBehavior::Checked => val,
                };
                vreg_map.insert(*dest, narrowed.into());
            }
            MirInst::UnitSaturate { dest, value, min, max } => {
                let val = self
                    .coerce_value_to_type(
                        self.get_vreg(value, vreg_map)?,
                        Some(self.runtime_int_type().into()),
                        builder,
                    )?
                    .into_int_value();
                let min_v = self.runtime_int_type().const_int(*min as u64, true);
                let max_v = self.runtime_int_type().const_int(*max as u64, true);
                let gt_max = builder
                    .build_int_compare(inkwell::IntPredicate::SGT, val, max_v, "unit_gt_max")
                    .map_err(|e| crate::error::factory::llvm_build_failed("unit gt max", &e))?;
                let clamped_high = builder
                    .build_select(gt_max, max_v, val, "unit_clamp_high")
                    .map_err(|e| crate::error::factory::llvm_build_failed("unit clamp high", &e))?
                    .into_int_value();
                let lt_min = builder
                    .build_int_compare(inkwell::IntPredicate::SLT, clamped_high, min_v, "unit_lt_min")
                    .map_err(|e| crate::error::factory::llvm_build_failed("unit lt min", &e))?;
                let clamped = builder
                    .build_select(lt_min, min_v, clamped_high, "unit_clamp")
                    .map_err(|e| crate::error::factory::llvm_build_failed("unit clamp", &e))?
                    .into_int_value();
                vreg_map.insert(*dest, clamped.into());
            }

            // Parallel iterator instructions (not yet implemented)
            MirInst::ParMap { dest, .. } | MirInst::ParReduce { dest, .. } | MirInst::ParFilter { dest, .. } => {
                let default_val = self.runtime_int_type().const_int(0, false);
                vreg_map.insert(*dest, default_val.into());
            }
            MirInst::ParForEach { .. } => {}

            // Boxing instructions — tag/untag values per RuntimeValue encoding
            // TAG_INT = 0b000, from_int(i) = i << 3, as_int() = val >> 3
            MirInst::BoxInt { dest, value } => {
                // DEFECT B (symmetric to the cranelift emit_box_int guard and to
                // UnboxInt's TAG_HEAP passthrough below): a value that is ALREADY a
                // tagged RuntimeValue heap handle (a user enum/struct/class =
                // TypeId >= 16, or ANY) must NOT be re-boxed — `handle << 3` shifts
                // its TAG_HEAP bits away and corrupts the pointer, so a later
                // rt_enum_payload/field access on the boxed value reads a garbage/nil
                // payload ("field access on nil receiver"). Pass such handles through
                // verbatim. A pure runtime tag-check cannot substitute here: a raw
                // int with nonzero low bits is indistinguishable from a tagged value,
                // so BoxInt must rely on the static source type.
                let src_ty = vreg_types.get(value).copied();
                if matches!(src_ty, Some(t) if t == crate::hir::TypeId::ANY || t.0 >= 16) {
                    let val = self.get_vreg(value, vreg_map)?;
                    vreg_map.insert(*dest, val);
                } else {
                    let val = self.get_vreg(value, vreg_map)?;
                    let i64_type = self.runtime_int_type();
                    let int_val = self
                        .coerce_value_to_type(val, Some(i64_type.into()), builder)?
                        .into_int_value();
                    if i64_type.get_bit_width() == 64 {
                        // An inline `ishl 3` steals the top 3 bits with NO range
                        // check, so any value needing 61+ bits is silently
                        // truncated and sign-extended back: 2^60 came back
                        // negative, i64::MAX came back as -1, 2^62 as 0. The
                        // runtime's `rt_value_int` range-checks and heap-boxes
                        // what does not fit (`HeapObjectType::WideInt`), keeping
                        // the bit-identical `i << 3` immediate in range. This
                        // mirrors what the Cranelift emitter already does and
                        // what `BoxFloat` has always done via `rt_value_float`.
                        // doc/08_tracking/bug/int61_bit_truncation_jit_scalars_and_native_container_boxing_2026-08-09.md
                        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                        let func = module
                            .get_function("rt_value_int")
                            .unwrap_or_else(|| module.add_function("rt_value_int", fn_type, None));
                        let call = builder
                            .build_call(func, &[int_val.into()], "box_int")
                            .map_err(|e| crate::error::factory::llvm_build_failed("box_int call", &e))?;
                        let boxed = call.try_as_basic_value().basic().ok_or_else(|| {
                            crate::error::factory::llvm_build_failed("box_int call", &"rt_value_int returned void")
                        })?;
                        vreg_map.insert(*dest, boxed);
                    } else {
                        let shifted = builder
                            .build_left_shift(int_val, i64_type.const_int(3, false), "box_int")
                            .map_err(|e| crate::error::factory::llvm_build_failed("box_int shift", &e))?;
                        vreg_map.insert(*dest, shifted.into());
                    }
                }
            }
            MirInst::UnboxInt { dest, value } => {
                let val = self.get_vreg(value, vreg_map)?;
                let unboxed = self.build_unbox_int_value(val, builder, module)?;
                vreg_map.insert(*dest, unboxed);
            }
            MirInst::BoxFloat { dest, value } => {
                let val = self.get_vreg(value, vreg_map)?;
                let boxed = self.build_box_float_value(val, builder, module)?;
                vreg_map.insert(*dest, boxed.into());
            }
            MirInst::UnboxFloat { dest, value } => {
                let val = self.get_vreg(value, vreg_map)?;
                let unboxed = self.build_unbox_float_value(val, builder, module)?;
                vreg_map.insert(*dest, unboxed.into());
            }

            MirInst::Spread { dest, .. } => {
                let default_val = self.runtime_int_type().const_int(0, false);
                vreg_map.insert(*dest, default_val.into());
            }
            MirInst::FStringFormat { dest, parts } => {
                use crate::mir::FStringPart;
                let i64_type = self.runtime_int_type();

                // Declare runtime functions — all i64 to match tagged-value ABI
                let string_new = self.declare_rt_string_new(module);
                let string_concat = module.get_function("rt_string_concat").unwrap_or_else(|| {
                    let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                    module.add_function("rt_string_concat", fn_type, None)
                });
                let value_to_string = module.get_function("rt_value_to_string").unwrap_or_else(|| {
                    let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                    module.add_function("rt_value_to_string", fn_type, None)
                });

                // Start with empty string (ptr=0, len=0)
                let zero = i64_type.const_int(0, false);
                let empty_call = builder
                    .build_call(string_new, &[self.context_ref().ptr_type(inkwell::AddressSpace::default()).const_null().into(), zero.into()], "empty_str")
                    .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_new", &e))?;
                let mut result = empty_call
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_type.const_int(0, false).into());

                for part in parts {
                    let part_str = match part {
                        FStringPart::Literal(s) => {
                            if s.is_empty() {
                                continue;
                            }
                            let str_val = self.context_ref().const_string(s.as_bytes(), false);
                            let global = module.add_global(str_val.get_type(), None, "fstr");
                            global.set_initializer(&str_val);
                            global.set_constant(true);
                            global.set_linkage(inkwell::module::Linkage::Private);
                            let str_ptr = global.as_pointer_value();
                            let str_len = i64_type.const_int(s.len() as u64, false);
                            // Interned: static fstring literal part re-executes
                            // per format evaluation (no-GC tier, see
                            // rt_string_new_literal).
                            let lit_new = self.declare_rt_string_new_literal(module);
                            let call = builder
                                .build_call(lit_new, &[str_ptr.into(), str_len.into()], "lit_str")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_new_literal", &e))?;
                            call.try_as_basic_value()
                                .basic()
                                .unwrap_or_else(|| i64_type.const_int(0, false).into())
                        }
                        FStringPart::Expr(vreg) => {
                            let val = self.get_vreg(vreg, vreg_map)?;
                            // An untagged FloatValue (e.g. a typed f64 struct-field
                            // load, which MIR does not BoxFloat) must be TAGGED here,
                            // not bitcast: coerce_value_to_type bitcasts f64→i64 raw,
                            // making rt_value_to_string print the IEEE-754 bit
                            // pattern as an integer (1.0 → 4607182418800017408).
                            let coerced = if val.is_float_value() {
                                self.build_box_float_value(val, builder, module)?.into()
                            } else {
                                self.coerce_value_to_type(val, Some(i64_type.into()), builder)?
                            };
                            let call = builder
                                .build_call(value_to_string, &[coerced.into()], "expr_str")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_value_to_string", &e))?;
                            call.try_as_basic_value()
                                .basic()
                                .unwrap_or_else(|| i64_type.const_int(0, false).into())
                        }
                    };

                    let concat_call = builder
                        .build_call(string_concat, &[result.into(), part_str.into()], "concat")
                        .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_concat", &e))?;
                    result = concat_call
                        .try_as_basic_value()
                        .basic()
                        .unwrap_or_else(|| i64_type.const_int(0, false).into());
                }

                vreg_map.insert(*dest, result);
            }

            // MethodCallVirtual — load object[0], redirect if through a non-first trait,
            // then call the selected vtable slot.
            MirInst::MethodCallVirtual {
                dest,
                receiver,
                vtable_slot,
                trait_name,
                param_types,
                return_type,
                args,
            } => {
                use inkwell::types::BasicType;

                let i64_type = self.runtime_int_type();
                let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
                let receiver_value = self.get_vreg(receiver, vreg_map)?;
                let receiver_int = self.coerce_value_to_type(receiver_value, Some(i64_type.into()), builder)?;
                let receiver_int = receiver_int.into_int_value();
                let object_bits = builder
                    .build_and(receiver_int, i64_type.const_int(!0x7, false), "virtual_object_bits")
                    .map_err(|e| crate::error::factory::llvm_build_failed("mask virtual receiver", &e))?;
                let object_ptr = builder
                    .build_int_to_ptr(object_bits, ptr_type, "virtual_object")
                    .map_err(|e| crate::error::factory::llvm_build_failed("virtual object pointer", &e))?;
                let vtable_ptr = builder
                    .build_load(ptr_type, object_ptr, "vtable")
                    .map_err(|e| crate::error::factory::llvm_build_failed("load vtable", &e))?
                    .into_pointer_value();
                let vtable_ptr = self.redirect_to_trait_vtable(vtable_ptr, trait_name.as_deref(), builder)?;
                let slot_ptr = unsafe {
                    builder.build_gep(
                        ptr_type,
                        vtable_ptr,
                        &[self.context_ref().i32_type().const_int(*vtable_slot as u64, false)],
                        "vtable_slot",
                    )
                }
                .map_err(|e| crate::error::factory::llvm_build_failed("vtable slot", &e))?;
                let method_ptr = builder
                    .build_load(ptr_type, slot_ptr, "virtual_method")
                    .map_err(|e| crate::error::factory::llvm_build_failed("load virtual method", &e))?
                    .into_pointer_value();

                let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = vec![receiver_int.into()];
                for arg in args {
                    let val = self.get_vreg(arg, vreg_map)?;
                    let casted = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
                    arg_vals.push(casted.into());
                }
                let mut llvm_params: Vec<inkwell::types::BasicMetadataTypeEnum> = vec![i64_type.into()];
                llvm_params.extend(
                    param_types
                        .iter()
                        .map(|_| inkwell::types::BasicMetadataTypeEnum::from(i64_type)),
                );
                let fn_type = if *return_type == crate::hir::TypeId::VOID {
                    self.context_ref().void_type().fn_type(&llvm_params, false)
                } else {
                    self.llvm_type(return_type)?.fn_type(&llvm_params, false)
                };
                let call = builder
                    .build_indirect_call(fn_type, method_ptr, &arg_vals, "virtual_call")
                    .map_err(|e| crate::error::factory::llvm_build_failed("virtual call", &e))?;
                if let Some(d) = dest {
                    let value = call
                        .try_as_basic_value()
                        .basic()
                        .unwrap_or_else(|| i64_type.const_zero().into());
                    vreg_map.insert(*d, value);
                }
            }
            // Method call instructions — compiled as regular function calls
            MirInst::MethodCallStatic {
                dest,
                receiver,
                func_name,
                args,
            } => {
                let i64_type = self.runtime_int_type();

                // Extract plain method name from qualified name. LLVM-side symbol
                // resolution may already have sanitized `Type.method` to
                // `Type_dot_method`, so handle both spellings here.
                let method = if let Some(dot_pos) = func_name.rfind("_dot_") {
                    &func_name[dot_pos + "_dot_".len()..]
                } else {
                    func_name.rsplit('.').next().unwrap_or(func_name)
                };

                // For qualified user-defined methods like `Boxed.get`, prefer
                // the exact resolved function symbol before consulting builtin
                // method shims such as `get -> rt_index_get`. Otherwise a
                // struct method can be misrouted through a collection helper
                // purely because it shares a common short name.
                let resolved_direct = self
                    .use_map
                    .get(func_name)
                    .or_else(|| self.import_map.get(func_name))
                    .map(|s| s.as_str());
                let dotted_direct = func_name.replace("_dot_", ".");
                let direct_func = resolved_direct
                    .and_then(|n| module.get_function(n))
                    .or_else(|| resolved_direct.and_then(|n| module.get_function(&n.replace("_dot_", "."))))
                    .or_else(|| module.get_function(func_name))
                    .or_else(|| module.get_function(&dotted_direct));
                // `set` has an erased-collection runtime fallback below. A
                // exact/import-mapped user method with this name is resolved
                // before that fallback. Do not scan all module functions here:
                // suffix discovery is both receiver-blind for Any and linear in
                // module size on a hot codegen path.
                if direct_func.is_some()
                    && (func_name.contains('.') || func_name.contains("_dot_") || func_name == "set")
                {
                    let func = direct_func.unwrap();
                    let declared_param_types = func.get_type().get_param_types();
                    // Mirror Cranelift (`closures_structs.rs`): omit `receiver`
                    // when the lowered callee dropped its unused `self` param
                    // (e.g. generic instance methods `S.pick<A>(x: A)` /
                    // `S.same<A>(x: A)`); passing `self` shifted the struct
                    // pointer into `x` and printed `<value:0x...>`
                    // (seed_llvm_generic_instance_method_prints_address_2026-12-24).
                    let mut all_args = if declared_param_types.len() == args.len() {
                        Vec::with_capacity(args.len())
                    } else {
                        let mut v = Vec::with_capacity(args.len() + 1);
                        v.push(*receiver);
                        v
                    };
                    all_args.extend_from_slice(args);
                    let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = Vec::new();
                    for (i, arg) in all_args.iter().enumerate() {
                        let val = self.get_vreg(arg, vreg_map)?;
                        let target_ty = declared_param_types
                            .get(i)
                            .copied()
                            .and_then(|ty| ty.try_into().ok())
                            .or_else(|| Some(i64_type.into()));
                        let casted = self.coerce_value_to_type(val, target_ty, builder)?;
                        arg_vals.push(casted.into());
                    }
                    let call_site = if declared_param_types.len() != arg_vals.len() {
                        let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
                            arg_vals.iter().map(|_| i64_type.into()).collect();
                        let fn_type = i64_type.fn_type(&param_types, false);
                        let fn_ptr = func.as_global_value().as_pointer_value();
                        builder
                            .build_indirect_call(fn_type, fn_ptr, &arg_vals, "mcall_direct")
                            .map_err(|e| crate::error::factory::llvm_build_failed("qualified method call", &e))?
                    } else {
                        builder
                            .build_call(func, &arg_vals, "mcall_direct")
                            .map_err(|e| crate::error::factory::llvm_build_failed("qualified method call", &e))?
                    };
                    if let Some(d) = dest {
                        if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                            vreg_map.insert(*d, self.ptr_result_to_word(ret_val, builder)?);
                        } else {
                            vreg_map.insert(*d, i64_type.const_int(0, false).into());
                        }
                    }
                    return Ok(());
                }

                // A BARE `byte_len` (no `str.`/`text.` owner) is the text
                // byte-length builtin unless the module defines a user `byte_len`
                // (Cranelift codegen/instr/calls.rs maps the bare leaf to
                // `rt_string_len`). Without this the leaf fell through to an
                // undefined `byte_len` extern at the stage2 link
                // (stage2_byte_len_unresolved_symbol_2026-11-08).
                // Gated like #7873's owner check: only when the module defines no
                // user `byte_len` and the receiver is text/erased; otherwise the
                // call falls through to normal resolution.
                let bare_byte_len = method == "byte_len"
                    && !func_name.replace("_dot_", ".").contains('.')
                    && !calls::module_has_user_byte_len(module)
                    && calls::byte_len_receiver_is_text_or_erased(vreg_types.get(receiver).copied());
                let text_byte_len =
                    bare_byte_len || super::resolved_text_runtime_method(func_name) == Some("rt_string_len");
                if text_byte_len {
                    if !args.is_empty() {
                        return Err(CompileError::semantic("text.byte_len expects no arguments"));
                    }
                    if vreg_types.get(receiver).is_some_and(|ty| {
                        *ty != crate::hir::TypeId::STRING
                            && *ty != crate::hir::TypeId::ANY
                            && *ty != crate::hir::TypeId::UNKNOWN
                    }) {
                        return Err(CompileError::semantic("text.byte_len requires a text receiver"));
                    }
                }

                // Builtin-receiver methods that today resolve ONLY through the
                // qualifier-discarding fallback in `resolve_name_variants`
                // (pipeline/native_project/imports.rs). That fallback matches on
                // the bare method name, so `Array.is_empty` could bind to any
                // user `is_empty` in the entry closure -- measured doing exactly
                // that, which silently emptied every MIR body
                // (bootstrap_stage2_empty_mir_bodies_2026-07-05). The fallback
                // cannot be tightened until these have real lowerings, because
                // the Stage-2 link depends on them resolving to something.
                //
                // All targets are existing `&[I64] -> &[I64]` runtime entries; no
                // new ABI surface is introduced, deliberately -- codegen-emitted
                // names the runtime never defines are a recurring defect class.
                //
                // Placed AFTER the `direct_func` block above, so a genuine user
                // method always wins and never reaches here.
                if args.is_empty() {
                    let recv_type = func_name.split('.').next().unwrap_or("");
                    let seq = matches!(recv_type, "Array" | "Slice" | "List" | "Tuple");
                    let txt = matches!(recv_type, "text" | "String" | "str");
                    let builtin_recv = seq || txt || matches!(recv_type, "Dict" | "Map" | "Set" | "Range");
                    // (runtime entry, needs `== 0` on the result)
                    let lowering: Option<(&str, bool)> = if !builtin_recv {
                        None
                    } else {
                        match method {
                            "is_empty" => Some(("rt_len", true)),
                            "ptr" if seq => Some(("rt_array_data_ptr", false)),
                            "ptr" if txt => Some(("rt_string_data", false)),
                            "to_bytes" if txt => Some(("rt_string_bytes", false)),
                            _ => None,
                        }
                    };
                    if let Some((rt_name, compare_zero)) = lowering {
                        let recv_val = self.get_vreg(receiver, vreg_map)?;
                        let recv_casted = self.coerce_value_to_type(recv_val, Some(i64_type.into()), builder)?;
                        let rt_fn_type = i64_type.fn_type(&[i64_type.into()], false);
                        let rt_func = if rt_name == "rt_string_data" {
                            self.declare_rt_string_data(module)
                        } else {
                            module
                                .get_function(rt_name)
                                .unwrap_or_else(|| module.add_function(rt_name, rt_fn_type, None))
                        };
                        let rt_call = builder
                            .build_call(rt_func, &[recv_casted.into()], "builtin_method")
                            .map_err(|e| crate::error::factory::llvm_build_failed("builtin method redirect", &e))?;
                        let mut result = rt_call
                            .try_as_basic_value()
                            .basic()
                            .unwrap_or_else(|| i64_type.const_int(0, false).into());
                        if result.is_pointer_value() {
                            result = builder
                                .build_ptr_to_int(result.into_pointer_value(), i64_type, "builtin_ptr")
                                .map_err(|e| crate::error::factory::llvm_build_failed("ptr method ptrtoint", &e))?
                                .into();
                        }
                        if compare_zero {
                            let as_int = self
                                .coerce_value_to_type(result, Some(i64_type.into()), builder)?
                                .into_int_value();
                            let cmp = builder
                                .build_int_compare(inkwell::IntPredicate::EQ, as_int, i64_type.const_zero(), "is_empty")
                                .map_err(|e| crate::error::factory::llvm_build_failed("is_empty compare", &e))?;
                            result = builder
                                .build_int_z_extend(cmp, i64_type, "is_empty_i64")
                                .map_err(|e| crate::error::factory::llvm_build_failed("is_empty zext", &e))?
                                .into();
                        }
                        if let Some(d) = dest {
                            vreg_map.insert(*d, result);
                        }
                        return Ok(());
                    }
                }

                // Special case: substring(start) → rt_slice_text_bytes(receiver, start, i64::MAX, 1)
                if method == "substring" && args.len() == 1 {
                    let recv_val = self.get_vreg(receiver, vreg_map)?;
                    let recv_casted = self.coerce_value_to_type(recv_val, Some(i64_type.into()), builder)?;
                    let start_val = self.get_vreg(&args[0], vreg_map)?;
                    let start_casted = self.coerce_value_to_type(start_val, Some(i64_type.into()), builder)?;
                    // Open end: BYTE offsets (owner decision 2026-11-07); the runtime
                    // clamps i64::MAX to `byte_len()`. `rt_len` counts code points.
                    let end_val = i64_type.const_int(i64::MAX as u64, false);
                    let step_val = i64_type.const_int(1, false);
                    // rt_slice(collection, start, end, step) takes 4 args
                    let slice_fn_type = i64_type.fn_type(
                        &[i64_type.into(), i64_type.into(), i64_type.into(), i64_type.into()],
                        false,
                    );
                    let slice_func = module
                        .get_function("rt_slice_text_bytes")
                        .unwrap_or_else(|| module.add_function("rt_slice_text_bytes", slice_fn_type, None));
                    let slice_args = &[recv_casted.into(), start_casted.into(), end_val.into(), step_val.into()];
                    let declared_params = slice_func.get_type().get_param_types().len();
                    let slice_call = if declared_params != 4 {
                        let fn_ptr = slice_func.as_global_value().as_pointer_value();
                        builder
                            .build_indirect_call(slice_fn_type, fn_ptr, slice_args, "substr")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_slice for substring", &e))?
                    } else {
                        builder
                            .build_call(slice_func, slice_args, "substr")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_slice for substring", &e))?
                    };
                    if let Some(d) = dest {
                        if let Some(ret_val) = slice_call.try_as_basic_value().basic() {
                            vreg_map.insert(*d, ret_val);
                        } else {
                            vreg_map.insert(*d, i64_type.const_int(0, false).into());
                        }
                    }
                    return Ok(());
                }

                if matches!(
                    method,
                    "to_u8" | "to_i8" | "to_u16" | "to_i16" | "to_u32" | "to_i32" | "to_u64" | "to_i64" | "to_int"
                ) {
                    let recv_val = self.get_vreg(receiver, vreg_map)?;
                    // A float receiver converts its VALUE. MIR names the
                    // receiver's HIR type in the method owner (`f64.to_int`);
                    // a FloatValue is a real float whatever the name says.
                    // The arms below only reshape integers: `to_int` on an f64
                    // took the `rt_to_int_dynamic` identity (an i64 carrier) or
                    // the ABI bitcast (a FloatValue), both the IEEE bits.
                    // doc/08_tracking/bug/llvm_f64_to_int_returns_ieee_bits_2026-12-09.md
                    let float_from = casts::float_receiver_owner(func_name).or(match recv_val {
                        inkwell::values::BasicValueEnum::FloatValue(value) => {
                            Some(if value.get_type() == self.context_ref().f32_type() {
                                crate::hir::TypeId::F32
                            } else {
                                crate::hir::TypeId::F64
                            })
                        }
                        _ => None,
                    });
                    if let (Some(float_from), Some(to_type)) = (float_from, casts::int_cast_method_target(method)) {
                        let converted = self.compile_float_to_int(recv_val, float_from, to_type, builder, module)?;
                        if let Some(d) = dest {
                            vreg_map.insert(*d, converted);
                        }
                        return Ok(());
                    }
                    let int_type = match method {
                        "to_u8" | "to_i8" => self.context_ref().i8_type(),
                        "to_u16" | "to_i16" => self.context_ref().i16_type(),
                        "to_u32" | "to_i32" => self.context_ref().i32_type(),
                        _ => self.context_ref().i64_type(),
                    };
                    // Fallback from the parallel fix e9065b77679: a receiver
                    // whose name carries no float owner (bare `to_int`) but
                    // whose vreg type is F32/F64 holds that float's bits in an
                    // integer carrier. Same saturating conversion as above.
                    let recv_hir_ty = vreg_types.get(receiver).copied();
                    if let (Some(float_from @ (crate::hir::TypeId::F32 | crate::hir::TypeId::F64)), Some(to_type)) =
                        (recv_hir_ty, casts::int_cast_method_target(method))
                    {
                        if recv_val.is_int_value()
                            && matches!(recv_val.into_int_value().get_type().get_bit_width(), 32 | 64)
                        {
                            let converted = self.compile_float_to_int(recv_val, float_from, to_type, builder, module)?;
                            if let Some(d) = dest {
                                vreg_map.insert(*d, converted);
                            }
                            return Ok(());
                        }
                    }
                    // See the twin block in emitter.rs (`emit_method_call_static`)
                    // for the measured incident: `to_i64`/`to_int` on an
                    // already-i64-wide value coerces to itself, and a `text`
                    // handle IS an i64 here, so the receiver's own word was
                    // returned instead of the parsed number. `rt_to_int_dynamic`
                    // parses a registry-validated heap string and is the
                    // IDENTITY for everything else, so the genuinely-i64 case is
                    // bit-for-bit unchanged; the narrowing targets keep the
                    // coercion because they really do change width.
                    if matches!(method, "to_i64" | "to_int")
                        && recv_val.is_int_value()
                        && recv_val.into_int_value().get_type() == int_type
                    {
                        let dyn_fn_type = i64_type.fn_type(&[i64_type.into()], false);
                        let dyn_func = module
                            .get_function("rt_to_int_dynamic")
                            .unwrap_or_else(|| module.add_function("rt_to_int_dynamic", dyn_fn_type, None));
                        let dyn_call = builder
                            .build_call(dyn_func, &[recv_val.into_int_value().into()], "to_int_dyn")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_to_int_dynamic", &e))?;
                        let dyn_val = dyn_call
                            .try_as_basic_value()
                            .basic()
                            .unwrap_or_else(|| i64_type.const_int(0, false).into());
                        if let Some(d) = dest {
                            vreg_map.insert(*d, dyn_val);
                        }
                        return Ok(());
                    }
                    let converted = self.coerce_value_to_type(recv_val, Some(int_type.into()), builder)?;
                    if let Some(d) = dest {
                        vreg_map.insert(*d, converted);
                    }
                    return Ok(());
                }

                // FLOAT conversion builtins. `pipeline/native_project/mangle.rs`
                // deliberately leaves `to_f32`/`to_f64`/`to_float` BARE when the
                // receiver type was erased, on the documented contract that codegen
                // lowers them through builtin numeric conversion. Cranelift honours
                // that contract (`codegen/instr/methods.rs` numeric_cast_target), but
                // the LLVM arm above covered only the INTEGER targets -- so a bare
                // `to_f32` fell through to the suffix scan below and aborted with
                // "ambiguous LLVM method resolution" the moment a module declared
                // more than one `T.to_f32`. That asymmetry is why only the LLVM lane
                // was blocked. Semantics below mirror the cranelift table exactly.
                //
                // NOTE: `coerce_value_to_type` must NOT be used for the int->float
                // direction here: it BITCASTS i64 <-> f64 to preserve the tagged-value
                // ABI, which would reinterpret an integer's bits as a double instead
                // of converting its value.
                let float_cast_bits = match method {
                    "to_f32" => Some(32u32),
                    "to_f64" | "to_float" => Some(64u32),
                    _ => None,
                };
                if let Some(bits) = float_cast_bits {
                    use crate::hir::TypeId;
                    let recv_val = self.get_vreg(receiver, vreg_map)?;
                    let f32_ty = self.context_ref().f32_type();
                    let f64_ty = self.context_ref().f64_type();
                    let target_ty = if bits == 32 { f32_ty } else { f64_ty };
                    let from_ty = vreg_types.get(receiver).copied();
                    // Text is a runtime handle, not a numeric integer. Match
                    // Cranelift: parse the text, then unbox the counted float.
                    // Numerically casting the handle corrupts the self-hosted
                    // parser's expr_get_float(...).to_float() literals.
                    if from_ty == Some(TypeId::STRING) {
                        let text = self.coerce_value_to_type(recv_val, Some(i64_type.into()), builder)?;
                        let parse_type = i64_type.fn_type(&[i64_type.into()], false);
                        let parse_fn = module.get_function("rt_string_to_float")
                            .unwrap_or_else(|| module.add_function("rt_string_to_float", parse_type, None));
                        let parsed = builder.build_call(parse_fn, &[text.into()], "parse_float")
                            .map_err(|e| crate::error::factory::llvm_build_failed("text float parse", &e))?
                            .try_as_basic_value().basic()
                            .ok_or_else(|| CompileError::semantic("text float parse returned no value".to_string()))?;
                        let unbox_type = f64_ty.fn_type(&[i64_type.into()], false);
                        let unbox_fn = module.get_function("rt_value_as_float")
                            .unwrap_or_else(|| module.add_function("rt_value_as_float", unbox_type, None));
                        let raw = builder.build_call(unbox_fn, &[parsed.into()], "unbox_float")
                            .map_err(|e| crate::error::factory::llvm_build_failed("text float unbox", &e))?
                            .try_as_basic_value().basic()
                            .ok_or_else(|| CompileError::semantic("text float unbox returned no value".to_string()))?
                            .into_float_value();
                        let converted = if bits == 32 {
                            builder.build_float_trunc(raw, f32_ty, "text_fptrunc")
                                .map_err(|e| crate::error::factory::llvm_build_failed("text to_f32", &e))?
                        } else {
                            raw
                        };
                        if let Some(d) = dest {
                            vreg_map.insert(*d, converted.into());
                        }
                        return Ok(());
                    }
                    let converted: inkwell::values::BasicValueEnum<'static> = match recv_val {
                        inkwell::values::BasicValueEnum::FloatValue(fv) => {
                            let cur = fv.get_type();
                            if cur == target_ty {
                                fv.into()
                            } else if bits == 64 {
                                builder
                                    .build_float_ext(fv, f64_ty, "fpext")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("to_f64 fpext", &e))?
                                    .into()
                            } else {
                                builder
                                    .build_float_trunc(fv, f32_ty, "fptrunc")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("to_f32 fptrunc", &e))?
                                    .into()
                            }
                        }
                        inkwell::values::BasicValueEnum::IntValue(iv) => {
                            // A HIR-float receiver carried in the tagged i64 ABI must be
                            // REINTERPRETED, not numerically converted -- same rule
                            // `coerce_value_to_type` applies for i64 <-> f64.
                            let hir_float = matches!(from_ty, Some(TypeId::F32) | Some(TypeId::F64));
                            if hir_float && iv.get_type().get_bit_width() == 64 {
                                let as_f64 = builder
                                    .build_bit_cast(iv, f64_ty, "i2f")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("bitcast_i2f", &e))?
                                    .into_float_value();
                                if bits == 32 {
                                    builder
                                        .build_float_trunc(as_f64, f32_ty, "fptrunc")
                                        .map_err(|e| crate::error::factory::llvm_build_failed("to_f32 fptrunc", &e))?
                                        .into()
                                } else {
                                    as_f64.into()
                                }
                            } else {
                                let unsigned = matches!(
                                    from_ty,
                                    Some(TypeId::U8) | Some(TypeId::U16) | Some(TypeId::U32) | Some(TypeId::U64)
                                );
                                if unsigned {
                                    builder
                                        .build_unsigned_int_to_float(iv, target_ty, "uitofp")
                                        .map_err(|e| crate::error::factory::llvm_build_failed("uitofp", &e))?
                                        .into()
                                } else {
                                    builder
                                        .build_signed_int_to_float(iv, target_ty, "sitofp")
                                        .map_err(|e| crate::error::factory::llvm_build_failed("sitofp", &e))?
                                        .into()
                                }
                            }
                        }
                        other => self.coerce_value_to_type(other, Some(target_ty.into()), builder)?,
                    };
                    if let Some(d) = dest {
                        vreg_map.insert(*d, converted);
                    }
                    return Ok(());
                }

                // Scalar float methods are native operations, not unresolved
                // user methods. The runtime math externs have a floating-point
                // ABI, so they cannot use the i64 method-shim path below.
                if args.is_empty()
                    && super::super::scalar_float_methods::is_native_unary(method)
                    && matches!(
                        vreg_types.get(receiver).copied(),
                        Some(crate::hir::TypeId::F32 | crate::hir::TypeId::F64)
                    )
                {
                    let is_f32 = vreg_types.get(receiver) == Some(&crate::hir::TypeId::F32);
                    let float_type = if is_f32 {
                        self.context_ref().f32_type()
                    } else {
                        self.context_ref().f64_type()
                    };
                    let recv = self.get_vreg(receiver, vreg_map)?;
                    let recv = self
                        .coerce_value_to_type(recv, Some(float_type.into()), builder)?;
                    let stem = super::super::scalar_float_methods::native_intrinsic_stem(method)
                        .expect("is_native_unary guarantees a stem");
                    let intrinsic = format!(
                        "llvm.{}.{}",
                        stem,
                        if is_f32 { "f32" } else { "f64" }
                    );
                    let fn_type = float_type.fn_type(&[float_type.into()], false);
                    let func = module
                        .get_function(&intrinsic)
                        .unwrap_or_else(|| module.add_function(&intrinsic, fn_type, None));
                    let call = builder
                        .build_call(func, &[recv.into()], "scalar_float_method")
                        .map_err(|e| crate::error::factory::llvm_build_failed("scalar float method", &e))?;
                    if let Some(d) = dest {
                        if let Some(value) = call.try_as_basic_value().basic() {
                            vreg_map.insert(*d, value);
                        }
                    }
                    return Ok(());
                }

                if matches!(method, "chr" | "to_char") {
                    let recv_val = self.get_vreg(receiver, vreg_map)?;
                    let recv_casted = self.coerce_value_to_type(recv_val, Some(i64_type.into()), builder)?;
                    let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                    let rt_func = module
                        .get_function("rt_char_from_code")
                        .unwrap_or_else(|| module.add_function("rt_char_from_code", fn_type, None));
                    let call_site = builder
                        .build_call(rt_func, &[recv_casted.into()], "char_from_code")
                        .map_err(|e| crate::error::factory::llvm_build_failed("rt_char_from_code call", &e))?;
                    if let Some(d) = dest {
                        if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                            vreg_map.insert(*d, ret_val);
                        }
                    }
                    return Ok(());
                }

                // Text.ord() reads the first Unicode code point; the existing
                // runtime helper returns zero for an empty string as well.
                if matches!(method, "ord" | "codepoint" | "code_point") && args.is_empty()
                    && (matches!(func_name.replace("_dot_", ".").split('.').next(), Some("str" | "text" | "String" | "string"))
                        || (func_name == method
                            && matches!(vreg_types.get(receiver).copied(), Some(crate::hir::TypeId::STRING))))
                {
                    let recv = self.get_vreg(receiver, vreg_map)?;
                    let recv = self.coerce_value_to_type(recv, Some(i64_type.into()), builder)?;
                    let code_at_ty = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                    let code_at = module.get_function("rt_string_char_code_at")
                        .unwrap_or_else(|| module.add_function("rt_string_char_code_at", code_at_ty, None));
                    let result = builder.build_call(code_at, &[recv.into(), i64_type.const_zero().into()], "ord")
                        .map_err(|e| crate::error::factory::llvm_build_failed("ord call", &e))?;
                    if let Some(d) = dest {
                        if let Some(value) = result.try_as_basic_value().basic() {
                            vreg_map.insert(*d, value);
                        }
                    }
                    return Ok(());
                }

                // Float math without a native intrinsic (`sin`, `pow`, `max`, ...)
                // goes to the same `rt_math_*` f64-ABI symbols Cranelift uses.
                if matches!(vreg_types.get(receiver).copied(), Some(crate::hir::TypeId::F32 | crate::hir::TypeId::F64)) {
                    let unary = super::super::scalar_float_methods::rt_math_unary(method).filter(|_| args.is_empty());
                    let binary = super::super::scalar_float_methods::rt_math_binary(method).filter(|_| args.len() == 1);
                    if unary.is_some() || binary.is_some() {
                        let is_f32 = vreg_types.get(receiver) == Some(&crate::hir::TypeId::F32);
                        let f64_ty = self.context_ref().f64_type();
                        let mut operands = vec![self.get_vreg(receiver, vreg_map)?];
                        if binary.is_some() {
                            operands.push(self.get_vreg(&args[0], vreg_map)?);
                        }
                        let mut call_args: Vec<inkwell::values::BasicMetadataValueEnum> = Vec::new();
                        for v in operands {
                            let v = if v.is_int_value() {
                                builder
                                    .build_signed_int_to_float(v.into_int_value(), f64_ty, "math_arg_sitofp")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("sitofp", &e))?
                                    .into()
                            } else {
                                self.coerce_value_to_type(v, Some(f64_ty.into()), builder)?
                            };
                            call_args.push(v.into());
                        }
                        let rt_name = unary.or(binary).expect("checked above");
                        let param_tys: Vec<inkwell::types::BasicMetadataTypeEnum> = call_args.iter().map(|_| f64_ty.into()).collect();
                        let rt_func = module
                            .get_function(rt_name)
                            .unwrap_or_else(|| module.add_function(rt_name, f64_ty.fn_type(&param_tys, false), None));
                        let call = builder
                            .build_call(rt_func, &call_args, "scalar_float_math")
                            .map_err(|e| crate::error::factory::llvm_build_failed("scalar float math", &e))?;
                        if let Some(d) = dest {
                            if let Some(value) = call.try_as_basic_value().basic() {
                                let value = if is_f32 {
                                    builder
                                        .build_float_trunc(value.into_float_value(), self.context_ref().f32_type(), "math_demote")
                                        .map_err(|e| crate::error::factory::llvm_build_failed("fptrunc", &e))?
                                        .into()
                                } else {
                                    value
                                };
                                vreg_map.insert(*d, value);
                            }
                        }
                        return Ok(());
                    }
                }

                if matches!(method, "min" | "max") && args.len() == 1 {
                    let is_unsigned = matches!(
                        vreg_types.get(receiver).copied(),
                        Some(
                            crate::hir::TypeId::U8
                                | crate::hir::TypeId::U16
                                | crate::hir::TypeId::U32
                                | crate::hir::TypeId::U64
                        )
                    ) || matches!(
                        vreg_types.get(&args[0]).copied(),
                        Some(
                            crate::hir::TypeId::U8
                                | crate::hir::TypeId::U16
                                | crate::hir::TypeId::U32
                                | crate::hir::TypeId::U64
                        )
                    );
                    let lhs = self.get_vreg(receiver, vreg_map)?;
                    let rhs = self.get_vreg(&args[0], vreg_map)?;
                    let lhs = self.coerce_value_to_type(lhs, Some(i64_type.into()), builder)?;
                    let rhs = self.coerce_value_to_type(rhs, Some(i64_type.into()), builder)?;
                    let lhs = lhs.into_int_value();
                    let rhs = rhs.into_int_value();
                    let pred = match (method, is_unsigned) {
                        ("min", true) => inkwell::IntPredicate::ULE,
                        ("min", false) => inkwell::IntPredicate::SLE,
                        (_, true) => inkwell::IntPredicate::UGE,
                        (_, false) => inkwell::IntPredicate::SGE,
                    };
                    let cmp = builder
                        .build_int_compare(pred, lhs, rhs, "int_minmax_cmp")
                        .map_err(|e| crate::error::factory::llvm_build_failed("int min/max compare", &e))?;
                    let selected = builder
                        .build_select(cmp, lhs, rhs, "int_minmax_select")
                        .map_err(|e| crate::error::factory::llvm_build_failed("int min/max select", &e))?;
                    if let Some(d) = dest {
                        vreg_map.insert(*d, selected);
                    }
                    return Ok(());
                }

                // A qualified receiver is TYPE EVIDENCE and must not be thrown
                // away in favour of a leaf-name shim. `XTri.to_text` names a
                // USER method that merely shares its leaf with the builtin
                // `to_text -> rt_to_string` alias below; rewriting it by leaf
                // silently changes the call target, and `rt_to_string` renders
                // any non-string receiver as `<enum@0x...>` / `<value:0x...>` /
                // `<invalid-heap:0x...>` instead of running the user's method.
                //
                // This is the SAME predicate that already guards the sibling
                // qualified-redirect site (`functions/calls.rs`, the
                // `qualified_runtime_method_owner_is_builtin(func_name_raw)`
                // gate) and the exact case its doc comment names: "Imported
                // user methods can share leaves such as `to_text`, `get`, or
                // `len`". The LLVM `MethodCallStatic` arm was left without it.
                // The Cranelift twin (`codegen/instr/calls.rs`,
                // `codegen/instr/closures_structs.rs`) carries the same
                // unguarded leaf table and is NOT fixed here — it is off the
                // LLVM-built Stage-2 path, but CI exercises both backends.
                //
                // The `direct_func` block above already returns whenever the
                // target symbol is resolvable in THIS LLVM module — so the gap
                // bites only a CROSS-UNIT call, which is why it is invisible in
                // a single-file `native-build` and fatal in the multi-unit
                // (`--source ... --entry ...`) project lane that emits Stage 2.
                //
                // Measured 2026-09-07 on the aarch64 Stage-2 candidate: the
                // whole 152 MB binary carried only 4 `.to_text` symbols for 218
                // `fn to_text` definitions in source, and
                // `BuiltinBackendCompileAdapter.compile_aot_into_path` called
                // `rt_to_string` where `BackendKind.to_text` should have been.
                // `--backend cranelift` therefore reached
                // `compile_module_with_backend_target_cpu_storage_bindings`
                // with the backend NAME `<enum@0x2ced1710>`, fell through that
                // function's `var kind = BackendKind.Llvm` default, and ran the
                // LLVM lane; there `config.triple.to_text()` was hijacked the
                // same way, so `llc` was invoked with
                // `-mtriple=<invalid-heap:0x13dedef1>`, which `/bin/sh -c`
                // parses as an input REDIRECT (`cannot open
                // invalid-heap:0x...: No such file`, exit 2) -> "backend
                // object-path status 1" on the Stage-2 hello-world probe.
                //
                // A bare (unqualified) name still reaches the table: that is a
                // genuinely erased receiver, where `rt_to_string` is correct.
                // ROUTE 4 of the `Poll.unwrap` rebind (2026-09-13, measured: 208
                // `bl Poll.unwrap` sites across 109 functions survived the
                // mangler-side guards because they are produced HERE, not by the
                // mangler). A qualified enum helper such as `i64.unwrap` or
                // `MirStaticInit.unwrap` is not a builtin OWNER, so this predicate
                // called it a user-type method, `runtime_func` became `None`, and
                // the fall-back below suffix-scanned the module for `.unwrap`,
                // found the single `lib__nogc_async_mut__async__poll__Poll.unwrap`
                // and bound to it -- returning 0 for every non-`Poll` receiver.
                //
                // For the enum helpers the qualifier names the PAYLOAD type, not
                // an owner that has an `unwrap` method, so it is not type evidence
                // at all and the builtin lowering is correct for every receiver --
                // the same conclusion the bare-name guards already rest on.
                //
                // A GENUINE user method is still protected: by the time it reaches
                // here the mangler has rewritten it to its full mangled spelling
                // (`lib__x__Rival.unwrap`), whose owner carries `__`. A payload-type
                // qualifier (`i64`, `text`, `T`, `MirStaticInit`) never does, so the
                // `__` test separates the two without a name list.
                let enum_helper_payload_qualifier = {
                    let dotted = func_name.replace("_dot_", ".");
                    let leaf = dotted.rsplit('.').next().unwrap_or("");
                    let owner = dotted.rsplit_once('.').map(|(o, _)| o).unwrap_or("");
                    matches!(
                        leaf,
                        "unwrap"
                            | "unwrap_or"
                            | "unwrap_or_else"
                            | "unwrap_err"
                            | "is_some"
                            | "is_none"
                            | "is_ok"
                            | "is_err"
                    ) && !owner.is_empty()
                        && !owner.contains("__")
                };
                let qualified_owner_is_user_type = {
                    let dotted = func_name.replace("_dot_", ".");
                    dotted.contains('.')
                        && !enum_helper_payload_qualifier
                        && !super::qualified_runtime_method_owner_is_builtin(func_name)
                };

                // Map well-known methods to runtime functions
                // MUST match Cranelift's exact mapping at src/codegen/instr/calls.rs:3162-3201
                let runtime_func = if qualified_owner_is_user_type {
                    None
                } else {
                    match method {
                    // Copied verbatim from Cranelift lines 3163-3200
                    "contains" | "contains_key" | "has_key" | "has" => Some("rt_contains"),
                    "len" | "length" => Some("rt_len"),
                    "byte_len" if text_byte_len => Some("rt_string_len"),
                    "starts_with" => Some("rt_string_starts_with"),
                    "ends_with" => Some("rt_string_ends_with"),
                    "concat" => Some("rt_string_concat"),
                    "char_at" => Some("rt_string_char_at"),
                    "char_count" => Some("rt_string_char_count"),
                    // Receiver-polymorphic; see emitter.rs. `at` on an array
                    // receiver must reach `rt_array_at` (a real `Option`), not
                    // the string-only `rt_string_char_at`, which answers `nil`
                    // for every index of every array. Cranelift already routes
                    // `at` to `rt_at` (codegen/instr/calls.rs); this keeps the
                    // two backends from disagreeing on the same source.
                    "at" => Some("rt_at"),
                    "char_code_at" => Some("rt_string_char_code_at"),
                    "byte_at" => Some("rt_string_byte_at"),
                    "char_count" => Some("rt_string_char_count"),
                    "push" => Some("rt_array_push"),
                    "write_span" => Some("rt_array_write_span"),
                    "fill_span" => Some("rt_array_fill_span"),
                    "pop" => Some("rt_array_pop"),
                    "sum" => Some("rt_array_sum"),
                    // Keep the LLVM bootstrap table synchronized with the
                    // Cranelift and pure-Simple lowerers. `write_span` is an
                    // array-only mutator whose expression result is the count
                    // copied, so the ordinary runtime-call result path below
                    // is correct; interpreter write-back remains owned by its
                    // dedicated mutating-method channel.
                    "write_span" => Some("rt_array_write_span"),
                    "fill_span" => Some("rt_array_fill_span"),
                    "clear" => Some("rt_clear"),
                    "reserve" => Some("rt_array_reserve"),
                    "enumerate" => Some("rt_array_enumerate"),
                    "join" => Some("rt_string_join"),
                    // "strip"/"trimmed" synonyms for "trim" (this table's own
                    // comment below documents this exact class of gap for
                    // lines/partition/is_*; strip fell through the same way,
                    // undefined `str.strip` at the Stage-4 macOS link 2026-09-07).
                    "trim" | "trimmed" | "strip" => Some("rt_string_trim"),
                    "trim_start" => Some("rt_string_trim_start"),
                    "trim_end" => Some("rt_string_trim_end"),
                    "split" => Some("rt_string_split"),
                    "bytes" => Some("rt_string_bytes"),
                    "chars" => Some("rt_string_chars"),
                    // Text methods below mirror the Cranelift table in
                    // codegen/instr/calls.rs (same alias groups, same runtime
                    // entry points). They were missing HERE — text method
                    // calls arrive as MethodCallStatic, which never consults
                    // the qualified_rt_redirect table in functions/calls.rs —
                    // so `report.lines()` etc. fell through to the fail-closed
                    // suffix scan and surfaced as undefined `str.lines` /
                    // `str.partition` / `str.is_*` symbols at the Stage 2 link
                    // (Windows was merely the first lane to link this way; the
                    // gap is backend-wide, not platform-specific).
                    "lines" | "split_lines" => Some("rt_string_lines"),
                    // TEXT-ONLY by contract, loud on any other receiver —
                    // matches the Cranelift comment: the array `partition`
                    // takes a predicate and has a different shape.
                    "partition" => Some("rt_string_partition"),
                    "rpartition" => Some("rt_string_rpartition"),
                    // Character-class predicates: seven spellings, four
                    // runtime entry points, exactly as in the interpreter
                    // (interpreter_method/string.rs) and Cranelift. All return
                    // i64 0/1 — deliberately NOT in `returns_bool` below,
                    // same as `starts_with`.
                    "is_digit" | "is_numeric" => Some("rt_string_is_digit"),
                    "is_alpha" | "is_alphabetic" => Some("rt_string_is_alpha"),
                    "is_alphanumeric" | "is_alnum" => Some("rt_string_is_alnum"),
                    "is_whitespace" => Some("rt_string_is_whitespace"),
                    "replace" => Some("rt_string_replace"),
                    "to_upper" | "upper" => Some("rt_string_to_upper"),
                    "to_lower" | "lower" => Some("rt_string_to_lower"),
                    "to_int" | "to_i64" => Some("rt_string_to_int"),
                    "parse_int" | "parse_i32" | "parse_i64" => Some("rt_string_parse_int"),
                    "to_float" | "to_f64" | "parse_float" | "parse_f64" | "parse_f64_safe" => {
                        Some("rt_string_to_float")
                    }
                    // Receiver-polymorphic: see the matching note in
                    // llvm/emitter.rs. Routing `index_of` to the string-only
                    // `rt_string_find` made every array `index_of` return the
                    // -1 receiver-mismatch sentinel under LLVM while the
                    // Cranelift/JIT path returned the true index.
                    "index_of" => Some("rt_index_of"),
                    "find" | "find_str" => Some("rt_string_find"),
                    "rfind" | "last_index_of" => Some("rt_string_rfind"),
                    "to_string" | "to_text" | "str" => Some("rt_to_string"),
                    "slice" | "substring" => Some("rt_slice_text_bytes"),
                    "get" if llvm_get_owner_is_array(func_name) => Some("rt_at"),
                    "get" => Some("rt_get"),
                    "keys" => Some("rt_dict_keys"),
                    "values" => Some("rt_dict_values"),
                    // The name-only fallback is safe only for the exact Dict
                    // method shape. User methods were considered above.
                    "set" if uses_erased_collection_set_fallback(
                        vreg_types.get(receiver).copied(),
                        method,
                        args.len(),
                    ) && resolved_direct.is_none() => {
                        Some("rt_collection_set")
                    }
                    // Receiver-dispatched — see the matching arm in
                    // codegen/instr/closures_structs.rs. Name-keyed table with
                    // no receiver type, so `rt_dict_remove` here silently
                    // no-opped every array `.remove(i)` on the native lane too.
                    // doc/08_tracking/bug/array_remove_returns_mutated_array_not_removed_element_2026-07-20.md
                    "remove" => Some("rt_collection_remove"),
                    "filter" => Some("rt_array_filter"),
                    "sort" => Some("rt_array_sort"),
                    "reverse" => Some("rt_array_reverse"),
                    "first" => Some("rt_array_first"),
                    "last" => Some("rt_array_last"),
                    "find" => Some("rt_array_find"),
                    "any" => Some("rt_array_any"),
                    "all" => Some("rt_array_all"),
                    // LLVM-specific mappings (not in Cranelift, verified to exist)
                    "repeat" => Some("lib__common__string_core__str_repeat"),
                    // Route every `.map` through `rt_map` (matching `emitter.rs`):
                    // `rt_map` dispatches array receivers to `rt_array_map` and
                    // Option/Result receivers to `rt_option_map`. Using
                    // `rt_option_map` here dropped Array.map into Option map.
                    "map" => Some("rt_map"),
                    // Option/Result methods (LLVM-specific)
                    // `.unwrap()` must use the trap helper, NOT the raw payload reader.
                    // `rt_enum_payload` returns NIL for any receiver that is not a boxed
                    // heap Enum, and a FLAT nullable (`text?` holding a bare text pointer,
                    // the representation `rt_is_some`/`rt_is_none` already accept) is not
                    // one -- so every `.unwrap()` on a flat optional silently produced nil
                    // under LLVM while Cranelift (`codegen/instr/closures_structs.rs`) and
                    // the tree-walk interpreter returned the value. `rt_unwrap_or_trap`
                    // implements the flat-nullable convention ("not a boxed enum: return
                    // the value unchanged") and traps only on a genuine None/Err.
                    // `.unwrap_or(d)` likewise needs the two-arg helper; mapping it here
                    // dropped `d` entirely. `unwrap_err` keeps the raw reader: there is no
                    // exported err-trap twin, and routing it through the Ok-trap helper
                    // would abort on the very receiver it exists to read.
                    "unwrap" => Some(if !self.target.is_baremetal() && !self.target.is_wasm() { "rt_unwrap_or_trap_tagged" } else { "rt_unwrap_or_trap" }),
                    "unwrap_or" => Some("rt_unwrap_or_value"),
                    "unwrap_or_else" => Some("rt_unwrap_or_else"),
                    "unwrap_err" => Some(if !self.target.is_baremetal() && !self.target.is_wasm() { "rt_enum_payload_tagged" } else { "rt_enum_payload" }),
                    "is_none" => Some("rt_is_none"),
                    "is_some" => Some("rt_is_some"),
                    "is_ok" | "is_err" => Some("rt_enum_check_discriminant"),
                        _ => None,
                    }
                };

                if let Some(rt_name) = runtime_func {
                    if rt_name == "rt_len" {
                        let len_args = [*receiver];
                        if self.compile_inline_len(*dest, &len_args, vreg_map, builder, false)? {
                            return Ok(());
                        }
                    }
                    // rt_slice requires exactly 4 args: (collection, start, end, step).
                    // Handle it specially to pad missing optional args with defaults
                    // (matching Cranelift behavior in try_compile_builtin_method_call).
                    if rt_name == "rt_slice_text_bytes" {
                        let coll = self.get_vreg(receiver, vreg_map)?;
                        let coll_i64 = self.coerce_value_to_type(coll, Some(i64_type.into()), builder)?;
                        let start_val = if !args.is_empty() {
                            let v = self.get_vreg(&args[0], vreg_map)?;
                            self.coerce_value_to_type(v, Some(i64_type.into()), builder)?
                        } else {
                            i64_type.const_int(0, false).into()
                        };
                        let end_val = if args.len() > 1 {
                            let v = self.get_vreg(&args[1], vreg_map)?;
                            self.coerce_value_to_type(v, Some(i64_type.into()), builder)?
                        } else {
                            i64_type.const_int(i64::MAX as u64, false).into()
                        };
                        let step_val = if args.len() > 2 {
                            let v = self.get_vreg(&args[2], vreg_map)?;
                            self.coerce_value_to_type(v, Some(i64_type.into()), builder)?
                        } else {
                            i64_type.const_int(1, false).into()
                        };
                        let slice_fn_type = i64_type.fn_type(
                            &[i64_type.into(), i64_type.into(), i64_type.into(), i64_type.into()],
                            false,
                        );
                        let slice_fn = module
                            .get_function("rt_slice_text_bytes")
                            .unwrap_or_else(|| module.add_function("rt_slice_text_bytes", slice_fn_type, None));
                        let call_site = builder
                            .build_call(
                                slice_fn,
                                &[coll_i64.into(), start_val.into(), end_val.into(), step_val.into()],
                                "rtslice",
                            )
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_slice call", &e))?;
                        if let Some(d) = dest {
                            if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                                vreg_map.insert(*d, ret_val);
                            }
                        }
                        return Ok(());
                    }
                    // Call the runtime function with receiver + args
                    let mut all_args_vregs = vec![*receiver];
                    all_args_vregs.extend_from_slice(args);
                    let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = Vec::new();
                    for (arg_idx, arg) in all_args_vregs.iter().enumerate() {
                        let mut val = self.get_vreg(arg, vreg_map)?;
                        // Membership needle / `rt_get` index must be boxed to
                        // match the tagged store; see llvm_rt_arg_is_tagged_value.
                        if llvm_rt_arg_is_tagged_value(rt_name, arg_idx, vreg_types.get(arg).copied())
                            || (rt_name == "rt_collection_set" && arg_idx > 0)
                        {
                            val = self.build_wrap_membership_needle(*arg, val, vreg_types, builder, module)?;
                        }
                        let casted = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
                        arg_vals.push(casted.into());
                    }
                    let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
                        all_args_vregs.iter().map(|_| i64_type.into()).collect();
                    // FAM freestanding push ABI: rt_array_push returns the
                    // possibly realloc-moved header (i64), not a bool.
                    let fam_push_returns_header = self.target.array_push_returns_header();
                    let returns_bool = matches!(
                        rt_name,
                        "rt_array_clear"
                            | "rt_array_reverse"
                            | "rt_array_sort"
                            | "rt_contains"
                            | "rt_dict_contains"
                            | "rt_is_none"
                            | "rt_is_none_variant"
                            | "rt_is_some"
                            | "rt_array_any"
                            | "rt_array_all"
                    ) || (rt_name == "rt_array_push" && !fam_push_returns_header);
                    let fn_type = if returns_bool {
                        self.context_ref().bool_type().fn_type(&param_types, false)
                    } else {
                        i64_type.fn_type(&param_types, false)
                    };
                    let rt_func = module
                        .get_function(rt_name)
                        .unwrap_or_else(|| module.add_function(rt_name, fn_type, None));
                    let declared_params = rt_func.get_type().get_param_types().len();
                    let call_site = if declared_params != all_args_vregs.len() {
                        let fn_ptr = rt_func.as_global_value().as_pointer_value();
                        builder
                            .build_indirect_call(fn_type, fn_ptr, &arg_vals, "rtcall")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt method call", &e))?
                    } else {
                        builder
                            .build_call(rt_func, &arg_vals, "rtcall")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt method call", &e))?
                    };
                    // For in-place mutating methods, return receiver.
                    // `clear` is excluded because `rt_clear` returns the
                    // receiver for Array/Dict and a new empty text for String;
                    // discarding its return value would hand back the uncleared
                    // text receiver.
                    let in_place = matches!(method, "push" | "reverse" | "sort");
                    if let Some(d) = dest {
                        if in_place {
                            let recv_val = self.get_vreg(receiver, vreg_map)?;
                            vreg_map.insert(*d, recv_val);
                        } else if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                            let ret_val = if returns_bool {
                                self.coerce_value_to_type(ret_val, Some(i64_type.into()), builder)?
                            } else if (rt_name == "rt_array_write_span" || rt_name == "rt_array_fill_span")
                                && ret_val.is_int_value()
                            {
                                // Raw i64 count from both runtimes; this result is
                                // consumed as a tagged value, so tag it like
                                // `rt_value_int`: `(v << 3) | INT(0)`. Same as the
                                // Cranelift lowering (closures_structs.rs).
                                builder
                                    .build_left_shift(ret_val.into_int_value(), i64_type.const_int(3, false), "ws_count_tag")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("write_span count tag", &e))?
                                    .into()
                            } else {
                                ret_val
                            };
                            vreg_map.insert(*d, ret_val);
                        } else {
                            vreg_map.insert(*d, i64_type.const_int(0, false).into());
                        }
                    }
                } else {
                    // Fall back: resolve via import_map/use_map, then exact name, then suffix match
                    let mut all_args = vec![*receiver];
                    all_args.extend_from_slice(args);
                    let resolved = self
                        .use_map
                        .get(func_name)
                        .or_else(|| self.import_map.get(func_name))
                        .map(|s| s.as_str());
                    let dotted_name = func_name.replace("_dot_", ".");
                    let suffix_match = || -> Result<Option<inkwell::values::FunctionValue<'static>>, CompileError> {
                        let suffix = format!(".{}", dotted_name);
                        let mut func_opt = module.get_first_function();
                        let mut matches: Vec<(String, inkwell::values::FunctionValue)> = Vec::new();
                        while let Some(f) = func_opt {
                            let name = f.get_name().to_string_lossy().to_string();
                            if name.ends_with(&suffix) {
                                matches.push((name, f));
                            }
                            func_opt = f.get_next_function();
                        }
                        // The scan above keys on the LEAF NAME ONLY, so every symbol
                        // ending in `.<method>` collides regardless of its receiver
                        // type. Narrow by RECEIVER TYPE first, then by arity:
                        // `f64.to_f32` and `i64.to_f32` stop being ambiguous the
                        // moment the receiver's type is known.
                        //
                        // Narrowing never INVENTS a pick. A filter is applied only
                        // when it leaves exactly one candidate; if the receiver type
                        // is unknown, or still does not single one out, the ambiguity
                        // is reported exactly as before. Silently taking a first hit
                        // is the defect class this guard exists to catch.
                        if matches.len() > 1 {
                            if let Some(recv_name) =
                                vreg_types.get(receiver).copied().and_then(primitive_type_symbol_name)
                            {
                                let qualified = format!(".{}", recv_name);
                                let narrowed: Vec<_> = matches
                                    .iter()
                                    .filter(|(name, _)| match name.strip_suffix(&suffix) {
                                        Some(head) => head == recv_name || head.ends_with(&qualified),
                                        None => false,
                                    })
                                    .cloned()
                                    .collect();
                                if narrowed.len() == 1 {
                                    matches = narrowed;
                                }
                            }
                        }
                        if matches.len() > 1 {
                            let expected_params = 1 + args.len();
                            let narrowed: Vec<_> = matches
                                .iter()
                                .filter(|(_, f)| f.get_type().get_param_types().len() == expected_params)
                                .cloned()
                                .collect();
                            if narrowed.len() == 1 {
                                matches = narrowed;
                            }
                        }
                        // A SOLE suffix hit still carries no owner-type guarantee — the
                        // scan keys on the leaf name only. When the receiver's type is
                        // known and disagrees with the sole candidate's owner, reject it
                        // rather than binding blindly: `text.bytes()` had exactly one
                        // suffix match (`PointerSize.bytes`) and was bound unchecked,
                        // producing a wrong-callee SIGSEGV at Stage-3 self-host.
                        // doc/08_tracking/bug/stage3_selfhost_segv_bare_leaf_bytes_hijacked_to_pointersize_bytes_2026-08-09.md
                        if matches.len() == 1 {
                            if let Some(recv_name) =
                                vreg_types.get(receiver).copied().and_then(primitive_type_symbol_name)
                            {
                                let owner_ok = matches[0]
                                    .0
                                    .strip_suffix(&suffix)
                                    .is_some_and(|head| calls::suffix_owner_matches(head, recv_name));
                                if !owner_ok {
                                    matches.clear();
                                }
                            } else if !dotted_name.contains('.')
                                && vreg_types.get(receiver).copied().map_or(true, |t| {
                                    t == crate::hir::TypeId::ANY || t == crate::hir::TypeId::UNKNOWN
                                })
                            {
                                // A BARE leaf on an ERASED receiver carries no owner
                                // proof at all: neither the name nor the type names a
                                // class. Binding the sole same-leaf/same-arity user
                                // method made a text/array receiver run as that class
                                // (c01 AV reading 0x48 in `StrictSdnReaderV1.byte_at`).
                                // Fail closed: the call falls through to the bare
                                // extern below, which links only if a real `leaf`
                                // symbol exists, never to a guessed method.
                                // doc/08_tracking/bug/llvm_suffix_match_fallback_binds_untyped_receiver_to_user_method_2026-11-08.md
                                matches.clear();
                            }
                        }
                        match matches.len() {
                            0 => Ok(None),
                            1 => Ok(matches.pop().map(|(_, f)| f)),
                            _ => {
                                matches.sort_by(|a, b| a.0.cmp(&b.0));
                                let names = matches.into_iter().map(|(name, _)| name).collect::<Vec<_>>().join(", ");
                                Err(CompileError::semantic(format!(
                                    "ambiguous LLVM method resolution for `{func_name}` via suffix `{suffix}`: {names}"
                                )))
                            }
                        }
                    };
                    let called_func = resolved
                        .and_then(|n| module.get_function(n))
                        .or_else(|| resolved.and_then(|n| module.get_function(&n.replace("_dot_", "."))))
                        .or_else(|| module.get_function(func_name))
                        .or_else(|| module.get_function(&dotted_name));
                    let called_func = if let Some(func) = called_func {
                        Some(func)
                    } else if func_name == "set" && resolved.is_some() {
                        // An explicit cross-unit mapping is authoritative. Do
                        // not let a local, receiver-blind `.set` suffix steal
                        // it before the existing external declaration path.
                        None
                    } else {
                        suffix_match()?
                    };

                    // `resolved` (from use_map/import_map) is already the correct,
                    // final mangled symbol name for a genuine cross-module
                    // function -- it must be declared verbatim. Blindly
                    // replacing "_dot_" -> "." here corrupted any identifier that
                    // merely CONTAINS that substring as ordinary text (not a
                    // dot-escape marker), e.g. `cosine_from_dot_and_magnitudes`
                    // -> `cosine_from.and_magnitudes`, producing an undefined
                    // symbol at the final Stage-4 macOS link (2026-09-07). No
                    // `RUNTIME_FUNCS` spec name ever contains a literal '.', so
                    // the replace never helped a real lookup either -- only the
                    // unresolved bare-name fallback (`dotted_name`) still needs
                    // dot-unescaping, for genuine `Owner_dot_method` shims.
                    let fallback_name = resolved.map(|n| n.to_string()).unwrap_or_else(|| dotted_name.clone());
                    let runtime_spec = crate::codegen::runtime_sffi::RUNTIME_FUNCS
                        .iter()
                        .find(|spec| spec.name == fallback_name || spec.name == func_name || spec.name == dotted_name);
                    let fallback_param_types: Vec<inkwell::types::BasicMetadataTypeEnum> = runtime_spec
                        .map(|spec| {
                            spec.params
                                .iter()
                                .map(|ty| {
                                    if *ty == cranelift_codegen::ir::types::I8 {
                                        self.context_ref().i8_type().into()
                                    } else if *ty == cranelift_codegen::ir::types::I16 {
                                        self.context_ref().i16_type().into()
                                    } else if *ty == cranelift_codegen::ir::types::I32 {
                                        self.context_ref().i32_type().into()
                                    } else {
                                        i64_type.into()
                                    }
                                })
                                .collect()
                        })
                        .unwrap_or_else(|| all_args.iter().map(|_| i64_type.into()).collect());
                    let fallback_fn_type = if let Some(spec) = runtime_spec {
                        match spec.returns {
                            [] => self.context_ref().void_type().fn_type(&fallback_param_types, false),
                            [ret] if *ret == cranelift_codegen::ir::types::I8 => {
                                self.context_ref().i8_type().fn_type(&fallback_param_types, false)
                            }
                            [ret] if *ret == cranelift_codegen::ir::types::I16 => {
                                self.context_ref().i16_type().fn_type(&fallback_param_types, false)
                            }
                            [ret] if *ret == cranelift_codegen::ir::types::I32 => {
                                self.context_ref().i32_type().fn_type(&fallback_param_types, false)
                            }
                            _ => i64_type.fn_type(&fallback_param_types, false),
                        }
                    } else {
                        i64_type.fn_type(&fallback_param_types, false)
                    };
                    // Project mangling runs before per-unit LLVM emission and may
                    // already replace a cross-unit call target with its final
                    // `module__path__function` symbol. Such a target is neither a
                    // builtin receiver qualifier nor a name that use/import maps
                    // are required to retain. Preserve it verbatim as an extern;
                    // otherwise the builtin fail-closed branch below rejects every
                    // already-mangled free-function call in Stage 2.
                    let already_mangled_project_symbol =
                        func_name.contains("__") && !func_name.contains('.') && !func_name.contains("_dot_");
                    let func = if let Some(spec) = runtime_spec {
                        module
                            .get_function(spec.name)
                            .unwrap_or_else(|| module.add_function(spec.name, fallback_fn_type, None))
                    } else if let Some(f) = called_func {
                        f
                    } else if already_mangled_project_symbol {
                        module.add_function(func_name, fallback_fn_type, None)
                    } else if qualified_owner_is_user_type {
                        // Owner is a genuine (non-builtin) user type -- e.g.
                        // `DbValue.to_text`. `fallback_name` is load-bearing
                        // here: real Stage-2 binaries carry symbols spelled
                        // exactly this way for cross-unit qualified user
                        // methods (see the #4 fix comment above). Preserve the
                        // existing behaviour.
                        module.add_function(&fallback_name, fallback_fn_type, None)
                    } else {
                        // Owner IS a builtin receiver (str/text/...), and
                        // `runtime_func`/`called_func`/`runtime_spec` have all
                        // already failed to find real backing for `method`.
                        // `fallback_name` ("text.split_whitespace" etc.) was
                        // never a real exported symbol -- it is MIR's
                        // receiver-type qualifier, invented for builtin
                        // dispatch, not a mangled name any compiled unit ever
                        // emits. Blindly declaring it here is exactly the
                        // "resolve by name, ignore the receiver type" defect
                        // that hijacked `to_i64`, struct offsets, struct field
                        // types, and `to_text` in this codebase: it silently
                        // manufactures an extern that can never link, so a
                        // real cross-unit UFCS method sharing a leaf with no
                        // builtin (`str.split_whitespace`) surfaces as an
                        // undefined symbol at Stage-2 link instead of running.
                        //
                        // The one resolution `use_map`/`import_map` can still
                        // give us is by the BARE method name: those maps are
                        // keyed on the imported symbol's own name (see
                        // `collect_use_imports`), never on the "Type.method"
                        // qualifier MIR synthesizes for a builtin-typed
                        // receiver, so the `func_name`-keyed lookups above
                        // never had a chance to find a real UFCS function
                        // here. Try that lookup now; if it also comes up
                        // empty, fail closed instead of guessing.
                        let bare_resolved = self
                            .use_map
                            .get(method)
                            .or_else(|| self.import_map.get(method))
                            .map(|s| s.as_str());
                        let bare_func = bare_resolved.and_then(|n| {
                            module.get_function(n).or_else(|| module.get_function(&n.replace("_dot_", ".")))
                        });
                        // A bare, unqualified method name on a non-primitive receiver
                        // (a trait-typed value whose implementor lives in another
                        // unit, e.g. `strategy.implementation_identity()` in
                        // pure_database.spl) names no invented builtin qualifier.
                        // Cranelift declares it as an extern import of the bare
                        // name (`calls.rs`, `Linkage::Import`); do the same instead
                        // of rejecting a call Cranelift accepts.
                        let bare_extern_name = (!dotted_name.contains('.')
                            && vreg_types
                                .get(receiver)
                                .copied()
                                .is_some_and(|t| primitive_type_symbol_name(t).is_none()))
                        .then_some(func_name);
                        match bare_func
                            .or_else(|| bare_resolved.map(|n| module.add_function(n, fallback_fn_type, None)))
                            .or_else(|| bare_extern_name.map(|n| module.add_function(n, fallback_fn_type, None)))
                        {
                            Some(f) => f,
                            None => {
                                return Err(CompileError::semantic(format!(
                                    "cannot resolve method call `{func_name}`: receiver is a builtin type but `{method}` is neither a known runtime method nor a resolvable user definition (checked use_map/import_map for `{method}`)"
                                )));
                            }
                        }
                    };
                    let declared_param_types = func.get_type().get_param_types();
                    let mut raw_arg_vals: Vec<inkwell::values::IntValue> = Vec::new();
                    for (i, arg) in all_args.iter().enumerate() {
                        let val = self.get_vreg(arg, vreg_map)?;
                        let target_ty = declared_param_types
                            .get(i)
                            .copied()
                            .and_then(|ty| ty.try_into().ok())
                            .filter(|ty: &inkwell::types::BasicTypeEnum| !ty.is_pointer_type() && func.get_call_conventions() != 64)
                            .or_else(|| Some(i64_type.into()));
                        let casted = self.coerce_value_to_type(val, target_ty, builder)?;
                        raw_arg_vals.push(casted.into_int_value());
                    }
                    let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = Vec::new();
                    let runtime_name = runtime_spec.map(|spec| spec.name).unwrap_or(&fallback_name);
                    let boxed_indices = crate::codegen::instr::calls::boxed_text_arg_indices(runtime_name);
                    let text_indices = crate::codegen::instr::calls::process_c_runtime_arg_indices(runtime_name)
                        .map(|(indices, _)| indices)
                        .or_else(|| crate::codegen::instr::calls::text_arg_indices(runtime_name));
                    let mut freed_text_copies: Vec<inkwell::values::BasicValueEnum<'static>> = Vec::new();
                    if let Some(boxed_indices) = boxed_indices {
                        let rt_string_data = self.declare_rt_string_data(module);
                        let rt_string_len = module.get_function("rt_string_len").unwrap_or_else(|| {
                            module.add_function("rt_string_len", i64_type.fn_type(&[i64_type.into()], false), None)
                        });
                        let rt_string_new = self.declare_rt_string_new(module);
                        for (i, val) in raw_arg_vals.iter().enumerate() {
                            if boxed_indices.contains(&i) {
                                let ptr = builder
                                    .build_call(rt_string_data, &[(*val).into()], "sffi_boxed_text_ptr")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_data", &e))?
                                    .try_as_basic_value()
                                    .basic()
                                    .unwrap();
                                let len = builder
                                    .build_call(rt_string_len, &[(*val).into()], "sffi_boxed_text_len")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_len", &e))?
                                    .try_as_basic_value()
                                    .basic()
                                    .unwrap();
                                let boxed = builder
                                    .build_call(rt_string_new, &[ptr.into(), len.into()], "sffi_boxed_text_value")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_new", &e))?
                                    .try_as_basic_value()
                                    .basic()
                                    .unwrap();
                                if crate::codegen::instr::calls::boxed_text_copy_freed_after_call(runtime_name) {
                                    freed_text_copies.push(boxed);
                                }
                                arg_vals.push(boxed.into());
                            } else {
                                arg_vals.push((*val).into());
                            }
                        }
                    } else if let Some(text_indices) = text_indices {
                        let rt_string_data = self.declare_rt_string_data(module);
                        let rt_string_len = module.get_function("rt_string_len").unwrap_or_else(|| {
                            let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                            module.add_function("rt_string_len", fn_type, None)
                        });
                        for (i, val) in raw_arg_vals.iter().enumerate() {
                            if text_indices.contains(&i) {
                                let ptr = builder
                                    .build_call(rt_string_data, &[(*val).into()], "sffi_text_ptr")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_data", &e))?
                                    .try_as_basic_value()
                                    .basic()
                                    .unwrap_or_else(|| i64_type.const_int(0, false).into());
                                let len = builder
                                    .build_call(rt_string_len, &[(*val).into()], "sffi_text_len")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_len", &e))?
                                    .try_as_basic_value()
                                    .basic()
                                    .unwrap_or_else(|| i64_type.const_int(0, false).into());
                                arg_vals.push(ptr.into());
                                arg_vals.push(len.into());
                            } else {
                                arg_vals.push((*val).into());
                            }
                        }
                    } else {
                        arg_vals.extend(
                            raw_arg_vals
                                .iter()
                                .map(|v| inkwell::values::BasicMetadataValueEnum::from(*v)),
                        );
                    }
                    let declared_params = func.get_type().get_param_types().len();
                    let typed = Self::ptr_arg_needs_typed_call(&func.get_type().get_param_types(), &arg_vals);
                    let call_site = if func.get_call_conventions() == 64 {
                        self.build_system_abi_call(func, &arg_vals, builder, "mcall")?
                    } else if declared_params != arg_vals.len() || typed {
                        let fn_ptr = func.as_global_value().as_pointer_value();
                        let call_ty = if typed { self.call_type_from_args(func.get_type(), &arg_vals) } else { fallback_fn_type };
                        builder
                            .build_indirect_call(call_ty, fn_ptr, &arg_vals, "mcall")
                            .map_err(|e| crate::error::factory::llvm_build_failed("method call", &e))?
                    } else {
                        self.words_to_declared_ptrs(&func.get_type().get_param_types(), &mut arg_vals, builder)?;
                        builder
                            .build_call(func, &arg_vals, "mcall")
                            .map_err(|e| crate::error::factory::llvm_build_failed("method call", &e))?
                    };
                    self.free_boxed_text_copies(module, builder, &freed_text_copies)?;
                    if let Some(d) = dest {
                        if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                            let ret_val = self.widen_system_abi_return(&func, ret_val, builder)?;
                            vreg_map.insert(*d, self.ptr_result_to_word(ret_val, builder)?);
                        } else {
                            vreg_map.insert(*d, i64_type.const_int(0, false).into());
                        }
                    }
                }
            }
            MirInst::BuiltinMethod {
                dest,
                receiver,
                receiver_type,
                method,
                args,
                ..
            } => {
                // Map builtin method calls to runtime functions (matching Cranelift backend)
                let i64_type = self.runtime_int_type();
                if method == "byte_len" {
                    if !matches!(receiver_type.as_str(), "str" | "text" | "String" | "string") {
                        return Err(CompileError::semantic("byte_len requires a text receiver"));
                    }
                    if !args.is_empty() {
                        return Err(CompileError::semantic("text.byte_len expects no arguments"));
                    }
                    if vreg_types.get(receiver).is_some_and(|ty| {
                        *ty != crate::hir::TypeId::STRING && *ty != crate::hir::TypeId::ANY
                    }) {
                        return Err(CompileError::semantic("text.byte_len requires a text receiver"));
                    }
                }
                let receiver_val = self.get_vreg(receiver, vreg_map)?;
                let receiver_i64 = self.coerce_value_to_type(receiver_val, Some(i64_type.into()), builder)?;

                // Determine runtime function name based on receiver type and method
                let rt_name: Option<&str> = match (receiver_type.as_str(), method.as_str()) {
                    ("Array" | "array", "push") => Some("rt_array_push"),
                    ("Array" | "array", "len") => Some("rt_array_len"),
                    ("Array" | "array", "get") => Some("rt_at"), // see llvm_get_owner_is_array
                    ("Array" | "array", "set") => Some("rt_index_set"),
                    ("Array" | "array", "pop") => Some("rt_array_pop"),
                    ("Array" | "array", "clear") => Some("rt_array_clear"),
                    ("Array" | "array", "reserve") => Some("rt_array_reserve"),
                    ("String" | "string", "len") => Some("rt_string_len"),
                    ("str" | "text" | "String" | "string", "byte_len") => Some("rt_string_len"),
                    ("String" | "string", "concat") => Some("rt_string_concat"),
                    ("String" | "string", "starts_with") => Some("rt_string_starts_with"),
                    ("String" | "string", "ends_with") => Some("rt_string_ends_with"),
                    ("String" | "string", "contains")
                    | ("Array" | "array", "contains")
                    | ("Dict" | "dict", "contains")
                    | ("String" | "string", "has")
                    | ("Array" | "array", "has")
                    | ("Dict" | "dict", "has") => Some("rt_contains"),
                    ("String" | "string", "substring") => Some("rt_slice_text_bytes"),
                    ("String" | "string", "split") => Some("rt_string_split"),
                    ("String" | "string" | "str" | "text", "trim" | "trimmed" | "strip") => {
                        Some("rt_string_trim")
                    }
                    ("String" | "string" | "str" | "text", "trim_start") => Some("rt_string_trim_start"),
                    ("String" | "string" | "str" | "text", "trim_end") => Some("rt_string_trim_end"),
                    ("String" | "string", "replace") => Some("rt_string_replace"),
                    ("String" | "string" | "str" | "text", "find" | "find_str" | "index_of") => Some("rt_string_find"),
                    ("String" | "string", "to_upper") | ("String" | "string", "upper") => Some("rt_string_to_upper"),
                    ("String" | "string", "to_lower") | ("String" | "string", "lower") => Some("rt_string_to_lower"),
                    ("String" | "string", "char_at") => Some("rt_string_char_at"),
                    ("String" | "string", "char_code_at") => Some("rt_string_char_code_at"),
                    ("String" | "string", "byte_at") => Some("rt_string_byte_at"),
                    ("Dict" | "dict", "get") => Some("rt_index_get"),
                    ("Dict" | "dict", "set") => Some("rt_dict_set"),
                    ("Dict" | "dict", "len") => Some("rt_dict_len"),
                    ("Dict" | "dict", "clear") => Some("rt_dict_clear"),
                    ("Dict" | "dict", "keys") => Some("rt_dict_keys"),
                    ("Dict" | "dict", "values") => Some("rt_dict_values"),
                    // `rt_dict_contains` is the exported name in BOTH runtimes
                    // (Rust: `rt_dict_contains(dict, key) -> bool`; C:
                    // `int8_t rt_dict_contains(int64_t, int64_t)`). This used to
                    // map to `rt_dict_contains_key`, which is defined in neither,
                    // so `d.contains_key(k)` failed at link time under the LLVM
                    // backend.
                    ("Dict" | "dict", "contains_key") => Some("rt_dict_contains"),
                    ("Tuple" | "tuple", "get") => Some("rt_tuple_get"),
                    ("Tuple" | "tuple", "len") => Some("rt_tuple_len"),
                    ("Tuple" | "tuple", "set") => Some("rt_tuple_set"),
                    ("Array" | "array", "slice") | ("String" | "string", "slice") => Some("rt_slice_text_bytes"),
                    ("Array" | "array", "join") => Some("rt_string_join"),
                    ("Array" | "array", "sort") => Some("rt_array_sort"),
                    ("Array" | "array", "reverse") => Some("rt_array_reverse"),
                    ("Array" | "array", "filter") => Some("rt_array_filter"),
                    ("Array" | "array", "map") => Some("rt_array_map"),
                    ("Array" | "array", "each") | ("Array" | "array", "for_each") => Some("rt_array_each"),
                    ("Array" | "array", "find") => Some("rt_array_find"),
                    ("Array" | "array", "any") => Some("rt_array_any"),
                    ("Array" | "array", "all") => Some("rt_array_all"),
                    ("Array" | "array", "reduce") | ("Array" | "array", "fold") => Some("rt_array_reduce"),
                    _ => None,
                };

                if let Some(rt_fn_name) = rt_name {
                    // rt_slice: handle specially to pad missing optional args
                    if rt_fn_name == "rt_slice_text_bytes" {
                        let start_val = if !args.is_empty() {
                            let v = self.get_vreg(&args[0], vreg_map)?;
                            self.coerce_value_to_type(v, Some(i64_type.into()), builder)?
                        } else {
                            i64_type.const_int(0, false).into()
                        };
                        let end_val = if args.len() > 1 {
                            let v = self.get_vreg(&args[1], vreg_map)?;
                            self.coerce_value_to_type(v, Some(i64_type.into()), builder)?
                        } else {
                            i64_type.const_int(i64::MAX as u64, false).into()
                        };
                        let step_val = if args.len() > 2 {
                            let v = self.get_vreg(&args[2], vreg_map)?;
                            self.coerce_value_to_type(v, Some(i64_type.into()), builder)?
                        } else {
                            i64_type.const_int(1, false).into()
                        };
                        let slice_fn_type = i64_type.fn_type(
                            &[i64_type.into(), i64_type.into(), i64_type.into(), i64_type.into()],
                            false,
                        );
                        let slice_fn = module
                            .get_function("rt_slice_text_bytes")
                            .unwrap_or_else(|| module.add_function("rt_slice_text_bytes", slice_fn_type, None));
                        let call_site = builder
                            .build_call(
                                slice_fn,
                                &[receiver_i64.into(), start_val.into(), end_val.into(), step_val.into()],
                                "bslice",
                            )
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_slice builtin call", &e))?;
                        if let Some(d) = dest {
                            if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                                vreg_map.insert(*d, ret_val);
                            }
                        }
                        return Ok(());
                    }
                    // Build arg list: receiver + method args
                    let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = vec![receiver_i64.into()];
                    for arg in args.iter() {
                        let val = self.get_vreg(arg, vreg_map)?;
                        let casted = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
                        arg_vals.push(casted.into());
                    }
                    let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
                        arg_vals.iter().map(|_| i64_type.into()).collect();
                    let fn_type = i64_type.fn_type(&param_types, false);
                    let rt_func = module
                        .get_function(rt_fn_name)
                        .unwrap_or_else(|| module.add_function(rt_fn_name, fn_type, None));
                    let call_site = builder
                        .build_call(rt_func, &arg_vals, "bcall")
                        .map_err(|e| crate::error::factory::llvm_build_failed("builtin call", &e))?;
                    if let Some(d) = dest {
                        if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                            vreg_map.insert(*d, self.ptr_result_to_word(ret_val, builder)?);
                        } else {
                            vreg_map.insert(*d, i64_type.const_int(0, false).into());
                        }
                    }
                } else {
                    // Fallback: try calling the method by name (may be user-defined)
                    let mut all_args = vec![*receiver];
                    all_args.extend_from_slice(args);
                    let func = module.get_function(method);
                    if let Some(func) = func {
                        let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = Vec::new();
                        for arg in &all_args {
                            let val = self.get_vreg(arg, vreg_map)?;
                            let casted = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
                            arg_vals.push(casted.into());
                        }
                        let call_site = builder
                            .build_call(func, &arg_vals, "bcall")
                            .map_err(|e| crate::error::factory::llvm_build_failed("builtin call", &e))?;
                        if let Some(d) = dest {
                            if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                                vreg_map.insert(*d, ret_val);
                            } else {
                                vreg_map.insert(*d, i64_type.const_int(0, false).into());
                            }
                        }
                    } else {
                        // Method not found — return nil
                        if let Some(d) = dest {
                            vreg_map.insert(*d, i64_type.const_int(3, false).into());
                            // tagged nil
                        }
                    }
                }
            }
            MirInst::ExternMethodCall {
                dest,
                receiver,
                class_name,
                method_name,
                args,
                ..
            } => {
                // Compile as ClassName.method_name(receiver?, args...)
                let i64_type = self.runtime_int_type();
                let full_name = format!("{}.{}", class_name, method_name);
                let mut all_args: Vec<crate::mir::VReg> = Vec::new();
                if let Some(r) = receiver {
                    all_args.push(*r);
                }
                all_args.extend_from_slice(args);
                // Resolve via import_map/use_map first
                let resolved_full = self
                    .use_map
                    .get(full_name.as_str())
                    .or_else(|| self.import_map.get(full_name.as_str()));
                let resolved_method = self
                    .use_map
                    .get(method_name.as_str())
                    .or_else(|| self.import_map.get(method_name.as_str()));
                let dotted_full = full_name.replace("_dot_", ".");
                let dotted_method = method_name.replace("_dot_", ".");
                let func = resolved_full
                    .and_then(|n| module.get_function(n))
                    .or_else(|| resolved_full.and_then(|n| module.get_function(&n.replace("_dot_", "."))))
                    .or_else(|| module.get_function(&full_name))
                    .or_else(|| module.get_function(&dotted_full))
                    .or_else(|| resolved_method.and_then(|n| module.get_function(n)))
                    .or_else(|| resolved_method.and_then(|n| module.get_function(&n.replace("_dot_", "."))))
                    .or_else(|| module.get_function(method_name))
                    .or_else(|| module.get_function(&dotted_method));
                let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
                    all_args.iter().map(|_| i64_type.into()).collect();
                let fn_type = i64_type.fn_type(&param_types, false);
                // Same defect class as the MethodCallStatic fallback above: a
                // resolved use_map/import_map symbol is already the correct
                // final mangled name and must not be dot-unescaped, or an
                // identifier that merely contains "_dot_" as ordinary text
                // gets corrupted into an undefined symbol at link time
                // (2026-09-07).
                let fallback_name = resolved_full
                    .map(|n| n.to_string())
                    .or_else(|| resolved_method.map(|n| n.to_string()))
                    .unwrap_or_else(|| dotted_full.clone());
                let func = func.unwrap_or_else(|| module.add_function(&fallback_name, fn_type, None));
                let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = Vec::new();
                for arg in &all_args {
                    let val = self.get_vreg(arg, vreg_map)?;
                    let casted = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
                    arg_vals.push(casted.into());
                }
                let declared_params = func.get_type().get_param_types().len();
                let call_site = if declared_params != all_args.len() {
                    let fn_ptr = func.as_global_value().as_pointer_value();
                    builder
                        .build_indirect_call(fn_type, fn_ptr, &arg_vals, "ecall")
                        .map_err(|e| crate::error::factory::llvm_build_failed("extern call", &e))?
                } else {
                    builder
                        .build_call(func, &arg_vals, "ecall")
                        .map_err(|e| crate::error::factory::llvm_build_failed("extern call", &e))?
                };
                if let Some(d) = dest {
                    if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                        vreg_map.insert(*d, ret_val);
                    } else {
                        vreg_map.insert(*d, i64_type.const_int(0, false).into());
                    }
                }
            }

            // Global variable access
            MirInst::GlobalLoad { dest, global_name, ty } => {
                let i64_type = self.runtime_int_type();
                if let Some(global) = module.get_global(global_name) {
                    let loaded = builder
                        .build_load(i64_type, global.as_pointer_value(), "gload")
                        .map_err(|e| crate::error::factory::llvm_build_failed("global load", &e))?;
                    vreg_map.insert(*dest, loaded);
                } else {
                    let resolved_name = self
                        .use_map
                        .get(global_name.as_str())
                        .or_else(|| self.import_map.get(global_name.as_str()))
                        .map(|s| s.as_str())
                        .unwrap_or(global_name.as_str());
                    let resolved_dotted = resolved_name.replace("_dot_", ".");
                    let boxed_fn = module
                        .get_function(&crate::codegen::boxed_entry_name(global_name))
                        .or_else(|| module.get_function(&crate::codegen::boxed_entry_name(resolved_name)))
                        .or_else(|| module.get_function(&crate::codegen::boxed_entry_name(&resolved_dotted)));

                    if let Some(boxed_fn) = boxed_fn {
                        let closure_rv = self.build_zero_capture_boxed_closure(boxed_fn, builder, module)?;
                        vreg_map.insert(*dest, closure_rv);
                    } else if let Some(func) = module
                        .get_function(resolved_name)
                        .or_else(|| module.get_function(&resolved_dotted))
                        .or_else(|| module.get_function(global_name))
                    {
                        let alloc_fn_type = i64_type.fn_type(&[i64_type.into()], false);
                        let alloc_fn = module
                            .get_function("rt_alloc")
                            .unwrap_or_else(|| module.add_function("rt_alloc", alloc_fn_type, None));
                        let closure_size = i64_type.const_int(16, false);
                        let alloc_call = builder
                            .build_call(alloc_fn, &[closure_size.into()], "alloc_closure")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_alloc", &e))?;
                        let closure_i64 = alloc_call
                            .try_as_basic_value()
                            .basic()
                            .ok_or_else(|| CompileError::semantic("rt_alloc did not return closure storage"))?;
                        let closure_ptr = builder
                            .build_int_to_ptr(
                                closure_i64.into_int_value(),
                                self.context_ref().ptr_type(inkwell::AddressSpace::default()),
                                "closure_ptr",
                            )
                            .map_err(|e| crate::error::factory::llvm_build_failed("int_to_ptr", &e))?;
                        let fn_addr = builder
                            .build_ptr_to_int(func.as_global_value().as_pointer_value(), i64_type, "fn_addr")
                            .map_err(|e| crate::error::factory::llvm_build_failed("ptr_to_int", &e))?;
                        let direct_marker = i64_type.const_int(0x5344_4952_4543_5446, false);
                        let slot_ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
                        let fn_slot = builder
                            .build_pointer_cast(closure_ptr, slot_ptr_type, "fn_slot")
                            .map_err(|e| crate::error::factory::llvm_cast_failed("cast fn slot", &e))?;
                        builder
                            .build_store(fn_slot, fn_addr)
                            .map_err(|e| crate::error::factory::llvm_build_failed("store fn addr", &e))?;
                        let marker_ptr = unsafe {
                            builder.build_gep(
                                self.context_ref().i8_type(),
                                closure_ptr,
                                &[self.context_ref().i32_type().const_int(8, false)],
                                "closure_marker_ptr",
                            )
                        }
                        .map_err(|e| crate::error::factory::llvm_build_failed("gep marker", &e))?;
                        let marker_slot = builder
                            .build_pointer_cast(marker_ptr, slot_ptr_type, "marker_slot")
                            .map_err(|e| crate::error::factory::llvm_cast_failed("cast marker slot", &e))?;
                        builder
                            .build_store(marker_slot, direct_marker)
                            .map_err(|e| crate::error::factory::llvm_build_failed("store marker", &e))?;
                        vreg_map.insert(*dest, closure_i64);
                    } else {
                        return Err(CompileError::semantic(format!(
                            "llvm global load referenced undeclared symbol `{}`",
                            global_name
                        )));
                    }
                }
            }
            MirInst::GlobalStore { global_name, value, ty } => {
                let i64_type = self.runtime_int_type();
                let val = self.get_vreg(value, vreg_map)?;
                let coerced = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
                let global = module.get_global(global_name).ok_or_else(|| {
                    CompileError::semantic(format!(
                        "llvm global store referenced undeclared symbol `{}`",
                        global_name
                    ))
                })?;
                let _ = builder.build_store(global.as_pointer_value(), coerced);
            }
            // Advanced memory instructions (not yet implemented — insert default dest values)
            MirInst::GetElementPtr { dest, .. } | MirInst::NeighborLoad { dest, .. } => {
                let default_val = self.runtime_int_type().const_int(0, false);
                vreg_map.insert(*dest, default_val.into());
            }
            MirInst::Wait { dest, .. } => {
                if let Some(d) = dest {
                    let default_val = self.runtime_int_type().const_int(0, false);
                    vreg_map.insert(*d, default_val.into());
                }
            }
            MirInst::GlobalStore { .. } => {}
        }

        Ok(())
    }

    // ============================================================================
    // Helper: VReg access
    // ============================================================================

    #[cfg(feature = "llvm")]
    fn get_vreg(
        &self,
        vreg: &crate::mir::VReg,
        vreg_map: &VRegMap,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        Ok(vreg_map
            .get(vreg)
            .copied()
            .unwrap_or_else(|| self.runtime_int_type().const_int(0, false).into()))
    }

    #[cfg(feature = "llvm")]
    fn get_vreg_val(
        &self,
        vreg: &crate::mir::VReg,
        vreg_map: &VRegMap,
        i64_type: inkwell::types::IntType<'static>,
    ) -> inkwell::values::BasicValueEnum<'static> {
        vreg_map
            .get(vreg)
            .copied()
            .unwrap_or_else(|| i64_type.const_int(0, false).into())
    }

    #[cfg(feature = "llvm")]
    fn compile_emitter_simd_instruction(
        &self,
        inst: &crate::mir::MirInst,
        vreg_map: &mut VRegMap,
        local_allocas: &std::collections::HashMap<usize, inkwell::values::PointerValue<'static>>,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<(), CompileError> {
        let mut emitter = super::emitter::LlvmEmitter {
            backend: self,
            vreg_map,
            local_allocas,
            builder,
            module,
        };
        crate::codegen::dispatch::dispatch_instruction(&mut emitter, inst)
            .map_err(|e| crate::error::factory::llvm_build_failed("simd_dispatch", &e))
    }

    #[cfg(feature = "llvm")]
    fn redirect_to_trait_vtable(
        &self,
        vtable_ptr: inkwell::values::PointerValue<'static>,
        trait_name: Option<&str>,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::PointerValue<'static>, CompileError> {
        let Some(pairs) = trait_name.and_then(|t| self.vtable_trait_redirects.borrow().get(t).cloned()) else {
            return Ok(vtable_ptr);
        };
        if pairs.is_empty() {
            return Ok(vtable_ptr);
        }
        let i64_type = self.runtime_int_type();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let current_bb = builder
            .get_insert_block()
            .ok_or_else(|| crate::error::factory::llvm_build_failed("vtable redirect block", &"missing insert block"))?;
        let current_fn = current_bb
            .get_parent()
            .ok_or_else(|| crate::error::factory::llvm_build_failed("vtable redirect fn", &"missing parent fn"))?;
        let merge_bb = self.context_ref().append_basic_block(current_fn, "vtable_redirect_merge");

        let vtable_int = builder
            .build_ptr_to_int(vtable_ptr, i64_type, "vtable_hdr_int")
            .map_err(|e| crate::error::factory::llvm_build_failed("vtable ptrtoint", &e))?;

        let global_pairs: Vec<(inkwell::values::PointerValue<'static>, inkwell::values::PointerValue<'static>)> = {
            let module_ref = self.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let get_or_declare = |sym: &str| {
                module
                    .get_global(sym)
                    .unwrap_or_else(|| {
                        let g = module.add_global(ptr_type.array_type(1), None, sym);
                        g.set_linkage(inkwell::module::Linkage::External);
                        g
                    })
                    .as_pointer_value()
            };
            pairs
                .iter()
                .map(|(header_sym, trait_sym)| (get_or_declare(header_sym), get_or_declare(trait_sym)))
                .collect()
        };

        let mut incoming: Vec<(inkwell::values::BasicValueEnum<'static>, inkwell::basic_block::BasicBlock<'static>)> =
            Vec::with_capacity(global_pairs.len() + 1);
        for (header_ptr, trait_ptr) in global_pairs {
            let header_int = builder
                .build_ptr_to_int(header_ptr, i64_type, "vtable_expected_int")
                .map_err(|e| crate::error::factory::llvm_build_failed("header ptrtoint", &e))?;
            let hit = builder
                .build_int_compare(inkwell::IntPredicate::EQ, vtable_int, header_int, "vtable_hit")
                .map_err(|e| crate::error::factory::llvm_build_failed("compare vtable header", &e))?;
            let next_bb = self.context_ref().append_basic_block(current_fn, "vtable_redirect_next");
            let from_bb = builder.get_insert_block().unwrap();
            builder
                .build_conditional_branch(hit, merge_bb, next_bb)
                .map_err(|e| crate::error::factory::llvm_build_failed("vtable redirect branch", &e))?;
            incoming.push((trait_ptr.into(), from_bb));
            builder.position_at_end(next_bb);
        }
        let fallback_bb = builder.get_insert_block().unwrap();
        builder
            .build_unconditional_branch(merge_bb)
            .map_err(|e| crate::error::factory::llvm_build_failed("vtable redirect fallback", &e))?;
        incoming.push((vtable_ptr.into(), fallback_bb));

        builder.position_at_end(merge_bb);
        let phi = builder
            .build_phi(ptr_type, "vtable_redirected")
            .map_err(|e| crate::error::factory::llvm_build_failed("vtable redirect phi", &e))?;
        let incoming_refs: Vec<(&dyn inkwell::values::BasicValue<'static>, inkwell::basic_block::BasicBlock<'static>)> =
            incoming.iter().map(|(v, bb)| (v as &dyn inkwell::values::BasicValue<'static>, *bb)).collect();
        phi.add_incoming(&incoming_refs);
        Ok(phi.as_basic_value().into_pointer_value())
    }
}

// ============================================================================
// Stub implementation for non-LLVM builds
// ============================================================================

#[cfg(not(feature = "llvm"))]
impl LlvmBackend {
    pub fn compile_function(&self, _func: &MirFunction) -> Result<(), CompileError> {
        Err(crate::error::factory::llvm_feature_not_enabled())
    }
}

#[cfg(all(test, feature = "llvm"))]
mod tests {
    use super::*;
    use crate::codegen::backend_trait::NativeBackend;
    use crate::mir::{CallTarget, LocalKind, MirInst, MirLocal, Terminator, VReg};
    use simple_common::target::{Target, TargetArch, TargetOS};
    use std::collections::HashMap;

    /// BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210: `compile_binop` widens an
    /// f32 x f64 pair to f64 (`fmix_ext_*`), so the vreg type map must record
    /// F64 for either operand order, not the LEFT operand's F32. Same-width and
    /// float x int pairs keep their existing types.
    #[test]
    fn llvm_binop_result_type_mixed_float_width_is_f64() {
        use crate::hir::{BinOp, TypeId};
        let cases = [
            (TypeId::F32, TypeId::F64, TypeId::F64),
            (TypeId::F64, TypeId::F32, TypeId::F64),
            (TypeId::F32, TypeId::F32, TypeId::F32),
            (TypeId::F32, TypeId::I64, TypeId::F32),
            (TypeId::I64, TypeId::F32, TypeId::F32),
        ];
        for op in [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div, BinOp::Mod, BinOp::Pow] {
            for (lhs, rhs, want) in cases {
                let got = binop_result_type(op, Some(lhs), Some(rhs));
                assert_eq!(got, Some(want), "{op:?} {lhs:?},{rhs:?}");
            }
        }
        let cmp = binop_result_type(BinOp::Lt, Some(TypeId::F32), Some(TypeId::F64));
        assert_eq!(cmp, Some(TypeId::BOOL));
    }

    /// MIR callers must not silently discard Yield when they bypass fallback selection.
    #[test]
    fn llvm_yield_refusal_errors_on_x86_and_x64() {
        use crate::hir::TypeId;
        use crate::mir::{MirFunction, MirInst, Terminator, VReg};
        use simple_parser::ast::Visibility;

        for arch in [TargetArch::X86_64, TargetArch::X86] {
            let backend = LlvmBackend::new(Target::new(arch, TargetOS::Linux)).unwrap();
            backend.create_module("yield_refusal").unwrap();
            let mut func = MirFunction::new("yield_value".to_string(), TypeId::I64, Visibility::Public);
            func.blocks[0].instructions.push(MirInst::ConstInt {
                dest: VReg(0),
                value: 42,
            });
            func.blocks[0].instructions.push(MirInst::Yield { value: VReg(0) });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

            let error = backend.compile_function(&func).expect_err("Yield must not compile as a no-op");
            assert!(
                error.to_string().contains("generators unsupported on LLVM backend"),
                "unexpected failure instead of the generator refusal: {error}"
            );
        }
    }

    /// The refusal is specific to Yield, not ordinary MIR value production/return.
    #[test]
    fn llvm_yield_refusal_preserves_ordinary_return() {
        use crate::hir::TypeId;
        use crate::mir::{MirFunction, MirInst, Terminator, VReg};
        use simple_parser::ast::Visibility;

        let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).unwrap();
        backend.create_module("ordinary_return_control").unwrap();
        let mut func = MirFunction::new("ordinary_return".to_string(), TypeId::I64, Visibility::Public);
        func.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 42,
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

        backend.compile_function(&func).unwrap();
        // MIR vregs initially live in allocas. The real object-emission path
        // runs LLVM optimization before the constant-return oracle is valid.
        let object = backend.emit_object(&crate::mir::MirModule::default()).unwrap();
        assert!(!object.is_empty(), "ordinary MIR must emit actual object bytes");
        backend.verify().unwrap();
        let optimized_ir = backend.get_ir().unwrap();
        assert!(optimized_ir.contains("ret i64 42"), "{optimized_ir}");
    }



    #[test]
    fn checked_typed_word_reads_use_layout_aware_runtime_getters() {
        for name in ["rt_typed_words_u32_at", "rt_typed_words_u64_at"] {
            let mut backend = LlvmBackend::new(Target::host()).unwrap();
            backend.create_module("checked_word_getter").unwrap();
            let mut function = MirFunction::new(
                "probe".to_string(), crate::hir::TypeId::I64,
                simple_parser::ast::Visibility::Public,
            );
            function.params.push(MirLocal {
                name: "array".to_string(), ty: crate::hir::TypeId::ANY,
                kind: LocalKind::Parameter, is_ghost: false,
            });
            function.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(1), value: 0 });
            function.blocks[0].instructions.push(MirInst::Call {
                dest: Some(VReg(2)), target: CallTarget::from_name(name),
                args: vec![VReg(0), VReg(1)],
            });
            function.blocks[0].terminator = Terminator::Return(Some(VReg(2)));
            backend.compile_function(&function).unwrap();
            backend.verify().unwrap();
            let ir = backend.get_ir().unwrap();
            assert!(ir.contains(&format!("call i64 @{name}(")), "{ir}");
        }
    }

    #[test]
    fn packed_f64_array_accessors_pass_and_return_raw_doubles() {
        let mut backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("packed_f64_accessors").unwrap();
        let mut function = MirFunction::new(
            "probe".to_string(), crate::hir::TypeId::F64,
            simple_parser::ast::Visibility::Public,
        );
        function.params.push(MirLocal {
            name: "array".to_string(), ty: crate::hir::TypeId::ANY,
            kind: LocalKind::Parameter, is_ghost: false,
        });
        function.params.push(MirLocal {
            name: "value".to_string(), ty: crate::hir::TypeId::F64,
            kind: LocalKind::Parameter, is_ghost: false,
        });
        let block = &mut function.blocks[0].instructions;
        block.push(MirInst::ConstInt { dest: VReg(2), value: 0 });
        block.push(MirInst::Call {
            dest: None, target: CallTarget::from_name("rt_typed_f64_set"),
            args: vec![VReg(0), VReg(2), VReg(1)],
        });
        block.push(MirInst::Call {
            dest: None, target: CallTarget::from_name("rt_typed_f64_push"),
            args: vec![VReg(0), VReg(1)],
        });
        block.push(MirInst::Call {
            dest: Some(VReg(3)), target: CallTarget::from_name("rt_typed_f64_at"),
            args: vec![VReg(0), VReg(2)],
        });
        function.blocks[0].terminator = Terminator::Return(Some(VReg(3)));
        backend.compile_function(&function).unwrap();
        backend.verify().unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("declare i8 @rt_typed_f64_set(i64, i64, double)"), "{ir}");
        assert!(ir.contains("declare i8 @rt_typed_f64_push(i64, double)"), "{ir}");
        assert!(ir.contains("declare double @rt_typed_f64_at(i64, i64)"), "{ir}");
        assert!(ir.contains("call double @rt_typed_f64_at("), "{ir}");
    }

    fn byte_len_dispatch_ir(inst: MirInst, receiver_type: crate::hir::TypeId) -> Result<String, CompileError> {
        let backend = LlvmBackend::new(Target::host())?;
        backend.create_module("byte_len_dispatch")?;
        let mut function = MirFunction::new(
            "probe".to_string(), crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        function.params.push(MirLocal {
            name: "receiver".to_string(), ty: receiver_type,
            kind: LocalKind::Parameter, is_ghost: false,
        });
        function.blocks[0].instructions.push(inst);
        function.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        backend.compile_function(&function)?;
        backend.verify()?;
        backend.get_ir()
    }

    #[test]
    fn text_byte_len_dispatch_uses_one_argument_byte_abi_for_every_text_alias() {
        for owner in ["str", "text", "String", "string", "lib__common__string_core__str"] {
            for separator in [".", "_dot_"] {
                let name = format!("{owner}{separator}byte_len");
                for inst in [
                    MirInst::Call {
                        dest: Some(VReg(1)), target: CallTarget::from_name(&name), args: vec![VReg(0)],
                    },
                    MirInst::MethodCallStatic {
                        dest: Some(VReg(1)), receiver: VReg(0), func_name: name.clone(), args: vec![],
                    },
                ] {
                    let ir = byte_len_dispatch_ir(inst, crate::hir::TypeId::STRING).unwrap();
                    assert!(ir.contains("call i64 @rt_string_len(i64 "), "{name}: {ir}");
                    assert!(ir.contains("declare i64 @rt_string_len(i64)"), "{name}: {ir}");
                    assert!(!ir.contains("rt_string_char_count"), "{name}: {ir}");
                }
            }
        }
        for owner in ["str", "text", "String", "string"] {
            let inst = MirInst::BuiltinMethod {
                dest: Some(VReg(1)), receiver: VReg(0), receiver_type: owner.to_string(),
                method: "byte_len".to_string(), args: vec![],
            };
            let ir = byte_len_dispatch_ir(inst, crate::hir::TypeId::STRING).unwrap();
            assert!(ir.contains("call i64 @rt_string_len(i64 "), "{owner}: {ir}");
            assert!(ir.contains("declare i64 @rt_string_len(i64)"), "{owner}: {ir}");
        }
    }

    /// stage2 link `Unresolved symbol preview: byte_len`: MIR hands the LLVM
    /// backend a BARE `byte_len` (no `str.`/`text.` owner) for a `.byte_len()`
    /// whose receiver is proven text or erased. `byte_len` is a compiler
    /// builtin with no user definition anywhere, and Cranelift already maps
    /// the bare leaf to `rt_string_len`; LLVM must not declare an undefined
    /// `byte_len` extern instead.
    #[test]
    fn bare_byte_len_dispatches_to_text_byte_abi_for_text_and_erased_receivers() {
        for receiver_type in [crate::hir::TypeId::STRING, crate::hir::TypeId::ANY, crate::hir::TypeId::UNKNOWN] {
            for inst in [
                MirInst::Call {
                    dest: Some(VReg(1)), target: CallTarget::from_name("byte_len"), args: vec![VReg(0)],
                },
                MirInst::MethodCallStatic {
                    dest: Some(VReg(1)), receiver: VReg(0), func_name: "byte_len".to_string(), args: vec![],
                },
            ] {
                let ir = byte_len_dispatch_ir(inst, receiver_type).unwrap();
                assert!(ir.contains("call i64 @rt_string_len(i64 "), "{receiver_type:?}: {ir}");
                assert!(ir.contains("declare i64 @rt_string_len(i64)"), "{receiver_type:?}: {ir}");
                assert!(!ir.contains("@byte_len("), "bare extern leaked: {receiver_type:?}: {ir}");
            }
        }
        // A proven non-text receiver is NOT a text byte_len: it falls through
        // to normal resolution (no rt_string_len rebinding, no build error).
        for inst in [
            MirInst::Call { dest: Some(VReg(1)), target: CallTarget::from_name("byte_len"), args: vec![VReg(0)] },
            MirInst::MethodCallStatic { dest: Some(VReg(1)), receiver: VReg(0), func_name: "byte_len".to_string(), args: vec![] },
        ] {
            match byte_len_dispatch_ir(inst, crate::hir::TypeId::I64) {
                Ok(ir) => assert!(!ir.contains("@rt_string_len("), "non-text receiver rebound to text builtin: {ir}"),
                // Normal resolution may still reject it, but NOT via the text-builtin guard.
                Err(e) => assert!(!e.to_string().contains("text receiver"), "text guard hijacked a non-text receiver: {e}"),
            }
        }
    }

    /// Module with a USER byte_len (`name`), then a caller of bare `byte_len`
    /// on a receiver of `receiver_type`. Returns the IR.
    fn bare_byte_len_with_user_def_ir(user_name: &str, receiver_type: crate::hir::TypeId, call_route: bool) -> String {
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("user_byte_len_gate").unwrap();
        let mut user = MirFunction::new(user_name.to_string(), crate::hir::TypeId::I64, simple_parser::ast::Visibility::Public);
        user.params.push(MirLocal { name: "data".to_string(), ty: crate::hir::TypeId::I64, kind: LocalKind::Parameter, is_ghost: false });
        user.blocks[0].terminator = Terminator::Return(Some(VReg(0)));
        backend.compile_function(&user).unwrap();
        let mut caller = MirFunction::new("caller".to_string(), crate::hir::TypeId::I64, simple_parser::ast::Visibility::Public);
        caller.params.push(MirLocal { name: "recv".to_string(), ty: receiver_type, kind: LocalKind::Parameter, is_ghost: false });
        caller.blocks[0].instructions.push(if call_route {
            MirInst::Call { dest: Some(VReg(1)), target: CallTarget::from_name("byte_len"), args: vec![VReg(0)] }
        } else {
            MirInst::MethodCallStatic { dest: Some(VReg(1)), receiver: VReg(0), func_name: "byte_len".to_string(), args: vec![] }
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        backend.compile_function(&caller).unwrap();
        backend.verify().unwrap();
        backend.get_ir().unwrap()
    }

    /// src/os/kernel/loader/byte_utils.spl defines `fn byte_len(data: [u8])`.
    /// A bare free call must keep binding to it, never `rt_string_len`.
    #[test]
    fn bare_byte_len_free_call_still_binds_user_function() {
        for receiver_type in [crate::hir::TypeId::I64, crate::hir::TypeId::ANY, crate::hir::TypeId::UNKNOWN] {
            let ir = bare_byte_len_with_user_def_ir("byte_len", receiver_type, true);
            assert!(ir.contains("call i64 @byte_len("), "{receiver_type:?}: {ir}");
            assert!(!ir.contains("@rt_string_len("), "{receiver_type:?}: {ir}");
        }
    }

    /// An ERASED receiver must not be silently rebound to the text builtin
    /// when a user `byte_len` (free or method) exists in the module.
    #[test]
    fn erased_receiver_bare_byte_len_not_rebound_when_user_byte_len_exists() {
        for user_name in ["byte_len", "ByteBuf.byte_len"] {
            for call_route in [true, false] {
                let ir = bare_byte_len_with_user_def_ir(user_name, crate::hir::TypeId::ANY, call_route);
                assert!(!ir.contains("@rt_string_len("), "{user_name} call_route={call_route}: {ir}");
            }
        }
    }

    #[test]
    fn text_byte_len_rejects_extra_or_missing_arguments_and_nontext_receivers() {
        let malformed = [
            MirInst::Call { dest: Some(VReg(1)), target: CallTarget::from_name("str.byte_len"), args: vec![] },
            MirInst::Call { dest: Some(VReg(1)), target: CallTarget::from_name("str_dot_byte_len"), args: vec![VReg(0), VReg(0)] },
            MirInst::MethodCallStatic { dest: Some(VReg(1)), receiver: VReg(0), func_name: "str.byte_len".to_string(), args: vec![VReg(0)] },
            MirInst::BuiltinMethod { dest: Some(VReg(1)), receiver: VReg(0), receiver_type: "text".to_string(), method: "byte_len".to_string(), args: vec![VReg(0)] },
        ];
        for inst in malformed {
            let error = byte_len_dispatch_ir(inst, crate::hir::TypeId::STRING).unwrap_err();
            assert!(error.to_string().contains("byte_len"), "{error}");
        }
        for owner in ["str", "Array", "i64"] {
            for inst in [
                MirInst::Call { dest: Some(VReg(1)), target: CallTarget::from_name(&format!("{owner}.byte_len")), args: vec![VReg(0)] },
                MirInst::MethodCallStatic { dest: Some(VReg(1)), receiver: VReg(0), func_name: format!("{owner}.byte_len"), args: vec![] },
                MirInst::BuiltinMethod { dest: Some(VReg(1)), receiver: VReg(0), receiver_type: owner.to_string(), method: "byte_len".to_string(), args: vec![] },
            ] {
                assert!(byte_len_dispatch_ir(inst, crate::hir::TypeId::I64).is_err(), "nontext {owner}.byte_len must fail closed");
            }
        }
        let unknown = MirInst::MethodCallStatic {
            dest: Some(VReg(1)), receiver: VReg(0), func_name: "str.byte_length".to_string(), args: vec![],
        };
        assert!(byte_len_dispatch_ir(unknown, crate::hir::TypeId::STRING).is_err());
    }

    #[test]
    fn text_byte_len_keeps_codepoint_and_existing_len_dispatch_separate() {
        let char_count = MirInst::MethodCallStatic {
            dest: Some(VReg(1)), receiver: VReg(0), func_name: "str.char_count".to_string(), args: vec![],
        };
        let ir = byte_len_dispatch_ir(char_count, crate::hir::TypeId::STRING).unwrap();
        assert!(ir.contains("call i64 @rt_string_char_count("), "{ir}");
        assert!(!ir.contains("@rt_string_len("), "{ir}");
        let len = MirInst::MethodCallStatic {
            dest: Some(VReg(1)), receiver: VReg(0), func_name: "str.len".to_string(), args: vec![],
        };
        let ir = byte_len_dispatch_ir(len, crate::hir::TypeId::STRING).unwrap();
        assert!(ir.contains("len_string_or_array"), "existing len must keep its inline path: {ir}");
        assert!(!ir.contains("@rt_string_len("), "byte_len redirect must not replace len: {ir}");
    }

    #[test]
    fn byte_len_named_user_methods_keep_their_exact_callee() {
        for (name, call_route) in [
            ("UserText.byte_len", true), ("UserText.byte_len", false),
            ("User__String.byte_len", true), ("User__String.byte_len", false),
            ("custom.str.byte_len", true), ("custom.str.byte_len", false),
        ] {
            let backend = LlvmBackend::new(Target::host()).unwrap();
            backend.create_module("user_byte_len").unwrap();
            let mut user = MirFunction::new(name.to_string(), crate::hir::TypeId::I64, simple_parser::ast::Visibility::Public);
            user.params.push(MirLocal { name: "self".to_string(), ty: crate::hir::TypeId::I64, kind: LocalKind::Parameter, is_ghost: false });
            user.blocks[0].terminator = Terminator::Return(Some(VReg(0)));
            backend.compile_function(&user).unwrap();
            let mut caller = MirFunction::new("caller".to_string(), crate::hir::TypeId::I64, simple_parser::ast::Visibility::Public);
            caller.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(0), value: 41 });
            caller.blocks[0].instructions.push(if call_route {
                MirInst::Call { dest: Some(VReg(1)), target: CallTarget::from_name(name), args: vec![VReg(0)] }
            } else {
                MirInst::MethodCallStatic { dest: Some(VReg(1)), receiver: VReg(0), func_name: name.to_string(), args: vec![] }
            });
            caller.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&caller).unwrap();
            backend.verify().unwrap();
            let ir = backend.get_ir().unwrap();
            assert!(ir.lines().any(|line| line.contains("call i64") && line.contains(name)), "{name}: {ir}");
            assert!(!ir.contains("@rt_string_len("), "{ir}");
        }
    }

    #[test]
    fn text_byte_len_source_materializes_the_byte_runtime_call() {
        let source = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../test/fixtures/native/text_byte_len_dispatch/main.spl"));
        let ast = simple_parser::Parser::new(source).parse().unwrap();
        let hir = crate::hir::lower(&ast).unwrap();
        let mir = crate::mir::lower_to_mir(&hir).unwrap();
        let mut backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("byte_len_source").unwrap();
        backend.compile(&mir).unwrap();
        backend.verify().unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_string_len(i64 "), "{ir}");
        assert!(ir.contains("call i64 @rt_string_char_count("), "{ir}");
        assert!(!ir.lines().any(|line| line.contains("call") && line.contains("str.byte_len")), "unresolved source method leaked: {ir}");
    }

    #[test]
    fn rt_pool_join_result_is_not_shifted() {
        let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).unwrap();
        backend.create_module("pool_join_raw").unwrap();
        let mut func = MirFunction::new(
            "join".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        func.params.push(MirLocal {
            name: "handle".to_string(), ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter, is_ghost: false,
        });
        func.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(1)),
            target: CallTarget::from_name("rt_pool_join"),
            args: vec![VReg(0)],
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("@rt_pool_join("), "{ir}");
        assert!(!ir.contains("rt_pool_join_tagged") && !ir.contains(" shl "), "rt_pool_join result must stay raw: {ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn boolean_constants_match_unboxed_payloads_in_both_dispatch_paths() {
        let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).unwrap();
        backend.create_module("raw_boolean_constants").unwrap();
        let module_ref = backend.module.borrow();
        let module = module_ref.as_ref().unwrap();
        let builder_ref = backend.builder.borrow();
        let builder = builder_ref.as_ref().unwrap();
        let ty = backend.runtime_int_type();
        let function = module.add_function("constants", ty.fn_type(&[], false), None);
        builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
        for value in [false, true] {
            let mut legacy = HashMap::new();
            backend.compile_const_bool(VReg(0), value, &mut legacy).unwrap();
            let mut shared = HashMap::new();
            backend.compile_emitter_simd_instruction(
                &MirInst::ConstBool { dest: VReg(0), value },
                &mut shared, &HashMap::new(), builder, module,
            ).unwrap();
            let expected = Some(u64::from(value));
            assert_eq!(legacy[&VReg(0)].into_int_value().get_zero_extended_constant(), expected);
            assert_eq!(shared[&VReg(0)].into_int_value().get_zero_extended_constant(), expected);
        }
        builder.build_return(Some(&ty.const_zero())).unwrap();
        backend.verify().unwrap();
    }

    #[test]
    fn shared_emitter_unbox_preserves_non_integer_values() {
        let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Windows)).unwrap();
        backend.create_module("unbox_non_integer_passthrough").unwrap();
        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let ty = backend.context_ref().f64_type();
            let function = module.add_function("extract", ty.fn_type(&[ty.into()], false), None);
            builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
            let original = function.get_first_param().unwrap();
            let mut values = HashMap::new();
            values.insert(VReg(0), original);
            backend.compile_emitter_simd_instruction(
                &MirInst::UnboxInt { dest: VReg(1), value: VReg(0) },
                &mut values, &HashMap::new(), builder, module,
            ).unwrap();
            assert_eq!(values[&VReg(1)], original);
            builder.build_return(Some(&values[&VReg(1)])).unwrap();
        }
        let ir = backend.get_ir().unwrap();
        assert!(!ir.contains("rt_value_unbox_int"), "non-integer values must bypass runtime decode: {ir}");
        backend.verify().unwrap();
    }
    #[test]
    fn shared_emitter_integer_extraction_uses_tag_aware_runtime() {
        let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Windows)).unwrap();
        backend.create_module("tag_aware_unbox").unwrap();
        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let ty = backend.runtime_int_type();
            let function = module.add_function("extract", ty.fn_type(&[ty.into()], false), None);
            builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
            let mut values = HashMap::new();
            values.insert(VReg(0), function.get_first_param().unwrap());
            backend
                .compile_emitter_simd_instruction(
                    &MirInst::UnboxInt {
                        dest: VReg(1),
                        value: VReg(0),
                    },
                    &mut values,
                    &HashMap::new(),
                    builder,
                    module,
                )
                .unwrap();
            builder.build_return(Some(&values[&VReg(1)])).unwrap();
        }
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_value_unbox_int(i64"), "{ir}");
        assert!(
            !ir.contains("ashr"),
            "shared dispatch must not shift tagged bools or heap handles: {ir}"
        );
        backend.verify().unwrap();
    }
    #[test]
    fn shared_emitter_box_int_uses_runtime_helper() {
        let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Windows)).unwrap();
        backend.create_module("box_int_rt").unwrap();
        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let ty = backend.runtime_int_type();
            let function = module.add_function("box_val", ty.fn_type(&[ty.into()], false), None);
            builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
            let mut values = HashMap::new();
            values.insert(VReg(0), function.get_first_param().unwrap());
            backend
                .compile_emitter_simd_instruction(
                    &MirInst::BoxInt {
                        dest: VReg(1),
                        value: VReg(0),
                    },
                    &mut values,
                    &HashMap::new(),
                    builder,
                    module,
                )
                .unwrap();
            builder.build_return(Some(&values[&VReg(1)])).unwrap();
        }
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_value_int(i64"), "{ir}");
        assert!(
            !ir.contains("shl"),
            "shared emitter BoxInt must not open-code shift: {ir}"
        );
        backend.verify().unwrap();
    }
    #[test]
    fn global_wide_int_array_init_uses_rt_value_int() {
        let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Windows)).unwrap();
        backend.create_module("global_wide_int_arr").unwrap();
        let mut mir_module = crate::mir::MirModule::new();
        mir_module
            .globals
            .push(("WIDE_ARR".to_string(), crate::hir::TypeId::I64, false));
        mir_module.local_globals.insert("WIDE_ARR".to_string());
        mir_module.global_init_arrays.insert(
            "WIDE_ARR".to_string(),
            crate::hir::HirGlobalArrayInit {
                element_type: crate::hir::TypeId::I64,
                values: vec![1i64 << 61],
                string_values: None,
            },
        );
        backend.declare_globals(&mir_module);
        backend.generate_module_init(&mir_module).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(
            ir.contains("@rt_value_int(i64 2305843009213693952)"),
            "global int array init must call rt_value_int with wide value: {ir}"
        );
        assert!(
            !ir.contains("shl i64"),
            "global int array init must not open-code shl: {ir}"
        );
        backend.verify().unwrap();
    }
    #[cfg(all(unix, feature = "llvm"))]
    #[test]
    fn llvm_aot_wide_int_object_executes_against_rust_runtime() {
        use crate::hir::TypeId;
        use simple_parser::ast::Visibility;
        let Ok(runtime_lib) = std::env::var("SIMPLE_RUNTIME_STATICLIB") else {
            return;
        };
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("wide_int_aot_exec").unwrap();
        let mut mir_module = crate::mir::MirModule::new();
        mir_module
            .globals
            .push(("WIDE_ARR".to_string(), crate::hir::TypeId::I64, false));
        mir_module.local_globals.insert("WIDE_ARR".to_string());
        let global_values: Vec<i64> = vec![
            1i64 << 60,
            -(1i64 << 60) - 1,
            1i64 << 61,
            1i64 << 62,
            i64::MAX,
            i64::MIN,
        ];
        mir_module.global_init_arrays.insert(
            "WIDE_ARR".to_string(),
            crate::hir::HirGlobalArrayInit {
                element_type: crate::hir::TypeId::I64,
                values: global_values.clone(),
                string_values: None,
            },
        );
        backend.declare_globals(&mir_module);

        let mut f_round = MirFunction::new("wide_box_unbox".to_string(), TypeId::I64, Visibility::Public);
        f_round.params.push(MirLocal {
            name: "x".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        f_round.blocks[0].instructions.push(MirInst::BoxInt {
            dest: VReg(1),
            value: VReg(0),
        });
        f_round.blocks[0].instructions.push(MirInst::UnboxInt {
            dest: VReg(2),
            value: VReg(1),
        });
        f_round.blocks[0].terminator = Terminator::Return(Some(VReg(2)));
        backend.compile_function(&f_round).unwrap();

        let mut f_box = MirFunction::new("wide_box_only".to_string(), TypeId::ANY, Visibility::Public);
        f_box.params.push(MirLocal {
            name: "x".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        f_box.blocks[0].instructions.push(MirInst::BoxInt {
            dest: VReg(1),
            value: VReg(0),
        });
        f_box.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        backend.compile_function(&f_box).unwrap();

        let mut f_g = MirFunction::new("wide_global_handle".to_string(), TypeId::ANY, Visibility::Public);
        f_g.blocks[0].instructions.push(MirInst::GlobalLoad {
            dest: VReg(0),
            global_name: "WIDE_ARR".to_string(),
            ty: TypeId::ANY,
        });
        f_g.blocks[0].terminator = Terminator::Return(Some(VReg(0)));
        backend.compile_function(&f_g).unwrap();

        backend.generate_module_init(&mir_module).unwrap();
        backend.verify().unwrap();
        let object = backend.emit_object(&mir_module).unwrap();
        assert!(!object.is_empty(), "LLVM AOT object must be non-empty");

        let init_sym = crate::codegen::common_backend::module_init_symbol(None);
        let dir = tempfile::tempdir().unwrap();
        let obj_path = dir.path().join("wide_int.o");
        let c_path = dir.path().join("main.c");
        let exe_path = dir.path().join("wide_int_aot");
        std::fs::write(&obj_path, &object).unwrap();
        let c_src = format!(
            r#"
#include <stdint.h>
#include <stdio.h>
#include <limits.h>
extern int64_t wide_box_unbox(int64_t x);
extern int64_t wide_box_only(int64_t x);
extern int64_t wide_global_handle(void);
extern int64_t rt_value_as_int(int64_t v);
extern int64_t rt_array_get(int64_t arr, int64_t idx);
extern void {init_sym}(void);
int main(void) {{
    int64_t vals[] = {{
        (int64_t)1152921504606846976LL,
        (int64_t)-1152921504606846977LL,
        (int64_t)2305843009213693952LL,
        (int64_t)4611686018427387904LL,
        INT64_MAX,
        INT64_MIN,
        0LL,
        -1LL,
        42LL
    }};
    int n = (int)(sizeof(vals) / sizeof(vals[0]));
    for (int i = 0; i < n; i++) {{
        int64_t r = wide_box_unbox(vals[i]);
        int64_t b = rt_value_as_int(wide_box_only(vals[i]));
        if (r != vals[i] || b != vals[i]) {{
            fprintf(stderr, "FAIL idx=%d want=%lld round=%lld box=%lld\n", i, (long long)vals[i], (long long)r, (long long)b);
            return 1;
        }}
        printf("BOX_OK %d %lld\n", i, (long long)r);
    }}
    {init_sym}();
    int64_t arr = wide_global_handle();
    for (int i = 0; i < 6; i++) {{
        int64_t g = rt_value_as_int(rt_array_get(arr, i));
        if (g != vals[i]) {{
            fprintf(stderr, "FAIL global idx=%d want=%lld got=%lld\n", i, (long long)vals[i], (long long)g);
            return 2;
        }}
        printf("GLOBAL_OK %d %lld\n", i, (long long)g);
    }}
    printf("RUST_LLVM_AOT_WIDE_INT: ALL PASS\n");
    return 0;
}}
"#
        );
        std::fs::write(&c_path, c_src).unwrap();
        let cc = std::env::var("CC").unwrap_or_else(|_| "clang-23".to_string());
        let link = std::process::Command::new(&cc)
            .arg(&c_path)
            .arg(&obj_path)
            .arg(&runtime_lib)
            .args(["-lpthread", "-ldl", "-lm", "-lrt", "-o"])
            .arg(&exe_path)
            .output()
            .unwrap();
        assert!(
            link.status.success(),
            "link failed: {}\n{}",
            String::from_utf8_lossy(&link.stdout),
            String::from_utf8_lossy(&link.stderr)
        );
        let run = std::process::Command::new(&exe_path).output().unwrap();
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success() && stdout.contains("RUST_LLVM_AOT_WIDE_INT: ALL PASS"),
            "exe failed rc={:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
            run.status.code()
        );
        println!("{stdout}");
    }
    #[test]
    fn text_float_cast_parses_and_unboxes_instead_of_converting_handle() {
        for (method, result_ty) in [
            ("to_float", crate::hir::TypeId::F64),
            ("to_f64", crate::hir::TypeId::F64),
            ("to_f32", crate::hir::TypeId::F32),
        ] {
            let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Windows)).unwrap();
            backend.create_module(method).unwrap();
            let mut func = MirFunction::new("parse".to_string(), result_ty, simple_parser::ast::Visibility::Public);
            func.params.push(MirLocal {
                name: "text".to_string(), ty: crate::hir::TypeId::STRING,
                kind: LocalKind::Parameter, is_ghost: false,
            });
            func.blocks[0].instructions.push(MirInst::MethodCallStatic {
                dest: Some(VReg(1)), receiver: VReg(0), func_name: method.to_string(), args: vec![],
            });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            assert_eq!(build_vreg_types(&func, &HashMap::new()).get(&VReg(1)), Some(&result_ty));
            backend.compile_function(&func).unwrap();
            let ir = backend.get_ir().unwrap();
            assert!(ir.contains("call i64 @rt_string_to_float("), "{ir}");
            assert!(ir.contains("call double @rt_value_as_float("), "{ir}");
            assert!(!ir.contains("sitofp") && !ir.contains("uitofp"), "text handle cast numerically: {ir}");
            if result_ty == crate::hir::TypeId::F32 { assert!(ir.contains("fptrunc double"), "{ir}"); }
            backend.verify().unwrap();
        }
    }

    #[test]
    fn numeric_float_cast_keeps_signed_and_unsigned_conversion() {
        for (input_ty, instruction) in [(crate::hir::TypeId::I64, "sitofp"), (crate::hir::TypeId::U64, "uitofp")] {
            let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Windows)).unwrap();
            backend.create_module(instruction).unwrap();
            let mut func = MirFunction::new("convert".to_string(), crate::hir::TypeId::F64, simple_parser::ast::Visibility::Public);
            func.params.push(MirLocal {
                name: "number".to_string(), ty: input_ty, kind: LocalKind::Parameter, is_ghost: false,
            });
            func.blocks[0].instructions.push(MirInst::MethodCallStatic {
                dest: Some(VReg(1)), receiver: VReg(0), func_name: "to_float".to_string(), args: vec![],
            });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&func).unwrap();
            let ir = backend.get_ir().unwrap();
            assert!(ir.contains(instruction), "{ir}");
            assert!(!ir.contains("rt_string_to_float") && !ir.contains("rt_value_as_float"), "{ir}");
            backend.verify().unwrap();
        }
    }

    #[test]
    fn typed_dict_len_llvm_uses_runtime_owner() {
        let source = include_str!("../../../../../../test/fixtures/native/typed_dict_len/main.spl");
        let mut parser = simple_parser::Parser::new(source);
        let ast = parser.parse().expect("parse Dict length fixture");
        let hir = crate::hir::lower(&ast).expect("type Dict length fixture");
        let mir = crate::mir::lower_to_mir(&hir).expect("lower Dict length fixture");
        let mut backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).unwrap();
        let object = backend.compile(&mir).expect("emit actual LLVM Dict length object");
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("@rt_dict_len("), "Dict length must reference its runtime ABI: {ir}");
        assert!(!ir.contains("rt_len_inline"), "typed Dict length must bypass the generic inline layout: {ir}");
        for name in ["dict_len_field", "dict_len_alias_field", "dict_len_alias_local", "dict_len_parameter", "dict_len_receiver_once"] {
            let start = ir.find(&format!("@{name}(" )).expect("exported length probe must survive object optimization");
            let body = &ir[start..start + ir[start..].find("\n}").unwrap()];
            assert!(body.contains("@rt_dict_len("), "{name}: actual probe must call the Dict owner: {body}");
        }
        backend.verify().unwrap();
        // An opt-in test artifact feeds the separately owned Core C link/run.
        // The test passes only its real compiler assertions; artifact emission
        // does not claim that external execution happened.
        if let Some(output) = std::env::var_os("SIMPLE_DICT_LEN_TEST_OBJECT") {
            std::fs::write(output, &object).expect("write LLVM component object");
        }
        if let Some(output) = std::env::var_os("SIMPLE_DICT_LEN_TEST_IR") {
            std::fs::write(output, &ir).expect("write LLVM component IR");
        }
    }

    #[test]
    fn erased_collection_set_fallback_is_exact_arity_and_any_only() {
        // This control prevents one or many unrelated Owner.set symbols from
        // changing erased Dict dispatch: user targets are resolved directly,
        // never by a module-wide leaf-name scan.
        assert!(uses_erased_collection_set_fallback(None, "set", 2));
        assert!(uses_erased_collection_set_fallback(Some(crate::hir::TypeId::ANY), "set", 2));
        assert!(!uses_erased_collection_set_fallback(Some(crate::hir::TypeId::I64), "set", 2));
        assert!(!uses_erased_collection_set_fallback(Some(crate::hir::TypeId::ANY), "set", 1));
        assert!(!uses_erased_collection_set_fallback(Some(crate::hir::TypeId::ANY), "push", 2));
    }

    #[test]
    fn builtin_method_symbols_and_float_intrinsics() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("builtin_method_symbols").unwrap();
        let cases = [
            ("str.char_count", 0usize, "@rt_string_char_count("),
            ("Array.write_span", 4, "@rt_array_write_span("),
            ("Array.enumerate", 0, "@rt_array_enumerate("),
            ("str.ord", 0, "@rt_string_char_code_at("),
        ];
        for (idx, (method, count, expected)) in cases.into_iter().enumerate() {
            let mut f = MirFunction::new(format!("builtin_{idx}"), crate::hir::TypeId::I64,
                simple_parser::ast::Visibility::Public);
            for i in 0..=count {
                f.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(i as u32), value: 0 });
            }
            let result = VReg((count + 1) as u32);
            f.blocks[0].instructions.push(MirInst::MethodCallStatic {
                dest: Some(result), receiver: VReg(0), func_name: method.to_string(),
                args: (1..=count).map(|i| VReg(i as u32)).collect(),
            });
            f.blocks[0].terminator = Terminator::Return(Some(result));
            backend.compile_function(&f).unwrap();
            let ir = backend.get_ir().unwrap();
            assert!(ir.contains(expected), "{method}: {ir}");
            if method == "str.ord" {
                assert!(ir.contains("i64 0)"), "ord must read codepoint zero: {ir}");
            }
        }
        for (method, intrinsic) in [("floor", "floor"), ("ceil", "ceil"), ("round", "round")] {
            let mut f = MirFunction::new(format!("float_{method}"), crate::hir::TypeId::F64,
                simple_parser::ast::Visibility::Public);
            f.blocks[0].instructions.push(MirInst::ConstFloat { dest: VReg(0), value: 1.5 });
            f.blocks[0].instructions.push(MirInst::MethodCallStatic {
                dest: Some(VReg(1)), receiver: VReg(0), func_name: format!("f64.{method}"), args: vec![],
            });
            f.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&f).unwrap();
            let ir = backend.get_ir().unwrap();
            assert!(ir.contains(&format!("@llvm.{intrinsic}.f64(")), "{method}: {ir}");
        }
        backend.verify().unwrap();
    }

    #[test]
    fn bare_ord_after_char_at_uses_unicode_runtime_helper() {
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("bare_ord_after_char_at").unwrap();
        let mut f = MirFunction::new("first_codepoint".to_string(), crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public);
        f.blocks[0].instructions.push(MirInst::ConstString { dest: VReg(0), value: "é".to_string() });
        f.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(1), value: 0 });
        f.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(2)), receiver: VReg(0), func_name: "str.char_at".to_string(), args: vec![VReg(1)],
        });
        f.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(3)), receiver: VReg(2), func_name: "ord".to_string(), args: vec![],
        });
        f.blocks[0].terminator = Terminator::Return(Some(VReg(3)));
        backend.compile_function(&f).unwrap();
        backend.verify().unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_string_char_at("), "{ir}");
        assert!(ir.contains("call i64 @rt_string_char_code_at("), "{ir}");
        assert!(!ir.contains("@ord("), "bare ord must not become an unresolved extern: {ir}");
        for (text, expected) in [("", 0), ("A", 65), ("é", 233), ("😀", 0x1f600)] {
            let value = simple_runtime::value::rt_string_new(text.as_ptr(), text.len() as u64);
            assert_eq!(simple_runtime::value::rt_string_char_code_at(value, 0), expected);
        }
    }

    #[test]
    fn bare_ord_on_unknown_user_receiver_keeps_user_resolution() {
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("user_ord").unwrap();
        let mut f = MirFunction::new("caller".to_string(), crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public);
        f.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(0), value: 0 });
        f.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(1)), receiver: VReg(0), func_name: "User.make".to_string(), args: vec![],
        });
        f.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(2)), receiver: VReg(1), func_name: "ord".to_string(), args: vec![],
        });
        f.blocks[0].terminator = Terminator::Return(Some(VReg(2)));
        let error = backend.compile_function(&f).unwrap_err().to_string();
        assert!(error.contains("cannot resolve method call `ord`"), "{error}");
        assert!(!backend.get_ir().unwrap().contains("@rt_string_char_code_at("));
    }

    #[test]
    fn scalar_f32_rounding_preserves_width() {
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("f32_rounding").unwrap();
        for method in ["floor", "ceil", "round"] {
            let mut f = MirFunction::new(format!("f32_{method}"), crate::hir::TypeId::F32,
                simple_parser::ast::Visibility::Public);
            f.params.push(MirLocal { name: "value".to_string(), ty: crate::hir::TypeId::F32,
                kind: LocalKind::Parameter, is_ghost: false });
            f.blocks[0].instructions.push(MirInst::MethodCallStatic {
                dest: Some(VReg(1)), receiver: VReg(0), func_name: format!("f32.{method}"), args: vec![],
            });
            f.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&f).unwrap();
            assert!(backend.get_ir().unwrap().contains(&format!("@llvm.{method}.f32(")));
        }
        backend.verify().unwrap();
    }

    #[test]
    fn scalar_round_halfway_values_execute_away_from_zero() {
        // The generated code is executed below, so its triple must match
        // the test runner host on Linux, macOS, Windows, and other hosts.
        let target = Target::host();
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("scalar_round_halfway").unwrap();
        for (name, value) in [("positive_halfway", 2.5), ("negative_halfway", -2.5)] {
            let mut f = MirFunction::new(name.to_string(), crate::hir::TypeId::F64,
                simple_parser::ast::Visibility::Public);
            f.blocks[0].instructions.push(MirInst::ConstFloat { dest: VReg(0), value });
            f.blocks[0].instructions.push(MirInst::MethodCallStatic {
                dest: Some(VReg(1)), receiver: VReg(0), func_name: "f64.round".to_string(), args: vec![],
            });
            f.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&f).unwrap();
        }
        backend.verify().unwrap();
        let module = backend.module.borrow();
        let engine = module.as_ref().unwrap()
            .create_jit_execution_engine(inkwell::OptimizationLevel::None).unwrap();
        unsafe {
            let positive = engine.get_function::<unsafe extern "C" fn() -> f64>("positive_halfway").unwrap();
            let negative = engine.get_function::<unsafe extern "C" fn() -> f64>("negative_halfway").unwrap();
            assert_eq!(positive.call(), 3.0);
            assert_eq!(negative.call(), -3.0);
        }
    }

    #[test]
    fn virtual_call_uses_emitted_vtable_and_object_header() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let mut backend = LlvmBackend::new(target).unwrap();
        let symbol = "__vtable__Owner__for__Trait";

        let mut method = MirFunction::new(
            "Owner_dot_method".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        method.params.push(MirLocal {
            name: "self".to_string(),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        method.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(1),
            value: 7,
        });
        method.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        let mut caller = MirFunction::new(
            "call_virtual".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 3,
        });
        caller.blocks[0].instructions.push(MirInst::StructInit {
            dest: VReg(1),
            type_id: crate::hir::TypeId::I64,
            struct_name: Some("Owner".to_string()),
            vtable_symbol: Some(symbol.to_string()),
            struct_size: 8,
            field_offsets: vec![0],
            field_types: vec![crate::hir::TypeId::I64],
            field_values: vec![VReg(0)],
        });
        caller.blocks[0].instructions.push(MirInst::MethodCallVirtual {
            dest: Some(VReg(2)),
            receiver: VReg(1),
            vtable_slot: 0,
            trait_name: None,
            param_types: vec![],
            return_type: crate::hir::TypeId::I64,
            args: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(2)));

        let mut mir = crate::mir::MirModule::new();
        mir.name = Some("virtual_dispatch".to_string());
        mir.functions = vec![method, caller];
        mir.vtable_impls.push((
            crate::hir::TypeId::I64,
            "Owner".to_string(),
            symbol.to_string(),
            vec![Some("Owner.method".to_string())],
            true,
        ));

        backend.compile(&mir).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains(symbol), "{ir}");
        assert!(ir.contains("virtual_call"), "{ir}");
        assert!(ir.contains("i64 16"), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn virtual_call_second_trait_redirects_from_header_vtable() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let mut backend = LlvmBackend::new(target).unwrap();
        let first_sym = "__vtable__Owner__for__FirstTrait";
        let second_sym = "__vtable__Owner__for__SecondTrait";

        let mut m1 = MirFunction::new(
            "Owner_dot_first".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        m1.params.push(MirLocal {
            name: "self".to_string(),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        m1.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(1),
            value: 111,
        });
        m1.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        let mut m2 = MirFunction::new(
            "Owner_dot_second".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        m2.params.push(MirLocal {
            name: "self".to_string(),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        m2.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(1),
            value: 222,
        });
        m2.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        let mut caller = MirFunction::new(
            "call_second_trait".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 3,
        });
        caller.blocks[0].instructions.push(MirInst::StructInit {
            dest: VReg(1),
            type_id: crate::hir::TypeId::I64,
            struct_name: Some("Owner".to_string()),
            vtable_symbol: Some(first_sym.to_string()),
            struct_size: 8,
            field_offsets: vec![0],
            field_types: vec![crate::hir::TypeId::I64],
            field_values: vec![VReg(0)],
        });
        caller.blocks[0].instructions.push(MirInst::MethodCallVirtual {
            dest: Some(VReg(2)),
            receiver: VReg(1),
            vtable_slot: 0,
            trait_name: Some("SecondTrait".to_string()),
            param_types: vec![],
            return_type: crate::hir::TypeId::I64,
            args: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(2)));

        let mut mir = crate::mir::MirModule::new();
        mir.name = Some("second_trait_dispatch".to_string());
        mir.functions = vec![m1, m2, caller];
        mir.vtable_impls.push((
            crate::hir::TypeId::I64,
            "Owner".to_string(),
            first_sym.to_string(),
            vec![Some("Owner.first".to_string())],
            true,
        ));
        mir.vtable_impls.push((
            crate::hir::TypeId::I64,
            "Owner".to_string(),
            second_sym.to_string(),
            vec![Some("Owner.second".to_string())],
            true,
        ));

        backend.compile(&mir).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(
            ir.contains("vtable_hit") || ir.contains("vtable_redirect_merge"),
            "expected LLVM redirect compare/merge in IR:\n{ir}"
        );
        assert!(ir.contains(first_sym), "{ir}");
        assert!(ir.contains(second_sym), "{ir}");
        backend.verify().unwrap();
    }

    /// Regression test for
    /// doc/08_tracking/bug/windows_msvc_stage2_compilerconfig_by_value_return_corruption_2026-08-31.md
    /// (and the sj-segv-2026-08-27 TODO it closed): copying a vtable-bearing
    /// value type by value (`var x = y` where `y`'s type implements a trait)
    /// must allocate and copy `byte_size + 8` bytes — the MIR `byte_size` is
    /// the UNSHIFTED field-only size, and the extra 8 bytes is the vtable
    /// header `StructInit` already prepends at offset 0. Without the
    /// `owner_has_vtable` shift this fixed, the copy under-allocates by one
    /// word, so the header pointer overwrites field 0 and the last field
    /// lands outside the allocation entirely.
    #[test]
    fn aggregate_copy_of_vtable_bearing_struct_shifts_for_header() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let mut backend = LlvmBackend::new(target).unwrap();
        let symbol = "__vtable__Owner__for__Trait";

        let mut caller = MirFunction::new(
            "copy_owner".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 10,
        });
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(1),
            value: 20,
        });
        // Two i64 fields -> byte_size = 2 * 8 = 16, matching
        // `copy_if_value_type`'s `(fields.len() as u32) * 8` at lowering.
        caller.blocks[0].instructions.push(MirInst::StructInit {
            dest: VReg(2),
            type_id: crate::hir::TypeId::I64,
            struct_name: Some("Owner".to_string()),
            vtable_symbol: Some(symbol.to_string()),
            struct_size: 16,
            field_offsets: vec![0, 8],
            field_types: vec![crate::hir::TypeId::I64, crate::hir::TypeId::I64],
            field_values: vec![VReg(0), VReg(1)],
        });
        caller.blocks[0].instructions.push(MirInst::AggregateCopy {
            dest: VReg(3),
            src: VReg(2),
            byte_size: 16,
            type_name: Some("Owner".to_string()),
            owner_has_vtable: Some(true),
            deep_fields: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(3)));

        let mut mir = crate::mir::MirModule::new();
        mir.name = Some("aggregate_copy_vtable".to_string());
        mir.functions = vec![caller];
        mir.vtable_impls.push((
            crate::hir::TypeId::I64,
            "Owner".to_string(),
            symbol.to_string(),
            vec![Some("Owner.method".to_string())],
            true,
        ));

        backend.compile(&mir).unwrap();
        let ir = backend.get_ir().unwrap();
        // words = (16 + 8) / 8 = 3 -> alloc_bytes = 24. A pre-fix build
        // (byte_size never shifted for the header) allocates only 16 here,
        // losing the header shift entirely.
        let alloc_line = ir
            .lines()
            .find(|l| l.contains("aggcopy_alloc") && l.contains("call"))
            .unwrap_or_else(|| panic!("no aggcopy_alloc rt_alloc call in IR:\n{ir}"));
        assert!(alloc_line.contains("i64 24"), "{alloc_line}\nfull ir:\n{ir}");
        assert!(!alloc_line.contains("i64 16"), "{alloc_line}\nfull ir:\n{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn method_call_static_arity_mismatch_uses_typed_indirect_call() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("method_arity_mismatch").unwrap();

        let mut method = MirFunction::new(
            "Boxed.read".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        method.blocks[0].instructions.push(MirInst::LocalAddr {
            dest: VReg(0),
            local_index: 1,
        });
        method.blocks[0].instructions.push(MirInst::Load {
            dest: VReg(1),
            addr: VReg(0),
            ty: crate::hir::TypeId::I64,
        });
        method.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        let mut caller = MirFunction::new(
            "main".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 3,
        });
        caller.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(1)),
            receiver: VReg(0),
            func_name: "Boxed.read".to_string(),
            args: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        backend.compile_function(&method).unwrap();
        backend.compile_function(&caller).unwrap();

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("mcall_direct"), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn direct_string_calls_use_runtime_symbols() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("direct_string_runtime_redirects").unwrap();

        let mut func = MirFunction::new(
            "probe".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        for (dest, value) in [(VReg(0), 0), (VReg(1), 1), (VReg(2), 2)] {
            func.blocks[0].instructions.push(MirInst::ConstInt { dest, value });
        }
        for (dest, name, args) in [
            (VReg(3), "substring", vec![VReg(0), VReg(1), VReg(2)]),
            (VReg(4), "str.bytes", vec![VReg(0)]),
            (VReg(5), "str.chars", vec![VReg(0)]),
            (VReg(6), "str.ord", vec![VReg(0)]),
            (VReg(7), "rt_string_contains", vec![VReg(0), VReg(0)]),
            (VReg(8), "rt_dict_insert", vec![VReg(0), VReg(1), VReg(2)]),
            (VReg(9), "has", vec![VReg(0), VReg(1)]),
        ] {
            func.blocks[0].instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name(name),
                args,
            });
        }
        func.blocks[0].terminator = Terminator::Return(Some(VReg(3)));

        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        for symbol in [
            "@rt_slice",
            "@rt_string_bytes",
            "@rt_string_chars",
            "@rt_string_char_code_at",
            "@rt_contains",
            "@rt_dict_set",
            "@has(",
        ] {
            assert!(ir.contains(symbol), "missing {symbol}:\n{ir}");
        }
        for raw in [
            "@substring(",
            "str.bytes",
            "str.chars",
            "str.ord",
            "rt_string_contains",
            "@rt_dict_insert",
        ] {
            assert!(!ir.contains(raw), "raw call {raw} leaked:\n{ir}");
        }
        backend.verify().unwrap();
    }

    #[test]
    fn method_call_static_uses_bulk_and_text_runtime_entries() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("method_runtime_entries").unwrap();
        let mut func = MirFunction::new(
            "probe".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        func.blocks[0].instructions.push(MirInst::ConstString {
            dest: VReg(0),
            value: "hello".to_string(),
        });
        func.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(1)),
            receiver: VReg(0),
            func_name: "str.char_count".to_string(),
            args: vec![],
        });
        for (dest, value) in [(VReg(2), 0), (VReg(3), 1), (VReg(4), 2), (VReg(5), 3), (VReg(6), 4)] {
            func.blocks[0].instructions.push(MirInst::ConstInt { dest, value });
        }
        func.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(7)),
            receiver: VReg(2),
            func_name: "Array.write_span".to_string(),
            args: vec![VReg(3), VReg(4), VReg(5), VReg(6)],
        });
        func.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(8)),
            receiver: VReg(2),
            func_name: "i64.chr".to_string(),
            args: vec![],
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_string_char_count("), "{ir}");
        assert!(ir.contains("call i64 @rt_array_write_span("), "{ir}");
        assert!(ir.contains("call i64 @rt_char_from_code("), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn method_call_static_float_rounding_uses_float_intrinsics() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("method_float_rounding").unwrap();
        let mut func = MirFunction::new(
            "probe".to_string(),
            crate::hir::TypeId::F64,
            simple_parser::ast::Visibility::Public,
        );
        func.blocks[0].instructions.push(MirInst::ConstFloat {
            dest: VReg(0),
            value: 1.25,
        });
        for (dest, method) in [(VReg(1), "floor"), (VReg(2), "ceil"), (VReg(3), "round")] {
            func.blocks[0].instructions.push(MirInst::MethodCallStatic {
                dest: Some(dest),
                receiver: VReg(0),
                func_name: format!("f64.{method}"),
                args: vec![],
            });
        }
        func.blocks[0].terminator = Terminator::Return(Some(VReg(3)));
        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        for name in ["llvm.floor.f64", "llvm.ceil.f64", "llvm.round.f64"] {
            assert!(ir.contains(name), "missing {name}:\n{ir}");
        }
        backend.verify().unwrap();
    }

    #[test]
    fn method_call_static_chained_float_rounding_preserves_vreg_type() {
        for (ty, owner, separator, suffix) in [
            (crate::hir::TypeId::F64, "f64", ".", "f64"),
            (crate::hir::TypeId::F64, "f64", "_dot_", "f64"),
            (crate::hir::TypeId::F32, "f32", ".", "f32"),
            (crate::hir::TypeId::F32, "f32", "_dot_", "f32"),
        ] {
            let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
            let backend = LlvmBackend::new(target).unwrap();
            backend.create_module(&format!("method_chained_{owner}_{separator}")).unwrap();
            let mut func = MirFunction::new(
                "probe".to_string(),
                ty,
                simple_parser::ast::Visibility::Public,
            );
            func.params.push(MirLocal {
                name: "value".to_string(),
                ty,
                kind: LocalKind::Parameter,
                is_ghost: false,
            });
            for (receiver, dest, method) in [
                (VReg(0), VReg(1), "floor"),
                (VReg(1), VReg(2), "ceil"),
                (VReg(2), VReg(3), "round"),
            ] {
                func.blocks[0].instructions.push(MirInst::MethodCallStatic {
                    dest: Some(dest),
                    receiver,
                    func_name: format!("{owner}{separator}{method}"),
                    args: vec![],
                });
            }
            func.blocks[0].terminator = Terminator::Return(Some(VReg(3)));
            backend.compile_function(&func).unwrap();
            let ir = backend.get_ir().unwrap();
            for name in ["floor", "ceil", "round"] {
                assert!(ir.contains(&format!("llvm.{name}.{suffix}")), "missing {name}:\n{ir}");
            }
            backend.verify().unwrap();
        }
    }

    #[test]
    fn method_call_static_round_matches_interpreter_half_ties() {
        let target = Target::new(TargetArch::X86_64, TargetOS::host());
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("method_round_ties").unwrap();
        let cases = [
            ("round_pos_2_5", 2.5, 3.0),
            ("round_pos_3_5", 3.5, 4.0),
            ("round_neg_2_5", -2.5, -3.0),
            ("round_neg_3_5", -3.5, -4.0),
        ];
        for (name, input, _) in cases {
            let mut func = MirFunction::new(
                name.to_string(),
                crate::hir::TypeId::F64,
                simple_parser::ast::Visibility::Public,
            );
            func.blocks[0].instructions.push(MirInst::ConstFloat {
                dest: VReg(0),
                value: input,
            });
            func.blocks[0].instructions.push(MirInst::MethodCallStatic {
                dest: Some(VReg(1)),
                receiver: VReg(0),
                func_name: "f64.round".to_string(),
                args: vec![],
            });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&func).unwrap();
        }
        backend.verify().unwrap();
        let module = backend.take_module().unwrap();
        let engine = module
            .create_jit_execution_engine(inkwell::OptimizationLevel::None)
            .unwrap();
        for (name, _, expected) in cases {
            let addr = engine.get_function_address(name).unwrap();
            let compiled: unsafe extern "C" fn() -> f64 = unsafe { std::mem::transmute(addr) };
            assert_eq!(unsafe { compiled() }, expected, "{name}");
        }
    }

    #[test]
    fn rt_value_bool_calls_receive_raw_boolean_bits() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("rt_value_bool_raw_bits").unwrap();

        let mut func = MirFunction::new(
            "probe".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        for (bool_reg, call_reg, value) in [(VReg(0), VReg(1), false), (VReg(2), VReg(3), true)] {
            func.blocks[0]
                .instructions
                .push(MirInst::ConstBool { dest: bool_reg, value });
            func.blocks[0].instructions.push(MirInst::Call {
                dest: Some(call_reg),
                target: CallTarget::from_name("rt_value_bool"),
                args: vec![bool_reg],
            });
        }
        func.blocks[0].terminator = Terminator::Return(Some(VReg(3)));

        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_value_bool(i64 0)"), "{ir}");
        assert!(ir.contains("call i64 @rt_value_bool(i64 1)"), "{ir}");
        assert!(!ir.contains("call i64 @rt_value_bool(i64 19)"), "{ir}");
        assert!(!ir.contains("call i64 @rt_value_bool(i64 11)"), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn process_run_uses_ptr_len_array_runtime_abi() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("process_run_runtime_abi").unwrap();

        let mut func = MirFunction::new(
            "probe".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        func.blocks[0].instructions.push(MirInst::ConstString {
            dest: VReg(0),
            value: "/bin/true".to_string(),
        });
        func.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(1),
            value: 1,
        });
        func.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(2)),
            target: CallTarget::from_name("rt_process_run"),
            args: vec![VReg(0), VReg(1)],
        });
        func.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(3)),
            receiver: VReg(0),
            func_name: "rt_process_run".to_string(),
            args: vec![VReg(1)],
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(3)));

        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        let calls: Vec<_> = ir
            .lines()
            .filter(|line| line.contains("call i64 @rt_process_run("))
            .collect();
        assert_eq!(calls.len(), 2, "{ir}");
        for call in calls {
            let call_args = call
                .split_once('(')
                .and_then(|(_, args)| args.rsplit_once(')'))
                .map(|(args, _)| args)
                .expect("malformed rt_process_run call");
            assert_eq!(call_args.matches("ptr ").count(), 1, "{call}\n{ir}");
            assert_eq!(call_args.matches("i64 ").count(), 2, "{call}\n{ir}");
        }
        assert!(ir.contains("call ptr @rt_string_data("), "{ir}");
        assert!(ir.contains("call i64 @rt_string_len("), "{ir}");
        assert!(!ir.contains("process_args_raw_ptr"), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn static_dict_remove_uses_runtime_symbol() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("static_builtin_runtime_redirects").unwrap();

        let mut func = MirFunction::new(
            "probe".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        for (dest, value) in [(VReg(0), 3), (VReg(1), 11)] {
            func.blocks[0].instructions.push(MirInst::ConstInt { dest, value });
        }
        func.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(2)),
            receiver: VReg(0),
            func_name: "Dict.remove".to_string(),
            args: vec![VReg(1)],
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(2)));

        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("@rt_dict_remove"), "missing runtime remove:\n{ir}");
        assert!(!ir.contains("Dict.remove"), "raw Dict.remove leaked:\n{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn static_array_write_span_uses_runtime_symbol() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("static_array_write_span_runtime").unwrap();

        let mut func = MirFunction::new(
            "probe".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        for (dest, value) in [(VReg(0), 101), (VReg(1), 202), (VReg(2), 1), (VReg(3), 0), (VReg(4), 2)] {
            func.blocks[0].instructions.push(MirInst::ConstInt { dest, value });
        }
        func.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(5)),
            receiver: VReg(0),
            func_name: "Array.write_span".to_string(),
            args: vec![VReg(1), VReg(2), VReg(3), VReg(4)],
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(5)));

        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(
            ir.contains("call i64 @rt_array_write_span(i64"),
            "missing runtime write_span call:\n{ir}"
        );
        assert!(
            !ir.contains("Array.write_span"),
            "raw Array.write_span leaked into LLVM IR:\n{ir}"
        );
        backend.verify().unwrap();
    }

    #[test]
    fn direct_call_dest_uses_callee_return_type() {
        let mut func = MirFunction::new(
            "caller".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Private,
        );
        func.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(0)),
            target: CallTarget::from_name("callee"),
            args: vec![],
        });

        let mut returns = HashMap::new();
        returns.insert("callee".to_string(), crate::hir::TypeId::I64);

        let types = build_vreg_types(&func, &returns);
        assert_eq!(types.get(&VReg(0)).copied(), Some(crate::hir::TypeId::I64));
    }

    #[test]
    fn rv32_call_return_scalar_compare_uses_native_compare() {
        let target = Target::new(TargetArch::Riscv32, TargetOS::SimpleOS);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("rv32_call_return_compare").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let rv_type = backend.runtime_int_type();
            let callee_type = rv_type.fn_type(&[], false);
            let callee = module.add_function("callee", callee_type, None);
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let entry = backend.context_ref().append_basic_block(callee, "entry");
            builder.position_at_end(entry);
            builder.build_return(Some(&rv_type.const_int(1, false))).unwrap();
        }

        backend
            .function_return_types
            .borrow_mut()
            .insert("callee".to_string(), crate::hir::TypeId::I64);

        let mut func = MirFunction::new(
            "caller".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Private,
        );
        func.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(0)),
            target: CallTarget::from_name("callee"),
            args: vec![],
        });
        func.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(1),
            value: 1,
        });
        func.blocks[0].instructions.push(MirInst::BinOp {
            dest: VReg(2),
            op: crate::hir::BinOp::NotEq,
            left: VReg(0),
            right: VReg(1),
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(2)));

        backend.compile_function(&func).unwrap();

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i32 @callee()"));
        assert!(ir.contains("icmp ne i32"));
        assert!(!ir.contains("rt_native_neq"));
        backend.verify().unwrap();
    }

    /// `x in c` / `x not in c` must call `rt_contains` with a boxed needle and
    /// produce a 0/1 bool, not pass the needle through as the result
    /// (seed_llvm_in_operator_result_is_wrong_bool_2026-12-24).
    #[test]
    fn membership_binop_calls_rt_contains_with_boxed_needle() {
        for (op, pred) in [(crate::hir::BinOp::In, "icmp ne i1"), (crate::hir::BinOp::NotIn, "icmp eq i1")] {
            let backend = LlvmBackend::new(Target::host()).unwrap();
            backend.create_module("membership_binop").unwrap();
            let mut func = MirFunction::new(
                "member".to_string(),
                crate::hir::TypeId::BOOL,
                simple_parser::ast::Visibility::Private,
            );
            func.params.push(MirLocal {
                name: "d".to_string(),
                ty: crate::hir::TypeId::ANY,
                kind: LocalKind::Parameter,
                is_ghost: false,
            });
            func.blocks[0].instructions.push(MirInst::LocalAddr {
                dest: VReg(0),
                local_index: 0,
            });
            func.blocks[0].instructions.push(MirInst::Load {
                dest: VReg(1),
                addr: VReg(0),
                ty: crate::hir::TypeId::ANY,
            });
            func.blocks[0].instructions.push(MirInst::ConstInt {
                dest: VReg(2),
                value: 9,
            });
            func.blocks[0].instructions.push(MirInst::BinOp {
                dest: VReg(3),
                op,
                left: VReg(2),
                right: VReg(1),
            });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(3)));

            backend.compile_function(&func).unwrap();
            backend.verify().unwrap();
            let ir = backend.get_ir().unwrap();
            assert!(ir.contains("%wrap_needle = call i64 @rt_value_int("), "needle must be boxed: {ir}");
            assert!(ir.contains("call i1 @rt_contains(i64 %v14, i64 %wrap_needle)"), "{ir}");
            assert!(ir.contains(pred), "{op:?} must compare the rt_contains result: {ir}");
            assert!(ir.contains("zext i1 %in_bool"), "{ir}");
            assert!(ir.contains("store i64 %in_result, ptr %v3"), "{op:?} must store the bool, not the needle: {ir}");
        }
    }

    #[test]
    fn rv32_param_guard_branch_uses_runtime_parameter() {
        let target = Target::new(TargetArch::Riscv32, TargetOS::SimpleOS);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("rv32_param_guard_branch").unwrap();

        let mut func = MirFunction::new(
            "heap_init_shape".to_string(),
            crate::hir::TypeId::BOOL,
            simple_parser::ast::Visibility::Private,
        );
        func.params.push(MirLocal {
            name: "heap_start".to_string(),
            ty: crate::hir::TypeId::U64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        func.params.push(MirLocal {
            name: "heap_size".to_string(),
            ty: crate::hir::TypeId::U64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        let fail = func.new_block();
        let ok = func.new_block();
        func.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(2),
            value: 8,
        });
        func.blocks[0].instructions.push(MirInst::BinOp {
            dest: VReg(3),
            op: crate::hir::BinOp::Lt,
            left: VReg(1),
            right: VReg(2),
        });
        func.blocks[0].terminator = Terminator::Branch {
            cond: VReg(3),
            then_block: fail,
            else_block: ok,
        };
        func.block_mut(fail).unwrap().instructions.push(MirInst::ConstBool {
            dest: VReg(4),
            value: false,
        });
        func.block_mut(fail).unwrap().terminator = Terminator::Return(Some(VReg(4)));
        func.block_mut(ok).unwrap().instructions.push(MirInst::ConstBool {
            dest: VReg(5),
            value: true,
        });
        func.block_mut(ok).unwrap().terminator = Terminator::Return(Some(VReg(5)));

        backend.compile_function(&func).unwrap();

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("define i32 @heap_init_shape(i32 %0, i32 %1)"));
        assert!(ir.contains("icmp slt i32"));
        assert!(ir.contains("br i1"));
        backend.verify().unwrap();
    }

    /// Two f64 params reached through their locals: MIR reuses v0/v1 as temps
    /// (v1 = LocalAddr a). Seeding v1 with param b's F64 type made the address
    /// slot `double`, and the Load through it lowered to `store double 0.0` --
    /// `a > b` compared 0.0 with b (2026-09-25, runner exit 133 at spec 20).
    #[test]
    fn two_f64_params_via_local_addr_load_the_real_first_param() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Windows);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("two_f64_params").unwrap();

        let mut func = MirFunction::new(
            "gt2".to_string(),
            crate::hir::TypeId::BOOL,
            simple_parser::ast::Visibility::Private,
        );
        for name in ["a", "b"] {
            func.params.push(MirLocal {
                name: name.to_string(),
                ty: crate::hir::TypeId::F64,
                kind: LocalKind::Parameter,
                is_ghost: false,
            });
        }
        let insts = &mut func.blocks[0].instructions;
        insts.push(MirInst::LocalAddr { dest: VReg(1), local_index: 0 });
        insts.push(MirInst::Load { dest: VReg(0), addr: VReg(1), ty: crate::hir::TypeId::F64 });
        insts.push(MirInst::LocalAddr { dest: VReg(3), local_index: 1 });
        insts.push(MirInst::Load { dest: VReg(2), addr: VReg(3), ty: crate::hir::TypeId::F64 });
        insts.push(MirInst::BinOp { dest: VReg(4), op: crate::hir::BinOp::Gt, left: VReg(0), right: VReg(2) });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(4)));

        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(!ir.contains("store double 0.000000e+00"), "first param lowered to 0.0:\n{ir}");
        assert!(ir.contains("fcmp ogt double"), "{ir}");
        backend.verify().unwrap();
    }

    /// Freestanding 32-bit targets (`Riscv32` + `SimpleOS`) use a 32-bit `i32`
    /// RuntimeValue, so 64-bit IEEE doubles cannot be bitcast inline to `i32`
    /// and must route through `rt_value_float` / `rt_value_as_float` (never the
    /// nonexistent `rt_box_float` / `rt_unbox_float`).
    #[test]
    fn test_riscv32_float_boxing_uses_runtime_helpers() {
        let target = Target::new(TargetArch::Riscv32, TargetOS::SimpleOS);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("rv32_float_boxing").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let f64_type = backend.context_ref().f64_type();
            let fn_type = backend.context_ref().void_type().fn_type(&[f64_type.into()], false);
            let func = module.add_function("test", fn_type, None);
            let block = backend.context_ref().append_basic_block(func, "entry");
            builder.position_at_end(block);

            let float_val = func.get_nth_param(0).unwrap();
            let boxed = backend.build_box_float_value(float_val, builder, module).unwrap();
            let unboxed = backend.build_unbox_float_value(boxed.into(), builder, module).unwrap();
            let _ = unboxed;
            builder.build_return(None).unwrap();
        }

        let ir = backend.get_ir().unwrap();
        assert!(
            ir.contains("call i32 @rt_value_float(double"),
            "freestanding 32-bit float boxing must call rt_value_float; IR was:\n{}",
            ir
        );
        assert!(
            ir.contains("call double @rt_value_as_float(i32"),
            "freestanding 32-bit float unboxing must call rt_value_as_float; IR was:\n{}",
            ir
        );
        assert!(!ir.contains("rt_box_float"), "rt_box_float does not exist in any runtime");
        assert!(!ir.contains("rt_unbox_float"), "rt_unbox_float does not exist in any runtime");
        assert!(!ir.contains("bitcast i32"));
        backend.verify().unwrap();
    }

    /// Hosted 32-bit targets (such as `i686-pc-windows-gnu`) link the standard
    /// C runtime where `RuntimeValue` is `uint64_t` (`i64`), so float boxing
    /// heap-boxes through `rt_value_float(double) -> i64` and unboxes through
    /// `rt_value_as_float(i64)`, never the lossy inline shift/or.
    #[test]
    fn test_i686_hosted_float_boxing_is_lossless_i64() {
        let target = Target::parse("i686-pc-windows-gnu").unwrap();
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("i686_float_boxing").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let f64_type = backend.context_ref().f64_type();
            let fn_type = backend.context_ref().void_type().fn_type(&[f64_type.into()], false);
            let func = module.add_function("test", fn_type, None);
            let block = backend.context_ref().append_basic_block(func, "entry");
            builder.position_at_end(block);

            let float_val = func.get_nth_param(0).unwrap();
            let boxed = backend.build_box_float_value(float_val, builder, module).unwrap();
            let unboxed = backend.build_unbox_float_value(boxed.into(), builder, module).unwrap();
            let _ = unboxed;
            builder.build_return(None).unwrap();
        }

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_value_float(double %0)"), "IR was:\n{}", ir);
        assert!(ir.contains("call double @rt_value_as_float(i64"), "IR was:\n{}", ir);
        assert!(!ir.contains("box_float = or"), "lossy inline box; IR was:\n{}", ir);
        assert!(!ir.contains(" lshr "), "lossy inline mantissa clear; IR was:\n{}", ir);
        assert!(!ir.contains("rt_box_float"), "rt_box_float does not exist in any runtime");
        assert!(!ir.contains("rt_unbox_float"), "rt_unbox_float does not exist in any runtime");
        assert!(!ir.contains("bitcast i32"));
        backend.verify().unwrap();
    }

    /// 64-bit sibling of the test above: the float box keeps all 64 bits.
    /// The old inline `(bits >> 3) << 3 | TAG_FLOAT` zeroed the low mantissa
    /// bits (`0.1 + 0.2` printed 0.2999999999999998 on the LLVM lane).
    /// doc/08_tracking/bug/llvm_integer_pow_returns_base_2026-12-09.md
    #[test]
    fn test_x86_64_float_boxing_is_lossless_runtime_call() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("x64_float_boxing").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let fn_type = backend.context_ref().void_type().fn_type(&[], false);
            let func = module.add_function("test", fn_type, None);
            let block = backend.context_ref().append_basic_block(func, "entry");
            builder.position_at_end(block);

            let float_val = backend.context_ref().f64_type().const_float(1.5);
            let boxed = backend
                .build_box_float_value(float_val.into(), builder, module)
                .unwrap();
            let unboxed = backend.build_unbox_float_value(boxed.into(), builder, module).unwrap();
            let _ = unboxed;
            builder.build_return(None).unwrap();
        }

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_value_float(double 1.500000e+00)"), "{ir}");
        assert!(ir.contains("call double @rt_value_as_float(i64"), "{ir}");
        assert!(!ir.contains(" lshr "), "lossy inline mantissa clear: {ir}");
        assert!(!ir.contains("rt_box_float"));
        assert!(!ir.contains("rt_unbox_float"));
        backend.verify().unwrap();
    }

    /// Regression guard for the `Dict.contains_key` runtime callee.
    ///
    /// This mapping is on the LIVE LLVM production path (unlike the emitter.rs
    /// probe emissions, which only `Vec*` SIMD instructions ever reach). It
    /// used to map to `rt_dict_contains_key`, which is defined in NEITHER
    /// runtime, so `d.contains_key(k)` compiled fine and then failed at LINK
    /// with `undefined reference to 'rt_dict_contains_key'`.
    ///
    /// `rt_dict_contains` is exported by BOTH runtimes — Rust
    /// `rt_dict_contains(dict, key) -> bool` and C
    /// `int8_t rt_dict_contains(int64_t, int64_t)` — confirmed with
    /// `nm --defined-only` on both built archives and then at the link level
    /// (broken name: rc=1 undefined reference; real name: rc=0 plus an ELF
    /// executable with the symbol at a real address).
    ///
    /// The positive assertions are the TRUE-POSITIVE CONTROL: deleting the
    /// mapping entirely would satisfy the negative assertion alone.
    #[test]
    fn dict_contains_key_maps_to_a_runtime_symbol_that_exists() {
        // Search the backend code only, never this test module, or the
        // assertions would match their own text and prove nothing.
        let src = include_str!("functions.rs");
        let split = src
            .find("#[cfg(all(test, feature = \"llvm\"))]")
            .expect("test module marker");
        let code = &src[..split];

        assert!(
            !code.contains("\"rt_dict_contains_key\""),
            "rt_dict_contains_key is defined in neither runtime; emitting it \
             makes every Dict.contains_key call fail at link time"
        );
        assert!(
            code.contains("(\"Dict\" | \"dict\", \"contains_key\") => Some(\"rt_dict_contains\")"),
            "the Dict.contains_key mapping must still exist and must name \
             rt_dict_contains, the symbol both runtimes export"
        );
        // It returns a bool, so it must stay in the bool-returning list or the
        // declared LLVM prototype will disagree with the runtime.
        assert!(
            code.contains("| \"rt_dict_contains\""),
            "rt_dict_contains returns bool and must remain in the returns_bool set"
        );
    }

    /// Regression: a bare `bytes` leaf on a text receiver must reach
    /// `rt_string_bytes`, and must NEVER be suffix-matched onto an unrelated
    /// `*.bytes` user accessor.
    ///
    /// doc/08_tracking/bug/stage3_selfhost_segv_bare_leaf_bytes_hijacked_to_pointersize_bytes_2026-08-09.md
    /// The hijack bound `s.bytes()` to `lib__common__target__PointerSize.bytes`,
    /// a zero-content accessor returning the constant 8; the result was then
    /// used as a pointer, faulting at `si_addr 0x10` in Stage 3.
    #[test]
    fn bare_bytes_leaf_never_binds_to_unrelated_owner_bytes() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("bare_leaf_bytes_hijack").unwrap();

        // The decoy: same leaf, same arity (1 = receiver), unrelated owner.
        let mut decoy = MirFunction::new(
            "lib__common__target__PointerSize.bytes".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        decoy.params.push(MirLocal {
            name: "self".to_string(),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        decoy.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 8,
        });
        decoy.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

        let mut caller = MirFunction::new(
            "hm_hash_text".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 0,
        });
        caller.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(1)),
            target: CallTarget::from_name("bytes"),
            args: vec![VReg(0)],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        backend.compile_function(&decoy).unwrap();
        backend.compile_function(&caller).unwrap();
        let ir = backend.get_ir().unwrap();

        assert!(ir.contains("@rt_string_bytes"), "{ir}");
        assert!(
            !ir.contains("call i64 @\"lib__common__target__PointerSize.bytes\""),
            "bare `bytes` was hijacked onto an unrelated owner: {ir}"
        );
        backend.verify().unwrap();
    }

    /// Regression: a bare leaf whose arity disagrees with a same-named free
    /// function must not silently bind to it. `T.max()` (0 args + receiver)
    /// against the free `fn max(a, b)` is the measured shape.
    #[test]
    fn bare_leaf_does_not_bind_free_function_with_wrong_arity() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("bare_leaf_arity_guard").unwrap();

        let mut free_max = MirFunction::new(
            "max".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        for name in ["a", "b"] {
            free_max.params.push(MirLocal {
                name: name.to_string(),
                ty: crate::hir::TypeId::I64,
                kind: LocalKind::Parameter,
                is_ghost: false,
            });
        }
        free_max.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 1,
        });
        free_max.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

        // A `Table.max` method exists, which is what makes the bare `max`
        // recognisably a method leaf rather than a call of the free function.
        let mut owner_max = MirFunction::new(
            "Table.max".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        owner_max.params.push(MirLocal {
            name: "self".to_string(),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        owner_max.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 2,
        });
        owner_max.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

        let mut caller = MirFunction::new(
            "probe_max".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 0,
        });
        caller.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(1)),
            target: CallTarget::from_name("max"),
            args: vec![VReg(0)],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        backend.compile_function(&free_max).unwrap();
        backend.compile_function(&owner_max).unwrap();
        backend.compile_function(&caller).unwrap();
        let ir = backend.get_ir().unwrap();

        assert!(
            !ir.contains("call i64 @max(i64"),
            "1-arg bare `max` bound to the 2-param free function: {ir}"
        );
        backend.verify().unwrap();
    }

    #[test]
    fn suffix_owner_matches_only_the_receiver_type() {
        use super::calls::suffix_owner_matches;
        assert!(suffix_owner_matches("text", "string"));
        assert!(suffix_owner_matches("string", "string"));
        assert!(suffix_owner_matches("lib__common__text", "string"));
        assert!(!suffix_owner_matches("lib__common__target__PointerSize", "string"));
        assert!(!suffix_owner_matches("Vec4f", "f64"));
        assert!(suffix_owner_matches("f64", "f64"));
    }

    /// Regression test for the fifth instance of the "resolve UFCS calls by
    /// name, ignoring the receiver type" defect family (see the four listed
    /// in the #4 fix comment above `qualified_owner_is_user_type`): a real
    /// user-defined free function (e.g. `mymod.wordtools.split_whitespace`,
    /// a genuine stdlib-shaped UFCS method with NO compiler-builtin backing
    /// on `text`) must still resolve to its real cross-unit symbol when the
    /// receiver's static builtin type makes MIR qualify the call as
    /// `text.split_whitespace`. `use_map`/`import_map` key on the BARE
    /// imported name (see `collect_use_imports`), never on that
    /// receiver-type qualifier, so every qualified lookup earlier in this
    /// match arm (`direct_func`, the first `resolved` in the fallback) can
    /// never find it -- only a bare-name lookup can.
    #[test]
    fn ufcs_builtin_receiver_user_method_resolves_via_bare_use_map() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let mut backend = LlvmBackend::new(target).unwrap();
        backend.create_module("ufcs_builtin_receiver_resolve").unwrap();

        // The real cross-unit definition, under its true mangled name --
        // never spelled "text.split_whitespace" anywhere.
        let mut real_fn = MirFunction::new(
            "mymod__wordtools__split_whitespace".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        real_fn.params.push(MirLocal {
            name: "s".to_string(),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        real_fn.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

        let mut caller = MirFunction::new(
            "main".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 999,
        });
        // MIR qualifies this the same way it qualifies a real
        // `some_text.split_whitespace()` UFCS call on a builtin receiver --
        // "text.split_whitespace" is not a real symbol anywhere.
        caller.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(1)),
            receiver: VReg(0),
            func_name: "text.split_whitespace".to_string(),
            args: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        let mut use_map = HashMap::new();
        use_map.insert(
            "split_whitespace".to_string(),
            "mymod__wordtools__split_whitespace".to_string(),
        );
        backend.set_use_map(use_map);

        backend.compile_function(&real_fn).unwrap();
        backend.compile_function(&caller).unwrap();

        let ir = backend.get_ir().unwrap();
        assert!(
            ir.contains("call i64 @mymod__wordtools__split_whitespace(i64"),
            "did not call the real cross-unit function:\n{ir}"
        );
        assert!(
            !ir.contains("@\"text.split_whitespace\""),
            "declared a phantom extern for the MIR-synthesized qualifier instead of the real symbol:\n{ir}"
        );
        backend.verify().unwrap();
    }

    /// Sibling of the test above: when NEITHER a runtime shim NOR a real
    /// user definition backs a builtin-receiver-qualified method call, this
    /// must fail closed with a compile error rather than silently declaring
    /// an extern spelled like the MIR qualifier -- a symbol no compiled unit
    /// ever exports, and undefined at Stage-2 link. This is the check that
    /// FAILS on the pre-fix shape: before this change, the fallback declared
    /// `module.add_function("text.split_whitespace", ...)` unconditionally
    /// and returned `Ok(())`.
    #[test]
    fn ufcs_builtin_receiver_unresolvable_method_fails_closed() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("ufcs_builtin_receiver_fail_closed").unwrap();

        let mut caller = MirFunction::new(
            "main".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 999,
        });
        caller.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(1)),
            receiver: VReg(0),
            func_name: "text.split_whitespace".to_string(),
            args: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        let result = backend.compile_function(&caller);
        assert!(
            result.is_err(),
            "must fail closed instead of silently declaring a phantom extern for an unresolvable builtin-receiver method"
        );
    }

    /// A resolved cross-unit free function can arrive in MethodCallStatic when
    /// its first parameter is a builtin. Its fully mangled name is exact symbol
    /// evidence, not a synthetic `text.method` qualifier.
    #[test]
    fn already_mangled_project_method_call_is_declared_verbatim() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("already_mangled_project_method").unwrap();

        let mut caller = MirFunction::new(
            "main".to_string(),
            crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        caller.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 999,
        });
        caller.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(1)),
            receiver: VReg(0),
            func_name: "compiler__frontend__core__types__str_len".to_string(),
            args: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        backend.compile_function(&caller).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(
            ir.contains("call i64 @compiler__frontend__core__types__str_len(i64"),
            "canonical project symbol was not preserved:\n{ir}"
        );
        assert!(
            !ir.contains("@rt_len("),
            "canonical free function was hijacked by the len builtin:\n{ir}"
        );
        assert!(
            !ir.contains("@\"text.str_len\""),
            "exact mangled free function was rewritten as a synthetic builtin qualifier: {ir}"
        );
        backend.verify().unwrap();
    }
    #[test]
    fn explicit_asm_dialect_reaches_normal_generic_and_naked_emitters() {
        use crate::hir::AsmDialect;
        for dialect in [AsmDialect::Default, AsmDialect::Att, AsmDialect::Intel] {
            let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).unwrap();
            backend.create_module("asm_dialect_transport").unwrap();
            {
                let module_ref = backend.module.borrow();
                let module = module_ref.as_ref().unwrap();
                let builder_ref = backend.builder.borrow();
                let builder = builder_ref.as_ref().unwrap();
                let ty = backend.context_ref().void_type();
                let function = module.add_function("emit", ty.fn_type(&[], false), None);
                builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
                let instructions = vec!["nop".to_string()];
                backend.compile_inline_asm(&instructions, dialect, true, "~{memory}", &[], &[], &mut HashMap::new(), builder).unwrap();
                backend.emit_raw_asm_block(&instructions, "~{memory}", dialect, builder).unwrap();
                backend.compile_emitter_simd_instruction(
                    &MirInst::InlineAsm {
                        dialect,
                        instructions,
                        volatile: true,
                        constraints: "~{memory}".to_string(),
                        inputs: vec![],
                        outputs: vec![],
                    },
                    &mut HashMap::new(), &HashMap::new(), builder, module,
                ).unwrap();
                builder.build_return(None).unwrap();
            }
            backend.verify().unwrap();
            let ir = backend.get_ir().unwrap();
            assert_eq!(ir.matches("inteldialect").count(), if dialect == AsmDialect::Intel { 3 } else { 0 }, "{ir}");
            assert_eq!(ir.matches("asm sideeffect").count(), 3, "{ir}");
        }
    }

    /// llvm_suffix_match_fallback_binds_untyped_receiver_to_user_method_2026-11-08:
    /// compiles a user method `lib__x__Reader.peek_word(self, offset)` and a
    /// probe calling `func_name` on a receiver of type `ty`; returns the IR.
    fn leaf_call_on_receiver_ir(ty: crate::hir::TypeId, func_name: &str) -> Result<String, CompileError> {
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("suffix_owner_gate").unwrap();
        let mut user = MirFunction::new(
            "lib__x__Reader.peek_word".to_string(), crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        for name in ["self", "offset"] {
            user.params.push(MirLocal {
                name: name.to_string(), ty: crate::hir::TypeId::I64,
                kind: LocalKind::Parameter, is_ghost: false,
            });
        }
        user.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        backend.compile_function(&user).unwrap();
        let mut probe = MirFunction::new(
            "probe".to_string(), crate::hir::TypeId::I64,
            simple_parser::ast::Visibility::Public,
        );
        probe.params.push(MirLocal {
            name: "receiver".to_string(), ty,
            kind: LocalKind::Parameter, is_ghost: false,
        });
        probe.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(1), value: 0 });
        probe.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(2)), receiver: VReg(0), func_name: func_name.to_string(), args: vec![VReg(1)],
        });
        probe.blocks[0].terminator = Terminator::Return(Some(VReg(2)));
        backend.compile_function(&probe)?;
        backend.get_ir()
    }

    fn probe_body(ir: &str) -> &str {
        &ir[ir.find("@probe(").expect("probe emitted")..]
    }

    #[test]
    fn erased_receiver_bare_leaf_is_not_bound_to_sole_user_method() {
        for ty in [crate::hir::TypeId::ANY, crate::hir::TypeId::UNKNOWN] {
            let ir = leaf_call_on_receiver_ir(ty, "peek_word").unwrap();
            assert!(
                !probe_body(&ir).contains("lib__x__Reader.peek_word"),
                "erased receiver ({ty:?}) must not be statically bound by leaf+arity:\n{ir}"
            );
        }
    }

    #[test]
    fn primitive_receiver_bare_leaf_is_not_bound_to_user_method() {
        // A typed builtin receiver fails the build loudly (pre-existing gate).
        match leaf_call_on_receiver_ir(crate::hir::TypeId::STRING, "peek_word") {
            Ok(ir) => assert!(!probe_body(&ir).contains("lib__x__Reader.peek_word"), "{ir}"),
            Err(e) => assert!(format!("{e:?}").contains("peek_word"), "{e:?}"),
        }
    }

    #[test]
    fn owner_qualified_name_still_binds_the_user_method() {
        let ir = leaf_call_on_receiver_ir(crate::hir::TypeId::ANY, "lib__x__Reader.peek_word").unwrap();
        assert!(probe_body(&ir).contains("lib__x__Reader.peek_word"), "{ir}");
    }

    /// Builds `wrap(ctx, ty, value: f64) -> i64 { <callee>(ctx, ty, value) }`
    /// where `<callee>` is declared on demand by `compile_call`, and
    /// returns the module IR.
    fn f64_param_extern_forward_ir(target: Target, callee: &str) -> String {
        use crate::hir::TypeId;
        let mut backend = LlvmBackend::new(target).unwrap();
        let param = |name: &str, ty: TypeId| MirLocal {
            name: name.to_string(),
            ty,
            kind: LocalKind::Parameter,
            is_ghost: false,
        };
        let mut wrap = MirFunction::new("wrap".to_string(), TypeId::I64, simple_parser::ast::Visibility::Public);
        wrap.params = vec![param("ctx", TypeId::I64), param("type_", TypeId::I64), param("value", TypeId::F64)];
        wrap.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(3)),
            target: CallTarget::from_name(callee),
            args: vec![VReg(0), VReg(1), VReg(2)],
        });
        wrap.blocks[0].terminator = Terminator::Return(Some(VReg(3)));
        let mut mir = crate::mir::MirModule::new();
        mir.name = Some("f64_param_extern".to_string());
        mir.functions = vec![wrap];
        backend.compile(&mir).unwrap();
        backend.verify().unwrap();
        backend.get_ir().unwrap()
    }

    /// doc/08_tracking/bug/seed_llvm_extern_f64_param_passed_in_integer_register_2026-12-01.md
    ///
    /// Runtime externs were declared with word parameters, so
    /// `rt_cranelift_fconst(ctx: i64, type_: i64, value: f64) -> i64`
    /// was declared `i64 (i64, i64, i64)` and its `value` reached the runtime's
    /// `double` parameter in an integer register (x2 / %rdx) while the callee
    /// read d0 / %xmm0. The Stage 2 Cranelift backend therefore emitted every
    /// f64 constant from leftover register content.
    #[test]
    fn extern_runtime_f64_param_is_declared_and_passed_as_double() {
        for arch in [TargetArch::Aarch64, TargetArch::X86_64] {
            let ir = f64_param_extern_forward_ir(Target::new(arch, TargetOS::Linux), "rt_cranelift_fconst");
            assert!(ir.contains("declare i64 @rt_cranelift_fconst(i64, i64, double)"), "{ir}");
            assert!(ir.contains("bitcast i64 %") && ir.contains(" to double"), "{ir}");
            assert!(ir.contains("@rt_cranelift_fconst(i64 %") && ir.contains(", double %"), "{ir}");
        }
    }

    /// A runtime callee that returns a C `double` answers in a float register.
    /// Declared as a word, `sqrt(1.25)` printed 1.25 on LLVM native.
    /// doc/08_tracking/bug/seed_llvm_extern_f64_return_read_as_word_2026-12-22.md
    #[test]
    fn extern_runtime_f64_return_is_declared_as_double() {
        use crate::hir::TypeId;
        for arch in [TargetArch::Aarch64, TargetArch::X86_64] {
            let backend = LlvmBackend::new(Target::new(arch, TargetOS::Linux)).unwrap();
            backend.create_module("f64_return").unwrap();
            let mut func = MirFunction::new("root".to_string(), TypeId::F64, simple_parser::ast::Visibility::Public);
            func.params.push(mir_param("x", TypeId::F64));
            func.blocks[0].instructions.push(MirInst::Call {
                dest: Some(VReg(1)),
                target: CallTarget::from_name("rt_math_sqrt"),
                args: vec![VReg(0)],
            });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&func).unwrap();
            backend.verify().unwrap();
            let ir = backend.get_ir().unwrap();
            assert!(ir.contains("declare double @rt_math_sqrt(double)"), "{ir}");
        }
    }

    /// A callee with no runtime spec keeps the word signature: the
    /// callee is Simple code compiled with the same all-word convention.
    #[test]
    fn extern_without_runtime_spec_keeps_word_signature() {
        let ir = f64_param_extern_forward_ir(
            Target::new(TargetArch::Aarch64, TargetOS::Linux),
            "lanen_user_extern_takes_f64",
        );
        assert!(ir.contains("declare i64 @lanen_user_extern_takes_f64(i64, i64, i64)"), "{ir}");
        assert!(!ir.contains("double"), "{ir}");
    }

    fn mir_param(name: &str, ty: crate::hir::TypeId) -> MirLocal {
        MirLocal { name: name.to_string(), ty, kind: LocalKind::Parameter, is_ghost: false }
    }

    /// Integer `**` is exponentiation by squaring, wrapping like the
    /// interpreter's `wrapping_pow`; `exp == 0` gives 1, and a negative
    /// exponent traps through `rt_trap_negative_exponent` (covered by the
    /// cross-lane subprocess specs). It used to return the base (`3 ** 2` = 3).
    /// doc/08_tracking/bug/llvm_integer_pow_returns_base_2026-12-09.md
    #[test]
    fn llvm_integer_pow_squares_and_wraps() {
        use crate::hir::TypeId;
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("int_pow").unwrap();
        let mut func = MirFunction::new("ipow".to_string(), TypeId::I64, simple_parser::ast::Visibility::Public);
        func.params.push(mir_param("b", TypeId::I64));
        func.params.push(mir_param("e", TypeId::I64));
        func.blocks[0].instructions.push(MirInst::BinOp {
            dest: VReg(2),
            op: crate::hir::BinOp::Pow,
            left: VReg(0),
            right: VReg(1),
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(2)));
        backend.compile_function(&func).unwrap();
        backend.verify().unwrap();
        let module = backend.take_module().unwrap();
        let engine = module.create_jit_execution_engine(inkwell::OptimizationLevel::None).unwrap();
        let addr = engine.get_function_address("ipow").unwrap();
        let ipow: unsafe extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(addr) };
        let cases: [(i64, i64); 14] = [
            (3, 2), (-7, 2), (-2, 3), (5, 0), (0, 0), (0, 5), (1, 100), (10, 18),
            (2, 62), (2, 63), (2, 64), (3, 41), (-3, 41), (7, 99),
        ];
        let mut wrong = Vec::new();
        for (b, e) in cases {
            let got = unsafe { ipow(b, e) };
            if got != b.wrapping_pow(e as u32) {
                wrong.push(format!("{b} ** {e} = {got}, want {}", b.wrapping_pow(e as u32)));
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    /// An `f32` crosses a call as a word holding its f64-widened bits: the
    /// caller encodes, the callee decodes its `f32` parameter, the return is
    /// encoded and the caller's `f32` call result decodes it. The caller used
    /// to `fptosi` the argument and `sitofp` the result, and the callee read
    /// the low 32 bits of the word, so `twice(1.25)` gave 0.0.
    /// doc/08_tracking/bug/llvm_f32_param_field_garbage_2026-12-09.md
    #[test]
    fn llvm_f32_param_and_return_carry_the_value() {
        use crate::hir::TypeId;
        let mut backend = LlvmBackend::new(Target::host()).unwrap();
        let mut twice = MirFunction::new("twice32".to_string(), TypeId::F32, simple_parser::ast::Visibility::Public);
        twice.params.push(mir_param("g", TypeId::F32));
        twice.blocks[0].instructions.push(MirInst::BinOp {
            dest: VReg(1),
            op: crate::hir::BinOp::Add,
            left: VReg(0),
            right: VReg(0),
        });
        twice.blocks[0].terminator = Terminator::Return(Some(VReg(1)));

        // drive(x: f64) -> f64 = twice32(x as f32) as f64
        let mut drive = MirFunction::new("drive32".to_string(), TypeId::F64, simple_parser::ast::Visibility::Public);
        drive.params.push(mir_param("x", TypeId::F64));
        let insts = &mut drive.blocks[0].instructions;
        insts.push(MirInst::Cast { dest: VReg(1), source: VReg(0), from_ty: TypeId::F64, to_ty: TypeId::F32 });
        insts.push(MirInst::Call { dest: Some(VReg(2)), target: CallTarget::from_name("twice32"), args: vec![VReg(1)] });
        insts.push(MirInst::Cast { dest: VReg(3), source: VReg(2), from_ty: TypeId::F32, to_ty: TypeId::F64 });
        drive.blocks[0].terminator = Terminator::Return(Some(VReg(3)));

        let mut mir = crate::mir::MirModule::new();
        mir.name = Some("f32_abi".to_string());
        mir.functions = vec![twice, drive];
        backend.compile(&mir).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(!ir.contains("fptosi float"), "an f32 word must keep the value, not truncate it:\n{ir}");
        backend.verify().unwrap();
        let module = backend.take_module().unwrap();
        let engine = module.create_jit_execution_engine(inkwell::OptimizationLevel::None).unwrap();
        let addr = engine.get_function_address("drive32").unwrap();
        let drive: unsafe extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(addr) };
        let mut wrong = Vec::new();
        for x in [1.25f64, 2.5, -0.125, 1.5, 3.0e10] {
            let got = f64::from_bits(unsafe { drive(x.to_bits() as i64) } as u64);
            let want = (x as f32 + x as f32) as f64;
            if got != want {
                wrong.push(format!("drive32({x}) = {got}, want {want}"));
            }
        }
        assert!(wrong.is_empty(), "{}\n{ir}", wrong.join("\n"));
    }

    /// `StructInit`/`FieldSet` store an `f32` field as a `float`, the width
    /// `FieldGet` loads. They stored the f64 word (8 bytes) and the 4-byte load
    /// read its low half: `P(f: 1.5).f` was 0.0.
    /// doc/08_tracking/bug/llvm_f32_param_field_garbage_2026-12-09.md
    #[test]
    fn llvm_f32_field_store_matches_its_load_width() {
        use crate::hir::TypeId;
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("f32_field").unwrap();
        let mut func = MirFunction::new("field32".to_string(), TypeId::F32, simple_parser::ast::Visibility::Public);
        func.params.push(mir_param("x", TypeId::F64));
        let insts = &mut func.blocks[0].instructions;
        insts.push(MirInst::StructInit {
            dest: VReg(1),
            type_id: TypeId::I64,
            struct_name: None,
            vtable_symbol: None,
            struct_size: 16,
            field_offsets: vec![0, 8],
            field_types: vec![TypeId::I64, TypeId::F32],
            field_values: vec![VReg(0), VReg(0)],
        });
        insts.push(MirInst::FieldSet {
            object: VReg(1),
            byte_offset: 8,
            field_type: TypeId::F32,
            value: VReg(0),
            owner_name: None,
            owner_has_vtable: None,
        });
        insts.push(MirInst::FieldGet {
            dest: VReg(2),
            object: VReg(1),
            byte_offset: 8,
            field_type: TypeId::F32,
            owner_name: None,
            owner_has_vtable: None,
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(2)));
        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        assert_eq!(ir.matches("fptrunc double").count(), 2, "both f32 field stores narrow to float:\n{ir}");
        assert_eq!(ir.matches("store float %ftrunc").count(), 2, "an f32 field must not be stored as an f64 word:\n{ir}");
        assert!(ir.contains("load float"), "{ir}");
        backend.verify().unwrap();
    }
}
