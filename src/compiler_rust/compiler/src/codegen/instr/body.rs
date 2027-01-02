// Complete MIR function body compilation.

use cranelift_codegen::ir::{condcodes::IntCC, types, InstBuilder, MemFlags};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::Module;
use std::collections::{HashMap, HashSet};

use crate::hir::{BinOp, TypeId, UnaryOp};
use crate::mir::{BlockId, CallTarget, MirFunction, MirInst, Terminator, VReg};

use crate::codegen::shared::implicit_local_param_slots;
use super::super::types_util::type_to_cranelift;
use super::async_ops::compile_yield;
use super::helpers::adapted_call;
use super::{compile_instruction, InstrContext, InstrResult};

/// Collect VRegs that are live across block boundaries.
/// Only these need Cranelift Variables for phi node insertion.
/// Block-local VRegs stay as raw Cranelift Values in vreg_values.
fn sorted_cross_block_vregs(live_ins: &HashMap<BlockId, HashSet<VReg>>) -> Vec<VReg> {
    let cross_block: HashSet<VReg> = live_ins.values().flatten().copied().collect();
    let mut vregs: Vec<_> = cross_block.into_iter().collect();
    vregs.sort_by_key(|v| v.0);
    vregs
}

/// Derive the bit-width unit-type from (bits, signed). Used by `build_vreg_types`
/// to map `UnitWiden` / `UnitNarrow` destination widths back onto the integer
/// TypeId constants.
fn unit_bits_to_type_id(bits: u8, signed: bool) -> Option<TypeId> {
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

/// Result type of a `BinOp` given the operand types.
/// Comparisons, membership, and identity produce BOOL; logical ops produce BOOL;
/// narrow unsigned (`u8`/`u16`/`u32`) `/` or `%` beside a signed operand
/// (except an in-range non-negative literal RHS) produces `i64`;
/// arithmetic, bitwise, and shift ops otherwise keep the left-operand type
/// (unknown operand → unknown result).
fn binop_result_type(
    op: BinOp,
    lhs_ty: Option<TypeId>,
    rhs_ty: Option<TypeId>,
    rhs_in_range_narrow_lit: bool,
) -> Option<TypeId> {
    match op {
        BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::LtEq | BinOp::Gt | BinOp::GtEq => Some(TypeId::BOOL),
        BinOp::Is | BinOp::In | BinOp::NotIn => Some(TypeId::BOOL),
        BinOp::And | BinOp::Or | BinOp::AndSuspend | BinOp::OrSuspend => Some(TypeId::BOOL),
        // As HIR types it: `(b << 8) + 1` of a u8 is an i64.
        BinOp::ShiftLeft if matches!(lhs_ty, Some(TypeId::U8 | TypeId::U16)) => Some(TypeId::I64),
        BinOp::Div | BinOp::Mod
            if matches!(lhs_ty, Some(TypeId::U8 | TypeId::U16 | TypeId::U32))
                && matches!(rhs_ty, Some(TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64))
                && !rhs_in_range_narrow_lit =>
        {
            Some(TypeId::I64)
        }
        BinOp::Div | BinOp::Mod
            if matches!(lhs_ty, Some(TypeId::I8 | TypeId::I16 | TypeId::I32))
                && matches!(rhs_ty, Some(TypeId::U8 | TypeId::U16 | TypeId::U32)) =>
        {
            Some(TypeId::I64)
        }
        _ => lhs_ty,
    }
}

/// Build the `vreg_types: HashMap<VReg, TypeId>` map for a MIR function.
///
/// Mirrors the SPIR-V backend's per-op `vreg_types` population (see
/// `src/codegen/vulkan/spirv_instructions.rs:31-108`) but runs as a single
/// pre-emission walk instead of inline during codegen — Cranelift does not
/// need the TypeId to emit each instruction, only to pick signed-vs-unsigned
/// variants later (FR-DRIVER-0002b). Walking in block + instruction order is
/// enough for SSA-style MIR: defs precede uses within a block, and block order
/// is NOT topological once inlining appends callee blocks, so the walk repeats
/// until no new entry appears. Consumers treat still-missing entries as
/// "unknown" (default signed in FR-0002b).
pub(crate) fn build_vreg_types(
    func: &MirFunction,
    function_return_types: &HashMap<String, TypeId>,
) -> HashMap<VReg, TypeId> {
    let mut types_map: HashMap<VReg, TypeId> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            if let MirInst::ConstInt { dest, value } = inst {
                const_ints.insert(*dest, *value);
            }
        }
    }

    // Iterate to a fixpoint: the MIR inliner appends callee blocks after the
    // caller block that uses their result, so one forward walk misses uses
    // that precede their def in block order. Stop once a pass adds no new
    // entry; the map is bounded by the vreg count, so this terminates.
    loop {
        let typed_before = types_map.len();
        for block in &func.blocks {
            for inst in &block.instructions {
                match inst {
                    MirInst::ConstInt { dest, .. } => {
                        // MIR integer constants widen to i64 in Cranelift
                        // (see constants::compile_const_int).
                        types_map.insert(*dest, TypeId::I64);
                    }
                    MirInst::ConstFloat { dest, .. } => {
                        types_map.insert(*dest, TypeId::F64);
                    }
                    MirInst::ConstBool { dest, .. } => {
                        types_map.insert(*dest, TypeId::BOOL);
                    }
                    MirInst::ConstString { dest, .. } => {
                        types_map.insert(*dest, TypeId::STRING);
                    }
                    MirInst::Copy { dest, src } => {
                        if let Some(&ty) = types_map.get(src) {
                            types_map.insert(*dest, ty);
                        }
                    }
                    MirInst::BinOp {
                        dest,
                        op,
                        left,
                        right,
                    } => {
                        let lhs_ty = types_map.get(left).copied();
                        let rhs_ty = types_map.get(right).copied();
                        let rhs_in_range_narrow_lit = match (lhs_ty, const_ints.get(right).copied()) {
                            (Some(TypeId::U8), Some(n)) => (0..=0xFF).contains(&n),
                            (Some(TypeId::U16), Some(n)) => (0..=0xFFFF).contains(&n),
                            (Some(TypeId::U32), Some(n)) => (0..=0xFFFF_FFFF).contains(&n),
                            _ => false,
                        };
                        if let Some(ty) = binop_result_type(*op, lhs_ty, rhs_ty, rhs_in_range_narrow_lit) {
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
                    MirInst::Load { dest, ty, .. } => {
                        types_map.insert(*dest, *ty);
                    }
                    MirInst::GlobalLoad { dest, ty, .. } => {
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
                    MirInst::IndirectCall {
                        dest: Some(d),
                        return_type,
                        ..
                    } => {
                        types_map.insert(*d, *return_type);
                    }
                    MirInst::IndirectCall { dest: None, .. } => {}
                    MirInst::MethodCallVirtual {
                        dest: Some(d),
                        return_type,
                        ..
                    } => {
                        types_map.insert(*d, *return_type);
                    }
                    MirInst::MethodCallVirtual { dest: None, .. } => {}
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_text"
                        || func_name == "to_string"
                        || func_name == "str"
                        || func_name.ends_with(".to_text")
                        || func_name.ends_with(".to_string")
                        || func_name.ends_with(".str") =>
                    {
                        types_map.insert(*d, TypeId::STRING);
                    }
                    // String-only transformation methods that return a fresh
                    // String (hir/lower/expr/mod.rs's `is_string` table:
                    // "trim" | "trim_start" | "trim_end" | "appended" |
                    // "prepended" => Some(TypeId::STRING)`) were missing from
                    // this types_map pre-pass, unlike their to_text/to_string/
                    // str sibling arm just above and the to_u8..to_i32 arms
                    // below. A CHAINED call directly off one of these (e.g.
                    // `s.trim().to_i64()`, no intermediate `val`) left the
                    // receiver untyped here, so the outer call took the
                    // untyped-receiver fallback path instead of the safe
                    // builtin/qualified dispatch (same failure class the
                    // `arr.len().to_i64()` comment below this documents and
                    // fixes for the `MirInst::Call` case) — silently
                    // mis-resolving to the wrong `Type.to_i64` symbol.
                    // Reproduced with a 6-line minimal repro under
                    // SIMPLE_EXECUTION_MODE=jit (gap 7,
                    // doc/08_tracking/bug/jit_drawirrendertarget_moduleresolver_gap_2026-07-30.md):
                    // interpreter gives the correct decoded ints, JIT prints
                    // large garbage that scales in fixed 32-byte steps per
                    // occurrence in the same function — consistent with reading
                    // an un-loaded slot/frame address for the receiver instead
                    // of its value. An intermediate `val t = s.trim(); t.to_i64()`
                    // was already correct (the Load arm below types `t`), which
                    // is why only the directly-chained form was affected.
                    //
                    // Deliberately NOT included here: "concat" / "slice" /
                    // "replace", which HIR's own table also types STRING for a
                    // string receiver, but "slice" collides with a real array
                    // method of the same name (`"slice" | "filter" | "map" =>
                    // Some(receiver.ty)` in the array-methods table just above
                    // in the same HIR file) that must NOT be typed STRING here.
                    // This `func_name`-only match has no receiver-type guard to
                    // disambiguate, so widening it to those three risks a new
                    // regression for chained array `.slice()`/`.concat()` — out
                    // of scope for this contained fix.
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        receiver,
                        func_name,
                        ..
                    } if {
                        // Only stamp STRING for string-owned calls or bare
                        // calls whose receiver is not a known non-string type
                        // and where no user type defines a non-string-returning
                        // method of the same name (e.g. `Word.trim() -> Word`;
                        // seed_jit_own_len_after_own_trim_gives_minus_one_2026-12-26).
                        let is_text_method = |m: &str| {
                            matches!(m, "trim" | "trim_start" | "trim_end" | "appended" | "prepended")
                        };
                        match func_name.rsplit_once('.') {
                            Some((owner, m)) if is_text_method(m) => {
                                matches!(owner, "str" | "String" | "string" | "text")
                                    || matches!(function_return_types.get(func_name.as_str()), Some(&TypeId::STRING))
                            }
                            None if is_text_method(func_name.as_str()) => {
                                match types_map.get(receiver).copied() {
                                    Some(TypeId::STRING) => true,
                                    Some(ty) if ty != TypeId::ANY => false,
                                    _ => {
                                        let suffix = format!(".{func_name}");
                                        !function_return_types
                                            .iter()
                                            .any(|(k, v)| k.ends_with(&suffix) && *v != TypeId::STRING)
                                    }
                                }
                            }
                            _ => false,
                        }
                    } =>
                    {
                        types_map.insert(*d, TypeId::STRING);
                    }
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_u8" || func_name.ends_with(".to_u8") => {
                        types_map.insert(*d, TypeId::U8);
                    }
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_u16" || func_name.ends_with(".to_u16") => {
                        types_map.insert(*d, TypeId::U16);
                    }
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_u32" || func_name.ends_with(".to_u32") => {
                        types_map.insert(*d, TypeId::U32);
                    }
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_u64" || func_name.ends_with(".to_u64") => {
                        types_map.insert(*d, TypeId::U64);
                    }
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_i8" || func_name.ends_with(".to_i8") => {
                        types_map.insert(*d, TypeId::I8);
                    }
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_i16" || func_name.ends_with(".to_i16") => {
                        types_map.insert(*d, TypeId::I16);
                    }
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_i32" || func_name.ends_with(".to_i32") => {
                        types_map.insert(*d, TypeId::I32);
                    }
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_i64"
                        || func_name == "to_int"
                        || func_name.ends_with(".to_i64")
                        || func_name.ends_with(".to_int") =>
                    {
                        types_map.insert(*d, TypeId::I64);
                    }
                    // F64-returning methods (`to_float`/`to_f64`) were missing from
                    // this arm list, unlike every I8..I64/U8..U64/STRING arm above.
                    // Without a vreg_types entry the dest VReg was untyped, so a
                    // CHAINED `.to_string()` on the result (e.g.
                    // `s.to_float().to_string()`) saw `allow_qualified_builtin =
                    // false` in compile_method_call_static (closures_structs.rs),
                    // fell through to name-suffix symbol resolution instead of the
                    // safe builtin `rt_to_string` dispatch, and printed the raw f64
                    // bit pattern as an int under the JIT. Mirrors the I64 arm just
                    // above. See float print bug (lane FLOATBOX, 2026-07-29).
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_float"
                        || func_name == "to_f64"
                        || func_name.ends_with(".to_float")
                        || func_name.ends_with(".to_f64") =>
                    {
                        types_map.insert(*d, TypeId::F64);
                    }
                    // `to_f32` had no arm either, so its dest stayed untyped and a
                    // chained int cast (`f(x).to_f32().to_i64()`) took the
                    // untyped-receiver `rt_to_int_dynamic` route, which returned
                    // the promoted-f64 BIT PATTERN (12.0 -> 0x4028000000000000).
                    // Bug: native_call_result_f64_to_int_conversion_bits_2026-11-23.md
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if func_name == "to_f32" || func_name.ends_with(".to_f32") => {
                        types_map.insert(*d, TypeId::F32);
                    }
                    // USER-DEFINED methods returning f32/f64. The arms above only
                    // cover the hard-coded builtin conversion names; a plain
                    // `class B: fn getf(k: i64) -> f64` fell through to the empty
                    // catch-all and left its dest VReg UNTYPED.
                    //
                    // User functions use a uniform i64 return ABI that carries an
                    // f64 as raw IEEE-754 BITS; consumers must bitcast i64->f64.
                    // `compile_binop` (instr/core.rs) only emits that
                    // `reinterpret_f64` when `vreg_types[vreg]` is F64/F32, so an
                    // untyped method result stayed "an integer" and Add/Sub/Mul/Div
                    // lowered to `iadd`/`isub`/`imul`/`sdiv` ON THE BIT PATTERN.
                    // `a.getf(1) * b.getf(1)` therefore computed
                    // `bits(11.0) * bits(101.0)` mod 2^64 == 0 -> printed `0.0`,
                    // and comparisons INVERTED (`3.0 < 5.0` -> false). Silent wrong
                    // numbers, exit 0.
                    //
                    // Free functions (`MirInst::Call`, just below) and static
                    // methods already consulted `function_return_types`; instance
                    // methods were the only unstamped call form. MIR names class
                    // methods `"B.getf"` — exactly the key `function_return_types`
                    // is populated with in common_backend.rs — so a direct lookup
                    // closes the gap. Stamping is restricted to float returns to
                    // match the existing i64-default behaviour for every other type.
                    // Same family as the 2026-06-21 f64-call-result fix (07d87555f0e),
                    // which stamped free-function results and missed methods.
                    MirInst::MethodCallStatic {
                        dest: Some(d),
                        func_name,
                        ..
                    } if matches!(
                        function_return_types.get(func_name.as_str()),
                        Some(&TypeId::F64) | Some(&TypeId::F32)
                    ) =>
                    {
                        let ty = function_return_types[func_name.as_str()];
                        types_map.insert(*d, ty);
                    }
                    MirInst::MethodCallStatic { .. } => {}
                    // A hybrid-routed call keeps the callee's declared return
                    // type on its dest exactly like the plain `Call` below.
                    // Without this stamp `compile_interp_call` had no scalar
                    // evidence for a plain user function's dest and left the
                    // bridge's tagged RuntimeValue in the vreg (an `-> i64`
                    // callee answering 7 reached the caller as 56). Heap
                    // (`boxed_result`) returns stay unstamped on purpose: their
                    // RuntimeValue must remain boxed across the bridge.
                    MirInst::InterpCall {
                        dest: Some(d),
                        func_name,
                        boxed_result: false,
                        ..
                    } => {
                        if let Some(&ty) = function_return_types.get(func_name.as_str()) {
                            types_map.insert(*d, ty);
                        }
                    }
                    MirInst::Call {
                        dest: Some(d),
                        target,
                        args,
                        ..
                    } => {
                        if let Some(&ty) = function_return_types.get(target.name()) {
                            types_map.insert(*d, ty);
                            continue;
                        }
                        let base = super::calls::strip_call_module_prefix(target.name());
                        let ty = match base {
                            "spl_load_i64" => Some(TypeId::I64),
                            "spl_load_u8" => Some(TypeId::U8),
                            // Inline bitcasts, absent from RUNTIME_FUNCS. An
                            // unstamped f64 operand is taken for an integer
                            // word and converted: 0.5 + 1.5 built from bits
                            // gave 4886401197650477056, not 2.0.
                            "spl_bits_to_f64" => Some(TypeId::F64),
                            "spl_f64_to_bits" => Some(TypeId::I64),
                            "rt_env_get" | "rt_get_env" | "rt_file_read_text" | "rt_file_read_text_rv" => {
                                Some(TypeId::STRING)
                            }
                            "rt_is_some"
                            | "rt_is_present"
                            | "rt_is_none"
                            | "rt_is_none_variant"
                            | "rt_struct_check_type" => Some(TypeId::BOOL),
                            "rt_string_eq" | "rt_native_eq" | "rt_native_neq" | "rt_native_cmp" | "rt_struct_type_id" => {
                                Some(TypeId::I64)
                            }
                            // Array/collection length returns a native i64. Recording
                            // it here types the `len()` result VReg so a CHAINED
                            // `arr.len().to_i64()` (or `.to_u32()` etc.) sees an i64
                            // receiver and takes the builtin-identity/cast path in
                            // compile_method_call_static — identical to the
                            // bound-intermediate `val n = arr.len(); n.to_i64()` form,
                            // whose reload is a typed `Load`. Without this the chained
                            // receiver is untyped, `prefer_builtin_first` is false, and
                            // `i64.to_i64` falls through to name-based symbol
                            // resolution that mis-picks an unrelated `Type.to_i64` in a
                            // large whole-program link (x64 freestanding SSH kernel:
                            // `our_version.len().to_i64()` returned garbage → empty
                            // server version → KEX "incorrect signature").
                            "rt_array_len" | "rt_len" => Some(TypeId::I64),
                            // libm-backed math helpers. Declared `-> F64` in
                            // runtime_sffi.rs::RUNTIME_FUNCS, so the Cranelift call
                            // really does produce an F64 value; without the stamp
                            // the result VReg is untyped and a directly-printed
                            // `sqrt(16.0)` renders the float as an integer.
                            // Emitted by mir/lower/lowering_expr_builtin.rs
                            // (`lower_libm_math`, Defect B). The rest of the
                            // f64-returning family (sin/cos/tan/...) is stamped
                            // by the RUNTIME_FUNCS fallback below the receiver-
                            // polymorphic block: engine wrappers call
                            // `rt_math_sin`/`rt_math_cos` directly, and an
                            // unstamped f64 result combined with a float
                            // operand in one expression is read as an integer
                            // word by the BinOp float path (fcvt_from_sint over
                            // the f64 bit pattern) — the renderer half of
                            // jit_class_array_field_store_write_lost_2026-11-27.
                            "rt_math_sqrt" | "rt_math_floor" | "rt_math_ceil" | "rt_math_pow" | "rt_math_round" => {
                                Some(TypeId::F64)
                            }
                            "rt_array_get_text" => Some(TypeId::STRING),
                            "rt_typed_words_i64_at" => Some(TypeId::I64),
                            "rt_typed_bytes_u8_at" | "rt_typed_bytes_u8_data_at" | "rt_bytes_u8_at" => Some(TypeId::U8),
                            "rt_typed_words_u32_at" | "rt_typed_words_u32_unchecked" | "rt_typed_words_u32_data_at" => {
                                Some(TypeId::U32)
                            }
                            "rt_typed_words_u64_at"
                            | "rt_typed_words_u64_unchecked"
                            | "rt_typed_words_u64_data_at"
                            | "rt_typed_words_u64_data_at_checked"
                            | "rt_typed_words_u64_raw_data_at"
                            | "rt_value_as_u64" => Some(TypeId::U64),
                            // Text-in/text-out runtime helpers. These names are
                            // string-only (no array overload), so the result is a
                            // String regardless of what typed the receiver.
                            "rt_string_concat"
                            | "rt_string_trim"
                            | "rt_string_trim_start"
                            | "rt_string_trim_end"
                            | "rt_string_replace"
                            | "rt_string_to_upper"
                            | "rt_string_to_lower"
                            | "rt_string_substr"
                            | "rt_string_substr_from" => Some(TypeId::STRING),
                            _ => None,
                        };
                        // RECEIVER-POLYMORPHIC runtime helpers: one symbol serves
                        // both String and Array receivers, so the result type is
                        // only knowable by PROPAGATING the receiver's type from
                        // arg 0. Without this, a CHAINED call off one of them
                        // (`t.substring(2).to_int()`, no intermediate `val`) left
                        // the receiver vreg untyped, and the numeric-cast block in
                        // codegen/instr/closures_structs.rs:1497 defaults a missing
                        // type to `TypeId::I64` (`unwrap_or(TypeId::I64)`) — so
                        // `to_int` skipped the `from_ty == TypeId::STRING` branch
                        // that routes to `rt_string_to_int` and fell into the
                        // generic raw-register conversion, returning the
                        // intermediate string's HEAP POINTER as a "successful"
                        // integer. Exit 0, no diagnostic, plausible-looking number
                        // (`"ab1234".substring(2).to_int()` -> 2791233887617 under
                        // the JIT, 1234 in the interpreter and in the
                        // bound-intermediate form, whose reload is a typed `Load`).
                        //
                        // This is the same defect class the `builtin_method_result_type`
                        // helper in closures_structs.rs was added for, but that fix
                        // only covers receivers produced by `MethodCallStatic`.
                        // `.substring()`/`.slice()` are expanded to a direct
                        // `MirInst::Call { Pure("rt_slice") }` during MIR lowering,
                        // so they never reach that helper — this arm is where the
                        // Call-shaped half of the family must be typed.
                        let ty = ty.or_else(|| match base {
                            "rt_slice" | "rt_slice_text_bytes" | "rt_string_slice_fresh" | "rt_take" | "rt_drop" | "rt_reverse" | "rt_reverse_mut" | "rt_concat" => {
                                match args.first().and_then(|a| types_map.get(a).copied()) {
                                    Some(TypeId::STRING) => Some(TypeId::STRING),
                                    _ => None,
                                }
                            }
                            _ => None,
                        });
                        // RUNTIME_FUNCS fallback (see the comment above the
                        // `let ty = match base` block): stamp any runtime
                        // helper whose declared signature returns exactly one
                        // f64, covering the libm family the explicit arms do
                        // not name (rt_math_sin/cos/tan/exp/log/...).
                        let ty = ty.or_else(|| {
                            match crate::codegen::runtime_sffi::spec_for(base) {
                                Some(spec) if spec.returns.len() == 1 && spec.returns[0] == types::F64 => {
                                    Some(TypeId::F64)
                                }
                                _ => None,
                            }
                        });
                        if let Some(ty) = ty {
                            types_map.insert(*d, ty);
                        }
                    }
                    MirInst::Call { dest: None, .. } => {}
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
                    MirInst::BoxInt { dest, .. } => {
                        // BoxInt produces a tagged RuntimeValue, not a raw i64
                        // (mirrors BoxFloat below), so erased conversions inspect
                        // its tag instead of treating `n << 3` as raw bits.
                        types_map.insert(*dest, TypeId::ANY);
                    }
                    MirInst::UnboxInt { dest, .. } => {
                        types_map.insert(*dest, TypeId::I64);
                    }
                    MirInst::BoxFloat { dest, .. } => {
                        // BoxFloat produces a tagged RuntimeValue, not a raw f64.
                        // Keeping it out of the raw-float provenance lane is
                        // essential when it crosses a block boundary.
                        types_map.insert(*dest, TypeId::ANY);
                    }
                    MirInst::UnboxFloat { dest, .. } => {
                        types_map.insert(*dest, TypeId::F64);
                    }
                    // Remaining variants either produce no typed value, or their
                    // typed output (arrays, closures, enums, SIMD lanes, GPU ops,
                    // futures, actors, generators, etc.) is not yet needed by
                    // FR-0002b's signedness dispatch. Leave `vreg_types` entry
                    // absent — consumers treat missing as "unknown".
                    _ => {}
                }
            }
        }
        if types_map.len() == typed_before {
            break;
        }
    }

    types_map
}

fn type_id_is_signed_integer(ty: TypeId) -> bool {
    matches!(ty, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64)
}

/// Coerce a value to i64 for storage in a Variable declared as i64.
fn coerce_to_i64_typed(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    type_hint: Option<TypeId>,
) -> cranelift_codegen::ir::Value {
    let ty = builder.func.dfg.value_type(val);
    if ty == types::I64 {
        val
    } else if ty.is_int() && ty.bits() < 64 {
        if type_hint.is_some_and(type_id_is_signed_integer) {
            builder.ins().sextend(types::I64, val)
        } else {
            builder.ins().uextend(types::I64, val)
        }
    } else if ty.is_int() && ty.bits() > 64 {
        builder.ins().ireduce(types::I64, val)
    } else if ty == types::F64 {
        builder
            .ins()
            .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), val)
    } else if ty == types::F32 {
        // F32 is 32-bit; bitcast requires equal-width types, so promote to F64 first
        let promoted = builder.ins().fpromote(types::F64, val);
        builder
            .ins()
            .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), promoted)
    } else {
        // For vector types etc., just use as-is (will be i64 in most cases)
        val
    }
}

/// Coerce a value to i64 for storage in a Variable declared as i64.
fn coerce_to_i64(builder: &mut FunctionBuilder, val: cranelift_codegen::ir::Value) -> cranelift_codegen::ir::Value {
    coerce_to_i64_typed(builder, val, None)
}

/// Safely def_var with type coercion to i64.
fn def_var_coerced(builder: &mut FunctionBuilder, var: Variable, val: cranelift_codegen::ir::Value) {
    let coerced = coerce_to_i64(builder, val);
    builder.def_var(var, coerced);
}

/// Safely def_var with type-aware coercion to i64.
fn def_var_coerced_typed(
    builder: &mut FunctionBuilder,
    var: Variable,
    val: cranelift_codegen::ir::Value,
    type_hint: Option<TypeId>,
) {
    let coerced = coerce_to_i64_typed(builder, val, type_hint);
    builder.def_var(var, coerced);
}

/// Sync cross-block vreg values to their predeclared Variables.
fn sync_vregs_to_vars(
    builder: &mut FunctionBuilder,
    vreg_values: &HashMap<VReg, cranelift_codegen::ir::Value>,
    vreg_vars: &HashMap<VReg, Variable>,
    vreg_types: &HashMap<VReg, TypeId>,
    sorted_cross_block_vregs: &[VReg],
) {
    for vreg in sorted_cross_block_vregs {
        if let (Some(&val), Some(&var)) = (vreg_values.get(vreg), vreg_vars.get(vreg)) {
            def_var_coerced_typed(builder, var, val, vreg_types.get(vreg).copied());
        }
    }
}

/// Sync Variables -> vreg_values at a block entry: `use_var` for the block's
/// LIVE-IN vregs only, and forget every other cross-block value, which belongs
/// to the previously translated block (the terminator sync would otherwise
/// write it back). Re-reading every declared Variable at every block made
/// translation O(vars x blocks): each `use_var` on a not-yet-sealed block adds
/// a block parameter (`layout_with_style_flow`, 2,212 vars x 3,134 blocks, ~1 s).
/// VRegs are sorted to ensure deterministic block parameter order.
/// Bug: doc/08_tracking/bug/jit_block_entry_sync_all_vars_quadratic_compile_2026-11-23.md
fn sync_vars_to_vregs(
    builder: &mut FunctionBuilder,
    vreg_values: &mut HashMap<VReg, cranelift_codegen::ir::Value>,
    vreg_vars: &HashMap<VReg, Variable>,
    vreg_types: &HashMap<VReg, TypeId>,
    live_in: &HashSet<VReg>,
    block_visit_order: &mut super::BlockVisitOrder,
    entry_block: cranelift_codegen::ir::Block,
) {
    for vreg in vreg_vars.keys() {
        if !live_in.contains(vreg) {
            vreg_values.remove(vreg);
        }
    }
    let mut sorted: Vec<_> = live_in.iter().filter_map(|v| vreg_vars.get_key_value(v)).collect();
    sorted.sort_by_key(|(v, _)| v.0);
    for (&vreg, &var) in sorted {
        let val = builder.use_var(var);
        let val = block_visit_order.maybe_anchor_var(builder, var, val, entry_block);
        // A float vreg crosses blocks as the i64 bit pattern of its promoted
        // f64 (`coerce_to_i64_typed`). Hand consumers the native float, exactly
        // as they see it inside its defining block: a float->int `Cast`
        // otherwise converted the BITS as an integer (`ireduce` of f64 bits),
        // e.g. an inlined `half(-7.0) as i32` gave 0.
        // doc/08_tracking/bug/jit_cross_block_float_cast_reads_f64_bits_as_int_2026-10-05.md
        let decoded = match vreg_types.get(&vreg).copied() {
            Some(TypeId::F64) => builder.ins().bitcast(types::F64, MemFlags::new(), val),
            Some(TypeId::F32) => {
                let wide = builder.ins().bitcast(types::F64, MemFlags::new(), val);
                builder.ins().fdemote(types::F32, wide)
            }
            _ => val,
        };
        vreg_values.insert(vreg, decoded);
    }
}

/// A call whose callee is declared `-> f64`/`-> f32` returns the float as raw
/// IEEE-754 bits in an i64 register (the uniform user-function return ABI;
/// f32 as the bits of its promoted f64). `build_vreg_types` already types the
/// dest from the callee's declared return type, so decode it here, at the
/// producer, exactly as `sync_vars_to_vregs` decodes a cross-block float.
/// Consumers that pick float vs. int lowering from the Cranelift value type
/// otherwise operated on the bits: `floor(x).to_i32()` gave 0, `.to_i64()`
/// gave 0x4047800000000000, `f(x).abs()`/`.sqrt()` returned garbage and
/// `f(x).floor()`/`.max(..)` failed with "function not found: f64.floor".
/// doc/08_tracking/bug/native_call_result_f64_to_int_conversion_bits_2026-11-23.md
fn decode_float_call_result(
    builder: &mut FunctionBuilder,
    inst: &MirInst,
    vreg_values: &mut HashMap<VReg, cranelift_codegen::ir::Value>,
    vreg_types: &HashMap<VReg, TypeId>,
) {
    let dest = match inst {
        MirInst::Call { dest: Some(d), .. }
        | MirInst::InterpCall { dest: Some(d), .. }
        | MirInst::IndirectCall { dest: Some(d), .. }
        | MirInst::MethodCallStatic { dest: Some(d), .. }
        | MirInst::MethodCallVirtual { dest: Some(d), .. } => *d,
        _ => return,
    };
    let Some(&val) = vreg_values.get(&dest) else {
        return;
    };
    if builder.func.dfg.value_type(val) != types::I64 {
        return;
    }
    let decoded = match vreg_types.get(&dest).copied() {
        Some(TypeId::F64) => builder.ins().bitcast(types::F64, MemFlags::new(), val),
        Some(TypeId::F32) => {
            let wide = builder.ins().bitcast(types::F64, MemFlags::new(), val);
            builder.ins().fdemote(types::F32, wide)
        }
        _ => return,
    };
    vreg_values.insert(dest, decoded);
}

/// Cranelift cannot inline raw assembly. A naked body is therefore emitted as
/// a same-ABI call to its C sidecar, explicitly forwarding arguments and
/// returning the assembly body's result instead of falling through to ud2.
fn compile_naked_function_body<M: Module>(
    module: &mut M,
    cranelift_func: &mut cranelift_codegen::ir::Function,
    func: &MirFunction,
    func_ids: &mut super::super::func_id_table::FuncIdTable,
) -> InstrResult<()> {
    let mut asm_blocks = 0usize;
    let mut naked_asm = None;
    for block in &func.blocks {
        for inst in &block.instructions {
            match inst {
                MirInst::InlineAsm {
                    dialect,
                    instructions,
                    volatile,
                    constraints,
                    inputs,
                    outputs,
                } => {
                    let declared: Vec<&str> = constraints
                        .split(',')
                        .filter(|c| !c.is_empty() && *c != "~{memory}")
                        .collect();
                    if !declared.is_empty() || !inputs.is_empty() || !outputs.is_empty() {
                        return Err(format!(
                            "E-NAKED-CLOBBER: `{}` is @naked; its raw asm block must not carry clobbers(...) \
                             or bound operands (the whole register file belongs to the author), found `{}`",
                            func.name, constraints
                        ));
                    }
                    naked_asm = Some((instructions, *volatile, *dialect));
                    asm_blocks += 1;
                }
                other => {
                    return Err(format!(
                        "E-NAKED-BODY: `{}` is @naked; its body must be exactly one raw asm block, found {:?}",
                        func.name, other
                    ));
                }
            }
        }
        if !matches!(block.terminator, Terminator::Return(None) | Terminator::Unreachable) {
            return Err(format!(
                "E-NAKED-BODY: `{}` is @naked; control flow other than fall-through is not allowed, found {:?}",
                func.name, block.terminator
            ));
        }
    }
    if asm_blocks != 1 {
        return Err(format!(
            "E-NAKED-BODY: `{}` is @naked; its body must be exactly one raw asm block, found {asm_blocks}",
            func.name
        ));
    }

    let (instructions, volatile, dialect) = naked_asm.expect("one naked asm block");
    let symbol = crate::codegen::inline_asm::register_naked_inline_asm(instructions, volatile, dialect);
    let func_id = if let Some(func_id) = func_ids.get(&symbol).copied() {
        func_id
    } else {
        let sig = crate::codegen::shared::build_mir_signature(func, module.isa().default_call_conv());
        let func_id = module
            .declare_function(&symbol, cranelift_module::Linkage::Import, &sig)
            .map_err(|e| e.to_string())?;
        func_ids.insert(symbol, func_id);
        func_id
    };

    let mut func_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(cranelift_func, &mut func_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let func_ref = module.declare_func_in_func(func_id, builder.func);
    let args = builder.block_params(entry).to_vec();
    let call = builder.ins().call(func_ref, &args);
    let results = builder.inst_results(call).to_vec();
    builder.ins().return_(&results);
    builder.seal_block(entry);
    builder.finalize();
    Ok(())
}

/// Indices into `func.blocks` in reverse post-order from the entry block
/// (iterative: nested if/else chains are thousands of blocks deep); blocks
/// unreachable from the entry follow in storage order.
fn reverse_post_order(func: &MirFunction) -> Vec<usize> {
    let index_of: HashMap<BlockId, usize> = func.blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();
    let succs = |i: usize| -> Vec<usize> {
        let mut v: Vec<usize> = func.blocks[i]
            .terminator
            .successors()
            .into_iter()
            .filter_map(|s| index_of.get(&s).copied())
            .collect();
        v.reverse(); // popped from the back: visit in terminator order
        v
    };
    let mut seen = vec![false; func.blocks.len()];
    let mut post: Vec<usize> = Vec::with_capacity(func.blocks.len());
    if let Some(&entry) = index_of.get(&func.entry_block) {
        seen[entry] = true;
        let mut stack: Vec<(usize, Vec<usize>)> = vec![(entry, succs(entry))];
        while let Some((node, pending)) = stack.last_mut() {
            if let Some(next) = pending.pop() {
                if !seen[next] {
                    seen[next] = true;
                    let s = succs(next);
                    stack.push((next, s));
                }
            } else {
                post.push(*node);
                stack.pop();
            }
        }
    }
    post.reverse();
    post.extend((0..func.blocks.len()).filter(|i| !seen[*i]));
    post
}

/// Compile a complete MIR function body.
/// This is shared between AOT (cranelift.rs) and JIT (jit.rs) backends.
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn compile_function_body<M: Module>(
    module: &mut M,
    cranelift_func: &mut cranelift_codegen::ir::Function,
    func: &MirFunction,
    func_ids: &mut super::super::func_id_table::FuncIdTable,
    runtime_funcs: &HashMap<&'static str, cranelift_module::FuncId>,
    global_ids: &std::collections::BTreeMap<String, cranelift_module::DataId>,
    import_map: &std::sync::Arc<std::collections::HashMap<String, String>>,
    use_map: &std::collections::HashMap<String, String>,
    ambiguous_names: &std::sync::Arc<std::collections::HashSet<String>>,
    data_exports: &std::sync::Arc<std::collections::HashSet<String>>,
    vtable_data_ids: &std::collections::BTreeMap<String, cranelift_module::DataId>,
    vtable_type_ids: &std::collections::BTreeMap<crate::hir::TypeId, cranelift_module::DataId>,
    vtable_trait_redirects: &std::collections::BTreeMap<String, Vec<(cranelift_module::DataId, cranelift_module::DataId)>>,
    fn_arities: &std::sync::Arc<std::collections::HashMap<String, usize>>,
    function_return_types: &HashMap<String, TypeId>,
    enum_defs: &std::sync::Arc<std::collections::HashMap<String, Vec<(String, Option<Vec<simple_parser::Type>>)>>>,
    type_value_kinds: &HashMap<String, bool>,
    type_registry: &crate::hir::TypeRegistry,
    module_tests_struct_types: bool,
    tag_runtime_pool_join_result: bool,
    // True when the compilation target is freestanding/baremetal
    // (`Target::is_baremetal()`). Threaded into `InstrContext` so the inline
    // `.len()` fast path only applies freestanding heap tags on freestanding
    // targets -- those tag numbers collide with hosted `HeapObjectType`s.
    baremetal: bool,
    // True when the target's RuntimeArray uses the freestanding FAM layout
    // (`Target::uses_fam_array_abi()`). Threaded into `InstrContext` so the
    // inline array accessor fast paths emit `u32 len@8; items@16` instead of
    // the hosted `u64 len@8; data*@24` layout.
    fam_arrays: bool,
    // True when the in-process JIT backend owns the module
    // (`CodegenBackend::jit_runtime_errors`). Threaded into `InstrContext`.
    jit_runtime_errors: bool,
    // The function's live-in sets when the caller already has them (the
    // JIT computes them on a helper thread, off the translation path).
    live_ins: Option<HashMap<BlockId, HashSet<VReg>>>,
) -> InstrResult<()> {
    if func.attributes.iter().any(|attr| attr == "naked") {
        return compile_naked_function_body(module, cranelift_func, func, func_ids);
    }

    if let (Some(state_addr), Some(target_name)) = (
        super::super::jit_sandbox::sandbox_state_addr(func),
        super::super::jit_sandbox::sandbox_regfuel_entry_target(func),
    ) {
        let mut func_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(cranelift_func, &mut func_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let mut call_args: Vec<cranelift_codegen::ir::Value> = builder.block_params(entry).to_vec();
        let flags = cranelift_codegen::ir::MemFlags::trusted();
        let call_conv = module.isa().default_call_conv();
        let state = builder.ins().iconst(types::I64, state_addr);
        let sp = builder.ins().get_stack_pointer(types::I64);
        let mut enter_sig = cranelift_codegen::ir::Signature::new(call_conv);
        enter_sig.params.push(cranelift_codegen::ir::AbiParam::new(types::I64));
        enter_sig.params.push(cranelift_codegen::ir::AbiParam::new(types::I64));
        enter_sig.returns.push(cranelift_codegen::ir::AbiParam::new(types::I64));
        let enter_sig_ref = builder.import_signature(enter_sig);
        let enter_fn = builder.ins().iconst(
            types::I64,
            super::super::jit_sandbox::sandbox_regfuel_enter as *const () as usize as i64,
        );
        let enter_call = builder.ins().call_indirect(enter_sig_ref, enter_fn, &[state, sp]);
        let reg_fuel = builder.inst_results(enter_call)[0];
        call_args.push(reg_fuel);
        let target_id = *func_ids
            .get(target_name)
            .ok_or_else(|| format!("missing register-fuel body '{target_name}'"))?;
        let target_ref = module.declare_func_in_func(target_id, builder.func);
        let call = builder.ins().call(target_ref, &call_args);
        let res = builder.inst_results(call)[0];
        let out_reg_fuel = builder.inst_results(call)[1];
        let rem_fuel = builder.ins().load(types::I64, flags, state, 0);
        let synced_fuel = builder.ins().iadd(rem_fuel, out_reg_fuel);
        builder.ins().store(flags, synced_fuel, state, 0);
        builder.ins().return_(&[res]);
        builder.finalize();
        return Ok(());
    }

    let mut func_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(cranelift_func, &mut func_ctx);

    // Create variables for parameters and locals
    let mut variables = HashMap::new();
    let mut var_idx = 0u32;
    let implicit_param_slots = implicit_local_param_slots(func);
    let float_closure_creates = super::closures_structs::float_closure_creates(func);
    let literal_vregs = super::core::literal_int_vregs(func);
    let closure_release_plan = super::closures_structs::closure_release_plan(func);
    let mut closure_result_release: HashMap<crate::mir::VReg, cranelift_codegen::ir::Value> = HashMap::new();
    let mut pinned_float = super::pinned_float::FreshArguments::new(func, !func_ids.pinned_float_readers().is_empty());
    let mut pinned_text = super::pinned_text::FreshSlices::new(func, !func_ids.pinned_text_readers().is_empty());
    let mut reader_sources = HashMap::new();
    let mut closure_create_unscoped: HashMap<crate::mir::VReg, cranelift_codegen::ir::Value> = HashMap::new();

    for i in 0..implicit_param_slots {
        let var = Variable::from_u32(var_idx);
        builder.declare_var(var, types::I64);
        variables.insert(i, var);
        var_idx += 1;
    }

    for (i, param) in func.params.iter().enumerate() {
        let var = Variable::from_u32(var_idx);
        let ty = type_to_cranelift(param.ty);
        builder.declare_var(var, ty);
        variables.insert(implicit_param_slots + i, var);
        var_idx += 1;
    }

    for (i, local) in func.locals.iter().enumerate() {
        let var = Variable::from_u32(var_idx);
        let ty = type_to_cranelift(local.ty);
        builder.declare_var(var, ty);
        variables.insert(implicit_param_slots + func.params.len() + i, var);
        var_idx += 1;
    }

    // Track values and blocks
    let mut vreg_values: HashMap<VReg, cranelift_codegen::ir::Value> = HashMap::new();
    // Nil-flag provenance; see InstrContext::nil_tainted.
    let mut nil_tainted: HashMap<VReg, (BlockId, cranelift_codegen::ir::Value)> = HashMap::new();
    let mut nil_tainted_locals: HashMap<usize, (BlockId, cranelift_codegen::ir::Value)> = HashMap::new();
    let mut pool_worker_flag: Option<cranelift_codegen::ir::Value> = None;
    // Dynamically-created variables for local indices not in the pre-allocated `variables` map
    let mut extra_variables: HashMap<usize, cranelift_frontend::Variable> = HashMap::new();
    // Reverse map: VReg → local_index (populated by Load, used by push to store back)
    let mut vreg_from_local: HashMap<VReg, usize> = HashMap::new();
    // FR-DRIVER-0002a: per-VReg TypeId, populated once up front from MIR.
    // Consumers (FR-0002b widening + shift emission) read via InstrContext.vreg_types.
    let mut vreg_types: HashMap<VReg, TypeId> = build_vreg_types(func, function_return_types);

    // Declare Cranelift Variables for all VRegs to handle SSA across blocks.
    // This lets Cranelift automatically insert phi nodes (block params) where needed.
    // VRegs are sorted to ensure deterministic Variable ID assignment.
    let live_ins = live_ins.unwrap_or_else(|| func.compute_live_ins());
    let sorted_cross_block_vregs = sorted_cross_block_vregs(&live_ins);
    let mut vreg_vars: HashMap<VReg, Variable> = HashMap::new();
    for vreg in &sorted_cross_block_vregs {
        let var = Variable::from_u32(var_idx);
        builder.declare_var(var, types::I64); // default to i64; type is refined on def_var
        vreg_vars.insert(*vreg, var);
        var_idx += 1;
    }

    // Base Cranelift Variable index for dynamically-created locals (temp locals
    // emitted by MIR lowering that are not in func.locals). `extra_var_base +
    // local_index` is injective per local and clears every pre-declared Variable
    // (params, locals, cross-block vregs). See InstrContext::extra_var_base.
    let extra_var_base: u32 = var_idx + 1024;

    // Create blocks
    let mut blocks = HashMap::new();
    for mir_block in &func.blocks {
        let cl_block = builder.create_block();
        blocks.insert(mir_block.id, cl_block);
    }

    // Entry block gets parameters
    let entry_block = *blocks.get(&func.entry_block).unwrap();
    builder.append_block_params_for_function_params(entry_block);
    builder.switch_to_block(entry_block);

    // Initialize parameter variables.
    // Function signatures normally use uniform I64 params; exact-ABI runtime
    // helpers can use narrower params. Convert block params to variable types.
    for i in 0..implicit_param_slots {
        let val = builder.block_params(entry_block)[i];
        let var = variables[&i];
        builder.def_var(var, val);
    }

    for (i, param) in func.params.iter().enumerate() {
        let val = builder.block_params(entry_block)[implicit_param_slots + i];
        let var = variables[&(implicit_param_slots + i)];
        let expected_ty = type_to_cranelift(param.ty);
        let actual_ty = builder.func.dfg.value_type(val);
        let converted = if actual_ty == expected_ty {
            val
        } else if expected_ty == types::I64 {
            val
        } else if expected_ty.is_int() {
            builder.ins().ireduce(expected_ty, val)
        } else if expected_ty == types::F32 {
            // Callers marshal f32 args as the bit pattern of the PROMOTED f64
            // (ensure_i64 / adapt_args_to_signature: fpromote + bitcast.i64).
            // Mirror that here: reinterpret as f64, then narrow. The previous
            // ireduce+bitcast.f32 read the low 32 bits of the f64 pattern,
            // which decoded every f32 parameter as garbage (usually 0.0).
            let as_f64 = builder
                .ins()
                .bitcast(types::F64, cranelift_codegen::ir::MemFlags::new(), val);
            builder.ins().fdemote(types::F32, as_f64)
        } else if expected_ty == types::F64 {
            builder
                .ins()
                .bitcast(types::F64, cranelift_codegen::ir::MemFlags::new(), val)
        } else {
            val
        };
        builder.def_var(var, converted);
    }

    // Sandboxed module: charge one fuel tick and check the stack limit on
    // every function entry (codegen/jit_sandbox.rs).
    let sandbox_state = super::super::jit_sandbox::sandbox_state_addr(func);
    let sandbox_call_conv = module.isa().default_call_conv();
    // A function that cannot run other sandboxed code (or a synthesized
    // self-recursive register-fuel body) carries the fuel in a register.
    // The index sits in the unused gap below `extra_var_base`.
    let mut sandbox_fuel_var: Option<Variable> = None;
    let mut sandbox_regfuel_body = false;
    if let Some(state_addr) = sandbox_state {
        if super::super::jit_sandbox::is_sandbox_regfuel_body(func) {
            let extra_base = implicit_param_slots + func.params.len();
            let init_fuel = builder.block_params(entry_block)[extra_base];
            let fuel_var = Variable::from_u32(var_idx + 512);
            builder.declare_var(fuel_var, types::I64);
            builder.def_var(fuel_var, init_fuel);
            super::super::jit_sandbox::emit_regfuel_entry_tick(
                &mut builder,
                sandbox_call_conv,
                state_addr,
                fuel_var,
            );
            sandbox_fuel_var = Some(fuel_var);
            sandbox_regfuel_body = true;
        } else {
            let check_stack = super::super::jit_sandbox::func_needs_stack_check(func);
            super::super::jit_sandbox::emit_tick(&mut builder, sandbox_call_conv, state_addr, check_stack);
            if super::super::jit_sandbox::fuel_in_register(func) {
                let fuel_var = Variable::from_u32(var_idx + 512);
                builder.declare_var(fuel_var, types::I64);
                super::super::jit_sandbox::emit_load_fuel(&mut builder, state_addr, fuel_var);
                sandbox_fuel_var = Some(fuel_var);
            }
        }
    }
    let aot_safepoint_var = if !jit_runtime_errors && runtime_funcs.contains_key("rt_pool_safepoint") {
        let safepoint_var = Variable::from_u32(var_idx + 513);
        builder.declare_var(safepoint_var, types::I64);
        let init = builder.ins().iconst(types::I64, 1);
        builder.def_var(safepoint_var, init);
        Some(safepoint_var)
    } else {
        None
    };
    let mut sandbox_emitted_blocks: HashSet<BlockId> = HashSet::new();

    // If this is an outlined lambda, hydrate captured locals from the closure struct.
    if let Some(meta) = func.outlined_bodies.get(&func.entry_block) {
        if meta.is_lambda && !meta.lambda_capture_local_indices.is_empty() {
            let closure_param = builder.block_params(entry_block)[0];
            // Runtime-facing closure convention (2026-08-21): the ctx pointer is
            // now a TAGGED handle to a real `HeapObjectType::Closure`, not a raw
            // `rt_alloc` block, so captures are read through
            // `rt_closure_get_capture` rather than by open-coded pointer
            // arithmetic. That helper untags and type-checks the handle and
            // stores/returns the word verbatim, so the capture transport stays
            // bit-preserving — exactly the bits `rt_closure_set_capture` seated
            // in `compile_closure_create`.
            let get_capture_id = runtime_funcs["rt_closure_get_capture"];
            let get_capture = crate::codegen::closure_abi::ClosureOp::bind_get_capture(
                module,
                &mut builder,
                runtime_funcs,
                get_capture_id,
                func_ids.closure_fast_layout(),
            );
            for (idx, local_index) in meta.lambda_capture_local_indices.iter().enumerate() {
                let idx_val = builder.ins().iconst(types::I32, idx as i64);
                let val = if !fam_arrays && !baremetal && matches!(get_capture, crate::codegen::closure_abi::ClosureCall::Direct(_)) {
                    let hdr_block = builder.create_block();
                    let load_block = builder.create_block();
                    let slow_block = builder.create_block();
                    let done_block = builder.create_block();
                    builder.set_cold_block(slow_block);
                    builder.append_block_param(done_block, types::I64);

                    let tag = builder.ins().band_imm(closure_param, 7);
                    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
                    let ptr_bits = builder.ins().band_imm(closure_param, !7i64);
                    let non_null = builder.ins().icmp_imm(IntCC::UnsignedGreaterThanOrEqual, ptr_bits, 4096);
                    let ok_ptr = builder.ins().band(is_heap, non_null);
                    builder.ins().brif(ok_ptr, hdr_block, &[], slow_block, &[]);

                    builder.switch_to_block(hdr_block);
                    builder.seal_block(hdr_block);
                    let obj_type = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
                    let obj_type64 = builder.ins().uextend(types::I64, obj_type);
                    let is_closure = builder.ins().icmp_imm(IntCC::Equal, obj_type64, 6);
                    let cap_cnt = builder.ins().load(types::I32, MemFlags::new(), ptr_bits, 16);
                    let cap_cnt64 = builder.ins().uextend(types::I64, cap_cnt);
                    let in_bounds = builder.ins().icmp_imm(IntCC::UnsignedGreaterThan, cap_cnt64, idx as i64);
                    let ok_hdr = builder.ins().band(is_closure, in_bounds);
                    builder.ins().brif(ok_hdr, load_block, &[], slow_block, &[]);

                    builder.switch_to_block(load_block);
                    builder.seal_block(load_block);
                    let cap_val = builder
                        .ins()
                        .load(types::I64, MemFlags::new(), ptr_bits, 24 + (idx as i32) * 8);
                    builder.ins().jump(done_block, &[cap_val]);

                    builder.switch_to_block(slow_block);
                    builder.seal_block(slow_block);
                    let slow_val = get_capture.emit(&mut builder, &[closure_param, idx_val]);
                    builder.ins().jump(done_block, &[slow_val]);

                    builder.switch_to_block(done_block);
                    builder.seal_block(done_block);
                    builder.block_params(done_block)[0]
                } else {
                    get_capture.emit(&mut builder, &[closure_param, idx_val])
                };
                let var = if let Some(&var) = variables.get(local_index) {
                    var
                } else if let Some(&var) = extra_variables.get(local_index) {
                    var
                } else {
                    let var = Variable::from_u32(extra_var_base + *local_index as u32);
                    builder.declare_var(var, types::I64);
                    extra_variables.insert(*local_index, var);
                    var
                };
                def_var_coerced(&mut builder, var, val);
            }
        } else if !meta.live_ins.is_empty() {
            let ctx_param = if func.generator_states.is_some() {
                let gen_param = builder.block_params(entry_block)[0];
                let get_ctx_id = runtime_funcs["rt_generator_get_ctx"];
                let get_ctx_ref = module.declare_func_in_func(get_ctx_id, builder.func);
                let call = adapted_call(&mut builder, get_ctx_ref, &[gen_param]);
                builder.inst_results(call)[0]
            } else {
                builder.block_params(entry_block)[implicit_param_slots + func.params.len().saturating_sub(1)]
            };
            let get_id = runtime_funcs["rt_array_get"];
            let get_ref = module.declare_func_in_func(get_id, builder.func);
            for (idx, reg) in meta.live_ins.iter().enumerate() {
                let idx_val = builder.ins().iconst(types::I64, idx as i64);
                let call = adapted_call(&mut builder, get_ref, &[ctx_param, idx_val]);
                let val = builder.inst_results(call)[0];
                vreg_values.insert(*reg, val);
                if let Some(&var) = vreg_vars.get(reg) {
                    def_var_coerced(&mut builder, var, val);
                }
            }
        }
    }

    let generator_states = func.generator_states.clone();
    let generator_state_len = generator_states.as_ref().map(|s| s.len()).unwrap_or(0);
    let generator_done_state = generator_state_len + 1;
    let generator_state_map = generator_states.as_ref().map(|states| {
        let mut map = HashMap::new();
        for s in states {
            map.insert(s.yield_block, s.clone());
        }
        map
    });
    let generator_resume_map = generator_states.as_ref().map(|states| {
        let mut map = HashMap::new();
        for s in states {
            map.insert(s.resume_block, s.clone());
        }
        map
    });

    // Async state machine dispatcher (similar to generator but for futures)
    let async_states = func.async_states.clone();
    let async_state_len = async_states.as_ref().map(|s| s.len()).unwrap_or(0);
    let async_done_state = async_state_len + 1;
    let async_state_map = async_states.as_ref().map(|states| {
        let mut map = HashMap::new();
        for s in states {
            map.insert(s.await_block, s.clone());
        }
        map
    });
    let async_resume_map = async_states.as_ref().map(|states| {
        let mut map = HashMap::new();
        for s in states {
            map.insert(s.resume_block, s.clone());
        }
        map
    });

    let mut skip_entry_terminator = false;
    if let Some(states) = &generator_states {
        let generator_param = builder.block_params(entry_block)[0];
        let get_state_id = runtime_funcs["rt_generator_get_state"];
        let get_state_ref = module.declare_func_in_func(get_state_id, builder.func);
        let call = adapted_call(&mut builder, get_state_ref, &[generator_param]);
        let state_val = builder.inst_results(call)[0];

        let mut dispatch_blocks = Vec::new();
        if let Some(entry_target) = func.block(func.entry_block).and_then(|b| match b.terminator {
            Terminator::Jump(t) => Some(t),
            _ => None,
        }) {
            let target_block = *blocks.get(&entry_target).unwrap();
            let mut targets = Vec::new();
            targets.push(target_block);
            for st in states {
                targets.push(*blocks.get(&st.resume_block).unwrap());
            }
            let default_block = func
                .generator_complete
                .and_then(|b| blocks.get(&b).copied())
                .unwrap_or(target_block);
            targets.push(default_block); // done state

            let mut current_block = entry_block;
            let mut is_first = true;
            for (idx, tgt) in targets.iter().enumerate() {
                if !is_first {
                    builder.switch_to_block(current_block);
                } else {
                    is_first = false;
                }
                let is_last = idx == targets.len() - 1;
                let next_block = if is_last {
                    default_block
                } else {
                    let nb = builder.create_block();
                    dispatch_blocks.push(nb);
                    nb
                };
                let cmp = builder.ins().icmp_imm(IntCC::Equal, state_val, idx as i64);
                builder.ins().brif(cmp, *tgt, &[], next_block, &[]);
                if !is_last {
                    current_block = next_block;
                }
            }
            builder.switch_to_block(default_block);
            skip_entry_terminator = true;

            for b in dispatch_blocks {
                builder.seal_block(b);
            }
        }
    }

    // Async state machine dispatcher (for async functions with multiple await points)
    if let Some(states) = &async_states {
        if !skip_entry_terminator {
            let async_param = builder.block_params(entry_block)[0];
            let get_state_id = runtime_funcs
                .get("rt_async_get_state")
                .or_else(|| runtime_funcs.get("rt_future_get_state"))
                .copied();

            if let Some(get_state_id) = get_state_id {
                let get_state_ref = module.declare_func_in_func(get_state_id, builder.func);
                let call = adapted_call(&mut builder, get_state_ref, &[async_param]);
                let state_val = builder.inst_results(call)[0];

                let mut dispatch_blocks = Vec::new();
                if let Some(entry_target) = func.block(func.entry_block).and_then(|b| match b.terminator {
                    Terminator::Jump(t) => Some(t),
                    _ => None,
                }) {
                    let target_block = *blocks.get(&entry_target).unwrap();
                    let mut targets = Vec::new();
                    targets.push(target_block); // State 0: initial entry
                    for st in states {
                        targets.push(*blocks.get(&st.resume_block).unwrap());
                    }
                    let default_block = func
                        .async_complete
                        .and_then(|b| blocks.get(&b).copied())
                        .unwrap_or(target_block);
                    targets.push(default_block); // Done state

                    let mut current_block = entry_block;
                    let mut is_first = true;
                    for (idx, tgt) in targets.iter().enumerate() {
                        if !is_first {
                            builder.switch_to_block(current_block);
                        } else {
                            is_first = false;
                        }
                        let is_last = idx == targets.len() - 1;
                        let next_block = if is_last {
                            default_block
                        } else {
                            let nb = builder.create_block();
                            dispatch_blocks.push(nb);
                            nb
                        };
                        let cmp = builder.ins().icmp_imm(IntCC::Equal, state_val, idx as i64);
                        builder.ins().brif(cmp, *tgt, &[], next_block, &[]);
                        if !is_last {
                            current_block = next_block;
                        }
                    }
                    builder.switch_to_block(default_block);
                    skip_entry_terminator = true;

                    for b in dispatch_blocks {
                        builder.seal_block(b);
                    }
                }
            }
        }
    }

    // Compile each block
    //
    // Pre-populate `local_addr_map` from EVERY `LocalAddr` in the function up
    // front, so Store/Load address resolution is independent of the order in
    // which `func.blocks` are compiled. Blocks are compiled in storage order,
    // which after inlining is NOT guaranteed to be dominator order: inlining a
    // Simple-fn branch inside an if-EXPRESSION can split/renumber the condition
    // block so the merge-slot `LocalAddr` lands in a high-id block stored AFTER
    // the low-id then/else/merge blocks that consume it. With lazy (first-touch)
    // population the merge Store/Load in those earlier blocks missed the
    // vreg->local mapping, fell through to the raw-value path, and silently
    // mis-resolved — corrupting an extern-`[u8]` handle carried through the
    // merge (abi_probe P9; if-STATEMENT P10 was clean because it reuses a
    // pre-declared local). `LocalAddr` is a pure, SSA-unique
    // `dest -> local_index` fact, so pre-scanning is order-safe for every
    // backend/target and changes no other lowering.
    let mut local_addr_map: HashMap<VReg, usize> = HashMap::new();
    for mir_block in &func.blocks {
        for inst in &mir_block.instructions {
            if let MirInst::LocalAddr { dest, local_index } = inst {
                local_addr_map.insert(*dest, *local_index);
            }
        }
    }

    // Translate blocks in reverse post-order from the entry (unreachable blocks
    // after, in storage order) and seal each block as soon as every predecessor
    // has been emitted. Storage order is not flow order (a value-position
    // `match` stores merge blocks before the nested else-chain), and sealing
    // everything at the end makes cranelift's SSA builder resolve each
    // cross-block use through the whole chain: quadratic, minutes for a
    // 1100+ arm `match`. Generator/async state machines keep storage order and
    // the final seal-all, since their dispatch blocks add extra edges.
    let early_seal = generator_states.is_none() && async_states.is_none();
    let translation_order: Vec<usize> = if early_seal {
        reverse_post_order(func)
    } else {
        (0..func.blocks.len()).collect()
    };
    let mut pending_preds: HashMap<BlockId, usize> = HashMap::new();
    if early_seal {
        for b in &func.blocks {
            for s in b.terminator.successors() {
                *pending_preds.entry(s).or_insert(0) += 1;
            }
        }
    }
    let mut sealed_early: HashSet<BlockId> = HashSet::new();
    let mut block_visit_order = super::BlockVisitOrder::default();
    if func.blocks.len() > super::BlockVisitOrder::MAX_DOM_DISTANCE as usize {
        block_visit_order.record(entry_block);
    }

    for &block_index in &translation_order {
        let mir_block = &func.blocks[block_index];
        if generator_states.is_some() && mir_block.id == func.entry_block {
            continue;
        }
        if async_states.is_some() && mir_block.id == func.entry_block {
            continue;
        }
        let cl_block = *blocks.get(&mir_block.id).unwrap();
        if func.blocks.len() > super::BlockVisitOrder::MAX_DOM_DISTANCE as usize
            || builder.func.dfg.num_blocks() > super::BlockVisitOrder::MAX_DOM_DISTANCE as usize
        {
            block_visit_order.record(cl_block);
        }

        if mir_block.id != func.entry_block {
            builder.switch_to_block(cl_block);
            // At block entry, populate vreg_values from Variables (SSA phi resolution)
            sync_vars_to_vregs(
                &mut builder,
                &mut vreg_values,
                &vreg_vars,
                &vreg_types,
                &live_ins[&mir_block.id],
                &mut block_visit_order,
                entry_block,
            );
        }

        if let Some(resume_map) = generator_resume_map.as_ref() {
            if let Some(state) = resume_map.get(&mir_block.id) {
                let gen_param = builder.block_params(entry_block)[0];
                let load_id = runtime_funcs["rt_generator_load_slot"];
                let load_ref = module.declare_func_in_func(load_id, builder.func);
                for (idx, reg) in state.live_after_yield.iter().enumerate() {
                    let idx_val = builder.ins().iconst(types::I64, idx as i64);
                    let call = adapted_call(&mut builder, load_ref, &[gen_param, idx_val]);
                    let val = builder.inst_results(call)[0];
                    vreg_values.insert(*reg, val);
                    if let Some(&var) = vreg_vars.get(reg) {
                        builder.def_var(var, val);
                    }
                }
            }
        }

        // Async resume block: restore live variables from future context
        if let Some(resume_map) = async_resume_map.as_ref() {
            if let Some(state) = resume_map.get(&mir_block.id) {
                let async_param = builder.block_params(entry_block)[0];
                let get_ctx_id = runtime_funcs
                    .get("rt_async_get_ctx")
                    .or_else(|| runtime_funcs.get("rt_future_get_ctx"))
                    .copied();
                if let Some(get_ctx_id) = get_ctx_id {
                    let get_ctx_ref = module.declare_func_in_func(get_ctx_id, builder.func);
                    let call = adapted_call(&mut builder, get_ctx_ref, &[async_param]);
                    let ctx_val = builder.inst_results(call)[0];

                    let get_id = runtime_funcs["rt_array_get"];
                    let get_ref = module.declare_func_in_func(get_id, builder.func);
                    for (idx, reg) in state.live_after_await.iter().enumerate() {
                        let idx_val = builder.ins().iconst(types::I64, idx as i64);
                        let call = adapted_call(&mut builder, get_ref, &[ctx_val, idx_val]);
                        let val = builder.inst_results(call)[0];
                        vreg_values.insert(*reg, val);
                        if let Some(&var) = vreg_vars.get(reg) {
                            builder.def_var(var, val);
                        }
                    }
                }
            }
        }

        // Compile instructions; if we hit a Yield, it already emits a return, so skip the terminator.
        let mut returned_via_yield = false;
        for (inst_idx, inst) in mir_block.instructions.iter().enumerate() {
            if let MirInst::Yield { value } = inst {
                let mut instr_ctx = InstrContext {
                    module,
                    func_ids,
                    runtime_funcs,
                    global_ids,
                    vreg_values: &mut vreg_values,
                    local_addr_map: &mut local_addr_map,
                    variables: &variables,
                    extra_variables: &mut extra_variables,
                    extra_var_base,
                    implicit_param_slots,
                    float_closure_creates: &float_closure_creates,
                    literal_vregs: &literal_vregs,
                    closure_release_plan: &closure_release_plan,
                    closure_result_release: &mut closure_result_release,
                    pinned_text: &mut pinned_text,
                    pinned_float: &mut pinned_float,
                    closure_create_unscoped: &mut closure_create_unscoped,
                    reader_sources: &mut reader_sources,
                    vreg_from_local: &mut vreg_from_local,
                    func,
                    entry_block,
                    blocks: &blocks,
                    mir_block_id: mir_block.id,
                    generator_state_map: &generator_state_map,
                    async_state_map: &async_state_map,
                    import_map,
                    use_map,
                    data_exports,
                    vtable_data_ids,
                    sandbox_fuel_var,
                    sandbox_regfuel_body,
                    vtable_type_ids,
                    vtable_trait_redirects,
                    type_value_kinds,
                    type_registry,
                    module_tests_struct_types,
                    vreg_types: &mut vreg_types,
                    nil_tainted: &mut nil_tainted,
                    nil_tainted_locals: &mut nil_tainted_locals,
                    pool_worker_flag: &mut pool_worker_flag,
                    aot_safepoint_var,
                    fn_arities,
                    ambiguous_names,
                    enum_defs,
                    tag_runtime_pool_join_result,
                    baremetal,
                    fam_arrays,
                    jit_runtime_errors,
                    block_visit_order: &mut block_visit_order,
                };
                compile_yield(&mut instr_ctx, &mut builder, *value)?;
                // Sync vreg_values → Variables after yield
                sync_vregs_to_vars(
                    &mut builder,
                    &vreg_values,
                    &vreg_vars,
                    &vreg_types,
                    &sorted_cross_block_vregs,
                );
                returned_via_yield = true;
                break;
            } else {
                let mut instr_ctx = InstrContext {
                    module,
                    func_ids,
                    runtime_funcs,
                    global_ids,
                    vreg_values: &mut vreg_values,
                    local_addr_map: &mut local_addr_map,
                    variables: &variables,
                    extra_variables: &mut extra_variables,
                    extra_var_base,
                    implicit_param_slots,
                    float_closure_creates: &float_closure_creates,
                    literal_vregs: &literal_vregs,
                    closure_release_plan: &closure_release_plan,
                    closure_result_release: &mut closure_result_release,
                    pinned_text: &mut pinned_text,
                    pinned_float: &mut pinned_float,
                    closure_create_unscoped: &mut closure_create_unscoped,
                    reader_sources: &mut reader_sources,
                    vreg_from_local: &mut vreg_from_local,
                    func,
                    entry_block,
                    blocks: &blocks,
                    mir_block_id: mir_block.id,
                    generator_state_map: &generator_state_map,
                    async_state_map: &async_state_map,
                    import_map,
                    use_map,
                    data_exports,
                    vtable_data_ids,
                    sandbox_fuel_var,
                    sandbox_regfuel_body,
                    vtable_type_ids,
                    vtable_trait_redirects,
                    type_value_kinds,
                    type_registry,
                    module_tests_struct_types,
                    vreg_types: &mut vreg_types,
                    nil_tainted: &mut nil_tainted,
                    nil_tainted_locals: &mut nil_tainted_locals,
                    pool_worker_flag: &mut pool_worker_flag,
                    aot_safepoint_var,
                    fn_arities,
                    ambiguous_names,
                    enum_defs,
                    tag_runtime_pool_join_result,
                    baremetal,
                    fam_arrays,
                    jit_runtime_errors,
                    block_visit_order: &mut block_visit_order,
                };
                compile_instruction(&mut instr_ctx, &mut builder, inst)?;
                decode_float_call_result(&mut builder, inst, &mut vreg_values, &vreg_types);
                // Ensure all vreg values are i64 (extend smaller int types)
                // and sync to Variables for cross-block SSA.
                //
                // FR-DRIVER-0002b: pick `sextend` for signed narrow ints so a
                // later `>>` on the widened value still sees the sign bit.
                // Unsigned and unknown keep the legacy `uextend` default —
                // that matches Rust-SFFI contracts for `u32 = 0xFFFFFFFF`.
                if let Some(dest) = inst.dest() {
                    if let Some(&val) = vreg_values.get(&dest) {
                        let ty = builder.func.dfg.value_type(val);
                        if ty.is_int() && ty.bits() < 64 {
                            let signed = vreg_types.get(&dest).copied().is_some_and(type_id_is_signed_integer);
                            let extended = if signed {
                                builder.ins().sextend(types::I64, val)
                            } else {
                                builder.ins().uextend(types::I64, val)
                            };
                            vreg_values.insert(dest, extended);
                            if let Some(&var) = vreg_vars.get(&dest) {
                                builder.def_var(var, extended);
                            }
                        } else if let Some(&var) = vreg_vars.get(&dest) {
                            def_var_coerced(&mut builder, var, val);
                        }
                    }
                }
            }
        }

        // Compile terminator
        if returned_via_yield {
            continue;
        }
        // Todo 1124: closures this block created and only called are dead
        // now (`closures_structs::dead_closures_by_block`). Only one whose
        // creation was unscoped is released: a scope end may already have
        // freed a scoped one and its address been reused.
        if let Some(dead) = closure_release_plan.dead_closures_at_end.get(&mir_block.id) {
            if let Some(&release_id) = runtime_funcs.get("rt_closure_release_fresh") {
                for v in dead {
                    let (Some(&closure), Some(&unscoped)) = (vreg_values.get(v), closure_create_unscoped.get(v)) else {
                        continue;
                    };
                    let release = builder.create_block();
                    let cont = builder.create_block();
                    builder.ins().brif(unscoped, release, &[], cont, &[]);
                    builder.switch_to_block(release);
                    builder.seal_block(release);
                    let release_ref = module.declare_func_in_func(release_id, builder.func);
                    let call = builder.ins().call(release_ref, &[closure]);
                    if let (Some(&cleanup), Some(&free_id)) = (reader_sources.get(v), runtime_funcs.get("rt_array_free")) {
                        let released = builder.inst_results(call)[0];
                        let released = builder.ins().icmp_imm(IntCC::NotEqual, released, 0);
                        if cleanup.free_source {
                            let may_free = builder.ins().band(released, cleanup.accepted);
                            let free = builder.create_block();
                            let after_src = builder.create_block();
                            builder.ins().brif(may_free, free, &[], after_src, &[]);
                            builder.switch_to_block(free);
                            builder.seal_block(free);
                            let free_ref = module.declare_func_in_func(free_id, builder.func);
                            builder.ins().call(free_ref, &[cleanup.source]);
                            builder.ins().jump(after_src, &[]);
                            builder.switch_to_block(after_src);
                            builder.seal_block(after_src);
                        }
                        if let Some(copy_val) = cleanup.fallback_copy {
                            let has_copy = builder.ins().icmp_imm(IntCC::NotEqual, copy_val, 0);
                            let may_free_copy = builder.ins().band(released, has_copy);
                            let free_copy = builder.create_block();
                            let after_copy = builder.create_block();
                            builder.ins().brif(may_free_copy, free_copy, &[], after_copy, &[]);
                            builder.switch_to_block(free_copy);
                            builder.seal_block(free_copy);
                            let free_ref = module.declare_func_in_func(free_id, builder.func);
                            builder.ins().call(free_ref, &[copy_val]);
                            builder.ins().jump(after_copy, &[]);
                            builder.switch_to_block(after_copy);
                            builder.seal_block(after_copy);
                        }
                    }
                    builder.ins().jump(cont, &[]);
                    builder.switch_to_block(cont);
                    builder.seal_block(cont);
                }
            }
        }
        if skip_entry_terminator && mir_block.id == func.entry_block {
            continue;
        }
        // Sync all vreg_values to Variables before terminators (for cross-block SSA)
        sync_vregs_to_vars(
            &mut builder,
            &vreg_values,
            &vreg_vars,
            &vreg_types,
            &sorted_cross_block_vregs,
        );
        // Sandboxed module: every CFG cycle contains an edge to a block that
        // was already translated, so a tick before each such edge bounds
        // every loop.
        if let Some(state_addr) = sandbox_state {
            sandbox_emitted_blocks.insert(mir_block.id);
            if mir_block
                .terminator
                .successors()
                .iter()
                .any(|succ| sandbox_emitted_blocks.contains(succ))
            {
                match sandbox_fuel_var {
                    Some(fuel_var) if sandbox_regfuel_body => {
                        super::super::jit_sandbox::emit_regfuel_entry_tick(
                            &mut builder,
                            sandbox_call_conv,
                            state_addr,
                            fuel_var,
                        )
                    }
                    Some(fuel_var) => super::super::jit_sandbox::emit_tick_in_register(
                        &mut builder,
                        sandbox_call_conv,
                        state_addr,
                        fuel_var,
                    ),
                    None => {
                        super::super::jit_sandbox::emit_tick(&mut builder, sandbox_call_conv, state_addr, false)
                    }
                }
            }
        }
        match &mir_block.terminator {
            Terminator::Return(val) => {
                macro_rules! emit_sandbox_return {
                    ($ret_val:expr) => {{
                        let rv = $ret_val;
                        if sandbox_regfuel_body {
                            let cur_fuel = builder.use_var(sandbox_fuel_var.expect("regfuel body has fuel_var"));
                            builder.ins().return_(&[rv, cur_fuel]);
                        } else {
                            if let (Some(sa), Some(fv)) = (sandbox_state, sandbox_fuel_var) {
                                super::super::jit_sandbox::emit_store_fuel(&mut builder, sa, fv);
                            }
                            builder.ins().return_(&[rv]);
                        }
                    }};
                }
                let mut mark_done = false;
                let mut next_state_val = generator_done_state as i64;
                if let Some(map) = generator_state_map.as_ref() {
                    if let Some(state) = map.get(&mir_block.id) {
                        next_state_val = (state.state_id + 1) as i64;
                    } else {
                        mark_done = true;
                    }
                }
                if generator_states.is_some() {
                    let gen_param = builder.block_params(entry_block)[0];
                    let set_state_id = runtime_funcs["rt_generator_set_state"];
                    let set_state_ref = module.declare_func_in_func(set_state_id, builder.func);
                    let next_state = builder.ins().iconst(types::I64, next_state_val);
                    let _ = adapted_call(&mut builder, set_state_ref, &[gen_param, next_state]);
                    if mark_done || next_state_val == generator_done_state as i64 {
                        let mark_id = runtime_funcs["rt_generator_mark_done"];
                        let mark_ref = module.declare_func_in_func(mark_id, builder.func);
                        let _ = adapted_call(&mut builder, mark_ref, &[gen_param]);
                    }
                }
                if let Some(v) = val {
                    // If function returns void, discard the return value
                    // (this can happen when return with value is used in a void function)
                    if func.return_type == TypeId::VOID {
                        if func.name == "main" {
                            let zero = builder.ins().iconst(types::I32, 0);
                            builder.ins().return_(&[zero]);
                        } else {
                            let ret_val = if let Some(&rv) = vreg_values.get(v) {
                                rv
                            } else {
                                // Missing return vreg indicates a MIR SSA/codegen bug;
                                // fail fast under SIMPLE_STRICT_VREG (default: legacy 0).
                                if std::env::var("SIMPLE_STRICT_VREG").is_ok() {
                                    eprintln!(
                                        "[strict-vreg] Return: missing value for {:?} in function {}",
                                        v, func.name
                                    );
                                    panic!(
                                        "codegen: missing VReg value for {:?} in Return of function {}",
                                        v, func.name
                                    );
                                }
                                builder.ins().iconst(types::I64, 0)
                            };
                            emit_sandbox_return!(ret_val);
                        }
                    } else {
                        // Use signature return type (main returns I32 for C ABI,
                        // all others use I64 to match uniform signature convention)
                        let ret_ty = if crate::codegen::shared::returns_c_int_exit_code(&func.name) {
                            types::I32
                        } else {
                            crate::codegen::runtime_sffi::RUNTIME_FUNCS
                                .iter()
                                .find(|spec| spec.name == func.name)
                                .and_then(|spec| spec.returns.first().copied())
                                .unwrap_or(types::I64)
                        };
                        // Handle missing VReg (can happen in complex control flow)
                        let mut ret_val = if let Some(&rv) = vreg_values.get(v) {
                            // Coerce value type to match function return type
                            let val_type = builder.func.dfg.value_type(rv);
                            if val_type == ret_ty {
                                rv
                            } else if val_type.is_int() && ret_ty.is_int() {
                                if val_type.bits() > ret_ty.bits() {
                                    builder.ins().ireduce(ret_ty, rv)
                                } else if val_type.bits() < ret_ty.bits() {
                                    let is_signed = matches!(
                                        func.return_type,
                                        TypeId::I8 | TypeId::I16 | TypeId::I32
                                    ) || (matches!(func.return_type, TypeId::I64)
                                        && matches!(
                                            vreg_types.get(v).copied(),
                                            Some(TypeId::I8 | TypeId::I16 | TypeId::I32)
                                        ));
                                    if is_signed {
                                        builder.ins().sextend(ret_ty, rv)
                                    } else {
                                        builder.ins().uextend(ret_ty, rv)
                                    }
                                } else {
                                    rv
                                }
                            } else if val_type.is_int() && ret_ty.is_float() {
                                // Int to float conversion for return value
                                let signed = match vreg_types.get(v).copied() {
                                    Some(TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64) => Some(true),
                                    Some(TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64) => Some(false),
                                    _ => None,
                                };
                                super::core::int_to_float(&mut builder, rv, ret_ty, signed)
                            } else if val_type.is_float() && ret_ty == types::I64 {
                                // Uniform tagged-i64 ABI slot: preserve the float's
                                // BITS (promote f32 first), matching how callers
                                // unpack float results (bitcast.f64, see
                                // compile_store / compile_cast). The previous
                                // fcvt_to_sint value-converted the float, so every
                                // float-returning fn came back as a truncated int.
                                let as_f64 = if val_type == types::F32 {
                                    builder.ins().fpromote(types::F64, rv)
                                } else {
                                    rv
                                };
                                builder
                                    .ins()
                                    .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), as_f64)
                            } else if val_type.is_float() && ret_ty.is_int() {
                                // Narrow int return slots (runtime-spec fns): real
                                // value conversion, saturating like an explicit cast.
                                super::helpers::float_to_int_saturating(&mut builder, rv, ret_ty, true)
                            } else if val_type.is_float() && ret_ty.is_float() {
                                // Float width conversion
                                if val_type.bits() < ret_ty.bits() {
                                    builder.ins().fpromote(ret_ty, rv)
                                } else {
                                    builder.ins().fdemote(ret_ty, rv)
                                }
                            } else {
                                rv
                            }
                        } else {
                            // Missing return vreg indicates a MIR SSA/codegen bug
                            // (silent constant-0 returns hid real miscompiles during
                            // bootstrap); fail fast under SIMPLE_STRICT_VREG.
                            if std::env::var("SIMPLE_STRICT_VREG").is_ok() {
                                eprintln!(
                                    "[strict-vreg] Return: missing value for {:?} in function {}",
                                    v, func.name
                                );
                                panic!(
                                    "codegen: missing VReg value for {:?} in Return of function {}",
                                    v, func.name
                                );
                            }
                            // Return a default value of the correct type
                            match ret_ty {
                                types::F32 => builder.ins().f32const(0.0),
                                types::F64 => builder.ins().f64const(0.0),
                                types::I8 => builder.ins().iconst(types::I8, 0),
                                types::I16 => builder.ins().iconst(types::I16, 0),
                                types::I32 => builder.ins().iconst(types::I32, 0),
                                _ => builder.ins().iconst(types::I64, 0),
                            }
                        };
                        if generator_states.is_some() {
                            let wrap_id = runtime_funcs["rt_value_int"];
                            let wrap_ref = module.declare_func_in_func(wrap_id, builder.func);
                            let wrap_call = adapted_call(&mut builder, wrap_ref, &[ret_val]);
                            ret_val = builder.inst_results(wrap_call)[0];
                        }
                        if ret_ty == types::I32 && func.name == "main" {
                            builder.ins().return_(&[ret_val]);
                        } else {
                            emit_sandbox_return!(ret_val);
                        }
                    }
                } else if generator_states.is_some() {
                    let nil_id = runtime_funcs["rt_value_nil"];
                    let nil_ref = module.declare_func_in_func(nil_id, builder.func);
                    let call = adapted_call(&mut builder, nil_ref, &[]);
                    let nil_val = builder.inst_results(call)[0];
                    emit_sandbox_return!(nil_val);
                } else if func.return_type == TypeId::VOID {
                    if func.name == "main" {
                        let zero = builder.ins().iconst(types::I32, 0);
                        builder.ins().return_(&[zero]);
                    } else {
                        let nil_val = builder.ins().iconst(types::I64, 0);
                        emit_sandbox_return!(nil_val);
                    }
                } else if func.return_type == TypeId::ANY {
                    // A function with no declared return type whose body ends
                    // in a value-producing expression is inferred `ANY`
                    // (module_lowering/function.rs `body_produces_value`), and
                    // a bare `return` inside it is ordinary Simple: leave with
                    // nil. It must not fall into the fail-fast trap below —
                    // that `ud2` is what SIGILL'd every stage-2 candidate on
                    // its first token (`current_core_lexer_save`: `if not
                    // flag[0]: return` followed by a `-> bool` tail call).
                    // Tagged nil is the constant 3 (TAG_SPECIAL=0b011 |
                    // SPECIAL_NIL=0), as in helpers.rs/pattern.rs; the AOT
                    // ObjectModule backend does not register "rt_value_nil"
                    // in `runtime_funcs`, so no runtime call here.
                    let nil_val = builder.ins().iconst(types::I64, 3);
                    emit_sandbox_return!(nil_val);
                } else {
                    if let (Some(sa), Some(fv)) = (sandbox_state, sandbox_fuel_var) {
                        super::super::jit_sandbox::emit_store_fuel(&mut builder, sa, fv);
                    }
                    super::super::jit_sandbox::emit_raise_before_trap(&mut builder, func, sandbox_call_conv);
                    builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(1));
                }
            }

            Terminator::Jump(target) => {
                let target_block = *blocks.get(target).unwrap();
                builder.ins().jump(target_block, &[]);
            }

            Terminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let cond_val = vreg_values.get(cond).copied().unwrap_or_else(|| {
                    // Use Variable if available, otherwise default to 0
                    if let Some(&var) = vreg_vars.get(cond) {
                        builder.use_var(var)
                    } else {
                        builder.ins().iconst(types::I64, 0)
                    }
                });
                // brif expects i8 (boolean), coerce if needed
                let cond_ty = builder.func.dfg.value_type(cond_val);
                let cond_val = if cond_ty != types::I8 && cond_ty.is_int() {
                    builder.ins().icmp_imm(IntCC::NotEqual, cond_val, 0)
                } else {
                    cond_val
                };
                let then_bl = *blocks.get(then_block).unwrap();
                let else_bl = *blocks.get(else_block).unwrap();
                builder.ins().brif(cond_val, then_bl, &[], else_bl, &[]);
            }

            Terminator::Switch {
                discriminant,
                cases,
                default,
            } => {
                // B5: lower MIR Switch to Cranelift's Switch builder, which
                // emits br_table for dense integer dispatches.
                let disc_val = vreg_values.get(discriminant).copied().unwrap_or_else(|| {
                    if let Some(&var) = vreg_vars.get(discriminant) {
                        builder.use_var(var)
                    } else {
                        builder.ins().iconst(types::I64, 0)
                    }
                });
                let default_bl = *blocks.get(default).unwrap();
                let mut switch = cranelift_frontend::Switch::new();
                // Cranelift Switch entries are unsigned and must fit the
                // discriminant's width: take a key's two's-complement bits at
                // that width. `*k as u128` sign-extended a negative key past
                // it, and the builder panicked (`match x: case -1: ...`).
                let disc_bits = builder.func.dfg.value_type(disc_val).bits();
                let key_mask = if disc_bits >= 128 {
                    u128::MAX
                } else {
                    (1u128 << disc_bits) - 1
                };
                // Arms are tried in order, so the first arm for a key wins and
                // a later duplicate (`case 1: .. case 1: ..`) is unreachable.
                // Setting the same entry twice panics the switch builder,
                // which aborts the host under `panic = "abort"`. Dedupe on
                // the masked key: distinct keys may collide at a narrow width.
                let mut seen_keys = std::collections::HashSet::new();
                for (k, target) in cases {
                    let key = (*k as u128) & key_mask;
                    if !seen_keys.insert(key) {
                        continue;
                    }
                    let target_bl = *blocks.get(target).unwrap();
                    switch.set_entry(key, target_bl);
                }
                switch.emit(&mut builder, disc_val, default_bl);
            }

            Terminator::Unreachable => {
                if let (Some(sa), Some(fv)) = (sandbox_state, sandbox_fuel_var) {
                    super::super::jit_sandbox::emit_store_fuel(&mut builder, sa, fv);
                }
                super::super::jit_sandbox::emit_raise_before_trap(&mut builder, func, sandbox_call_conv);
                builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(1));
            }
        }

        if early_seal {
            for succ in mir_block.terminator.successors() {
                if let Some(count) = pending_preds.get_mut(&succ) {
                    *count -= 1;
                    if *count == 0 && succ != func.entry_block {
                        if let Some(&succ_cl) = blocks.get(&succ) {
                            builder.seal_block(succ_cl);
                            sealed_early.insert(succ);
                        }
                    }
                }
            }
        }
    }

    // Seal all remaining blocks after all predecessors are known
    for mir_block in &func.blocks {
        if sealed_early.contains(&mir_block.id) {
            continue;
        }
        let cl_block = *blocks.get(&mir_block.id).unwrap();
        builder.seal_block(cl_block);
    }

    builder.finalize();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::{BinOp, TypeId};
    use crate::mir::{BlockId, MirFunction, MirInst, Terminator, VReg};
    use simple_parser::ast::Visibility;

    #[test]
    fn cross_block_sync_candidates_ignore_block_local_vregs() {
        let mut func = MirFunction::new("wide_dispatch".to_string(), TypeId::I64, Visibility::Private);
        let shared = func.new_vreg();
        func.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt { dest: shared, value: 1 });

        let blocks: Vec<_> = (0..128).map(|_| func.new_block()).collect();
        func.block_mut(BlockId(0)).unwrap().terminator = Terminator::Jump(blocks[0]);

        for (index, block_id) in blocks.iter().copied().enumerate() {
            let copied = func.new_vreg();
            let locals: Vec<_> = (0..64).map(|_| func.new_vreg()).collect();
            let block = func.block_mut(block_id).unwrap();
            block.instructions.push(MirInst::Copy {
                dest: copied,
                src: shared,
            });
            for local in locals {
                block.instructions.push(MirInst::ConstInt {
                    dest: local,
                    value: index as i64,
                });
            }
            block.terminator = if index + 1 < blocks.len() {
                Terminator::Jump(blocks[index + 1])
            } else {
                Terminator::Return(Some(shared))
            };
        }

        assert_eq!(sorted_cross_block_vregs(&func.compute_live_ins()), vec![shared]);
    }

    /// FR-DRIVER-0002a: verify `build_vreg_types` populates a TypeId for every
    /// dest VReg produced by the covered MIR op kinds. This is the acceptance
    /// test for the Cranelift-side map — it does NOT exercise the emitter
    /// itself (that's FR-0002b).
    #[test]
    fn build_vreg_types_covers_common_ops() {
        let mut func = MirFunction::new("test".to_string(), TypeId::I32, Visibility::Private);

        let r0 = func.new_vreg(); // ConstInt -> I64
        let r1 = func.new_vreg(); // Cast -> I32
        let r2 = func.new_vreg(); // Cast -> U32
        let r3 = func.new_vreg(); // BinOp Add -> propagates r1 type (I32)
        let r4 = func.new_vreg(); // BinOp Eq -> BOOL
        let r5 = func.new_vreg(); // Copy from r2 -> U32
        let r6 = func.new_vreg(); // Load from addr (arbitrary) -> F64
        let r7 = func.new_vreg(); // ConstBool -> BOOL

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::ConstInt { dest: r0, value: 5 });
        entry.instructions.push(MirInst::Cast {
            dest: r1,
            source: r0,
            from_ty: TypeId::I64,
            to_ty: TypeId::I32,
        });
        entry.instructions.push(MirInst::Cast {
            dest: r2,
            source: r0,
            from_ty: TypeId::I64,
            to_ty: TypeId::U32,
        });
        entry.instructions.push(MirInst::BinOp {
            dest: r3,
            op: BinOp::Add,
            left: r1,
            right: r1,
        });
        entry.instructions.push(MirInst::BinOp {
            dest: r4,
            op: BinOp::Eq,
            left: r1,
            right: r1,
        });
        entry.instructions.push(MirInst::Copy { dest: r5, src: r2 });
        entry.instructions.push(MirInst::Load {
            dest: r6,
            addr: r0,
            ty: TypeId::F64,
        });
        entry.instructions.push(MirInst::ConstBool { dest: r7, value: true });
        entry.terminator = Terminator::Return(Some(r3));

        let map = build_vreg_types(&func, &HashMap::new());

        assert_eq!(map.get(&r0).copied(), Some(TypeId::I64), "ConstInt -> I64");
        assert_eq!(map.get(&r1).copied(), Some(TypeId::I32), "Cast to I32");
        assert_eq!(map.get(&r2).copied(), Some(TypeId::U32), "Cast to U32");
        assert_eq!(map.get(&r3).copied(), Some(TypeId::I32), "Add propagates lhs type");
        assert_eq!(map.get(&r4).copied(), Some(TypeId::BOOL), "Eq -> BOOL");
        assert_eq!(map.get(&r5).copied(), Some(TypeId::U32), "Copy propagates src type");
        assert_eq!(map.get(&r6).copied(), Some(TypeId::F64), "Load carries ty");
        assert_eq!(map.get(&r7).copied(), Some(TypeId::BOOL), "ConstBool -> BOOL");
    }

    /// The MIR inliner appends a callee's blocks AFTER the caller block that
    /// consumes the result, so an inlined `spl_load_i64` wrapper defines its
    /// result `Copy` in a later-listed block than the `BitAnd`/`Eq` using it.
    /// A single forward walk left that chain untyped, and `compile_binop`
    /// then lowered `(load & mask) == MAGIC` to `rt_native_eq(raw, raw)`,
    /// which dereferenced a raw header word inside the pure-Simple runtime.
    #[test]
    fn build_vreg_types_types_uses_before_later_block_defs() {
        let mut func = MirFunction::new("test".to_string(), TypeId::BOOL, Visibility::Private);
        let ptr = func.new_vreg();
        let loaded = func.new_vreg();
        let copied = func.new_vreg();
        let mask = func.new_vreg();
        let masked = func.new_vreg();
        let magic = func.new_vreg();
        let eq = func.new_vreg();
        let use_block = func.new_block();
        let inlined_block = func.new_block();

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::ConstInt { dest: ptr, value: 4096 });
        entry.terminator = Terminator::Jump(inlined_block);

        let use_bb = func.block_mut(use_block).unwrap();
        use_bb.instructions.push(MirInst::ConstInt {
            dest: mask,
            value: 4294967295,
        });
        use_bb.instructions.push(MirInst::BinOp {
            dest: masked,
            op: BinOp::BitAnd,
            left: copied,
            right: mask,
        });
        use_bb.instructions.push(MirInst::ConstInt {
            dest: magic,
            value: 0x55494E54,
        });
        use_bb.instructions.push(MirInst::BinOp {
            dest: eq,
            op: BinOp::Eq,
            left: masked,
            right: magic,
        });
        use_bb.terminator = Terminator::Return(Some(eq));

        let inlined_bb = func.block_mut(inlined_block).unwrap();
        inlined_bb.instructions.push(MirInst::Call {
            dest: Some(loaded),
            target: CallTarget::from_name("spl_load_i64"),
            args: vec![ptr, ptr],
        });
        inlined_bb.instructions.push(MirInst::Copy {
            dest: copied,
            src: loaded,
        });
        inlined_bb.terminator = Terminator::Jump(use_block);

        let map = build_vreg_types(&func, &HashMap::new());

        assert_eq!(map.get(&copied).copied(), Some(TypeId::I64));
        assert_eq!(
            map.get(&masked).copied(),
            Some(TypeId::I64),
            "a BitAnd whose operand is defined in a later-listed block must still be typed"
        );
    }

    #[test]
    fn build_vreg_types_stamps_typed_word_runtime_reads() {
        let mut func = MirFunction::new("test".to_string(), TypeId::U64, Visibility::Private);
        let array = func.new_vreg();
        let index = func.new_vreg();
        let word = func.new_vreg();
        let hoisted_word = func.new_vreg();

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::ConstInt { dest: array, value: 0 });
        entry.instructions.push(MirInst::ConstInt { dest: index, value: 0 });
        entry.instructions.push(MirInst::Call {
            dest: Some(word),
            target: CallTarget::from_name("rt_typed_words_u64_unchecked"),
            args: vec![array, index],
        });
        entry.instructions.push(MirInst::Call {
            dest: Some(hoisted_word),
            target: CallTarget::from_name("rt_typed_words_u64_data_at"),
            args: vec![array, index],
        });
        entry.terminator = Terminator::Return(Some(hoisted_word));

        let map = build_vreg_types(&func, &HashMap::new());

        assert_eq!(map.get(&word).copied(), Some(TypeId::U64));
        assert_eq!(map.get(&hoisted_word).copied(), Some(TypeId::U64));
    }

    #[test]
    fn build_vreg_types_uses_direct_callee_return_type() {
        let mut func = MirFunction::new("caller".to_string(), TypeId::BOOL, Visibility::Private);
        let result = func.new_vreg();

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::Call {
            dest: Some(result),
            target: CallTarget::from_name("first_f64"),
            args: vec![],
        });

        let returns = HashMap::from([("first_f64".to_string(), TypeId::F64)]);
        assert_eq!(build_vreg_types(&func, &returns).get(&result), Some(&TypeId::F64));
    }

    /// An f64-returning INSTANCE method must be stamped just like a free
    /// function. Unstamped, `compile_binop` skips the i64->f64 `reinterpret_f64`
    /// and lowers float arithmetic to INTEGER ops on the IEEE-754 payload bits:
    /// `a.getf() * b.getf()` returned 0.0 and `a.getf() < 5.0` INVERTED.
    /// That is what zeroed every cell of `Matrix4.multiply`.
    /// End-to-end guard: test/01_unit/compiler/codegen/f64_method_return_binop_spec.spl
    #[test]
    fn build_vreg_types_stamps_f64_instance_method_returns() {
        let mut func = MirFunction::new("caller".to_string(), TypeId::BOOL, Visibility::Private);
        let recv = func.new_vreg();
        let float_result = func.new_vreg();
        let int_result = func.new_vreg();

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::MethodCallStatic {
            dest: Some(float_result),
            receiver: recv,
            func_name: "Box.getf".to_string(),
            args: vec![],
        });
        entry.instructions.push(MirInst::MethodCallStatic {
            dest: Some(int_result),
            receiver: recv,
            func_name: "Box.geti".to_string(),
            args: vec![],
        });

        // MIR names class methods "Class.method" -- the same key
        // `function_return_types` is populated with in common_backend.rs.
        let returns = HashMap::from([
            ("Box.getf".to_string(), TypeId::F64),
            ("Box.geti".to_string(), TypeId::I64),
        ]);
        let map = build_vreg_types(&func, &returns);

        assert_eq!(map.get(&float_result), Some(&TypeId::F64));
        // Non-float returns keep the pre-existing i64-default behaviour, so
        // this fix stays scoped to the float-reinterpret path.
        assert_eq!(map.get(&int_result), None);
    }

    /// The Cranelift lane must stamp `.?`'s presence call BOOL, exactly as it
    /// already does for `rt_is_some`. Without this the branch terminator tests
    /// a raw tagged word.
    /// doc/08_tracking/bug/native_codegen_dotq_true_on_empty_array_2026-09-13.md
    #[test]
    fn build_vreg_types_stamps_rt_is_present_call_bool() {
        let mut func = MirFunction::new("test".to_string(), TypeId::BOOL, Visibility::Private);
        let value = func.new_vreg();
        let present = func.new_vreg();

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::ConstInt { dest: value, value: 3 });
        entry.instructions.push(MirInst::Call {
            dest: Some(present),
            target: CallTarget::from_name("rt_is_present"),
            args: vec![value],
        });
        entry.terminator = Terminator::Return(Some(present));

        assert_eq!(
            build_vreg_types(&func, &HashMap::new()).get(&present).copied(),
            Some(TypeId::BOOL)
        );
    }

    /// The erased-receiver owner chain compares this id inline; an untyped
    /// dest sent every compare through an `rt_native_eq` call.
    #[test]
    fn build_vreg_types_stamps_rt_struct_type_id_call_i64() {
        let mut func = MirFunction::new("test".to_string(), TypeId::I64, Visibility::Private);
        let value = func.new_vreg();
        let id = func.new_vreg();

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::ConstInt { dest: value, value: 3 });
        entry.instructions.push(MirInst::Call {
            dest: Some(id),
            target: CallTarget::from_name("rt_struct_type_id"),
            args: vec![value],
        });
        entry.terminator = Terminator::Return(Some(id));

        assert_eq!(build_vreg_types(&func, &HashMap::new()).get(&id).copied(), Some(TypeId::I64));
    }

    #[test]
    fn build_vreg_types_stamps_optional_presence_calls_bool() {
        let mut func = MirFunction::new("test".to_string(), TypeId::BOOL, Visibility::Private);
        let value = func.new_vreg();
        let present = func.new_vreg();

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::ConstInt { dest: value, value: 3 });
        entry.instructions.push(MirInst::Call {
            dest: Some(present),
            target: CallTarget::from_name("rt_is_some"),
            args: vec![value],
        });
        entry.terminator = Terminator::Return(Some(present));

        assert_eq!(
            build_vreg_types(&func, &HashMap::new()).get(&present).copied(),
            Some(TypeId::BOOL)
        );
    }

    /// Signedness classification derived from `build_vreg_types` output —
    /// this is what `core::vreg_is_signed` will read once FR-0002b wires it in.
    #[test]
    fn build_vreg_types_classifies_signedness() {
        let mut func = MirFunction::new("test".to_string(), TypeId::VOID, Visibility::Private);
        let signed = func.new_vreg();
        let unsigned = func.new_vreg();
        let boolean = func.new_vreg();

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::Cast {
            dest: signed,
            source: VReg(999),
            from_ty: TypeId::I64,
            to_ty: TypeId::I32,
        });
        entry.instructions.push(MirInst::Cast {
            dest: unsigned,
            source: VReg(999),
            from_ty: TypeId::I64,
            to_ty: TypeId::U32,
        });
        entry.instructions.push(MirInst::ConstBool {
            dest: boolean,
            value: false,
        });
        entry.terminator = Terminator::Return(None);

        let map = build_vreg_types(&func, &HashMap::new());

        // Signed integer types
        for ty in [TypeId::I8, TypeId::I16, TypeId::I32, TypeId::I64] {
            let is_signed = matches!(ty, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64);
            assert!(is_signed, "{:?} should classify as signed", ty);
        }
        // Unsigned integer types
        for ty in [TypeId::U8, TypeId::U16, TypeId::U32, TypeId::U64] {
            let is_unsigned = matches!(ty, TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64);
            assert!(is_unsigned, "{:?} should classify as unsigned", ty);
        }

        assert_eq!(map.get(&signed).copied(), Some(TypeId::I32));
        assert_eq!(map.get(&unsigned).copied(), Some(TypeId::U32));
        assert_eq!(map.get(&boolean).copied(), Some(TypeId::BOOL));
    }

    #[test]
    fn build_vreg_types_marks_box_int_as_any_and_unbox_int_as_i64() {
        let mut func = MirFunction::new("test".to_string(), TypeId::I64, Visibility::Private);
        let raw = func.new_vreg();
        let boxed = func.new_vreg();
        let unboxed = func.new_vreg();
        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::ConstInt { dest: raw, value: 65 });
        entry.instructions.push(MirInst::BoxInt { dest: boxed, value: raw });
        entry.instructions.push(MirInst::UnboxInt {
            dest: unboxed,
            value: boxed,
        });
        entry.terminator = Terminator::Return(Some(unboxed));

        let map = build_vreg_types(&func, &HashMap::new());
        assert_eq!(map.get(&boxed).copied(), Some(TypeId::ANY));
        assert_eq!(map.get(&unboxed).copied(), Some(TypeId::I64));
    }
}
