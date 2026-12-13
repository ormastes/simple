// Helper functions for instruction compilation.

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{types, InstBuilder, MemFlags, StackSlotData, StackSlotKind};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;

use super::{InstrContext, InstrResult};
use crate::mir::VReg;

/// Helper to get a VReg value, returning tagged nil (3) if missing.
/// This handles cases where control flow or complex patterns leave VRegs undefined.
/// Note: Creating default values can cause SSA violations in some control flow patterns.
/// We create the value in the entry block to minimize domination issues.
pub(crate) fn get_vreg_or_default<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    vreg: &VReg,
) -> cranelift_codegen::ir::Value {
    if let Some(val) = ctx.vreg_values.get(vreg) {
        return *val;
    }

    // Missing VReg value indicates a bug in MIR SSA construction or codegen
    // (e.g., incomplete phi coverage). Fallbacks silently produced bad code
    // during bootstrap, so fail fast when debugging.
    if std::env::var("SIMPLE_STRICT_VREG").is_ok() {
        // Emit immediate context to stderr so bootstrap logs show the offending site
        eprintln!(
            "[strict-vreg] missing value for {:?} in function {}",
            vreg, ctx.func.name
        );
        panic!(
            "codegen: missing VReg value for {:?} in function {}",
            vreg, ctx.func.name
        );
    }

    // Default: tagged nil (TAG_SPECIAL=0b011 | SPECIAL_NIL=0 = 3)
    builder.ins().iconst(types::I64, 3)
}

/// `baremetal` enables only the riscv64 freestanding dict tag (11), which
/// overlaps hosted `HeapObjectType::Unique`. RtCore and hosted Rust dictionaries
/// share tag 3 and the `{header, len, capacity}` prefix, while closures use tag
/// 6 in both runtimes, so the ordinary dict/closure decode needs no target gate.
///
/// `string_cp_len` is the declared `rt_string_char_count` func ref. User-facing
/// `.len()` on text counts CODE POINTS (ADR-005 item 5), so the string arm
/// calls it instead of loading the offset-8 BYTE length; `None` (baremetal C
/// cores without that symbol) keeps the byte load. Bug:
/// text_len_bytes_vs_codepoint_index_bound_disagree_2026_11_03.
///
/// `tuple_len` is the declared `rt_tuple_len` func ref: heap tag 4 is a
/// `RuntimeTuple` in the Rust runtime but an enum in the C core, so the tag is
/// not decoded inline; the runtime answers the arity, or -1 for a non-tuple.
/// `None` keeps the -1 sentinel. Bug:
/// seed_jit_any_typed_tuple_len_returns_minus_one_2026-11-27.
pub(crate) fn inline_runtime_len_value(
    builder: &mut FunctionBuilder,
    value: cranelift_codegen::ir::Value,
    baremetal: bool,
    fam_arrays: bool,
    string_cp_len: Option<cranelift_codegen::ir::FuncRef>,
    tuple_len: Option<cranelift_codegen::ir::FuncRef>,
) -> cranelift_codegen::ir::Value {
    let invalid = builder.ins().iconst(types::I64, -1);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);

    let type_block = builder.create_block();
    let len_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);

    let tag = builder.ins().band(value, tag_mask);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
    builder.ins().brif(is_heap, type_block, &[], done_block, &[invalid]);

    builder.switch_to_block(type_block);
    let ptr_bits = builder.ins().band(value, ptr_mask);
    let kind_u32 = builder.ins().load(types::I32, MemFlags::new(), ptr_bits, 0);
    let object_type = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
    // Match the LLVM len fast path: strings may use the RtCoreString STR1
    // magic, while arrays use the first-byte heap object tag.
    let is_core_string = builder.ins().icmp_imm(IntCC::Equal, kind_u32, 0x5354_5231);
    let is_heap_string = builder.ins().icmp_imm(IntCC::Equal, object_type, 1);
    let is_string = builder.ins().bor(is_core_string, is_heap_string);
    let is_array = builder.ins().icmp_imm(IntCC::Equal, object_type, 2);
    // Hosted RuntimeDict and RtCoreDict both use object_type 0x03 and store
    // their entry count at offset 8. Closure is 0x06 in both runtimes and must
    // fall through to the -1 sentinel rather than reading its capture count.
    let is_dict = builder.ins().icmp_imm(IntCC::Equal, object_type, 3);
    // The riscv64/SimpleOS BAREMETAL runtime tags its dict with 11
    // (examples/09_embedded/simple_os/arch/riscv64/boot/baremetal_stubs.c:48,
    // `#define HEAP_DICT 11U`). Without this case an ANY-erased
    // `Dict<SymbolId, HirFunction>` fell through to the -1 sentinel below, and
    // -1 is the worst possible answer: `x.len() == 0` is FALSE while
    // `while i < x.len()` runs ZERO times, so an emptiness guard cannot fire
    // AND every loop over the dict silently does nothing. Measured in-guest
    // under real OpenSBI: `hir.functions.len()` answered -1, HIR lowering
    // dropped `main`, and the interpreter reported "module has no main
    // function".
    // See doc/08_tracking/bug/riscv64_freestanding_len_eq_zero_guard_never_fires_2026-09-01.md
    //
    // Its layout is {HeapHeader hdr(8), uint64 len, uint64 cap, keys, vals}
    // (baremetal_runtime_core.inc.c:2060-2068), so len sits at offset 8.
    //
    // TARGET-GATED, and it has to be: hosted `HeapObjectType::Unique` is 0x0B
    // == 11 (runtime/src/value/heap.rs:19), so an ungated tag-11 arm would make
    // `.len()` on a hosted Unique load its offset-8 word -- not a length -- and
    // report it as one. The predicate is `Target::is_baremetal()`
    // (common/src/target.rs), reaching here as `InstrContext::baremetal`.
    // RuntimeString, RuntimeArray and RuntimeDict store len at offset 8.
    let has_len_str_arr = builder.ins().bor(is_string, is_array);
    let has_len_rt = builder.ins().bor(has_len_str_arr, is_dict);
    let has_len = if baremetal {
        let is_bm_dict = builder.ins().icmp_imm(IntCC::Equal, object_type, 11);
        builder.ins().bor(has_len_rt, is_bm_dict)
    } else {
        has_len_rt
    };
    if let Some(tuple_len_ref) = tuple_len {
        let other_block = builder.create_block();
        let tuple_block = builder.create_block();
        builder.ins().brif(has_len, len_block, &[], other_block, &[]);
        builder.seal_block(type_block);

        builder.switch_to_block(other_block);
        let is_tag4 = builder.ins().icmp_imm(IntCC::Equal, object_type, 4);
        builder.ins().brif(is_tag4, tuple_block, &[], done_block, &[invalid]);
        builder.seal_block(other_block);

        builder.switch_to_block(tuple_block);
        let call = adapted_call(builder, tuple_len_ref, &[value]);
        let arity = builder.inst_results(call)[0];
        builder.ins().jump(done_block, &[arity]);
        builder.seal_block(tuple_block);
    } else {
        builder.ins().brif(has_len, len_block, &[], done_block, &[invalid]);
        builder.seal_block(type_block);
    }

    builder.switch_to_block(len_block);
    // Text: code-point count via the runtime (ASCII fast path inside it);
    // arrays/dicts fall through to the inline offset-8 element count.
    if let Some(cp_len_ref) = string_cp_len {
        let cp_block = builder.create_block();
        let other_block = builder.create_block();
        builder.ins().brif(is_string, cp_block, &[], other_block, &[]);
        builder.seal_block(len_block);

        builder.switch_to_block(cp_block);
        let cp_call = adapted_call(builder, cp_len_ref, &[value]);
        let cp_len = builder.inst_results(cp_call)[0];
        builder.ins().jump(done_block, &[cp_len]);
        builder.seal_block(cp_block);

        builder.switch_to_block(other_block);
        let len = if fam_arrays {
            let len32 = builder.ins().load(types::I32, MemFlags::new(), ptr_bits, 8);
            builder.ins().uextend(types::I64, len32)
        } else {
            builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 8)
        };
        builder.ins().jump(done_block, &[len]);
        builder.seal_block(other_block);

        builder.switch_to_block(done_block);
        let result = builder.block_params(done_block)[0];
        builder.seal_block(done_block);
        return result;
    }
    // On FAM-array baremetal targets (aarch64/arm32/x86_32 C runtimes) the
    // offset-8 length is a `u32` for arrays AND dicts
    // (`RuntimeMap{u32 len; u32 cap; keys*; values*}`), while RuntimeString
    // keeps its `u64 len` — so the offset-8 group splits by width there.
    // Without the split, an inlined `.len()` on a 512-element sector buffer
    // reads `len | cap<<32` = 2199023256064 (aarch64 clang-bringup Blocker 2).
    if fam_arrays {
        let str_block = builder.create_block();
        let arrdict_block = builder.create_block();
        builder.ins().brif(is_string, str_block, &[], arrdict_block, &[]);
        builder.seal_block(len_block);

        builder.switch_to_block(str_block);
        let str_len = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 8);
        builder.ins().jump(done_block, &[str_len]);
        builder.seal_block(str_block);

        builder.switch_to_block(arrdict_block);
        let len32 = builder.ins().load(types::I32, MemFlags::new(), ptr_bits, 8);
        let arrdict_len = builder.ins().uextend(types::I64, len32);
        builder.ins().jump(done_block, &[arrdict_len]);
        builder.seal_block(arrdict_block);
    } else {
        let len = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 8);
        builder.ins().jump(done_block, &[len]);
        builder.seal_block(len_block);
    }

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    result
}

/// Declared `rt_string_char_count` for `inline_runtime_len_value`: the text arm of a
/// user-facing `.len()` counts code points (ADR-005 item 5). `None` on baremetal
/// targets, whose C cores do not define the symbol (byte load kept there).
pub(crate) fn string_cp_len_ref<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
) -> Option<cranelift_codegen::ir::FuncRef> {
    if ctx.baremetal {
        return None;
    }
    let id = *ctx.runtime_funcs.get("rt_string_char_count")?;
    Some(ctx.module.declare_func_in_func(id, builder.func))
}

/// `rt_tuple_len` for `inline_runtime_len_value`; hosted targets only, like
/// `string_cp_len_ref` (baremetal tag 4 has no tuple contract).
pub(crate) fn tuple_len_ref<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
) -> Option<cranelift_codegen::ir::FuncRef> {
    if ctx.baremetal {
        return None;
    }
    let id = *ctx.runtime_funcs.get("rt_tuple_len")?;
    Some(ctx.module.declare_func_in_func(id, builder.func))
}

pub(crate) fn inline_runtime_array_len_value(
    builder: &mut FunctionBuilder,
    value: cranelift_codegen::ir::Value,
    fam_arrays: bool,
) -> cranelift_codegen::ir::Value {
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(value, ptr_mask);
    let zero = builder.ins().iconst(types::I64, 0);
    let is_null = builder.ins().icmp_imm(IntCC::Equal, ptr_bits, 0);
    let len_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);
    builder.ins().brif(is_null, done_block, &[zero], len_block, &[]);

    builder.switch_to_block(len_block);
    // FAM baremetal runtimes store `u32 len` at offset 8 (cap follows at 12);
    // the hosted layout stores `u64 len` at offset 8. An i64 load across the
    // FAM pair returns len|cap<<32 — the 512<<32 seen in the aarch64 OS lane.
    let len = if fam_arrays {
        let len32 = builder.ins().load(types::I32, MemFlags::new(), ptr_bits, 8);
        builder.ins().uextend(types::I64, len32)
    } else {
        builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 8)
    };
    builder.ins().jump(done_block, &[len]);
    builder.seal_block(len_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    result
}

/// Load a RuntimeArray length field as i64 for the target's layout.
/// Hosted / riscv64 / x86_64 freestanding: `u64 len` at offset 8.
/// FAM baremetal (aarch64/arm32/x86_32 C runtimes): `u32 len` at offset 8,
/// zero-extended — an i64 load there would pair `len` with `cap`.
pub(crate) fn array_len_i64(
    builder: &mut FunctionBuilder,
    ptr_bits: cranelift_codegen::ir::Value,
    fam_arrays: bool,
) -> cranelift_codegen::ir::Value {
    if fam_arrays {
        let len32 = builder.ins().load(types::I32, MemFlags::new(), ptr_bits, 8);
        builder.ins().uextend(types::I64, len32)
    } else {
        builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 8)
    }
}

/// Load a RuntimeArray capacity field as i64 for the target's layout.
/// Hosted: `u64 cap` at offset 16. FAM: `u32 cap` at offset 12, zero-extended.
pub(crate) fn array_cap_i64(
    builder: &mut FunctionBuilder,
    ptr_bits: cranelift_codegen::ir::Value,
    fam_arrays: bool,
) -> cranelift_codegen::ir::Value {
    if fam_arrays {
        let cap32 = builder.ins().load(types::I32, MemFlags::new(), ptr_bits, 12);
        builder.ins().uextend(types::I64, cap32)
    } else {
        builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 16)
    }
}

/// RuntimeArray element storage base for the target's layout.
/// Hosted: `RuntimeValue *data` at offset 24 (separate allocation).
/// FAM: the items flexible-array member starts at offset 16, so the base is
/// the header pointer itself plus 16 — there is NO pointer indirection.
pub(crate) fn array_items_base(
    builder: &mut FunctionBuilder,
    ptr_bits: cranelift_codegen::ir::Value,
    fam_arrays: bool,
) -> cranelift_codegen::ir::Value {
    if fam_arrays {
        builder.ins().iadd_imm(ptr_bits, 16)
    } else {
        builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 24)
    }
}

/// Store an updated RuntimeArray length field.
/// Hosted: i64 at offset 8. FAM: i32 at offset 8 (the C `u32 len` field).
pub(crate) fn store_array_len(
    builder: &mut FunctionBuilder,
    ptr_bits: cranelift_codegen::ir::Value,
    len_i64: cranelift_codegen::ir::Value,
    fam_arrays: bool,
) {
    if fam_arrays {
        let len32 = builder.ins().ireduce(types::I32, len_i64);
        builder.ins().store(MemFlags::new(), len32, ptr_bits, 8);
    } else {
        builder.ins().store(MemFlags::new(), len_i64, ptr_bits, 8);
    }
}

/// Decode one logical byte from a tagged RuntimeValue slot, mirroring the
/// freestanding C `arm64_array_byte_at_raw_index`: integer-tagged slots carry
/// the byte as ENCODE_INT(byte) (payload in bits 3..), any other slot's low
/// byte is used directly.
pub(crate) fn decode_byte_from_slot(
    builder: &mut FunctionBuilder,
    slot: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let zero = builder.ins().iconst(types::I64, 0);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let byte_mask = builder.ins().iconst(types::I64, 0xff);
    let slot_tag = builder.ins().band(slot, tag_mask);
    let slot_is_int = builder.ins().icmp(IntCC::Equal, slot_tag, zero);
    let int_payload = builder.ins().sshr_imm(slot, 3);
    let int_byte = builder.ins().band(int_payload, byte_mask);
    let raw_byte = builder.ins().band(slot, byte_mask);
    builder.ins().select(slot_is_int, int_byte, raw_byte)
}

/// Helper to create a string constant in module data and return (ptr, len) values.
/// Uses content-based naming for deterministic output and deduplication.
///
/// MUST be module data, never a stack slot: consumers pass the pointer to
/// `rt_string_new_literal`, whose intern cache is keyed by `(address, len)`
/// and lives for the process. A stack address is reused by other frames, so
/// two same-length literals interned that way alias to whichever string hit
/// the cache first ("simple_seed" came back as "--log-mode=" in the stage4
/// macOS CLI, corrupting seed-sibling delegation, 2026-07-25).
pub(crate) fn create_string_constant<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    text: &str,
) -> InstrResult<(cranelift_codegen::ir::Value, cranelift_codegen::ir::Value)> {
    let bytes = text.as_bytes();
    if bytes.is_empty() {
        let ptr = builder.ins().iconst(types::I64, 0);
        let len = builder.ins().iconst(types::I64, 0);
        return Ok((ptr, len));
    }

    let data_id = declare_named_bytes(ctx, bytes)?;
    let gv = ctx.module.declare_data_in_func(data_id, builder.func);
    let ptr = builder.ins().global_value(types::I64, gv);
    let len = builder.ins().iconst(types::I64, bytes.len() as i64);

    Ok((ptr, len))
}

/// FNV-1a 64-bit hash of byte slice — used for content-based data naming.
fn fnv1a_hash(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

/// Declare a named data segment from raw bytes using content-based FNV-1a hash.
/// Returns the DataId. Handles deduplication via deterministic naming.
pub(crate) fn declare_named_bytes<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    bytes: &[u8],
) -> InstrResult<cranelift_module::DataId> {
    let name = format!(".Ldata_{:016x}", fnv1a_hash(bytes));
    match ctx
        .module
        .declare_data(&name, cranelift_module::Linkage::Local, false, false)
    {
        Ok(id) => {
            let mut data_desc = cranelift_module::DataDescription::new();
            data_desc.define(bytes.to_vec().into_boxed_slice());
            let _ = ctx.module.define_data(id, &data_desc);
            Ok(id)
        }
        Err(e) => Err(e.to_string()),
    }
}

/// Create a null-terminated C string constant and return a pointer value.
/// Uses content-based naming for deterministic output and deduplication.
pub(crate) fn create_cstring_constant<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    text: &str,
) -> InstrResult<cranelift_codegen::ir::Value> {
    let mut bytes = text.as_bytes().to_vec();
    bytes.push(0);
    let data_id = declare_named_bytes(ctx, &bytes)?;
    let global_val = ctx.module.declare_data_in_func(data_id, builder.func);
    let ptr = builder.ins().global_value(types::I64, global_val);
    Ok(ptr)
}

/// Safely extend a value to i64, skipping if already i64.
/// Handles int types (uextend) and float types (bitcast).
pub(crate) fn safe_extend_to_i64(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let ty = builder.func.dfg.value_type(val);
    if ty == types::I64 {
        val
    } else if ty.is_int() && ty.bits() < 64 {
        builder.ins().uextend(types::I64, val)
    } else if ty == types::F64 {
        builder
            .ins()
            .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), val)
    } else if ty == types::F32 {
        let promoted = builder.ins().fpromote(types::F64, val);
        builder
            .ins()
            .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), promoted)
    } else {
        val
    }
}

/// Ensure a value is i64, converting floats via bitcast.
/// Use this before passing values to functions that expect i64.
/// Uses uextend (zero-extend) to preserve unsigned semantics.
pub(crate) fn ensure_i64_for_call(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let ty = builder.func.dfg.value_type(val);
    if ty == types::I64 {
        val
    } else if ty.is_int() && ty.bits() < 64 {
        builder.ins().uextend(types::I64, val)
    } else if ty == types::F64 {
        builder
            .ins()
            .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), val)
    } else if ty == types::F32 {
        let promoted = builder.ins().fpromote(types::F64, val);
        builder
            .ins()
            .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), promoted)
    } else {
        val
    }
}

/// Call a function with automatic argument type adaptation.
/// Ensures arguments match the function signature types, handling:
/// - int width conversions (sextend/ireduce)
/// - float→int (bitcast f64→i64 for RuntimeValue, fcvt_to_sint otherwise)
/// - int→float (fcvt_from_sint)
/// - float width conversions (fpromote/fdemote)
/// - missing arguments (padded with zero)
/// - extra arguments (truncated)
pub(crate) fn adapted_call(
    builder: &mut FunctionBuilder,
    func_ref: cranelift_codegen::ir::FuncRef,
    args: &[cranelift_codegen::ir::Value],
) -> cranelift_codegen::ir::Inst {
    let sig_ref = builder.func.dfg.ext_funcs[func_ref].signature;
    let adapted = adapt_call_args(builder, sig_ref, args);
    builder.ins().call(func_ref, &adapted)
}

pub(crate) fn adapt_call_args(
    builder: &mut FunctionBuilder,
    sig_ref: cranelift_codegen::ir::SigRef,
    args: &[cranelift_codegen::ir::Value],
) -> Vec<cranelift_codegen::ir::Value> {
    let expected_types: Vec<cranelift_codegen::ir::Type> = builder.func.dfg.signatures[sig_ref]
        .params
        .iter()
        .map(|p| p.value_type)
        .collect();

    let mut adapted = Vec::with_capacity(expected_types.len());
    for (i, &expected_ty) in expected_types.iter().enumerate() {
        if i < args.len() {
            adapted.push(adapt_value_to_type(builder, args[i], expected_ty));
        } else {
            // Missing arg — pad with default zero value
            adapted.push(default_for_type(builder, expected_ty));
        }
    }
    adapted
}

// ============================================================================
// C1: call_runtime_N helpers — promoted from methods.rs private helpers to pub
// ============================================================================

/// Resolve a runtime call to its local body when one is declared, otherwise
/// use the predeclared runtime import.
pub(crate) fn resolve_runtime_func<M: Module>(ctx: &InstrContext<'_, M>, func_name: &str) -> cranelift_module::FuncId {
    ctx.func_ids
        .get(func_name)
        .copied()
        .or_else(|| ctx.runtime_funcs.get(func_name).copied())
        .unwrap_or_else(|| panic!("missing runtime fn '{}' in {}", func_name, ctx.func.name))
}

/// True when this function is compiled by the in-process JIT for an ordinary
/// (unsandboxed) run: the lane whose runtime errors must match the
/// interpreter's report and exit code. The JIT backend says so through
/// `InstrContext::jit_runtime_errors` (calling thread and translation workers
/// alike). AOT objects and sandboxed modules keep their own conventions (a
/// sandbox leaves through its trap codes), and so does the freestanding FAM
/// array ABI, which the hosted JIT never selects.
/// Bug: doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md
pub(crate) fn jit_reports_runtime_errors<M: Module>(ctx: &InstrContext<'_, M>) -> bool {
    ctx.jit_runtime_errors
        && !ctx.fam_arrays
        && crate::codegen::jit_sandbox::sandbox_state_addr(ctx.func).is_none()
}

/// Call a diverging runtime error reporter (`rt_trap_*`, which prints and
/// exits 1) in the current (cold) block. Returns false, having terminated the
/// block with a bare trap, when the module did not declare the reporter:
/// still a stop, never a value. On true the caller terminates the block.
pub(crate) fn emit_runtime_error_report<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    args: &[cranelift_codegen::ir::Value],
) -> bool {
    let func_id = ctx
        .func_ids
        .get(func_name)
        .copied()
        .or_else(|| ctx.runtime_funcs.get(func_name).copied());
    let Some(func_id) = func_id else {
        builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(15));
        return false;
    };
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    adapted_call(builder, func_ref, args);
    true
}

/// Encode a boolean `0/1` value (i8 or i64) as a tagged RuntimeValue bool word
/// without calling `rt_value_bool`: `true -> (1<<3)|3 = 11`, `false -> (2<<3)|3 = 19`.
pub(crate) fn box_bool_inline_val(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let is_true = builder.ins().icmp_imm(IntCC::NotEqual, val, 0);
    let tagged_true = builder.ins().iconst(types::I64, 11);
    let tagged_false = builder.ins().iconst(types::I64, 19);
    builder.ins().select(is_true, tagged_true, tagged_false)
}

/// Encode a raw i64 into a tagged `RuntimeValue`: inline `val << 3` when `val` fits in 61 bits
/// (`(val << 3) >> 3 == val`), falling back on a cold block to `box_int_ref` (`rt_value_int`).
pub(crate) fn box_i64_inline_with_ref(
    builder: &mut FunctionBuilder,
    box_int_ref: Option<cranelift_codegen::ir::FuncRef>,
    raw_i64: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let shifted = builder.ins().ishl_imm(raw_i64, 3);
    let Some(box_ref) = box_int_ref else {
        return shifted;
    };
    let round_trip = builder.ins().sshr_imm(shifted, 3);
    let fits = builder.ins().icmp(IntCC::Equal, round_trip, raw_i64);

    let slow_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);
    builder.set_cold_block(slow_block);
    builder.ins().brif(fits, done_block, &[shifted], slow_block, &[]);

    builder.switch_to_block(slow_block);
    builder.seal_block(slow_block);
    let call = adapted_call(builder, box_ref, &[raw_i64]);
    let boxed_slow = builder.inst_results(call)[0];
    builder.ins().jump(done_block, &[boxed_slow]);

    builder.switch_to_block(done_block);
    builder.seal_block(done_block);
    builder.block_params(done_block)[0]
}

/// Encode a raw i64 via `rt_value_int` cold fallback using `InstrContext`.
pub(crate) fn box_i64_inline_ctx<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    raw_i64: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let box_ref = ctx
        .func_ids
        .get("rt_value_int")
        .copied()
        .or_else(|| ctx.runtime_funcs.get("rt_value_int").copied())
        .map(|id| ctx.module.declare_func_in_func(id, builder.func));
    box_i64_inline_with_ref(builder, box_ref, raw_i64)
}

/// Decode a tagged `RuntimeValue` into a raw `i64`: inline `tagged >> 3` when low 3 bits == 0
/// (`TAG_INT`), falling back on a cold block to `unbox_int_ref` (`rt_value_unbox_int`) for heap
/// ints, bools, floats, or passthrough values.
pub(crate) fn unbox_i64_inline_with_ref(
    builder: &mut FunctionBuilder,
    unbox_int_ref: Option<cranelift_codegen::ir::FuncRef>,
    tagged_val: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let tag = builder.ins().band_imm(tagged_val, 7);
    let is_int = builder.ins().icmp_imm(IntCC::Equal, tag, 0);
    let fast_block = builder.create_block();
    let slow_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);
    builder.set_cold_block(slow_block);
    builder.ins().brif(is_int, fast_block, &[], slow_block, &[]);

    builder.switch_to_block(fast_block);
    builder.seal_block(fast_block);
    let fast_unboxed = builder.ins().sshr_imm(tagged_val, 3);
    builder.ins().jump(done_block, &[fast_unboxed]);

    builder.switch_to_block(slow_block);
    builder.seal_block(slow_block);
    let slow_unboxed = match unbox_int_ref {
        Some(unbox_ref) => {
            let call = adapted_call(builder, unbox_ref, &[tagged_val]);
            builder.inst_results(call)[0]
        }
        None => tagged_val,
    };
    builder.ins().jump(done_block, &[slow_unboxed]);

    builder.switch_to_block(done_block);
    builder.seal_block(done_block);
    builder.block_params(done_block)[0]
}

/// Decode a tagged `RuntimeValue` via `rt_value_unbox_int` cold fallback using `InstrContext`.
pub(crate) fn unbox_i64_inline_ctx<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    tagged_val: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let unbox_ref = ctx
        .func_ids
        .get("rt_value_unbox_int")
        .copied()
        .or_else(|| ctx.runtime_funcs.get("rt_value_unbox_int").copied())
        .map(|id| ctx.module.declare_func_in_func(id, builder.func));
    unbox_i64_inline_with_ref(builder, unbox_ref, tagged_val)
}

/// Inline fast path for `rt_array_push` and `rt_typed_words_i64_push` on hosted unpacked arrays:
/// writes `elem_val` (or `elem_val << 3` when `box_inline_i64`) directly into `data[len]` and increments
/// `len` when `(array & 7) == 1 && ptr >= 4096 && object_type == Array && (gc_flags & 0x98) == 0 && len < capacity`.
/// Falls back to `runtime_fn_name` on a cold block when boxing, growth, or validation is needed.
pub(crate) fn emit_inline_array_push_impl<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    runtime_fn_name: &str,
    array_val: cranelift_codegen::ir::Value,
    elem_val: cranelift_codegen::ir::Value,
    box_inline_i64: bool,
    wants_result: bool,
) -> Option<cranelift_codegen::ir::Value> {
    if ctx.fam_arrays || ctx.baremetal {
        return None;
    }
    let push_id = ctx
        .runtime_funcs
        .get(runtime_fn_name)
        .copied()
        .or_else(|| ctx.func_ids.get(runtime_fn_name).copied())?;
    let push_ref = ctx.module.declare_func_in_func(push_id, builder.func);

    let ptr_block = builder.create_block();
    let hdr_block = builder.create_block();
    let cap_block = builder.create_block();
    let store_block = builder.create_block();
    let slow_block = builder.create_block();
    let done_block = builder.create_block();
    builder.set_cold_block(slow_block);
    if wants_result {
        builder.append_block_param(done_block, types::I64);
    }

    let tag = builder.ins().band_imm(array_val, 7);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
    builder.ins().brif(is_heap, ptr_block, &[], slow_block, &[]);

    builder.switch_to_block(ptr_block);
    builder.seal_block(ptr_block);
    let ptr_bits = builder.ins().band_imm(array_val, !7i64);
    let non_null = builder.ins().icmp_imm(IntCC::UnsignedGreaterThanOrEqual, ptr_bits, 4096);
    builder.ins().brif(non_null, hdr_block, &[], slow_block, &[]);

    builder.switch_to_block(hdr_block);
    builder.seal_block(hdr_block);
    let obj_type = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
    let obj_type64 = builder.ins().uextend(types::I64, obj_type);
    let is_array = builder.ins().icmp_imm(IntCC::Equal, obj_type64, 2);
    let flags = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 1);
    let flags64 = builder.ins().uextend(types::I64, flags);
    let packed = builder.ins().band_imm(flags64, 0x98);
    let unpacked = builder.ins().icmp_imm(IntCC::Equal, packed, 0);
    let mut ok_hdr = builder.ins().band(is_array, unpacked);
    let store_val = if box_inline_i64 {
        let shifted = builder.ins().ishl_imm(elem_val, 3);
        let round_trip = builder.ins().sshr_imm(shifted, 3);
        let fits = builder.ins().icmp(IntCC::Equal, round_trip, elem_val);
        ok_hdr = builder.ins().band(ok_hdr, fits);
        shifted
    } else {
        elem_val
    };
    builder.ins().brif(ok_hdr, cap_block, &[], slow_block, &[]);

    builder.switch_to_block(cap_block);
    builder.seal_block(cap_block);
    let len = array_len_i64(builder, ptr_bits, false);
    let cap = array_cap_i64(builder, ptr_bits, false);
    let has_cap = builder.ins().icmp(IntCC::UnsignedLessThan, len, cap);
    builder.ins().brif(has_cap, store_block, &[], slow_block, &[]);

    builder.switch_to_block(store_block);
    builder.seal_block(store_block);
    let data_ptr = array_items_base(builder, ptr_bits, false);
    let slot_off = builder.ins().ishl_imm(len, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_off);
    builder.ins().store(MemFlags::new(), store_val, slot_ptr, 0);
    let next_len = builder.ins().iadd_imm(len, 1);
    store_array_len(builder, ptr_bits, next_len, false);
    if wants_result {
        let ok_val = builder.ins().iconst(types::I64, 1);
        builder.ins().jump(done_block, &[ok_val]);
    } else {
        builder.ins().jump(done_block, &[]);
    }

    builder.switch_to_block(slow_block);
    builder.seal_block(slow_block);
    let slow_call = adapted_call(builder, push_ref, &[array_val, elem_val]);
    if wants_result {
        let raw_res = builder.inst_results(slow_call)[0];
        let ext_res = safe_extend_to_i64(builder, raw_res);
        builder.ins().jump(done_block, &[ext_res]);
    } else {
        builder.ins().jump(done_block, &[]);
    }

    builder.switch_to_block(done_block);
    builder.seal_block(done_block);
    if wants_result {
        Some(builder.block_params(done_block)[0])
    } else {
        Some(builder.ins().iconst(types::I64, 1))
    }
}

pub(crate) fn emit_inline_array_push<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    array_val: cranelift_codegen::ir::Value,
    elem_val: cranelift_codegen::ir::Value,
    wants_result: bool,
) -> Option<cranelift_codegen::ir::Value> {
    emit_inline_array_push_impl(ctx, builder, "rt_array_push", array_val, elem_val, false, wants_result)
}

/// Call a runtime function with no arguments (arity-0, void return).
/// The function may be a pre-declared runtime import or a local definition.
#[inline]
pub fn call_runtime_0<M: Module>(ctx: &mut InstrContext<'_, M>, builder: &mut FunctionBuilder, func_name: &str) {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    adapted_call(builder, func_ref, &[]);
}

/// Call a runtime function with one argument and return its result.
/// The function may be a pre-declared runtime import or a local definition.
#[inline]
pub fn call_runtime_1<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    arg: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    let call = adapted_call(builder, func_ref, &[arg]);
    builder.inst_results(call)[0]
}

/// Call a runtime function with one argument, discarding the return value.
/// Use this for void runtime fns like rt_print_value, rt_actor_reply, rt_condition_probe.
/// The function may be a pre-declared runtime import or a local definition.
#[inline]
pub fn call_runtime_1_void<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    arg: cranelift_codegen::ir::Value,
) {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    adapted_call(builder, func_ref, &[arg]);
}

/// Call a runtime function with two arguments and return its result.
/// The function may be a pre-declared runtime import or a local definition.
#[inline]
pub fn call_runtime_2<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    arg1: cranelift_codegen::ir::Value,
    arg2: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    let call = adapted_call(builder, func_ref, &[arg1, arg2]);
    builder.inst_results(call)[0]
}

/// Call a runtime function with two arguments, discarding the return value.
/// The function may be a pre-declared runtime import or a local definition.
#[inline]
pub fn call_runtime_2_void<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    arg1: cranelift_codegen::ir::Value,
    arg2: cranelift_codegen::ir::Value,
) {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    adapted_call(builder, func_ref, &[arg1, arg2]);
}

/// Call a runtime function with three arguments and return its result.
/// The function may be a pre-declared runtime import or a local definition.
#[inline]
pub fn call_runtime_3<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    arg1: cranelift_codegen::ir::Value,
    arg2: cranelift_codegen::ir::Value,
    arg3: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    let call = adapted_call(builder, func_ref, &[arg1, arg2, arg3]);
    builder.inst_results(call)[0]
}

/// Call a runtime function with four arguments and return its result.
/// The function may be a pre-declared runtime import or a local definition.
#[inline]
pub fn call_runtime_4<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    arg1: cranelift_codegen::ir::Value,
    arg2: cranelift_codegen::ir::Value,
    arg3: cranelift_codegen::ir::Value,
    arg4: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    let call = adapted_call(builder, func_ref, &[arg1, arg2, arg3, arg4]);
    builder.inst_results(call)[0]
}

/// Call a runtime function with three arguments, discarding the return value.
/// Use this for void runtime fns like rt_condition_probe.
/// The function may be a pre-declared runtime import or a local definition.
#[inline]
pub fn call_runtime_3_void<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    arg1: cranelift_codegen::ir::Value,
    arg2: cranelift_codegen::ir::Value,
    arg3: cranelift_codegen::ir::Value,
) {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    adapted_call(builder, func_ref, &[arg1, arg2, arg3]);
}

/// Call a five-argument runtime function, discarding its return value.
///
/// Kept explicit rather than padding a smaller helper: the coverage ABI carries
/// the source owner and exact span as real arguments, not optional metadata.
#[inline]
pub fn call_runtime_5_void<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    arg1: cranelift_codegen::ir::Value,
    arg2: cranelift_codegen::ir::Value,
    arg3: cranelift_codegen::ir::Value,
    arg4: cranelift_codegen::ir::Value,
    arg5: cranelift_codegen::ir::Value,
) {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    adapted_call(builder, func_ref, &[arg1, arg2, arg3, arg4, arg5]);
}

/// Call a six-argument runtime function, discarding its return value.
#[inline]
pub fn call_runtime_6_void<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    arg1: cranelift_codegen::ir::Value,
    arg2: cranelift_codegen::ir::Value,
    arg3: cranelift_codegen::ir::Value,
    arg4: cranelift_codegen::ir::Value,
    arg5: cranelift_codegen::ir::Value,
    arg6: cranelift_codegen::ir::Value,
) {
    let func_ref = ctx
        .module
        .declare_func_in_func(resolve_runtime_func(ctx, func_name), builder.func);
    adapted_call(builder, func_ref, &[arg1, arg2, arg3, arg4, arg5, arg6]);
}

// ============================================================================
// C2: declare_uniform_i64_import — cache-check + sig-build + declare + cache
// ============================================================================

/// Look up or declare a uniform import (all I64 params → I64 return) and
/// return the cached `FuncId`.
///
/// Returns `Ok(FuncId)` on success, `Err(ModuleError)` if `declare_function`
/// fails and the name is not already cached. Each call site is responsible for
/// its own error recovery (e.g., fall through to NIL, store null, or fallback
/// to `rt_method_not_found`).
///
/// The `_builder` parameter is retained for API uniformity with other helpers;
/// signature building does not emit IR instructions.
#[inline]
pub fn declare_uniform_i64_import<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    _builder: &mut FunctionBuilder,
    name: &str,
    n_params: usize,
) -> Result<cranelift_module::FuncId, Box<cranelift_module::ModuleError>> {
    use cranelift_codegen::ir::{AbiParam, Signature};
    use cranelift_module::Linkage;

    if let Some(&existing) = ctx.func_ids.get(name) {
        return Ok(existing);
    }
    let mut sig = Signature::new(ctx.module.isa().default_call_conv());
    for _ in 0..n_params {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));
    let result = ctx
        .module
        .declare_function(name, Linkage::Import, &sig)
        .map_err(Box::new);
    if let Ok(id) = &result {
        ctx.func_ids.insert(name.to_string(), *id);
    }
    result
}

/// Adapt a single value to match an expected Cranelift type.
fn adapt_value_to_type(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    expected_ty: cranelift_codegen::ir::Type,
) -> cranelift_codegen::ir::Value {
    let actual_ty = builder.func.dfg.value_type(val);
    if actual_ty == expected_ty {
        return val;
    }
    // int → int (use uextend to preserve unsigned semantics —
    // sextend turns u16 0xFFFF into i64 -1, breaking PCI vendor checks etc.)
    if actual_ty.is_int() && expected_ty.is_int() {
        if actual_ty.bits() < expected_ty.bits() {
            return builder.ins().uextend(expected_ty, val);
        } else {
            return builder.ins().ireduce(expected_ty, val);
        }
    }
    // float → int (bitcast for RuntimeValue preservation)
    if actual_ty.is_float() && expected_ty.is_int() {
        if actual_ty == types::F64 && expected_ty == types::I64 {
            return builder
                .ins()
                .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), val);
        }
        if actual_ty == types::F32 {
            let promoted = builder.ins().fpromote(types::F64, val);
            if expected_ty == types::I64 {
                return builder
                    .ins()
                    .bitcast(types::I64, cranelift_codegen::ir::MemFlags::new(), promoted);
            }
        }
        // Narrow int slot: saturate like an explicit cast (NaN -> 0), never trap.
        return float_to_int_saturating(builder, val, expected_ty, true);
    }
    // int → float
    if actual_ty.is_int() && expected_ty.is_float() {
        return builder.ins().fcvt_from_sint(expected_ty, val);
    }
    // float → float
    if actual_ty.is_float() && expected_ty.is_float() {
        if actual_ty == expected_ty {
            return val; // same type, no conversion needed
        } else if actual_ty.bits() < expected_ty.bits() {
            return builder.ins().fpromote(expected_ty, val);
        } else {
            return builder.ins().fdemote(expected_ty, val);
        }
    }
    // Fallback: use as-is
    val
}

/// Create a default zero value for a given Cranelift type.
fn default_for_type(builder: &mut FunctionBuilder, ty: cranelift_codegen::ir::Type) -> cranelift_codegen::ir::Value {
    if ty.is_int() {
        builder.ins().iconst(ty, 0)
    } else if ty == types::F32 {
        builder.ins().f32const(0.0)
    } else if ty == types::F64 {
        builder.ins().f64const(0.0)
    } else {
        builder.ins().iconst(types::I64, 0)
    }
}

/// Helper to perform indirect call with result handling.
/// Automatically adapts argument count and types to match the signature.
pub(crate) fn indirect_call_with_result<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    sig_ref: cranelift_codegen::ir::SigRef,
    fn_ptr: cranelift_codegen::ir::Value,
    call_args: &[cranelift_codegen::ir::Value],
    dest: &Option<VReg>,
) {
    // Adapt args to match the indirect call signature
    let sig = &builder.func.dfg.signatures[sig_ref];
    let expected_count = sig.params.len();
    let expected_types: Vec<cranelift_codegen::ir::Type> = sig.params.iter().map(|p| p.value_type).collect();

    let mut adapted = Vec::with_capacity(expected_count);
    for (i, &expected_ty) in expected_types.iter().enumerate() {
        if i < call_args.len() {
            adapted.push(adapt_value_to_type(builder, call_args[i], expected_ty));
        } else {
            adapted.push(default_for_type(builder, expected_ty));
        }
    }
    // Truncate extra args (don't pass more than signature expects)

    let call = builder.ins().call_indirect(sig_ref, fn_ptr, &adapted);

    if let Some(d) = dest {
        let results = builder.inst_results(call);
        if !results.is_empty() {
            ctx.vreg_values.insert(*d, results[0]);
        } else {
            // Tagged nil (3) for missing return values
            let nil = builder.ins().iconst(types::I64, 3);
            ctx.vreg_values.insert(*d, nil);
        }
    }
}

/// Float -> integer conversion with the interpreter's semantics
/// (`semantics::cast_float_to_numeric`, i.e. Rust `as`): truncate toward
/// zero, SATURATE to the target width's range, NaN -> 0. Used by every
/// `x as uN/iN` and `x.to_uN()/to_iN()` lowering so the compiled engines agree
/// with the interpreter. The old `fcvt_to_{sint,uint}.i64` + `ireduce` wrapped
/// in-i64-range values (`70000.5.to_u16()` = 4464) and TRAPPED (SIGILL) on a
/// negative float to an unsigned type and on NaN/out-of-i64-range input.
/// `to_int` selects the result width (I8/I16/I32/I64); `signed` the range.
/// doc/08_tracking/bug/compiled_float_to_narrow_uint_wraps_or_traps_vs_interpreter_saturates_2026-11-23.md
pub(crate) fn float_to_int_saturating(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    to_int: types::Type,
    signed: bool,
) -> cranelift_codegen::ir::Value {
    let wide = if signed {
        builder.ins().fcvt_to_sint_sat(types::I64, val)
    } else {
        builder.ins().fcvt_to_uint_sat(types::I64, val)
    };
    if to_int == types::I64 {
        return wide;
    }
    let bits = to_int.bits();
    let clamped = if signed {
        let max = builder.ins().iconst(types::I64, (1i64 << (bits - 1)) - 1);
        let min = builder.ins().iconst(types::I64, -(1i64 << (bits - 1)));
        let upper = builder.ins().smin(wide, max);
        builder.ins().smax(upper, min)
    } else {
        let max = builder.ins().iconst(types::I64, ((1u64 << bits) - 1) as i64);
        builder.ins().umin(wide, max)
    };
    builder.ins().ireduce(to_int, clamped)
}

/// Implicit float -> narrow-int slot adapters (`adapt_value_to_type`, used by
/// every `adapted_call`) used trapping `fcvt_to_sint`, so NaN, +/-inf or an
/// out-of-range float passed into an i8/i16/i32 runtime/SFFI slot killed the
/// process with SIGILL. They now saturate exactly like an explicit cast.
#[cfg(test)]
mod float_adapt_tests {
    use super::*;
    use cranelift_codegen::ir::AbiParam;
    use cranelift_codegen::settings;
    use cranelift_frontend::FunctionBuilderContext;
    use cranelift_jit::{JITBuilder, JITModule};
    use cranelift_module::Linkage;

    /// JIT `f(x: f64) -> i64 = sextend(adapt_value_to_type(x, slot))`.
    fn adapt_fn(slot: types::Type) -> (JITModule, extern "C" fn(f64) -> i64) {
        let isa = cranelift_native::builder()
            .expect("host ISA")
            .finish(settings::Flags::new(settings::builder()))
            .expect("ISA");
        let mut module = JITModule::new(JITBuilder::with_isa(isa, cranelift_module::default_libcall_names()));
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(types::F64));
        sig.returns.push(AbiParam::new(types::I64));
        let id = module.declare_function("adapt", Linkage::Export, &sig).expect("declare");
        let mut ctx = module.make_context();
        ctx.func.signature = sig;
        let mut fctx = FunctionBuilderContext::new();
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            let x = b.block_params(entry)[0];
            let narrow = adapt_value_to_type(&mut b, x, slot);
            let wide = b.ins().sextend(types::I64, narrow);
            b.ins().return_(&[wide]);
            b.finalize();
        }
        module.define_function(id, &mut ctx).expect("define");
        module.finalize_definitions().expect("finalize");
        let code = module.get_finalized_function(id);
        (module, unsafe { std::mem::transmute::<*const u8, extern "C" fn(f64) -> i64>(code) })
    }

    #[test]
    fn float_into_narrow_int_slot_saturates_instead_of_trapping() {
        let inputs = [-5.5, 3.7, 70000.5, -40000.25, 1e20, -1e20, f64::NAN, f64::INFINITY, f64::NEG_INFINITY];
        let mut failures = Vec::new();
        for slot in [types::I8, types::I16, types::I32] {
            let (_module, f) = adapt_fn(slot);
            for x in inputs {
                let want = match slot {
                    types::I8 => x as i8 as i64,
                    types::I16 => x as i16 as i64,
                    _ => x as i32 as i64,
                };
                let got = f(x);
                if got != want {
                    failures.push(format!("{slot} <- {x}: got {got}, want {want}"));
                }
            }
        }
        assert!(failures.is_empty(), "narrow slot adapters:\n{}", failures.join("\n"));
    }
}
