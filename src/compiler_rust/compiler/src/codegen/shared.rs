//! Shared codegen utilities used by both AOT (cranelift.rs) and JIT (jit.rs) backends.
//!
//! This module extracts common functionality to reduce code duplication.

use std::collections::{HashMap, HashSet};

use cranelift_codegen::ir::{types, AbiParam, InstBuilder, Signature, UserFuncName};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module};

use crate::hir::TypeId;
use crate::mir::{
    lower_generator, LambdaParamBinding, LocalKind, MirFunction, MirInst, MirLocal, MirModule, Terminator, Visibility,
};

use super::types_util::type_to_cranelift;


// Also compiled by the standalone compiler backfill; keep the policy in one
// dependency-free source rather than importing this module's HIR/MIR owners.
#[path = "function_alignment.rs"]
mod function_alignment;
pub use function_alignment::{compile_aligned, define_compiled, define_function_aligned, MIN_FUNCTION_ALIGNMENT};

/// Runtime constructor of an enum value. A variant NAMED `None` of a user enum
/// is built by `rt_enum_new_none`, which stamps the object so a bare `None` /
/// `nil` arm over an untyped subject (`rt_is_none_variant`) matches it by name,
/// as the interpreter does. The builtin Option/Result ids keep `rt_enum_new`.
/// seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27
pub(crate) fn enum_constructor_symbol(enum_name: &str, variant_name: &str) -> &'static str {
    if variant_name == "None" && enum_runtime_type_id(enum_name) >= 2 {
        "rt_enum_new_none"
    } else {
        "rt_enum_new"
    }
}

/// Runtime constructor of an enum value whose single payload may carry raw
/// IEEE-754 `f64` bits (`f64` or promoted `f32`). Stamps
/// `RT_ENUM_FLAG_RAW_F64_PAYLOAD` on the object header so the interpreter
/// bridge, equality, and display decode it without a concrete declaration.
pub(crate) fn enum_constructor_symbol_with_raw_f64(
    enum_name: &str,
    variant_name: &str,
    raw_f64: bool,
) -> &'static str {
    if raw_f64 {
        "rt_enum_new_raw_f64"
    } else {
        enum_constructor_symbol(enum_name, variant_name)
    }
}

/// Stable runtime type ID shared by native enum constructors and match checks.
/// IDs 0 and 1 are reserved for the built-in Result and Option types.
pub(crate) fn enum_runtime_type_id(runtime_name: &str) -> u32 {
    match runtime_name {
        "Result" => return 0,
        "Option" => return 1,
        _ => {}
    }

    let mut hash = if runtime_name.is_empty() {
        0
    } else {
        0xcbf29ce484222325_u64
    };
    for byte in runtime_name.bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    let signed = hash as i64;
    let positive = if signed < 0 { signed.wrapping_neg() } else { signed };
    (positive.rem_euclid(2_147_483_646) as u32) + 2
}

/// CRuby `RBasic.flags`-style 64-bit object header kind/flag layout passed to
/// `rt_struct_alloc_typed(size, flags)` (must match `struct_type_registry_impl.h`).
pub(crate) const RT_BASIC_TYPE_ID_MASK: u64 = 0x00ff_ffff_ffff_ffff;
pub(crate) const RT_BASIC_KIND_CLASS: u64 = 0x0000_0000_0000_0000;
pub(crate) const RT_BASIC_KIND_STRUCT: u64 = 0x0100_0000_0000_0000;
pub(crate) const RT_BASIC_FL_VALUE_EQ: u64 = 0x1000_0000_0000_0000;
pub(crate) const RT_BASIC_FL_STRUCT_MARK: u64 = 0x8000_0000_0000_0000;
pub(crate) const RT_BASIC_CLASS_HEADER: u64 = RT_BASIC_KIND_CLASS;
pub(crate) const RT_BASIC_STRUCT_HEADER: u64 =
    RT_BASIC_FL_STRUCT_MARK | RT_BASIC_FL_VALUE_EQ | RT_BASIC_KIND_STRUCT;

const RT_STRUCT_SIZE_HAS_LAYOUT_BIT: u64 = 1u64 << 62;
const RT_STRUCT_SIZE_BYTES_MASK: u64 = 0x000f_ffff;
const RT_STRUCT_SIZE_LAYOUT_SHIFT: u32 = 20;
const RT_STRUCT_LAYOUT_MASK: u64 = 0x0000_03ff_ffff_ffff;
const RT_STRUCT_LAYOUT_PRESENT_BIT: u64 = 0x1;
const RT_STRUCT_LAYOUT_HAS_VTABLE_BIT: u64 = 0x2;
const RT_STRUCT_LAYOUT_MAX_FIELDS: usize = 13;

const RT_SFIELD_RAW64: u64 = 1;
const RT_SFIELD_BOOL: u64 = 2;
const RT_SFIELD_F64: u64 = 3;
const RT_SFIELD_F32: u64 = 4;
const RT_SFIELD_TAGGED: u64 = 5;

/// Stable nonzero 56-bit nominal runtime type ID for a struct/class, computed
/// from its owner-qualified canonical name (FNV-1a). Zero is reserved as untyped;
/// bits 56..63 are reserved for `RtBasicFlags` kind/flag markers.
pub(crate) fn struct_runtime_type_id(runtime_name: &str) -> i64 {
    let mut hash = 0xcbf29ce484222325_u64;
    for byte in runtime_name.bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    let id = (hash & RT_BASIC_TYPE_ID_MASK) as i64;
    if id == 0 {
        1
    } else {
        id
    }
}

/// Resolve whether `name` (owner-qualified or bare) is a declared value `struct`.
pub(crate) fn is_value_struct_name(type_value_kinds: &HashMap<String, bool>, name: &str) -> bool {
    if let Some(&is_val) = type_value_kinds.get(name) {
        return is_val;
    }
    if let Some((_, bare)) = name.rsplit_once("__") {
        if let Some(&is_val) = type_value_kinds.get(bare) {
            return is_val;
        }
    }
    false
}

/// Compose the 64-bit `flags` word passed to `rt_struct_alloc_typed(size, flags)`.
pub(crate) fn struct_alloc_flags(runtime_name: Option<&str>, is_value_struct: bool) -> i64 {
    let nominal = runtime_name
        .filter(|s| !s.is_empty())
        .map(|s| (struct_runtime_type_id(s) as u64) & RT_BASIC_TYPE_ID_MASK)
        .unwrap_or(0);
    let header = if is_value_struct {
        RT_BASIC_STRUCT_HEADER
    } else {
        RT_BASIC_CLASS_HEADER
    };
    (header | nominal) as i64
}

fn classify_struct_field_slot_kind(registry: Option<&crate::hir::TypeRegistry>, ty: TypeId) -> u64 {
    match ty {
        TypeId::I8
        | TypeId::I16
        | TypeId::I32
        | TypeId::I64
        | TypeId::U8
        | TypeId::U16
        | TypeId::U32
        | TypeId::U64
        | TypeId::CHAR => RT_SFIELD_RAW64,
        TypeId::BOOL => RT_SFIELD_BOOL,
        TypeId::F64 => RT_SFIELD_F64,
        TypeId::F32 => RT_SFIELD_F32,
        _ => match registry.and_then(|r| r.get(ty)) {
            Some(crate::hir::HirType::Int { .. }) | Some(crate::hir::HirType::Char) => RT_SFIELD_RAW64,
            Some(crate::hir::HirType::Bool) => RT_SFIELD_BOOL,
            Some(crate::hir::HirType::Float { bits: 32 }) => RT_SFIELD_F32,
            Some(crate::hir::HirType::Float { .. }) => RT_SFIELD_F64,
            Some(crate::hir::HirType::UnitType { repr, .. }) => classify_struct_field_slot_kind(registry, *repr),
            _ => RT_SFIELD_TAGGED,
        },
    }
}

/// Pack `alloc_bytes` together with `has_vtable` and per-field slot kinds into
/// the positive `i64` `size` word consumed by `rt_struct_alloc_typed`.
pub(crate) fn pack_value_struct_alloc_size(
    alloc_bytes: u64,
    has_vtable: bool,
    field_types: &[TypeId],
    registry: Option<&crate::hir::TypeRegistry>,
) -> i64 {
    if alloc_bytes == 0 || alloc_bytes > RT_STRUCT_SIZE_BYTES_MASK {
        return alloc_bytes as i64;
    }
    let mut layout = RT_STRUCT_LAYOUT_PRESENT_BIT;
    if has_vtable {
        layout |= RT_STRUCT_LAYOUT_HAS_VTABLE_BIT;
    }
    for (idx, &fty) in field_types.iter().take(RT_STRUCT_LAYOUT_MAX_FIELDS).enumerate() {
        let fkind = classify_struct_field_slot_kind(registry, fty) & 0x7;
        layout |= fkind << (3 + 3 * idx);
    }
    layout &= RT_STRUCT_LAYOUT_MASK;
    (alloc_bytes | (layout << RT_STRUCT_SIZE_LAYOUT_SHIFT) | RT_STRUCT_SIZE_HAS_LAYOUT_BIT) as i64
}

/// Return the host calling convention for host-only JIT/FFI entry points.
///
/// On Windows, Cranelift JIT-compiled code must use WindowsFastcall to match
/// the ABI that Rust `fn()` pointers expect. On other platforms, SystemV is used.
/// Cross-target code generation must use the owning module ISA instead.
pub fn platform_call_conv() -> CallConv {
    if cfg!(target_os = "windows") {
        CallConv::WindowsFastcall
    } else {
        CallConv::SystemV
    }
}

/// Body kind for outlined functions
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BodyKind {
    Actor,
    Generator,
    Future,
    Lambda,
}

/// Create a no-op body stub function. Returns the function ID.
/// This is used by both AOT and JIT when we don't yet outline a body_block.
pub fn create_body_stub<M: Module>(
    module: &mut M,
    ctx: &mut cranelift_codegen::Context,
    name: &str,
) -> Result<cranelift_module::FuncId, String> {
    let call_conv = module.isa().default_call_conv();
    let sig = Signature::new(call_conv);

    let func_id = module
        .declare_function(name, Linkage::Local, &sig)
        .map_err(|e| e.to_string())?;

    ctx.func.signature = Signature::new(call_conv);
    ctx.func.name = UserFuncName::user(0, func_id.as_u32());

    {
        let mut fb_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        let block = builder.create_block();
        builder.switch_to_block(block);
        builder.seal_block(block);
        builder.ins().return_(&[]);
        builder.finalize();
    }

    define_function_aligned(module, func_id, ctx).map_err(|e| e.to_string())?;
    module.clear_context(ctx);

    Ok(func_id)
}

/// Declare all functions in a MIR module to the Cranelift module.
/// Returns a map of function names to their FuncIds.
pub fn declare_functions<M: Module>(
    module: &mut M,
    functions: &[MirFunction],
) -> Result<std::collections::BTreeMap<String, cranelift_module::FuncId>, String> {
    let mut func_ids = std::collections::BTreeMap::new();

    for func in functions {
        // Skip if already declared (handles duplicate functions in MIR)
        if func_ids.contains_key(&func.name) {
            continue;
        }

        let sig = build_mir_signature(func, module.isa().default_call_conv());

        // Determine linkage:
        // - Extern functions (empty blocks) use Import linkage
        // - "main" is always exported for native binary compatibility
        // - Other functions use Export (public) or Local (private) based on visibility
        let linkage = if func.blocks.is_empty() {
            Linkage::Import
        } else if func.is_public() || func.name == "main" {
            Linkage::Export
        } else {
            Linkage::Local
        };

        let func_id = module
            .declare_function(&func.name, linkage, &sig)
            .map_err(|e| e.to_string())?;

        func_ids.insert(func.name.clone(), func_id);
    }

    Ok(func_ids)
}

/// `main` returns the process exit code as a C `int` (I32 in its signature);
/// every other user function returns I64. A caller that reads `main`'s
/// result as an i64 must read the i32 and sign-extend it (todo 1135).
pub fn returns_c_int_exit_code(name: &str) -> bool {
    name == "main"
}

/// Build a Cranelift signature for a MIR function.
///
/// Uses uniform I64 for all parameters and returns to match cross-module
/// import convention. All Simple values are i64-tagged at the ABI level,
/// and function body variables are declared as I64 (body.rs).
/// `adapt_args_to_signature` handles type conversions at call sites.
/// The caller supplies the target module convention, never the compiler host.
pub fn build_mir_signature(func: &MirFunction, call_conv: CallConv) -> Signature {
    let mut sig = Signature::new(call_conv);
    let runtime_param_types = crate::codegen::runtime_sffi::RUNTIME_FUNCS
        .iter()
        .find(|spec| spec.name == func.name)
        .and_then(|spec| {
            if spec.params.len() == func.params.len()
                && spec
                    .params
                    .iter()
                    .zip(func.params.iter())
                    .all(|(runtime_ty, param)| *runtime_ty == type_to_cranelift(param.ty))
            {
                Some(spec.params)
            } else {
                None
            }
        });

    // User functions use uniform I64 parameters for cross-module imports.
    // Pure-Simple runtime helpers may opt into exact runtime ABI parameters
    // when their declared Simple parameter types already match the runtime
    // table. This lets simple-core provide narrow ABI symbols like rt_enum_new.
    let implicit_local_params = implicit_local_param_slots(func);

    if let Some(params) = runtime_param_types {
        for param_ty in params {
            sig.params.push(AbiParam::new(*param_ty));
        }
    } else {
        for _ in 0..implicit_local_params {
            sig.params.push(AbiParam::new(types::I64));
        }
        for _param in &func.params {
            sig.params.push(AbiParam::new(types::I64));
        }
        if crate::codegen::jit_sandbox::is_sandbox_regfuel_body(func) {
            // Extra register argument: `reg_fuel`.
            sig.params.push(AbiParam::new(types::I64));
        }
    }

    // Return type: main() must return I32 for process exit code.
    // All other functions get I64 return — Simple semantics guarantee every
    // function returns a value (nil when no explicit return), and MIR
    // return_type is VOID for inferred-return functions.
    if returns_c_int_exit_code(&func.name) {
        sig.returns.push(AbiParam::new(types::I32));
    } else {
        let runtime_return = crate::codegen::runtime_sffi::RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == func.name)
            .and_then(|spec| spec.returns.first().copied());
        sig.returns.push(AbiParam::new(runtime_return.unwrap_or(types::I64)));
        if crate::codegen::jit_sandbox::is_sandbox_regfuel_body(func) {
            // Second return register: updated `fuel`.
            sig.returns.push(AbiParam::new(types::I64));
        }
    }

    sig
}

pub fn implicit_local_param_slots(func: &MirFunction) -> usize {
    let declared_slots = func.params.len() + func.locals.len();
    let mut max_local_index = None;
    for block in &func.blocks {
        for inst in &block.instructions {
            if let crate::mir::MirInst::LocalAddr { local_index, .. } = inst {
                max_local_index = Some(max_local_index.map_or(*local_index, |cur: usize| cur.max(*local_index)));
            }
        }
    }

    match max_local_index {
        Some(max_idx) if max_idx + 1 > declared_slots => (max_idx + 1) - declared_slots,
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{BlockId, VReg};

    fn param(name: &str, ty: TypeId) -> MirLocal {
        MirLocal {
            name: name.to_string(),
            ty,
            kind: LocalKind::Parameter,
            is_ghost: false,
        }
    }

    #[test]
    fn enum_runtime_type_id_reserves_builtins_and_matches_known_collision() {
        assert_eq!(enum_runtime_type_id("Result"), 0);
        assert_eq!(enum_runtime_type_id("Option"), 1);
        assert_ne!(enum_runtime_type_id("pkg.Result"), 0);
        assert_ne!(enum_runtime_type_id("pkg.Option"), 1);
        assert_eq!(
            enum_runtime_type_id("collision.Type175882"),
            enum_runtime_type_id("collision.Type255081")
        );
    }

    #[test]
    fn runtime_helper_uses_exact_params_when_simple_decl_matches_runtime_abi() {
        let mut func = MirFunction::new("rt_enum_new".to_string(), TypeId::I64, Visibility::Public);
        func.params.push(param("enum_id", TypeId::I32));
        func.params.push(param("discriminant", TypeId::I32));
        func.params.push(param("payload", TypeId::I64));

        let sig = build_mir_signature(&func, platform_call_conv());

        assert_eq!(sig.params[0].value_type, types::I32);
        assert_eq!(sig.params[1].value_type, types::I32);
        assert_eq!(sig.params[2].value_type, types::I64);
        assert_eq!(sig.returns[0].value_type, types::I64);
    }

    #[test]
    fn runtime_helper_keeps_uniform_params_when_simple_decl_does_not_match_runtime_abi() {
        let mut func = MirFunction::new("rt_enum_new".to_string(), TypeId::I64, Visibility::Public);
        func.params.push(param("enum_id", TypeId::I64));
        func.params.push(param("discriminant", TypeId::I64));
        func.params.push(param("payload", TypeId::I64));

        let sig = build_mir_signature(&func, platform_call_conv());

        assert_eq!(sig.params[0].value_type, types::I64);
        assert_eq!(sig.params[1].value_type, types::I64);
        assert_eq!(sig.params[2].value_type, types::I64);
        assert_eq!(sig.returns[0].value_type, types::I64);
    }

    #[test]
    fn outlined_lambda_preserves_user_params_after_ctx() {
        let mut func = MirFunction::new("main".to_string(), TypeId::I64, Visibility::Public);
        func.locals.push(MirLocal {
            name: "$lambda_param_a_hole".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Local,
            is_ghost: false,
        });
        func.locals.push(MirLocal {
            name: "$lambda_param_b_hole".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Local,
            is_ghost: false,
        });
        func.locals.push(MirLocal {
            name: "temp".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Local,
            is_ghost: false,
        });

        let body_block = func.new_block();
        func.block_mut(body_block).unwrap().instructions.extend([
            MirInst::LocalAddr {
                dest: VReg(10),
                local_index: 0,
            },
            MirInst::LocalAddr {
                dest: VReg(11),
                local_index: 1,
            },
            MirInst::LocalAddr {
                dest: VReg(12),
                local_index: 2,
            },
        ]);
        func.block_mut(body_block).unwrap().terminator = Terminator::Return(Some(VReg(10)));
        func.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ClosureCreate {
                dest: VReg(0),
                func_name: "main_outlined_1".to_string(),
                closure_size: 8,
                capture_offsets: vec![],
                capture_types: vec![],
                captures: vec![],
                lambda_params: vec![
                    LambdaParamBinding {
                        local_index: 0,
                        name: "a".to_string(),
                        ty: TypeId::I64,
                    },
                    LambdaParamBinding {
                        local_index: 1,
                        name: "b".to_string(),
                        ty: TypeId::I64,
                    },
                ],
                body_block: Some(body_block),
                return_type: crate::hir::TypeId::ANY,
            });

        let mut module = MirModule::new();
        module.functions.push(func);

        let expanded = expand_with_outlined(&module);
        let outlined = expanded.iter().find(|f| f.name == "main_outlined_1").unwrap();
        let param_names: Vec<_> = outlined.params.iter().map(|p| p.name.as_str()).collect();
        assert_eq!(param_names, vec!["ctx", "a", "b"]);

        let local_indices: Vec<_> = outlined
            .block(body_block)
            .unwrap()
            .instructions
            .iter()
            .filter_map(|inst| match inst {
                MirInst::LocalAddr { local_index, .. } => Some(*local_index),
                _ => None,
            })
            .collect();
        assert_eq!(local_indices, vec![1, 2, 5]);
    }

    #[test]
    fn outlined_lambda_maps_captured_parent_param_and_local_to_closure_slots() {
        let mut func = MirFunction::new("main".to_string(), TypeId::I64, Visibility::Public);
        func.params.push(param("seed_param", TypeId::I64));
        func.locals.push(MirLocal {
            name: "seed_local".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Local,
            is_ghost: false,
        });

        let body_block = func.new_block();
        func.block_mut(body_block).unwrap().instructions.extend([
            MirInst::LocalAddr {
                dest: VReg(10),
                local_index: 0,
            },
            MirInst::LocalAddr {
                dest: VReg(11),
                local_index: 1,
            },
        ]);
        func.block_mut(body_block).unwrap().terminator = Terminator::Return(Some(VReg(10)));
        func.block_mut(BlockId(0)).unwrap().instructions.extend([
            MirInst::LocalAddr {
                dest: VReg(20),
                local_index: 0,
            },
            MirInst::Load {
                dest: VReg(21),
                addr: VReg(20),
                ty: TypeId::I64,
            },
            MirInst::LocalAddr {
                dest: VReg(22),
                local_index: 1,
            },
            MirInst::Load {
                dest: VReg(23),
                addr: VReg(22),
                ty: TypeId::I64,
            },
            MirInst::ClosureCreate {
                dest: VReg(0),
                func_name: "main_outlined_1".to_string(),
                closure_size: 24,
                capture_offsets: vec![8, 16],
                capture_types: vec![TypeId::I64, TypeId::I64],
                captures: vec![VReg(21), VReg(23)],
                lambda_params: vec![],
                body_block: Some(body_block),
                return_type: crate::hir::TypeId::ANY,
            },
        ]);

        let mut module = MirModule::new();
        module.functions.push(func);

        let expanded = expand_with_outlined(&module);
        let outlined = expanded.iter().find(|f| f.name == "main_outlined_1").unwrap();
        let meta = outlined.outlined_bodies.get(&body_block).unwrap();
        assert!(meta.is_lambda);
        assert_eq!(meta.lambda_capture_local_indices, vec![2, 3]);
        let local_names: Vec<_> = outlined.locals.iter().map(|local| local.name.as_str()).collect();
        assert_eq!(
            local_names,
            vec!["seed_local", "$lambda_capture_0", "$lambda_capture_1"]
        );

        let local_indices: Vec<_> = outlined
            .block(body_block)
            .unwrap()
            .instructions
            .iter()
            .filter_map(|inst| match inst {
                MirInst::LocalAddr { local_index, .. } => Some(*local_index),
                _ => None,
            })
            .collect();
        assert_eq!(local_indices, vec![2, 3]);
    }
}

/// Return a function address for an outlined MIR block.
///
/// Panics if the function is not declared in func_ids.
pub fn get_func_block_addr<M: Module>(
    func_ids: &super::func_id_table::FuncIdTable,
    module: &mut M,
    parent_name: &str,
    block: crate::mir::BlockId,
    builder: &mut FunctionBuilder,
) -> cranelift_codegen::ir::Value {
    let name = format!("{}_outlined_{}", parent_name, block.0);
    let func_id = *func_ids
        .get(&name)
        .unwrap_or_else(|| panic!("outlined function {name} not declared"));
    let func_ref = module.declare_func_in_func(func_id, builder.func);
    builder.ins().func_addr(types::I64, func_ref)
}

/// Extract body kind from a MIR instruction if it creates an outlined body
pub fn get_body_kind(
    inst: &MirInst,
) -> Option<(
    crate::mir::BlockId,
    BodyKind,
    Vec<LambdaParamBinding>,
    Vec<crate::mir::VReg>,
    crate::hir::TypeId,
)> {
    let any = crate::hir::TypeId::ANY;
    match inst {
        MirInst::ActorSpawn { body_block, .. } => Some((*body_block, BodyKind::Actor, Vec::new(), Vec::new(), any)),
        MirInst::GeneratorCreate { body_block, .. } => {
            Some((*body_block, BodyKind::Generator, Vec::new(), Vec::new(), any))
        }
        MirInst::FutureCreate { body_block, .. } => Some((*body_block, BodyKind::Future, Vec::new(), Vec::new(), any)),
        MirInst::ClosureCreate {
            body_block: Some(bb),
            lambda_params,
            captures,
            return_type,
            ..
        } => Some((
            *bb,
            BodyKind::Lambda,
            lambda_params.clone(),
            captures.clone(),
            *return_type,
        )),
        _ => None,
    }
}

/// Expand MIR module with outlined functions for each body_block use.
///
/// This is used by both AOT and JIT backends to handle actors, generators, and futures
/// by extracting their body blocks into separate functions.
pub fn expand_with_outlined(mir: &MirModule) -> Vec<MirFunction> {
    expand_with_outlined_consuming(mir.functions.clone())
}

/// Consume `functions` and append outlined actor/generator/future/lambda bodies
/// without duplicating the entire input `Vec<MirFunction>`.
pub fn expand_with_outlined_consuming(mut functions: Vec<MirFunction>) -> Vec<MirFunction> {
    let orig_len = functions.len();
    let mut seen = HashSet::new();

    for idx in 0..orig_len {
        let has_outlined = functions[idx]
            .blocks
            .iter()
            .any(|b| b.instructions.iter().any(|inst| get_body_kind(inst).is_some()));
        if !has_outlined {
            continue;
        }
        let func = functions[idx].clone();
        // Liveness only matters for functions that own an outlined body;
        // computing it for all ~4,300 JIT functions cost ~150 ms of startup.
        let mut live_ins_map = None;
        for block in &func.blocks {
            for (inst_index, inst) in block.instructions.iter().enumerate() {
                if let Some((body_block, kind, lambda_params, capture_regs, lambda_return_type)) = get_body_kind(inst) {
                    let name = format!("{}_outlined_{}", func.name, body_block.0);
                    if seen.contains(&name) {
                        continue;
                    }
                    seen.insert(name.clone());
                    let capture_local_indices = if kind == BodyKind::Lambda {
                        lambda_capture_local_indices(block, inst_index, &capture_regs)
                    } else {
                        Vec::new()
                    };

                    // Create outlined function from parent
                    let outlined = create_outlined_function(
                        &func,
                        &name,
                        body_block,
                        kind,
                        &lambda_params,
                        &capture_local_indices,
                        live_ins_map.get_or_insert_with(|| func.compute_live_ins()),
                        &mut functions,
                        lambda_return_type,
                    );
                    functions.push(outlined);
                }
            }
        }
    }
    functions
}

/// Create an outlined function from a parent function's body block
fn create_outlined_function(
    func: &MirFunction,
    name: &str,
    body_block: crate::mir::BlockId,
    kind: BodyKind,
    lambda_params: &[LambdaParamBinding],
    capture_local_indices: &[usize],
    live_ins_map: &std::collections::HashMap<crate::mir::BlockId, std::collections::HashSet<crate::mir::VReg>>,
    functions: &mut [MirFunction],
    lambda_return_type: crate::hir::TypeId,
) -> MirFunction {
    let original_param_count = func.params.len();
    let mut outlined = func.clone();
    outlined.name = name.to_string();
    outlined.visibility = Visibility::Private;
    outlined.entry_block = body_block;
    outlined.return_type = match kind {
        BodyKind::Generator | BodyKind::Future => crate::hir::TypeId::I64,
        // A lambda's outlined function must DECLARE the type it actually
        // returns. Hardcoding I64 made every f64-bodied lambda's Cranelift
        // signature disagree with the value its `Return` terminator produces,
        // and disagree again with the `IndirectCall` signature built from
        // `return_type` at the call site — the two halves of the same lie that
        // forced the previous closure-ABI attempt to be reverted.
        // One rule, shared with MIR lowering of a `return` inside the body.
        BodyKind::Lambda => crate::codegen::lambda_outlined_return_type(lambda_return_type),
        BodyKind::Actor => crate::hir::TypeId::VOID,
    };
    outlined.outlined_bodies.clear();
    outlined.retain_reachable_from(body_block);

    // Only strip returns for actors (void bodies)
    if kind == BodyKind::Actor {
        for b in &mut outlined.blocks {
            if let Terminator::Return(Some(_)) = b.terminator {
                b.terminator = Terminator::Return(None);
            }
        }
    }

    // Set parameters based on body kind
    if kind == BodyKind::Generator {
        outlined.params.clear();
        outlined.params.push(MirLocal {
            name: "generator".to_string(),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
    } else if kind == BodyKind::Lambda {
        outlined.params.clear();
        outlined.params.push(MirLocal {
            name: "ctx".to_string(),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        for param in lambda_params {
            outlined.params.push(MirLocal {
                name: param.name.clone(),
                ty: param.ty,
                kind: LocalKind::Parameter,
                is_ghost: false,
            });
        }
        let lambda_capture_local_indices = rewrite_lambda_local_indices(
            &mut outlined,
            original_param_count,
            lambda_params,
            capture_local_indices,
        );
        set_lambda_capture_metadata(
            &mut outlined,
            body_block,
            &name,
            kind,
            &live_ins_map,
            &lambda_capture_local_indices,
            lambda_return_type,
            functions,
            &func.name,
        );
    } else {
        if matches!(kind, BodyKind::Future | BodyKind::Actor) {
            outlined.params.clear();
        }
        outlined.params.push(MirLocal {
            name: "ctx".to_string(),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        if kind == BodyKind::Actor && original_param_count != 1 {
            // Actor entry takes a single `ctx` parameter (`extern "C" fn(*const u8)`).
            // Shift local slots (`>= original_param_count`) so LocalAddr matches
            // `outlined.params.len() == 1`.
            for block in &mut outlined.blocks {
                for inst in &mut block.instructions {
                    if let MirInst::LocalAddr { local_index, .. } = inst {
                        if *local_index >= original_param_count {
                            *local_index = 1 + (*local_index - original_param_count);
                        }
                    }
                }
            }
        }
    }

    // Compute and record live-ins
    let mut live_ins: Vec<_> = live_ins_map
        .get(&body_block)
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .collect();
    live_ins.sort_by_key(|v| v.0);

    if kind != BodyKind::Lambda {
        // Update original function's metadata
        if let Some(orig) = functions.iter_mut().find(|f| f.name == func.name) {
            orig.outlined_bodies.insert(
                body_block,
                crate::mir::OutlinedBody {
                    name: name.to_string(),
                    live_ins: live_ins.clone(),
                    frame_slots: None,
                    is_lambda: false,
                    lambda_capture_local_indices: Vec::new(),
                    lambda_returns_bool: false,
                },
            );
        }

        // Set metadata on outlined function
        outlined.outlined_bodies.insert(
            body_block,
            crate::mir::OutlinedBody {
                name: name.to_string(),
                live_ins: live_ins.clone(),
                frame_slots: None,
                is_lambda: false,
                lambda_capture_local_indices: Vec::new(),
                lambda_returns_bool: false,
            },
        );
    }

    // Handle generator lowering
    if kind == BodyKind::Generator {
        let lowered = lower_generator(&outlined, body_block);
        let slots = lowered
            .states
            .iter()
            .map(|s| s.live_after_yield.len())
            .max()
            .unwrap_or(0);

        // Update frame_slots in original
        if let Some(orig) = functions.iter_mut().find(|f| f.name == func.name) {
            if let Some(meta) = orig.outlined_bodies.get_mut(&body_block) {
                meta.frame_slots = Some(slots);
            }
        }

        let mut lowered_func = lowered.rewritten;
        if let Some(meta) = lowered_func.outlined_bodies.get_mut(&body_block) {
            meta.frame_slots = Some(slots);
        }
        lowered_func
    } else {
        outlined
    }
}

fn rewrite_lambda_local_indices(
    outlined: &mut MirFunction,
    original_param_count: usize,
    lambda_params: &[LambdaParamBinding],
    capture_local_indices: &[usize],
) -> Vec<usize> {
    let lambda_param_map: HashMap<usize, usize> = lambda_params
        .iter()
        .enumerate()
        .map(|(i, param)| (param.local_index, i + 1))
        .collect();
    let new_param_count = lambda_params.len() + 1;
    let original_local_count = outlined.locals.len();
    let capture_map: HashMap<usize, usize> = capture_local_indices
        .iter()
        .enumerate()
        .map(|(i, local_index)| (*local_index, new_param_count + original_local_count + i))
        .collect();

    for (i, _local_index) in capture_local_indices.iter().enumerate() {
        outlined.locals.push(MirLocal {
            name: format!("$lambda_capture_{i}"),
            ty: crate::hir::TypeId::I64,
            kind: LocalKind::Local,
            is_ghost: false,
        });
    }

    for block in &mut outlined.blocks {
        for inst in &mut block.instructions {
            if let MirInst::LocalAddr { local_index, .. } = inst {
                if let Some(mapped) = lambda_param_map.get(local_index) {
                    *local_index = *mapped;
                } else if let Some(mapped) = capture_map.get(local_index) {
                    *local_index = *mapped;
                } else if *local_index >= original_param_count {
                    *local_index = new_param_count + (*local_index - original_param_count);
                }
            }
        }
    }
    capture_local_indices
        .iter()
        .filter_map(|local_index| capture_map.get(local_index).copied())
        .collect()
}

fn lambda_capture_local_indices(
    block: &crate::mir::MirBlock,
    closure_inst_index: usize,
    capture_regs: &[crate::mir::VReg],
) -> Vec<usize> {
    let mut addr_to_local = HashMap::new();
    let mut load_to_local = HashMap::new();
    for inst in block.instructions.iter().take(closure_inst_index) {
        match inst {
            MirInst::LocalAddr { dest, local_index } => {
                addr_to_local.insert(*dest, *local_index);
            }
            MirInst::Load { dest, addr, .. } => {
                if let Some(local_index) = addr_to_local.get(addr) {
                    load_to_local.insert(*dest, *local_index);
                }
            }
            // Todo 1139: a capture snapshotted at creation is the private
            // `rt_array_copy` / `rt_dict_copy` / `AggregateCopy` of the local's load; it still seats that local.
            MirInst::Call {
                dest: Some(dest),
                target,
                args,
            } if matches!(target.name(), "rt_array_copy" | "rt_dict_copy") && args.len() == 1 => {
                if let Some(local_index) = load_to_local.get(&args[0]).copied() {
                    load_to_local.insert(*dest, local_index);
                }
            }
            MirInst::AggregateCopy { dest, src, .. } => {
                if let Some(local_index) = load_to_local.get(src).copied() {
                    load_to_local.insert(*dest, local_index);
                }
            }
            _ => {}
        }
    }
    capture_regs
        .iter()
        .filter_map(|reg| load_to_local.get(reg).copied())
        .collect()
}

fn set_lambda_capture_metadata(
    outlined: &mut MirFunction,
    body_block: crate::mir::BlockId,
    name: &str,
    kind: BodyKind,
    live_ins_map: &std::collections::HashMap<crate::mir::BlockId, std::collections::HashSet<crate::mir::VReg>>,
    lambda_capture_local_indices: &[usize],
    lambda_return_type: crate::hir::TypeId,
    functions: &mut [MirFunction],
    original_func_name: &str,
) {
    let mut live_ins: Vec<_> = live_ins_map
        .get(&body_block)
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .collect();
    live_ins.sort_by_key(|v| v.0);

    let meta = crate::mir::OutlinedBody {
        name: name.to_string(),
        live_ins,
        frame_slots: None,
        is_lambda: kind == BodyKind::Lambda,
        lambda_capture_local_indices: lambda_capture_local_indices.to_vec(),
        lambda_returns_bool: kind == BodyKind::Lambda && lambda_return_type == crate::hir::TypeId::BOOL,
    };
    if let Some(orig) = functions.iter_mut().find(|f| f.name == original_func_name) {
        orig.outlined_bodies.insert(body_block, meta.clone());
    }
    outlined.outlined_bodies.insert(body_block, meta);
}
