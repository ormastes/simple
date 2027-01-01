//! Function call instruction compilation.
//!
//! Handles all forms of function calls: user-defined, runtime SFFI, and built-in functions.

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{types, Block, InstBuilder, MemFlags, Value};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{Linkage, Module};

use crate::codegen::runtime_sffi::RUNTIME_FUNCS;
use crate::hir::TypeId;
use crate::mir::{CallTarget, VReg};

use super::core::{compile_builtin_io_call, vreg_is_signed};
use super::helpers::{
    adapted_call, array_cap_i64, array_items_base, array_len_i64, call_runtime_0, call_runtime_1, call_runtime_2,
    call_runtime_3, create_cstring_constant, decode_byte_from_slot, emit_runtime_error_report, get_vreg_or_default,
    inline_runtime_array_len_value, inline_runtime_len_value, jit_reports_runtime_errors, store_array_len,
    string_cp_len_ref, tuple_len_ref,
};
use super::{InstrContext, InstrResult};

/// Check if a function name is a profiler function (to avoid recursive instrumentation)
/// Bitcast call args that are F32/F64 per MIR `vreg_types` but arrive as
/// Cranelift I64 (cross-block floats travel as raw f64 bits in i64) back to
/// f64 before signature adaptation. Without this, `adapt_value_to_type`'s
/// int→float arm value-converts the raw bits (`math_sqrt(dist_sq)` became
/// sqrt(4.6e18) in the physics narrowphase). Safe for i64 params too: the
/// float→i64 adaptation arm bitcasts back, round-tripping the exact bits.
fn reinterpret_float_bit_args<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    args: &[VReg],
    arg_vals: Vec<Value>,
) -> Vec<Value> {
    arg_vals
        .into_iter()
        .enumerate()
        .map(|(i, v)| {
            if args
                .get(i)
                .is_some_and(|vreg| matches!(ctx.vreg_types.get(vreg).copied(), Some(TypeId::F64) | Some(TypeId::F32)))
                && builder.func.dfg.value_type(v) == types::I64
            {
                builder.ins().bitcast(types::F64, MemFlags::new(), v)
            } else {
                v
            }
        })
        .collect()
}

fn is_profiler_function(name: &str) -> bool {
    name.starts_with("rt_profiler_")
}

fn linkage_is_defined_local(linkage: Option<Linkage>) -> bool {
    linkage.is_some_and(|linkage| linkage != Linkage::Import)
}

fn has_defined_local_function<M: Module>(ctx: &InstrContext<'_, M>, name: &str) -> bool {
    let Some(&func_id) = ctx.func_ids.get(name) else {
        return false;
    };
    linkage_is_defined_local(Some(crate::codegen::xlate_view::func_decl_linkage_params(&*ctx.module, func_id).0))
}

/// Pure predicate for [`has_imported_user_function`]: `true` when
/// `func_name` resolves to an explicitly imported user-defined function (via
/// per-module `use_map` or an already-mangled symbol in `fn_arities`) rather
/// than an unmangled runtime/extern symbol.
fn is_imported_user_function_target(
    func_name: &str,
    use_map: &std::collections::HashMap<String, String>,
    fn_arities: &std::collections::HashMap<String, usize>,
    has_runtime_symbol: impl Fn(&str) -> bool,
) -> bool {
    let is_mangled_user_target = |candidate: &str| -> bool {
        let base = strip_call_module_prefix(candidate);
        if candidate == base || candidate.starts_with("__") {
            return false;
        }
        let sanitized = if candidate.contains('.') {
            std::borrow::Cow::Owned(candidate.replace('.', "_dot_"))
        } else {
            std::borrow::Cow::Borrowed(candidate)
        };
        fn_arities.contains_key(sanitized.as_ref())
            || (!base.starts_with("rt_") && !has_runtime_symbol(candidate))
    };

    let resolved = use_map.get(func_name).map(|s| s.as_str()).or_else(|| {
        let dot_pos = func_name.rfind('.')?;
        let type_name = &func_name[..dot_pos];
        let method = &func_name[dot_pos + 1..];
        let dunder = format!("{type_name}__{method}");
        use_map
            .get(&dunder)
            .or_else(|| {
                let lower = format!("{}_{}", type_name.to_lowercase(), method);
                use_map.get(&lower)
            })
            .map(|s| s.as_str())
    });

    if let Some(target) = resolved {
        return target != func_name && is_mangled_user_target(target);
    }
    is_mangled_user_target(func_name)
}

/// Returns `true` when `func_name` resolves to an explicitly imported
/// user-defined function (via per-module `use_map` or an already-mangled
/// cross-module symbol registered in `fn_arities`) rather than a runtime/extern
/// symbol. Global `import_map` is excluded so an unrelated module's symbol
/// cannot shadow builtins or runtime tables.
/// Bug: imported_function_loses_to_seed_name_list_2026-12-25
fn has_imported_user_function<M: Module>(ctx: &InstrContext<'_, M>, func_name: &str) -> bool {
    is_imported_user_function_target(func_name, ctx.use_map, ctx.fn_arities, |name| {
        ctx.runtime_funcs.contains_key(name)
    })
}

fn compile_user_function_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    func_name: &str,
    args: &[VReg],
    callee_id: cranelift_module::FuncId,
) -> InstrResult<()> {
    if !is_profiler_function(func_name) {
        emit_profiler_call(ctx, builder, func_name)?;
    }
    let callee_ref = ctx.module.declare_func_in_func(callee_id, builder.func);
    let arg_vals: Vec<_> = args.iter().map(|a| get_vreg_or_default(ctx, builder, a)).collect();
    let mut arg_vals = reinterpret_float_bit_args(ctx, builder, args, arg_vals);
    let mut arg_signed: Vec<Option<bool>> = args.iter().map(|arg| super::core::vreg_is_signed(ctx, *arg)).collect();
    let regfuel_self_call = if let (Some(fuel_var), true) = (ctx.sandbox_fuel_var, ctx.sandbox_regfuel_body) {
        if func_name == ctx.func.name {
            arg_vals.push(builder.use_var(fuel_var));
            arg_signed.push(Some(true));
            Some(fuel_var)
        } else {
            None
        }
    } else {
        None
    };
    let arg_vals = adapt_args_to_signature_with_signedness(builder, callee_ref, arg_vals, Some(&arg_signed));
    let proven_factory = dest.and_then(|d| {
        ctx.func.fresh_closure_call_ids.as_ref()?.get(&d).copied().filter(|(id, _)| {
            *id == callee_id.as_u32() && ctx.closure_release_plan.dead_closures.contains(&d)
        })
    });
    let result = if let (Some((_, Some(len))), [array], true) =
        (proven_factory, arg_vals.as_slice(), jit_reports_runtime_errors(ctx))
    {
        let deferred_copy = dest.and_then(|d| ctx.func.deferred_reader_copies.get(&d).copied());
        // The generic call remains authoritative for a failed literal, packed
        // slots, a paused scope, or an allocation failure.
        let mut sig = ctx.module.make_signature();
        let word = cranelift_codegen::ir::AbiParam::new(types::I64);
        sig.params.extend([word, word]);
        sig.returns.push(word);
        let sig = builder.import_signature(sig);
        let constructor = builder
            .ins()
            .iconst(types::I64, simple_runtime::value::jit_literal_index_reader as *const () as usize as i64);
        let len = builder.ins().iconst(types::I64, i64::from(len));
        let attempt = builder.ins().call_indirect(sig, constructor, &[*array, len]);
        let handle = builder.inst_results(attempt)[0];
        let accepted = builder
            .ins()
            .icmp_imm(IntCC::NotEqual, handle, simple_runtime::value::RuntimeValue::NIL.to_raw() as i64);
        let fallback = builder.create_block();
        let done = builder.create_block();
        builder.append_block_param(done, types::I64);
        if deferred_copy.is_some() {
            builder.append_block_param(done, types::I64);
            let zero = builder.ins().iconst(types::I64, 0);
            builder.ins().brif(accepted, done, &[handle, zero], fallback, &[]);
        } else {
            builder.ins().brif(accepted, done, &[handle], fallback, &[]);
        }
        builder.switch_to_block(fallback);
        builder.seal_block(fallback);
        let (generic, fallback_copy_val) = if deferred_copy.is_some() {
            let copy_val = call_runtime_1(ctx, builder, "rt_array_copy", *array);
            let call = adapted_call(builder, callee_ref, &[copy_val]);
            (builder.inst_results(call)[0], Some(copy_val))
        } else {
            let call = adapted_call(builder, callee_ref, &arg_vals);
            (builder.inst_results(call)[0], None)
        };
        if let Some(copy_val) = fallback_copy_val {
            builder.ins().jump(done, &[generic, copy_val]);
        } else {
            builder.ins().jump(done, &[generic]);
        }
        builder.switch_to_block(done);
        builder.seal_block(done);
        let done_params = builder.block_params(done);
        let chosen = done_params[0];
        let merged_fallback_copy = deferred_copy.and_then(|(_, _, can_free)| can_free.then(|| done_params[1]));
        if let Some(d) = dest {
            let free_source = ctx.func.dead_reader_sources.contains(d);
            if free_source || merged_fallback_copy.is_some() {
                ctx.reader_sources.insert(
                    *d,
                    super::ReaderSourceCleanup {
                        source: *array,
                        accepted,
                        free_source,
                        fallback_copy: merged_fallback_copy,
                    },
                );
            }
        }
        Some(chosen)
    } else {
        let call = adapted_call(builder, callee_ref, &arg_vals);
        let call_results = builder.inst_results(call);
        let primary = call_results.first().copied();
        if let Some(fuel_var) = regfuel_self_call {
            if let Some(&updated_fuel) = call_results.get(1) {
                builder.def_var(fuel_var, updated_fuel);
            }
        }
        primary
    };
    if let (Some(d), Some(handle), Some(_)) = (dest, result, proven_factory) {
        let unscoped = call_runtime_1(ctx, builder, "rt_closure_unscoped", handle);
        ctx.closure_create_unscoped.insert(*d, unscoped);
    }
    if !is_profiler_function(func_name) {
        emit_profiler_return(ctx, builder)?;
    }
    if let Some(d) = dest {
        let value = result.unwrap_or_else(|| builder.ins().iconst(types::I64, 0));
        ctx.vreg_values.insert(*d, value);
    }
    Ok(())
}

fn is_cross_module_data_export<M: Module>(ctx: &InstrContext<'_, M>, raw_name: &str, resolved_name: &str) -> bool {
    ctx.data_exports.contains(raw_name)
        || ctx.data_exports.contains(resolved_name)
        || ctx.data_exports.contains(&resolved_name.replace('.', "_dot_"))
}

fn inline_numeric_arg(builder: &mut FunctionBuilder, value: Value) -> Value {
    let zero = builder.ins().iconst(types::I64, 0);
    let eight = builder.ins().iconst(types::I64, 8);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let tag = builder.ins().band(value, tag_mask);
    let is_int_tag = builder.ins().icmp(IntCC::Equal, tag, zero);
    let is_tagged_payload = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, value, eight);
    let is_tagged_int = builder.ins().band(is_int_tag, is_tagged_payload);
    let payload = builder.ins().sshr_imm(value, 3);
    builder.ins().select(is_tagged_int, payload, value)
}

/// Type-aware variant of [`inline_numeric_arg`]: a VReg whose MIR type is a
/// known scalar integer is a RAW machine integer, so skip the tagged-int
/// heuristic — it false-positives on any raw value that is a multiple of 8
/// (e.g. color 0xFF202020 written through `[u32]` set arrived as value>>3,
/// blanking the engine3d framebuffer clear).
fn inline_numeric_arg_typed<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    vreg: VReg,
    value: Value,
) -> Value {
    if vreg_is_signed(ctx, vreg).is_some() {
        return value;
    }
    inline_numeric_arg(builder, value)
}

// create_cstring_constant is now imported from helpers

/// Emit profiler call/return instrumentation around a function call.
/// Only emits if profiling is active at codegen time (zero overhead when off).
fn emit_profiler_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
) -> InstrResult<()> {
    if !crate::runtime_profile::is_profiling_active() {
        return Ok(());
    }
    if let Some(&record_call_id) = ctx.runtime_funcs.get("rt_profiler_record_call") {
        let name_ptr = create_cstring_constant(ctx, builder, func_name)?;
        let record_call_ref = ctx.module.declare_func_in_func(record_call_id, builder.func);
        let adapted = adapt_args_to_signature(builder, record_call_ref, vec![name_ptr]);
        adapted_call(builder, record_call_ref, &adapted);
    }
    Ok(())
}

#[cfg(test)]
#[path = "fam_abi_tests.rs"]
mod fam_abi_tests;

#[cfg(test)]
mod tests {
    use cranelift_module::Linkage;

    use super::{
        boxed_text_arg_indices, boxed_text_copy_freed_after_call, linkage_is_defined_local, sffi_alias_target, sffi_alias_target_shadowed,
        strip_call_module_prefix, text_arg_indices,
    };

    /// A flattened private helper named `_i64` must not decay to the `i64`
    /// builtin (every engine2d `_i64(width)` returned 0 under the JIT).
    #[test]
    fn module_prefix_strip_keeps_leading_underscores_of_the_bare_name() {
        assert_eq!(strip_call_module_prefix("__spl_flat_a_spl_2f38f839801620b5___i64"), "_i64");
        assert_eq!(strip_call_module_prefix("__spl_flat_a_spl_2f38f839801620b5____priv"), "__priv");
        assert_eq!(strip_call_module_prefix("compiler__driver__driver_types__rt_file_read_text"), "rt_file_read_text");
        assert_eq!(strip_call_module_prefix("mod___x"), "_x");
    }

    /// Everything without a mid-string underscore run of 3+ keeps the old
    /// `rsplit_once("__")` result.
    #[test]
    fn module_prefix_strip_matches_rsplit_once_elsewhere() {
        for name in [
            "rt_len",
            "_i64",
            "widen",
            "__module_init",
            "__module_init_dynamic",
            "a__b__c",
            "compiler__x__rt_value_int",
            "__simple_runtime_init",
        ] {
            let old = name.rsplit_once("__").map(|(_, t)| t).unwrap_or(name);
            assert_eq!(strip_call_module_prefix(name), old, "{name}");
        }
    }

    /// doc/08_tracking/bug/module_fn_shadowed_by_builtin_name_2026-08-21.md:
    /// a module-level `fn len(xs)` must not be replaced by `rt_len` in the JIT.
    #[test]
    fn user_defined_function_wins_over_builtin_alias() {
        assert_eq!(sffi_alias_target_shadowed("len", false), Some("rt_len"));
        assert_eq!(sffi_alias_target_shadowed("len", true), None);
        assert_eq!(sffi_alias_target_shadowed("to_string", true), None);
        // Process-control names ignore the gate entirely.
        for name in crate::interpreter::PRELUDE_UNSHADOWABLE {
            assert_eq!(sffi_alias_target_shadowed(name, true), sffi_alias_target(name));
        }
        // Names with no alias are unaffected either way.
        assert_eq!(sffi_alias_target_shadowed("freeze", false), None);
    }

    #[test]
    fn imported_user_function_wins_over_builtin_and_runtime_tables() {
        let mut use_map = std::collections::HashMap::new();
        let mut fn_arities = std::collections::HashMap::new();
        use_map.insert("parse_int".to_string(), "std__common__x__length__parse_int".to_string());
        fn_arities.insert("std__common__x__length__parse_int".to_string(), 1);
        use_map.insert("common__parse_int".to_string(), "std__common__x__length__parse_int".to_string());
        use_map.insert("len".to_string(), "my_mod__len".to_string());
        fn_arities.insert("my_mod__len".to_string(), 1);
        use_map.insert("println".to_string(), "my_mod__println".to_string());
        fn_arities.insert("my_mod__println".to_string(), 1);
        use_map.insert("rt_string_len".to_string(), "my_mod__rt_string_len".to_string());
        fn_arities.insert("my_mod__rt_string_len".to_string(), 1);
        use_map.insert("contains".to_string(), "my_mod__contains".to_string());
        fn_arities.insert("my_mod__contains".to_string(), 2);
        // Extern runtime declarations stay unmangled (`name -> name`) or have no fn_arities row.
        use_map.insert("rt_file_read_text".to_string(), "rt_file_read_text".to_string());
        use_map.insert("sffi_env_get_i64".to_string(), "rt_env_get_i64".to_string());

        let is_rt = |name: &str| matches!(name, "rt_file_read_text" | "rt_env_get_i64" | "rt_string_len");
        let check = |name: &str| super::is_imported_user_function_target(name, &use_map, &fn_arities, is_rt);

        assert!(check("parse_int"));
        assert!(check("common.parse_int"));
        assert!(check("std__common__x__length__parse_int"));
        assert!(check("len"));
        assert!(check("println"));
        assert!(check("rt_string_len"));

        // Bare method name in `use_map` must NOT hijack dotted receiver calls.
        assert!(!check("ALPHA_LOWER.contains"));
        assert!(!check("other.parse_int"));
        // Unbound names (even if present in a global import_map) do not shadow.
        assert!(!check("other_println"));
        assert!(!check("rt_file_read_text"));
        assert!(!check("compiler__driver__rt_file_read_text"));
        assert!(!check("sffi_env_get_i64"));
        assert!(!check("to_string"));
        assert!(!check("__module_init_foo"));
    }

    #[test]
    fn private_provider_text_crosses_as_pointer_and_length() {
        for (name, texts, machine_args) in [
            ("rt_shared_parse_cell_read_v1", &[0][..], 3),
            ("rt_cache_daemon_route_v1", &[0][..], 2),
            ("rt_cache_daemon_serve_v1", &[0][..], 2),
            ("rt_counterpart_open", &[0, 1][..], 4),
            ("rt_counterpart_probe_abi", &[0][..], 3),
            ("rt_counterpart_invoke", &[1, 2][..], 5),
        ] {
            assert_eq!(text_arg_indices(name), Some(texts), "{name}");
            let spec = crate::codegen::runtime_sffi::RUNTIME_FUNCS.iter().find(|spec| spec.name == name);
            assert_eq!(spec.map(|spec| spec.params.len()), Some(machine_args), "{name}");
        }
    }

    #[test]
    fn atomic_publication_retains_tagged_text_and_scalar_mode() {
        assert_eq!(boxed_text_arg_indices("rt_file_atomic_write"), Some(&[0, 1][..]));
        assert_eq!(boxed_text_arg_indices("rt_file_atomic_write_mode"), Some(&[0, 1][..]));
        assert!(!boxed_text_arg_indices("rt_file_atomic_write_mode").unwrap().contains(&2));
        assert_eq!(boxed_text_arg_indices("other.rt_file_atomic_write"), None);
        assert_eq!(boxed_text_arg_indices("other.rt_file_atomic_write_mode"), None);
        assert_eq!(boxed_text_arg_indices("rt_file_atomic_write_mode_extra"), None);
        assert_eq!(boxed_text_arg_indices("rt_path_normalize"), Some(&[0][..]));
        assert_eq!(boxed_text_arg_indices("rt_string_builder_push"), Some(&[1][..]));
    }

    #[test]
    fn string_builder_push_boxes_only_its_text_argument() {
        assert_eq!(boxed_text_arg_indices("rt_string_builder_push"), Some(&[1][..]));
        assert_eq!(boxed_text_arg_indices("rt_string_builder_finish"), None);
        assert_eq!(boxed_text_arg_indices("rt_print_str"), None);
    }

    #[test]
    fn only_the_string_builder_push_copy_is_freed_after_the_call() {
        assert!(boxed_text_copy_freed_after_call("rt_string_builder_push"));
        for name in ["rt_path_normalize", "rt_pty_write", "rt_file_atomic_write", "rt_string_builder_finish"] {
            assert!(!boxed_text_copy_freed_after_call(name), "{name}");
        }
    }

    #[test]
    fn secure_staging_expands_both_text_arguments_to_ptr_len_pairs() {
        for name in ["rt_secure_temp_dir", "rt_file_publish_noreplace"] {
            assert_eq!(text_arg_indices(name), Some(&[0, 1][..]), "{name}");
        }
    }

    #[test]
    fn secure_temp_dir_split_setters_take_one_boxed_text_value() {
        // Seed-vintage independent ABI: no (ptr, len) expansion row, so the
        // boxed RuntimeValue crosses as one word in every seed.
        for name in [
            "rt_secure_temp_dir_set_parent",
            "rt_secure_temp_dir_set_prefix",
            "rt_secure_temp_dir_make",
        ] {
            assert_eq!(text_arg_indices(name), None, "{name}");
            assert_eq!(boxed_text_arg_indices(name), None, "{name}");
        }
    }

    #[test]
    fn real_directory_probe_expands_text_to_path_pointer_and_length() {
        assert_eq!(text_arg_indices("rt_dir_is_real_no_follow"), Some(&[0][..]));
    }

    #[test]
    fn linux_owner_text_pairs_preserve_arrays_and_scalar_limits() {
        assert_eq!(text_arg_indices("rt_linux_group_available_capacity_v1"), Some(&[0][..]));
        assert_eq!(text_arg_indices("rt_linux_group_parent_acquire_v1"), Some(&[0, 1][..]));
        assert_eq!(text_arg_indices("rt_linux_group_parent_acquire_at_v2"), Some(&[0, 1, 2][..]));
        assert_eq!(text_arg_indices("rt_linux_group_launch_broker_v1"), Some(&[0, 1][..]));
        assert_eq!(text_arg_indices("rt_linux_group_start_v1"), Some(&[0, 1, 4, 5, 6, 9, 10][..]));
        assert_eq!(text_arg_indices("rt_linux_group_poll_v1"), None);
    }

    /// glob_imported_private_fn_lowers_to_unmangled_extern_2026-09-13
    /// (Cranelift lane): a glob import never binds `_`-private names and an
    /// ambiguous private name keeps no first-wins fallback, so when such a
    /// call target reaches the cross-module fabricate path, declaring an
    /// Import under the raw name would emit an unmangled extern that only
    /// fails at link time. It must be a compile error instead -- the call
    /// twin of the `declare_globals` "ambiguous private global" guard.
    #[test]
    fn ambiguous_private_call_refuses_unmangled_extern_fabrication() {
        use cranelift_codegen::{ir::{types, AbiParam}, settings};
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        use cranelift_jit::{JITBuilder, JITModule};
        use cranelift_module::Module;

        let isa = cranelift_native::builder().expect("host ISA")
            .finish(settings::Flags::new(settings::builder())).expect("ISA flags");
        let jit = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let mut module = JITModule::new(jit);
        let mut context = module.make_context();
        context.func.signature = module.make_signature();
        context.func.signature.returns.push(AbiParam::new(types::I64));
        let mut frontend = FunctionBuilderContext::new();
        let ambiguous = std::collections::HashSet::from(["_helper".to_string()]);
        let mut ctx = super::super::InstrContext::new_for_test_with_ambiguous(
            &mut module,
            &std::collections::HashMap::new(),
            ambiguous,
        );
        let result = {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut frontend);
            let block = builder.create_block();
            builder.switch_to_block(block);
            builder.seal_block(block);
            let target = crate::mir::CallTarget::from_name("_helper");
            let outcome = super::compile_call(&mut ctx, &mut builder, &None, &target, &[]);
            builder.finalize();
            outcome
        };
        let err = result.expect_err("bare ambiguous private call must fail closed");
        assert!(err.contains("ambiguous private call `_helper`"), "got: {err}");
        assert!(err.contains("must be imported explicitly"), "got: {err}");
        // And the module must NOT have gained the fabricated import.
        assert!(
            ctx.func_ids.get("_helper").is_none(),
            "the unmangled extern must not be declared"
        );
    }

    /// The guard is scoped: a private name that is NOT in the ambiguous set
    /// (a unique name the import map serves elsewhere) keeps the historical
    /// fabricate-an-import behavior.
    #[test]
    fn non_ambiguous_private_call_keeps_fabricate_behavior() {
        use cranelift_codegen::{ir::{types, AbiParam, InstBuilder}, settings};
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        use cranelift_jit::{JITBuilder, JITModule};
        use cranelift_module::Module;

        let isa = cranelift_native::builder().expect("host ISA")
            .finish(settings::Flags::new(settings::builder())).expect("ISA flags");
        let jit = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let mut module = JITModule::new(jit);
        let mut context = module.make_context();
        context.func.signature = module.make_signature();
        context.func.signature.returns.push(AbiParam::new(types::I64));
        let mut frontend = FunctionBuilderContext::new();
        let mut ctx = super::super::InstrContext::new_for_test_with_ambiguous(
            &mut module,
            &std::collections::HashMap::new(),
            std::collections::HashSet::new(),
        );
        let result = {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut frontend);
            let block = builder.create_block();
            builder.switch_to_block(block);
            builder.seal_block(block);
            let target = crate::mir::CallTarget::from_name("_helper");
            let outcome = super::compile_call(&mut ctx, &mut builder, &None, &target, &[]);
            let zero = builder.ins().iconst(types::I64, 0);
            builder.ins().return_(&[zero]);
            builder.finalize();
            outcome
        };
        result.expect("non-ambiguous private call keeps the fabricate-an-import path");
        assert!(
            ctx.func_ids.get("_helper").is_some(),
            "the import declaration must be fabricated as before"
        );
    }

    #[test]
    fn linux_parent_generated_call_keeps_four_machine_arguments() {        use cranelift_codegen::{ir::{types, AbiParam, InstBuilder}, settings};
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        use cranelift_jit::{JITBuilder, JITModule};
        use cranelift_module::Module;

        extern "C" fn capture(first: i64, first_len: i64, second: i64, second_len: i64) -> i64 {
            i64::from([first, first_len, second, second_len] == [11, 22, 33, 64])
        }

        let isa = cranelift_native::builder().expect("host ISA")
            .finish(settings::Flags::new(settings::builder())).expect("ISA flags");
        let mut jit = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        jit.symbol("rt_linux_group_parent_acquire_v1", capture as *const u8);
        let mut module = JITModule::new(jit);
        let spec = crate::codegen::runtime_sffi::spec_for("rt_linux_group_parent_acquire_v1")
            .expect("registered Linux owner machine signature");
        let signature = spec.build_signature(module.make_signature().call_conv);
        let owner = module.declare_function(spec.name, Linkage::Import, &signature).unwrap();
        let mut context = module.make_context();
        context.func.signature = module.make_signature();
        context.func.signature.returns.push(AbiParam::new(types::I64));
        let entry = module.declare_function("linux_parent_abi_probe", Linkage::Export,
            &context.func.signature).unwrap();
        let mut frontend = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut frontend);
            let block = builder.create_block();
            builder.switch_to_block(block);
            builder.seal_block(block);
            let target = module.declare_func_in_func(owner, builder.func);
            let machine_args = [11, 22, 33, 64].into_iter()
                .map(|value| builder.ins().iconst(types::I64, value)).collect();
            let adapted = super::adapt_args_to_signature(&mut builder, target, machine_args);
            assert_eq!(adapted.len(), 4, "expanded text pairs must not be truncated");
            let call = builder.ins().call(target, &adapted);
            let result = builder.inst_results(call)[0];
            builder.ins().return_(&[result]);
            builder.finalize();
        }
        module.define_function(entry, &mut context).unwrap();
        module.finalize_definitions().unwrap();
        let compiled: extern "C" fn() -> i64 = unsafe {
            std::mem::transmute(module.get_finalized_function(entry))
        };
        assert_eq!(compiled(), 1, "generated native call must deliver all four C ABI words");
    }

    #[test]
    fn linux_parent_v2_generated_call_keeps_six_machine_arguments() {
        use cranelift_codegen::{ir::{types, AbiParam, InstBuilder}, settings};
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        use cranelift_jit::{JITBuilder, JITModule};
        use cranelift_module::Module;

        extern "C" fn capture(path: i64, path_len: i64, attempt: i64, attempt_len: i64,
                identity: i64, identity_len: i64) -> i64 {
            i64::from([path, path_len, attempt, attempt_len, identity, identity_len] ==
                [101, 7, 202, 9, 303, 64])
        }

        let isa = cranelift_native::builder().expect("host ISA")
            .finish(settings::Flags::new(settings::builder())).expect("ISA flags");
        let mut jit = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        jit.symbol("rt_linux_group_parent_acquire_at_v2", capture as *const u8);
        let mut module = JITModule::new(jit);
        let spec = crate::codegen::runtime_sffi::spec_for("rt_linux_group_parent_acquire_at_v2")
            .expect("registered Linux owner machine signature");
        let signature = spec.build_signature(module.make_signature().call_conv);
        let owner = module.declare_function(spec.name, Linkage::Import, &signature).unwrap();
        let mut context = module.make_context();
        context.func.signature = module.make_signature();
        context.func.signature.returns.push(AbiParam::new(types::I64));
        let entry = module.declare_function("linux_parent_v2_abi_probe", Linkage::Export,
            &context.func.signature).unwrap();
        let mut frontend = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut frontend);
            let block = builder.create_block();
            builder.switch_to_block(block);
            builder.seal_block(block);
            let target = module.declare_func_in_func(owner, builder.func);
            let machine_args = [101, 7, 202, 9, 303, 64].into_iter()
                .map(|value| builder.ins().iconst(types::I64, value)).collect();
            let adapted = super::adapt_args_to_signature(&mut builder, target, machine_args);
            assert_eq!(adapted.len(), 6, "three text arguments must retain all six ABI words");
            let call = builder.ins().call(target, &adapted);
            let result = builder.inst_results(call)[0];
            builder.ins().return_(&[result]);
            builder.finalize();
        }
        module.define_function(entry, &mut context).unwrap();
        module.finalize_definitions().unwrap();
        let compiled: extern "C" fn() -> i64 = unsafe {
            std::mem::transmute(module.get_finalized_function(entry))
        };
        assert_eq!(compiled(), 1, "generated native call must deliver all six C ABI words");
    }

    /// doc/08_tracking/bug/file_write_bytes_truncates_to_3_bytes_under_codegen_2026-08-27.md:
    /// a compiled call site for the Simple-facing `rt_file_write_bytes` spelling
    /// must cross as exactly TWO owner words (path RuntimeValue, `[u8]` array
    /// RuntimeValue) into the owner-preserving `rt_file_write_bytes_array`
    /// adapter, which extracts the byte (ptr, len) pair itself. The historical
    /// defect expanded only the path text to (ptr, len) and passed the array
    /// handle as `data_ptr` with a stale register as `data_len`, silently
    /// writing 3 garbage bytes while returning `true`.
    #[test]
    fn file_write_bytes_compiled_call_writes_every_byte_of_a_u8_array() {
        use cranelift_codegen::{ir::{types, AbiParam, InstBuilder}, settings};
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        use cranelift_jit::{JITBuilder, JITModule};
        use cranelift_module::Module;

        // Table pins: the Simple-facing 4-arg C-ABI spelling binds to the
        // 2-RuntimeValue adapter, and NEITHER adapter argument may be
        // (ptr, len)-expanded at the call site — partial expansion of the
        // path alone is exactly the misaligned-ABI shape that produced the
        // 3-byte garbage write.
        assert_eq!(
            sffi_alias_target("rt_file_write_bytes"),
            Some("rt_file_write_bytes_array"),
            "Simple-facing spelling must bind to the owner-preserving byte adapter"
        );
        assert_eq!(text_arg_indices("rt_file_write_bytes_array"), None);
        assert_eq!(boxed_text_arg_indices("rt_file_write_bytes_array"), None);
        assert_eq!(super::text_cstr_arg_indices("rt_file_write_bytes_array"), None);

        // End-to-end: JIT-compile `entry(path, data) = rt_file_write_bytes_array(path, data)`
        // against the REAL runtime adapter and verify the full payload lands.
        let isa = cranelift_native::builder().expect("host ISA")
            .finish(settings::Flags::new(settings::builder())).expect("ISA flags");
        let mut jit = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        jit.symbol(
            "rt_file_write_bytes_array",
            simple_runtime::value::rt_file_write_bytes_array as *const u8,
        );
        let mut module = JITModule::new(jit);
        let spec = crate::codegen::runtime_sffi::spec_for("rt_file_write_bytes_array")
            .expect("registered file-write byte adapter signature");
        let signature = spec.build_signature(module.make_signature().call_conv);
        assert_eq!(signature.params.len(), 2, "adapter takes exactly path + data owners");
        let adapter = module.declare_function(spec.name, Linkage::Import, &signature).unwrap();

        let mut context = module.make_context();
        context.func.signature = module.make_signature();
        context.func.signature.params.push(AbiParam::new(types::I64));
        context.func.signature.params.push(AbiParam::new(types::I64));
        context.func.signature.returns.push(AbiParam::new(types::I64));
        let entry = module.declare_function("file_write_bytes_abi_probe", Linkage::Export,
            &context.func.signature).unwrap();
        let mut frontend = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut frontend);
            let block = builder.create_block();
            builder.switch_to_block(block);
            builder.seal_block(block);
            let path_word = builder.append_block_param(block, types::I64);
            let data_word = builder.append_block_param(block, types::I64);
            let target = module.declare_func_in_func(adapter, builder.func);
            let adapted = super::adapt_args_to_signature(&mut builder, target, vec![path_word, data_word]);
            assert_eq!(adapted.len(), 2, "both owner words must reach the call, no truncation");
            let call = builder.ins().call(target, &adapted);
            let ok = builder.inst_results(call)[0];
            let wide = builder.ins().uextend(types::I64, ok);
            builder.ins().return_(&[wide]);
            builder.finalize();
        }
        module.define_function(entry, &mut context).unwrap();
        module.finalize_definitions().unwrap();
        let compiled: extern "C" fn(i64, i64) -> i64 = unsafe {
            std::mem::transmute(module.get_finalized_function(entry))
        };

        let out = std::env::temp_dir()
            .join(format!("simple_fwbytes_abi_probe_{}.bin", std::process::id()));
        let path_text = out.to_string_lossy().to_string();
        let path_value = simple_runtime::value::rt_string_new(path_text.as_ptr(), path_text.len() as u64);
        // 256-byte payload with the high bit set on every other byte: the
        // observed failure wrote 3 header bytes, and a length taken from the
        // wrong field (elements-of-something-else) or a pointer truncated to
        // i32 cannot survive a full-content check at this size.
        let payload: Vec<u8> = (0..256u32).map(|i| ((i * 37 + 11) & 0xff) as u8).collect();
        assert!(payload.iter().any(|b| b & 0x80 != 0), "payload must exercise high bits");
        let data_value = unsafe {
            simple_runtime::value::rt_bytes_from_raw(payload.as_ptr() as i64, payload.len() as i64)
        };

        let ok = compiled(path_value.to_raw() as i64, data_value.to_raw() as i64);
        assert_eq!(ok, 1, "adapter must report success");
        let written = std::fs::read(&out).expect("adapter must create the file");
        std::fs::remove_file(&out).ok();
        assert_eq!(written.len(), payload.len(),
            "byte length must be the full array length in bytes, not elements of another width");
        assert_eq!(written, payload, "every byte incl. high-bit values must round-trip");
    }

    #[test]
    fn owned_process_v3_start_expands_only_command_text() {
        assert_eq!(
            super::process_c_runtime_arg_indices("rt_process_owned_v3_start_value"),
            Some((&[0][..], &[1][..]))
        );
    }

    #[test]
    fn owned_bounded_capsules_expand_command_text_to_ptr_len() {
        for (name, expected_len) in [
            ("rt_process_run_owned_bounded_value", 5usize),
            ("rt_process_run_owned_observed_bounded_value", 5usize),
            ("rt_process_run_owned_contained_bounded_v2_value", 6usize),
        ] {
            assert_eq!(super::process_c_runtime_arg_indices(name), Some((&[0][..], &[1][..])), "{name}");
            let spec = crate::codegen::runtime_sffi::spec_for(name).expect("owned capsule runtime spec");
            assert_eq!(spec.params.len(), expected_len, "{name}");
        }
    }

    #[test]
    fn owned_pinned_process_path_expands_to_ptr_len() {
        assert_eq!(text_arg_indices("rt_process_pin_executable_owned_value"), Some(&[0][..]));
        assert_eq!(text_arg_indices("rt_process_observation_v4_pin_cwd_value"), Some(&[0][..]));
        assert_eq!(
            super::process_c_runtime_arg_indices("rt_process_owned_v3_start_pinned_value"),
            None
        );
    }

    #[test]
    fn conversion_aliases_resolve_to_runtime_symbols() {
        assert_eq!(sffi_alias_target("to_int"), Some("rt_string_to_int"));
        assert_eq!(sffi_alias_target("to_i64"), Some("rt_string_to_int"));
        assert_eq!(sffi_alias_target("parse_int"), Some("rt_string_parse_int"));
        assert_eq!(sffi_alias_target("parse_i64"), Some("rt_string_parse_int"));
        assert_eq!(sffi_alias_target("to_float"), Some("rt_string_to_float"));
        assert_eq!(sffi_alias_target("to_f64"), Some("rt_string_to_float"));
        assert_eq!(sffi_alias_target("to_string"), Some("rt_to_string"));
        assert_eq!(sffi_alias_target("to_text"), Some("rt_to_string"));
        assert_eq!(sffi_alias_target("rt_file_delete"), Some("rt_file_remove"));
        assert_eq!(
            sffi_alias_target("rt_file_write_bytes"),
            Some("rt_file_write_bytes_array")
        );
        assert_eq!(sffi_alias_target("dealloc"), Some("rt_free"));
    }

    #[test]
    fn collection_aliases_resolve_to_runtime_symbols() {
        assert_eq!(sffi_alias_target("rt_string_contains"), Some("rt_contains"));
        assert_eq!(sffi_alias_target("rt_dict_insert"), Some("rt_dict_set"));
    }

    #[test]
    fn only_defined_local_functions_shadow_runtime_symbols() {
        assert!(linkage_is_defined_local(Some(Linkage::Export)));
        assert!(linkage_is_defined_local(Some(Linkage::Local)));
        assert!(!linkage_is_defined_local(Some(Linkage::Import)));
        assert!(!linkage_is_defined_local(None));
    }
}

fn emit_profiler_return<M: Module>(ctx: &mut InstrContext<'_, M>, builder: &mut FunctionBuilder) -> InstrResult<()> {
    if !crate::runtime_profile::is_profiling_active() {
        return Ok(());
    }
    if let Some(&record_return_id) = ctx.runtime_funcs.get("rt_profiler_record_return") {
        let record_return_ref = ctx.module.declare_func_in_func(record_return_id, builder.func);
        adapted_call(builder, record_return_ref, &[]);
    }
    Ok(())
}

fn compile_simple_runtime_memory_intrinsic<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    intrinsic: &str,
    args: &[VReg],
) -> InstrResult<bool> {
    if !matches!(
        intrinsic,
        "spl_load_i64" | "spl_store_i64" | "spl_load_u8" | "spl_store_u8" | "spl_f64_to_bits"
            | "spl_bits_to_f64"
    ) {
        return Ok(false);
    }

    // Bit-preserving inverse of `spl_f64_to_bits`. Lowered inline so the
    // pure-Simple core archive needs no C provider for it.
    if intrinsic == "spl_bits_to_f64" {
        if args.len() != 1 {
            return Err(format!("{intrinsic} expects 1 args, got {}", args.len()));
        }
        let Some(d) = dest else {
            return Ok(true);
        };
        let value = get_vreg_or_default(ctx, builder, &args[0]);
        let float = if builder.func.dfg.value_type(value) == types::I64 {
            builder.ins().bitcast(types::F64, MemFlags::new(), value)
        } else {
            value
        };
        ctx.vreg_values.insert(*d, float);
        return Ok(true);
    }

    if intrinsic == "spl_f64_to_bits" {
        if args.len() != 1 {
            return Err(format!("{intrinsic} expects 1 args, got {}", args.len()));
        }
        let Some(d) = dest else {
            return Ok(true);
        };
        let value = get_vreg_or_default(ctx, builder, &args[0]);
        let value_ty = builder.func.dfg.value_type(value);
        let bits = if value_ty == types::F64 {
            builder.ins().bitcast(types::I64, MemFlags::new(), value)
        } else if value_ty == types::F32 {
            let promoted = builder.ins().fpromote(types::F64, value);
            builder.ins().bitcast(types::I64, MemFlags::new(), promoted)
        } else {
            value
        };
        ctx.vreg_values.insert(*d, bits);
        return Ok(true);
    }

    let expected_args = if intrinsic.starts_with("spl_load_") { 2 } else { 3 };
    if args.len() != expected_args {
        return Err(format!("{intrinsic} expects {expected_args} args, got {}", args.len()));
    }

    let base = get_vreg_or_default(ctx, builder, &args[0]);
    let offset = get_vreg_or_default(ctx, builder, &args[1]);
    let addr = builder.ins().iadd(base, offset);
    let flags = MemFlags::new();

    match intrinsic {
        "spl_load_i64" => {
            let loaded = builder.ins().load(types::I64, flags, addr, 0);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, loaded);
            }
        }
        "spl_load_u8" => {
            let loaded = builder.ins().load(types::I8, flags, addr, 0);
            let widened = builder.ins().uextend(types::I64, loaded);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, widened);
            }
        }
        "spl_store_i64" | "spl_store_u8" => {
            let value = get_vreg_or_default(ctx, builder, &args[2]);
            let value = if intrinsic == "spl_store_u8" {
                builder.ins().ireduce(types::I8, value)
            } else {
                value
            };
            builder.ins().store(flags, value, addr, 0);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, builder.ins().iconst(types::I64, 0));
            }
        }
        _ => unreachable!(),
    }

    Ok(true)
}

fn compile_inline_len<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    trusted_array: bool,
) -> InstrResult<bool> {
    if args.len() != 1 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let value = coerce_vreg_to_i64(ctx, builder, args[0]);
    let result = if trusted_array {
        inline_runtime_array_len_value(builder, value, ctx.fam_arrays)
    } else {
        let cp_len = string_cp_len_ref(ctx, builder);
        let tuple_len = tuple_len_ref(ctx, builder);
        inline_runtime_len_value(builder, value, ctx.baremetal, ctx.fam_arrays, cp_len, tuple_len)
    };
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

fn ctype_call_name<M: Module>(ctx: &InstrContext<'_, M>, func_name: &str, sffi_name: &str) -> Option<&'static str> {
    let resolved = ctx
        .use_map
        .get(func_name)
        .or_else(|| ctx.import_map.get(func_name))
        .map(|name| name.as_str())
        .unwrap_or(func_name);
    if !func_name.contains("ctype") && !resolved.contains("ctype") {
        return None;
    }
    match sffi_name {
        "digit" | "is_digit" => Some("digit"),
        "upper" | "is_upper" => Some("upper"),
        "lower" | "is_lower" => Some("lower"),
        "alpha" | "is_alpha" => Some("alpha"),
        "alnum" | "is_alnum" => Some("alnum"),
        "xdigit" | "is_xdigit" => Some("xdigit"),
        "space" | "is_space" => Some("space"),
        "to_lower" => Some("to_lower"),
        "to_upper" => Some("to_upper"),
        _ => None,
    }
}

fn inline_char_range(builder: &mut FunctionBuilder, ch: Value, lo: i64, hi: i64) -> Value {
    let shifted = builder.ins().iadd_imm(ch, -lo);
    builder.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, shifted, hi - lo)
}

pub(crate) fn compile_inline_ctype_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    func_name: &str,
    sffi_name: &str,
    args: &[VReg],
) -> InstrResult<bool> {
    let Some(kind) = ctype_call_name(ctx, func_name, sffi_name) else {
        return Ok(false);
    };
    if args.len() != 1 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(true);
    };

    let ch = coerce_vreg_to_i64(ctx, builder, args[0]);
    let result = match kind {
        "digit" => inline_char_range(builder, ch, 48, 57),
        "upper" => inline_char_range(builder, ch, 65, 90),
        "lower" => inline_char_range(builder, ch, 97, 122),
        "alpha" => {
            let folded = builder.ins().bor_imm(ch, 32);
            inline_char_range(builder, folded, 97, 122)
        }
        "alnum" => {
            let folded = builder.ins().bor_imm(ch, 32);
            let alpha = inline_char_range(builder, folded, 97, 122);
            let digit = inline_char_range(builder, ch, 48, 57);
            builder.ins().bor(alpha, digit)
        }
        "xdigit" => {
            let digit = inline_char_range(builder, ch, 48, 57);
            let folded = builder.ins().bor_imm(ch, 32);
            let hex_alpha = inline_char_range(builder, folded, 97, 102);
            builder.ins().bor(digit, hex_alpha)
        }
        "space" => {
            let sp = builder.ins().icmp_imm(IntCC::Equal, ch, 32);
            let control_space = inline_char_range(builder, ch, 9, 13);
            builder.ins().bor(sp, control_space)
        }
        "to_lower" => {
            let upper = inline_char_range(builder, ch, 65, 90);
            let converted = builder.ins().iadd_imm(ch, 32);
            builder.ins().select(upper, converted, ch)
        }
        "to_upper" => {
            let lower = inline_char_range(builder, ch, 97, 122);
            let converted = builder.ins().iadd_imm(ch, -32);
            builder.ins().select(lower, converted, ch)
        }
        _ => return Ok(false),
    };
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

fn compile_inline_bytes_u8_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    trusted_array: bool,
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        // Pure read with an unused result: nothing to emit.
        return Ok(true);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let zero = builder.ins().iconst(types::I64, 0);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let byte_mask = builder.ins().iconst(types::I64, 0xff);
    let index_is_unsigned = matches!(
        ctx.vreg_types.get(&args[1]).copied(),
        Some(TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64)
    );

    let bounds_block = builder.create_block();
    let load_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);

    let ptr_bits = builder.ins().band(array, ptr_mask);
    if trusted_array {
        builder.ins().jump(bounds_block, &[]);
    } else {
        let type_block = builder.create_block();
        let tag = builder.ins().band(array, tag_mask);
        let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
        builder.ins().brif(is_heap, type_block, &[], done_block, &[zero]);

        builder.switch_to_block(type_block);
        let object_type = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
        let is_array = builder.ins().icmp_imm(IntCC::Equal, object_type, 2);
        builder.ins().brif(is_array, bounds_block, &[], done_block, &[zero]);
        builder.seal_block(type_block);
    }

    builder.switch_to_block(bounds_block);
    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let (normalized_index, in_bounds) = if index_is_unsigned {
        let lt_len = builder.ins().icmp(IntCC::UnsignedLessThan, index, len);
        (index, lt_len)
    } else {
        let index_is_negative = builder.ins().icmp(IntCC::SignedLessThan, index, zero);
        let negative_index = builder.ins().iadd(len, index);
        let normalized_index = builder.ins().select(index_is_negative, negative_index, index);
        let ge_zero = builder
            .ins()
            .icmp(IntCC::SignedGreaterThanOrEqual, normalized_index, zero);
        let lt_len = builder.ins().icmp(IntCC::SignedLessThan, normalized_index, len);
        let in_bounds = builder.ins().band(ge_zero, lt_len);
        (normalized_index, in_bounds)
    };
    if trusted_array {
        brif_in_bounds_or_report(ctx, builder, in_bounds, load_block, done_block, zero, array, index);
    } else {
        builder.ins().brif(in_bounds, load_block, &[], done_block, &[zero]);
    }
    builder.seal_block(bounds_block);

    builder.switch_to_block(load_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    // FAM arrays never byte-pack (no gc_flags in the freestanding HeapHeader),
    // so the packed_block arm is omitted there.
    let packed_block = if ctx.fam_arrays {
        None
    } else {
        Some(builder.create_block())
    };
    let slot_block = builder.create_block();
    if let Some(packed_block) = packed_block {
        let gc_flags = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 1);
        let byte_packed = builder.ins().band_imm(gc_flags, 8);
        let is_byte_packed = builder.ins().icmp_imm(IntCC::NotEqual, byte_packed, 0);
        builder.ins().brif(is_byte_packed, packed_block, &[], slot_block, &[]);
    } else {
        builder.ins().jump(slot_block, &[]);
    }
    builder.seal_block(load_block);

    if let Some(packed_block) = packed_block {
        builder.switch_to_block(packed_block);
        let byte_ptr = builder.ins().iadd(data_ptr, normalized_index);
        let packed_byte = builder.ins().load(types::I8, MemFlags::new(), byte_ptr, 0);
        let packed_value = builder.ins().uextend(types::I64, packed_byte);
        builder.ins().jump(done_block, &[packed_value]);
        builder.seal_block(packed_block);
    }

    builder.switch_to_block(slot_block);
    let slot_offset = builder.ins().imul_imm(normalized_index, 8);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let raw = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
    let value = if ctx.fam_arrays || ctx.baremetal {
        // Same decode as decode_byte_from_slot, reusing this block's constants.
        let raw_tag = builder.ins().band(raw, tag_mask);
        let raw_is_int = builder.ins().icmp(IntCC::Equal, raw_tag, zero);
        let int_payload = builder.ins().sshr_imm(raw, 3);
        let int_byte = builder.ins().band(int_payload, byte_mask);
        let raw_byte = builder.ins().band(raw, byte_mask);
        builder.ins().select(raw_is_int, int_byte, raw_byte)
    } else {
        maybe_packed_u64_load_word(ctx, builder, ptr_bits, raw, 1)
    };
    builder.ins().jump(done_block, &[value]);
    builder.seal_block(slot_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

fn decode_byte_from_slot_hosted<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    slot: Value,
) -> Value {
    let has_fallback = !ctx.fam_arrays
        && !ctx.baremetal
        && (ctx.func_ids.contains_key("rt_value_as_u64") || ctx.runtime_funcs.contains_key("rt_value_as_u64"));
    if !has_fallback {
        return decode_byte_from_slot(builder, slot);
    }
    let tag = builder.ins().band_imm(slot, 7);
    let is_inline_int = builder.ins().icmp_imm(IntCC::Equal, tag, 0);
    let int_payload = builder.ins().sshr_imm(slot, 3);
    let word = fast_value_or_runtime_1(ctx, builder, is_inline_int, int_payload, "rt_value_as_u64", slot);
    builder.ins().band_imm(word, 0xff)
}

/// Little-endian `width`-byte read at `index` from a hosted `[u8]`, for
/// either element layout: a byte-packed array (gc_flags bit 3, the packed
/// RT_CORE_ARRAY_FLAG_BYTES layout) is read directly; a slot array (8-byte
/// tagged elements — what e.g. `[0u8; n]` with a runtime `n` builds) is
/// composed from per-slot byte decodes. Reading packed bytes out of a slot
/// array returned the slot words' low bytes (a 16-byte sum of 2040 read 105).
fn hosted_bytes_le_load<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    ptr_bits: Value,
    index: Value,
    width: i64,
) -> Value {
    let data_ptr = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 24);
    let packed_block = builder.create_block();
    let slot_block = builder.create_block();
    let join_block = builder.create_block();
    builder.append_block_param(join_block, types::I64);
    let gc_flags = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 1);
    let byte_packed = builder.ins().band_imm(gc_flags, 8);
    let is_byte_packed = builder.ins().icmp_imm(IntCC::NotEqual, byte_packed, 0);
    builder.ins().brif(is_byte_packed, packed_block, &[], slot_block, &[]);

    builder.switch_to_block(packed_block);
    let byte_ptr = builder.ins().iadd(data_ptr, index);
    // The `_le_` contract is little-endian bytes, independent of the host:
    // the multi-byte packed loads say so explicitly (a no-op on LE hosts, a
    // byte swap on BE). The slot arm below composes bytes with shifts.
    let le = MemFlags::new().with_endianness(cranelift_codegen::ir::Endianness::Little);
    let packed = if width == 8 {
        builder.ins().load(types::I64, le, byte_ptr, 0)
    } else if width == 1 {
        let value = builder.ins().load(types::I8, MemFlags::new(), byte_ptr, 0);
        builder.ins().uextend(types::I64, value)
    } else {
        let value = builder.ins().load(types::I32, le, byte_ptr, 0);
        builder.ins().uextend(types::I64, value)
    };
    builder.ins().jump(join_block, &[packed]);
    builder.seal_block(packed_block);

    builder.switch_to_block(slot_block);
    let mut acc: Option<Value> = None;
    for i in 0..width {
        let off = builder.ins().iadd_imm(index, i);
        let slot_off = builder.ins().imul_imm(off, 8);
        let slot_ptr = builder.ins().iadd(data_ptr, slot_off);
        let slot = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
        let byte = decode_byte_from_slot_hosted(ctx, builder, slot);
        let piece = if i == 0 {
            byte
        } else {
            builder.ins().ishl_imm(byte, (i * 8) as i64)
        };
        acc = Some(match acc {
            None => piece,
            Some(a) => builder.ins().bor(a, piece),
        });
    }
    let composed = acc.expect("at least one byte composed");
    builder.ins().jump(join_block, &[composed]);
    builder.seal_block(slot_block);

    builder.switch_to_block(join_block);
    builder.seal_block(join_block);
    builder.block_params(join_block)[0]
}

fn compile_inline_bytes_le_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let zero = builder.ins().iconst(types::I64, 0);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);

    let load_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);

    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let ge_zero = builder.ins().icmp(IntCC::SignedGreaterThanOrEqual, index, zero);
    let end = builder.ins().iadd_imm(index, width);
    let in_len = builder.ins().icmp(IntCC::SignedLessThanOrEqual, end, len);
    let in_bounds = builder.ins().band(ge_zero, in_len);
    builder.ins().brif(in_bounds, load_block, &[], done_block, &[zero]);

    builder.switch_to_block(load_block);
    let loaded = if ctx.fam_arrays {
        // FAM elements are tagged slots at items@16; compose the little-endian
        // value from per-slot byte decodes (mirrors the C rt_arm_array_get_u32_le).
        let items = array_items_base(builder, ptr_bits, true);
        let mut acc: Option<Value> = None;
        for i in 0..width {
            let off = builder.ins().iadd_imm(index, i);
            let slot_off = builder.ins().imul_imm(off, 8);
            let slot_ptr = builder.ins().iadd(items, slot_off);
            let slot = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
            let byte = decode_byte_from_slot(builder, slot);
            let piece = if i == 0 {
                byte
            } else {
                builder.ins().ishl_imm(byte, (i * 8) as i64)
            };
            acc = Some(match acc {
                None => piece,
                Some(a) => builder.ins().bor(a, piece),
            });
        }
        acc.expect("at least one byte composed")
    } else {
        hosted_bytes_le_load(ctx, builder, ptr_bits, index, width)
    };
    builder.ins().jump(done_block, &[loaded]);
    builder.seal_block(load_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

fn compile_inline_typed_bytes_le_unchecked<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        // Pure read with an unused result: nothing to emit.
        return Ok(true);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    let loaded = if ctx.fam_arrays || ctx.baremetal {
        // FAM byte arrays store each element as a tagged RuntimeValue slot at
        // items@16 (never raw-packed), so the little-endian value must be
        // composed from per-slot decodes — mirroring the freestanding C
        // rt_arm_array_get_u16_le / rt_arm_array_get_u32_le helpers.
        // The NON-FAM freestanding runtimes (riscv64 / x86_64 baremetal_stubs,
        // rt_extras.c) keep the hosted header (items POINTER @24) but also
        // store tagged 8-byte slots, never packed bytes — only the hosted
        // runtime has the packed RT_CORE_ARRAY_FLAG_BYTES layout. Reading
        // packed bytes there made adler32 (and every DBFS checkpoint check
        // built on it) wrong on riscv64.
        let items = array_items_base(builder, ptr_bits, ctx.fam_arrays);
        let mut acc: Option<Value> = None;
        for i in 0..width {
            let off = builder.ins().iadd_imm(index, i);
            let slot_off = builder.ins().imul_imm(off, 8);
            let slot_ptr = builder.ins().iadd(items, slot_off);
            let slot = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
            let byte = decode_byte_from_slot(builder, slot);
            let piece = if i == 0 {
                byte
            } else {
                builder.ins().ishl_imm(byte, (i * 8) as i64)
            };
            acc = Some(match acc {
                None => piece,
                Some(a) => builder.ins().bor(a, piece),
            });
        }
        acc.expect("at least one byte composed")
    } else {
        hosted_bytes_le_load(ctx, builder, ptr_bits, index, width)
    };
    ctx.vreg_values.insert(*dest, loaded);
    Ok(true)
}

/// `rt_array_is_byte_packed(array)` -> 1 when the hosted array stores packed
/// bytes (gc_flags bit 3), else 0. FAM/freestanding arrays never byte-pack.
fn compile_inline_array_is_byte_packed<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 1 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(true);
    };
    let value = if ctx.fam_arrays || ctx.baremetal {
        builder.ins().iconst(types::I64, 0)
    } else {
        let array = coerce_vreg_to_i64(ctx, builder, args[0]);
        let ptr_bits = builder.ins().band_imm(array, !7i64);
        let gc_flags = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 1);
        let packed = builder.ins().band_imm(gc_flags, 8);
        let is_packed = builder.ins().icmp_imm(IntCC::NotEqual, packed, 0);
        builder.ins().uextend(types::I64, is_packed)
    };
    ctx.vreg_values.insert(*dest, value);
    Ok(true)
}

fn compile_inline_array_data_ptr<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 1 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };
    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    // FAM: the items flexible-array member starts at offset 16 — no pointer
    // indirection (and the C runtime exports only rt_array_data_ptr_text).
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    ctx.vreg_values.insert(*dest, data_ptr);
    Ok(true)
}

fn compile_inline_array_header_ptr<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 1 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };
    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    ctx.vreg_values.insert(*dest, ptr_bits);
    Ok(true)
}

/// Inline fast path for `rt_array_push(array, value)` when called directly via MIR `Call`.
fn compile_inline_array_push<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let value = coerce_vreg_to_i64(ctx, builder, args[1]);
    let Some(res) = super::helpers::emit_inline_array_push(ctx, builder, array, value, dest.is_some()) else {
        return Ok(false);
    };
    if let Some(d) = dest {
        ctx.vreg_values.insert(*d, res);
    }
    Ok(true)
}

/// Inline fast path for `rt_any_add`/`rt_any_sub`/`rt_any_mul` when both operands are `TAG_INT`.
fn compile_inline_any_int_binop<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    sffi_name: &str,
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };
    let Some(&runtime_id) = ctx.runtime_funcs.get(sffi_name) else {
        return Ok(false);
    };
    let lhs = coerce_vreg_to_i64(ctx, builder, args[0]);
    let rhs = coerce_vreg_to_i64(ctx, builder, args[1]);

    let both = builder.ins().bor(lhs, rhs);
    let tag = builder.ins().band_imm(both, 7);
    let both_int = builder.ins().icmp_imm(IntCC::Equal, tag, 0);

    let fast_block = builder.create_block();
    let slow_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);
    builder.set_cold_block(slow_block);
    builder.ins().brif(both_int, fast_block, &[], slow_block, &[]);

    builder.switch_to_block(fast_block);
    builder.seal_block(fast_block);
    let l = builder.ins().sshr_imm(lhs, 3);
    let r = builder.ins().sshr_imm(rhs, 3);
    let raw = match sffi_name {
        "rt_any_add" => builder.ins().iadd(l, r),
        "rt_any_sub" => builder.ins().isub(l, r),
        "rt_any_mul" => builder.ins().imul(l, r),
        _ => unreachable!(),
    };
    let boxed = super::helpers::box_i64_inline_ctx(ctx, builder, raw);
    builder.ins().jump(done_block, &[boxed]);

    builder.switch_to_block(slow_block);
    builder.seal_block(slow_block);
    let runtime_ref = ctx.module.declare_func_in_func(runtime_id, builder.func);
    let adapted = adapt_args_to_signature(builder, runtime_ref, vec![lhs, rhs]);
    let call = adapted_call(builder, runtime_ref, &adapted);
    let slow_res = builder.inst_results(call)[0];
    builder.ins().jump(done_block, &[slow_res]);

    builder.switch_to_block(done_block);
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, builder.block_params(done_block)[0]);
    Ok(true)
}

fn compile_inline_array_get<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let zero = builder.ins().iconst(types::I64, 0);
    let nil = builder.ins().iconst(types::I64, 3);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    let index_is_unsigned = vreg_is_signed(ctx, args[1]) == Some(false);

    // Blocks: nil_check → bounds_block → load_block → {byte_block, word_block} → done_block
    // FAM-array targets never byte-pack (no gc_flags in their HeapHeader), so the
    // byte_block arm is omitted there and every element is a tagged slot.
    let bounds_block = builder.create_block();
    let load_block = builder.create_block();
    let byte_block = if ctx.fam_arrays {
        None
    } else {
        Some(builder.create_block())
    };
    let word_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);

    // Guard: array must be a heap pointer (tag == 1). Nil (tag==3) or integer would
    // load from address 0 if we skipped this, causing SIGSEGV.
    let tag = builder.ins().band(array, tag_mask);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
    builder.ins().brif(is_heap, bounds_block, &[], done_block, &[nil]);

    // Bounds check — len and normalized_index computed here, after we know ptr is valid.
    builder.switch_to_block(bounds_block);
    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let normalized_index = if index_is_unsigned {
        index
    } else {
        let negative = builder.ins().icmp(IntCC::SignedLessThan, index, zero);
        let from_end = builder.ins().iadd(len, index);
        builder.ins().select(negative, from_end, index)
    };
    let in_bounds = if index_is_unsigned {
        builder.ins().icmp(IntCC::UnsignedLessThan, normalized_index, len)
    } else {
        let ge_zero = builder
            .ins()
            .icmp(IntCC::SignedGreaterThanOrEqual, normalized_index, zero);
        let lt_len = builder.ins().icmp(IntCC::SignedLessThan, normalized_index, len);
        builder.ins().band(ge_zero, lt_len)
    };
    brif_in_bounds_or_report(ctx, builder, in_bounds, load_block, done_block, nil, array, index);
    builder.seal_block(bounds_block);

    // Load the items base only after the bounds check passes — avoids the wild
    // read on OOB. FAM: items base is header+16 (no indirection, no byte-packing).
    builder.switch_to_block(load_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    // Word-packed arrays (flag 0x10: a `[i64]` packed in place by a wide store,
    // or a `[u64]`) hold RAW words, which the tagged-slot load below would hand
    // out untagged. They are tagged here instead; a word outside the inline
    // range needs a heap box, which only `rt_value_int` can make (the same
    // runtime entry BoxInt already uses, so no new symbol and no
    // `rt_array_get` call is introduced).
    let words_block = if ctx.fam_arrays { None } else { Some(builder.create_block()) };
    if let Some(byte_block) = byte_block {
        let flags = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 1);
        let flags64 = builder.ins().uextend(types::I64, flags);
        if let Some(words_block) = words_block {
            let dispatch_block = builder.create_block();
            let any_packed = builder.ins().band_imm(flags64, 0x18);
            let is_any_packed = builder.ins().icmp_imm(IntCC::NotEqual, any_packed, 0);
            builder.ins().brif(is_any_packed, dispatch_block, &[], word_block, &[]);
            builder.switch_to_block(dispatch_block);
            let byte_packed = builder.ins().band_imm(flags64, 0x08);
            let is_byte_packed = builder.ins().icmp_imm(IntCC::NotEqual, byte_packed, 0);
            builder.ins().brif(is_byte_packed, byte_block, &[], words_block, &[]);
            builder.seal_block(dispatch_block);
        } else {
            let byte_packed = builder.ins().band_imm(flags64, 0x08);
            let is_byte_packed = builder.ins().icmp_imm(IntCC::NotEqual, byte_packed, 0);
            builder.ins().brif(is_byte_packed, byte_block, &[], word_block, &[]);
        }
    } else {
        builder.ins().jump(word_block, &[]);
    }
    builder.seal_block(load_block);

    if let Some(words_block) = words_block {
        builder.switch_to_block(words_block);
        let slot_offset = builder.ins().ishl_imm(normalized_index, 3);
        let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
        let raw_word = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
        // A packed `[f64]` array (flag 0x80, always with 0x10) holds raw
        // doubles, not integer words: a generic read hands out a boxed float,
        // exactly as the runtime `rt_array_get` does. Tested FIRST.
        let f64_block = builder.create_block();
        let int_block = builder.create_block();
        let is_f64_packed = f64_packed_condition(builder, ptr_bits);
        builder.ins().brif(is_f64_packed, f64_block, &[], int_block, &[]);
        builder.seal_block(words_block);
        builder.set_cold_block(f64_block);
        builder.switch_to_block(f64_block);
        let raw_f64 = builder.ins().bitcast(types::F64, MemFlags::new(), raw_word);
        let boxed_f64 = call_runtime_1(ctx, builder, "rt_value_float", raw_f64);
        builder.ins().jump(done_block, &[boxed_f64]);
        builder.seal_block(f64_block);
        builder.switch_to_block(int_block);
        let words_block = int_block;
        let tagged = builder.ins().ishl_imm(raw_word, 3);
        let round_trip = builder.ins().sshr_imm(tagged, 3);
        let fits = builder.ins().icmp(IntCC::Equal, round_trip, raw_word);
        let wide_block = builder.create_block();
        builder.ins().brif(fits, done_block, &[tagged], wide_block, &[]);
        builder.seal_block(words_block);
        builder.set_cold_block(wide_block);
        builder.switch_to_block(wide_block);
        let boxed = call_runtime_1(ctx, builder, "rt_value_int", raw_word);
        builder.ins().jump(done_block, &[boxed]);
        builder.seal_block(wide_block);
    }

    if let Some(byte_block) = byte_block {
        builder.switch_to_block(byte_block);
        let byte_ptr = builder.ins().iadd(data_ptr, normalized_index);
        let byte = builder.ins().load(types::I8, MemFlags::new(), byte_ptr, 0);
        let byte_value = builder.ins().uextend(types::I64, byte);
        // Tag it (`from_int`: `v << 3`), exactly what the runtime
        // `rt_array_get` returns for a byte-packed array and what every MIR
        // consumer decodes (UnboxInt). The raw byte used to escape here, so a
        // byte that is a multiple of 8 was shifted on decode: `for b in bytes`
        // read 104 as 13 under the JIT, while 101 passed through untouched.
        let tagged_byte = builder.ins().ishl_imm(byte_value, 3);
        builder.ins().jump(done_block, &[tagged_byte]);
        builder.seal_block(byte_block);
    }

    builder.switch_to_block(word_block);
    let slot_offset = builder.ins().ishl_imm(normalized_index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let value = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
    builder.ins().jump(done_block, &[value]);
    builder.seal_block(word_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

fn compile_inline_array_get_word<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let zero = builder.ins().iconst(types::I64, 0);
    let nil = builder.ins().iconst(types::I64, 3);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    let index_is_unsigned = vreg_is_signed(ctx, args[1]) == Some(false);

    let bounds_block = builder.create_block();
    let load_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);

    // Guard: must be heap pointer (tag == 1) before dereferencing.
    let tag = builder.ins().band(array, tag_mask);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
    builder.ins().brif(is_heap, bounds_block, &[], done_block, &[nil]);

    builder.switch_to_block(bounds_block);
    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let normalized_index = if index_is_unsigned {
        index
    } else {
        let negative = builder.ins().icmp(IntCC::SignedLessThan, index, zero);
        let from_end = builder.ins().iadd(len, index);
        builder.ins().select(negative, from_end, index)
    };
    let in_bounds = if index_is_unsigned {
        builder.ins().icmp(IntCC::UnsignedLessThan, normalized_index, len)
    } else {
        let ge_zero = builder
            .ins()
            .icmp(IntCC::SignedGreaterThanOrEqual, normalized_index, zero);
        let lt_len = builder.ins().icmp(IntCC::SignedLessThan, normalized_index, len);
        builder.ins().band(ge_zero, lt_len)
    };
    brif_in_bounds_or_report(ctx, builder, in_bounds, load_block, done_block, nil, array, index);
    builder.seal_block(bounds_block);

    builder.switch_to_block(load_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    let slot_offset = builder.ins().ishl_imm(normalized_index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let value = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
    builder.ins().jump(done_block, &[value]);
    builder.seal_block(load_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

fn compile_inline_array_set<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 3 {
        return Ok(false);
    }

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let value = get_vreg_or_default(ctx, builder, &args[2]);
    let zero = builder.ins().iconst(types::I64, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    let index_is_unsigned = vreg_is_signed(ctx, args[1]) == Some(false);

    let bounds_block = builder.create_block();
    let store_block = builder.create_block();
    // FAM-array targets never byte-pack, so the byte_block arm is omitted there.
    let byte_block = if ctx.fam_arrays {
        None
    } else {
        Some(builder.create_block())
    };
    let word_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);

    // Guard: must be heap pointer (tag == 1) before dereferencing.
    let tag = builder.ins().band(array, tag_mask);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
    builder.ins().brif(is_heap, bounds_block, &[], done_block, &[zero]);

    builder.switch_to_block(bounds_block);
    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let normalized_index = if index_is_unsigned {
        index
    } else {
        let negative = builder.ins().icmp(IntCC::SignedLessThan, index, zero);
        let from_end = builder.ins().iadd(len, index);
        builder.ins().select(negative, from_end, index)
    };
    let in_bounds = if index_is_unsigned {
        builder.ins().icmp(IntCC::UnsignedLessThan, normalized_index, len)
    } else {
        let ge_zero = builder
            .ins()
            .icmp(IntCC::SignedGreaterThanOrEqual, normalized_index, zero);
        let lt_len = builder.ins().icmp(IntCC::SignedLessThan, normalized_index, len);
        builder.ins().band(ge_zero, lt_len)
    };
    brif_store_in_bounds(
        ctx,
        builder,
        dest,
        in_bounds,
        store_block,
        done_block,
        zero,
        array,
        index,
    );
    builder.seal_block(bounds_block);

    builder.switch_to_block(store_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    // Word-packed arrays (flag 0x10) hold raw words: storing the tagged value
    // here would corrupt them. Inline ints store their decoded word directly;
    // everything else takes the cold `rt_array_set` call (see wide_block).
    let words_block = if ctx.fam_arrays { None } else { Some(builder.create_block()) };
    if let Some(byte_block) = byte_block {
        let flags = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 1);
        let flags64 = builder.ins().uextend(types::I64, flags);
        if let Some(words_block) = words_block {
            let dispatch_block = builder.create_block();
            let any_packed = builder.ins().band_imm(flags64, 0x18);
            let is_any_packed = builder.ins().icmp_imm(IntCC::NotEqual, any_packed, 0);
            builder.ins().brif(is_any_packed, dispatch_block, &[], word_block, &[]);
            builder.switch_to_block(dispatch_block);
            let byte_packed = builder.ins().band_imm(flags64, 0x08);
            let is_byte_packed = builder.ins().icmp_imm(IntCC::NotEqual, byte_packed, 0);
            builder.ins().brif(is_byte_packed, byte_block, &[], words_block, &[]);
            builder.seal_block(dispatch_block);
        } else {
            let byte_packed = builder.ins().band_imm(flags64, 0x08);
            let is_byte_packed = builder.ins().icmp_imm(IntCC::NotEqual, byte_packed, 0);
            builder.ins().brif(is_byte_packed, byte_block, &[], word_block, &[]);
        }
    } else {
        builder.ins().jump(word_block, &[]);
    }
    builder.seal_block(store_block);

    if let Some(words_block) = words_block {
        builder.switch_to_block(words_block);
        let slot_offset = builder.ins().ishl_imm(normalized_index, 3);
        let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
        let value_tag = builder.ins().band(value, tag_mask);
        let is_inline_int = builder.ins().icmp_imm(IntCC::Equal, value_tag, 0);
        // A packed `[f64]` array (flag 0x80, always with 0x10) never takes the
        // raw integer-word store: every generic write goes to `rt_array_set`,
        // which unboxes a float and traps on anything else.
        let is_f64_packed = f64_packed_condition(builder, ptr_bits);
        let is_inline_int = builder.ins().band_not(is_inline_int, is_f64_packed);
        let inline_block = builder.create_block();
        let wide_block = builder.create_block();
        builder.ins().brif(is_inline_int, inline_block, &[], wide_block, &[]);
        builder.seal_block(words_block);
        builder.switch_to_block(inline_block);
        let inline_word = builder.ins().sshr_imm(value, 3);
        builder.ins().store(MemFlags::new(), inline_word, slot_ptr, 0);
        builder.ins().jump(done_block, &[one]);
        builder.seal_block(inline_block);
        builder.set_cold_block(wide_block);
        builder.switch_to_block(wide_block);
        // Not an inline int: a wide (heap-boxed) integer, or a value the word
        // layout cannot hold (nil/float/text). `rt_array_set` stores the former
        // as a raw word and returns the array to the tagged layout for the latter.
        let set_ok = call_runtime_3(ctx, builder, "rt_array_set", array, index, value);
        let set_ok64 = builder.ins().uextend(types::I64, set_ok);
        builder.ins().jump(done_block, &[set_ok64]);
        builder.seal_block(wide_block);
    }

    if let Some(byte_block) = byte_block {
        // `value` is a tagged word, as `rt_array_set` takes it: decode an inline
        // int before the byte store. Its raw low byte used to be stored, so
        // `bytes.set(1, 9)` wrote 72. Anything else goes to the runtime, which
        // decodes a wide integer and stops on a non-integer.
        builder.switch_to_block(byte_block);
        let value_tag = builder.ins().band(value, tag_mask);
        let is_inline_int = builder.ins().icmp_imm(IntCC::Equal, value_tag, 0);
        let byte_store_block = builder.create_block();
        let byte_call_block = builder.create_block();
        builder
            .ins()
            .brif(is_inline_int, byte_store_block, &[], byte_call_block, &[]);
        builder.seal_block(byte_block);
        builder.switch_to_block(byte_store_block);
        let byte_ptr = builder.ins().iadd(data_ptr, normalized_index);
        let decoded = builder.ins().sshr_imm(value, 3);
        let byte_value = builder.ins().ireduce(types::I8, decoded);
        builder.ins().store(MemFlags::new(), byte_value, byte_ptr, 0);
        builder.ins().jump(done_block, &[one]);
        builder.seal_block(byte_store_block);
        builder.set_cold_block(byte_call_block);
        builder.switch_to_block(byte_call_block);
        let set_ok = call_runtime_3(ctx, builder, "rt_array_set", array, index, value);
        let set_ok64 = builder.ins().uextend(types::I64, set_ok);
        builder.ins().jump(done_block, &[set_ok64]);
        builder.seal_block(byte_call_block);
    }

    builder.switch_to_block(word_block);
    let slot_offset = builder.ins().ishl_imm(normalized_index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    builder.ins().store(MemFlags::new(), value, slot_ptr, 0);
    builder.ins().jump(done_block, &[one]);
    builder.seal_block(word_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    if let Some(dest) = dest {
        ctx.vreg_values.insert(*dest, result);
    }
    Ok(true)
}

fn compile_inline_array_set_word<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 3 {
        return Ok(false);
    }

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let value = get_vreg_or_default(ctx, builder, &args[2]);
    let zero = builder.ins().iconst(types::I64, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    let index_is_unsigned = vreg_is_signed(ctx, args[1]) == Some(false);

    let bounds_block = builder.create_block();
    let store_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);

    // Guard: must be heap pointer (tag == 1) before dereferencing.
    let tag = builder.ins().band(array, tag_mask);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
    builder.ins().brif(is_heap, bounds_block, &[], done_block, &[zero]);

    builder.switch_to_block(bounds_block);
    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let normalized_index = if index_is_unsigned {
        index
    } else {
        let negative = builder.ins().icmp(IntCC::SignedLessThan, index, zero);
        let from_end = builder.ins().iadd(len, index);
        builder.ins().select(negative, from_end, index)
    };
    let in_bounds = if index_is_unsigned {
        builder.ins().icmp(IntCC::UnsignedLessThan, normalized_index, len)
    } else {
        let ge_zero = builder
            .ins()
            .icmp(IntCC::SignedGreaterThanOrEqual, normalized_index, zero);
        let lt_len = builder.ins().icmp(IntCC::SignedLessThan, normalized_index, len);
        builder.ins().band(ge_zero, lt_len)
    };
    brif_store_in_bounds(
        ctx,
        builder,
        dest,
        in_bounds,
        store_block,
        done_block,
        zero,
        array,
        index,
    );
    builder.seal_block(bounds_block);

    builder.switch_to_block(store_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    let slot_offset = builder.ins().ishl_imm(normalized_index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    builder.ins().store(MemFlags::new(), value, slot_ptr, 0);
    builder.ins().jump(done_block, &[one]);
    builder.seal_block(store_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    if let Some(dest) = dest {
        ctx.vreg_values.insert(*dest, result);
    }
    Ok(true)
}

fn compile_scalar_numeric_xor_sum_u64<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    raw_data: bool,
) -> InstrResult<bool> {
    let expected_args = if raw_data { 3 } else { 2 };
    if args.len() != expected_args {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let first_arg = coerce_vreg_to_i64(ctx, builder, args[0]);
    let length_arg = if raw_data {
        Some(coerce_vreg_to_i64(ctx, builder, args[1]))
    } else {
        None
    };
    let xor_value = coerce_vreg_to_i64(ctx, builder, args[if raw_data { 2 } else { 1 }]);
    let zero = builder.ins().iconst(types::I64, 0);
    let min_heap_value = builder.ins().iconst(types::I64, 4096);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = if raw_data {
        first_arg
    } else {
        builder.ins().band(first_arg, ptr_mask)
    };

    let kind_block = builder.create_block();
    let len_block = builder.create_block();
    let loop_block = builder.create_block();
    let body_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(loop_block, types::I64);
    builder.append_block_param(loop_block, types::I64);
    builder.append_block_param(loop_block, types::I64);
    builder.append_block_param(body_block, types::I64);
    builder.append_block_param(body_block, types::I64);
    builder.append_block_param(body_block, types::I64);
    builder.append_block_param(done_block, types::I64);

    let length: Value;
    if raw_data {
        length = length_arg.expect("raw numeric xor-sum lowering provides length");
        builder.ins().jump(loop_block, &[zero, zero, ptr_bits]);
    } else {
        let too_small = builder.ins().icmp(IntCC::SignedLessThan, first_arg, min_heap_value);
        builder.ins().brif(too_small, done_block, &[zero], kind_block, &[]);

        builder.switch_to_block(kind_block);
        let tag = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
        let tag64 = builder.ins().uextend(types::I64, tag);
        let is_array = builder.ins().icmp_imm(IntCC::Equal, tag64, 2);
        builder.ins().brif(is_array, len_block, &[], done_block, &[zero]);
        builder.seal_block(kind_block);

        builder.switch_to_block(len_block);
        length = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 8);
        let negative_len = builder.ins().icmp(IntCC::SignedLessThan, length, zero);
        let data_ptr = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 24);
        builder
            .ins()
            .brif(negative_len, done_block, &[zero], loop_block, &[zero, zero, data_ptr]);
        builder.seal_block(len_block);
    }

    builder.switch_to_block(loop_block);
    let sum = builder.block_params(loop_block)[0];
    let idx = builder.block_params(loop_block)[1];
    let cursor = builder.block_params(loop_block)[2];
    let has_more = builder.ins().icmp(IntCC::SignedLessThan, idx, length);
    let result_sum = if raw_data { sum } else { builder.ins().ishl_imm(sum, 3) };
    builder
        .ins()
        .brif(has_more, body_block, &[sum, idx, cursor], done_block, &[result_sum]);

    builder.switch_to_block(body_block);
    let sum = builder.block_params(body_block)[0];
    let idx = builder.block_params(body_block)[1];
    let cursor = builder.block_params(body_block)[2];
    let value = builder.ins().load(types::I64, MemFlags::new(), cursor, 0);
    let xored = builder.ins().bxor(value, xor_value);
    let next_sum = builder.ins().iadd(sum, xored);
    let next_idx = builder.ins().iadd_imm(idx, 1);
    let next_cursor = builder.ins().iadd_imm(cursor, 8);
    builder.ins().jump(loop_block, &[next_sum, next_idx, next_cursor]);
    builder.seal_block(body_block);
    builder.seal_block(loop_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

/// Sibling of `compile_inline_numeric_contains_u64`: same overgeneration bug
/// (unconditional I64X2 SIMD with no target gate, see the `use_simd` comment
/// there). Dispatches to a pure-scalar reduction on targets without a
/// hardware-supported vector unit at this width.
fn compile_inline_numeric_xor_sum_u64<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    raw_data: bool,
) -> InstrResult<bool> {
    let use_simd = matches!(
        ctx.module.isa().triple().architecture,
        target_lexicon::Architecture::X86_64 | target_lexicon::Architecture::Aarch64(_)
    );
    if !use_simd {
        return compile_scalar_numeric_xor_sum_u64(ctx, builder, dest, args, raw_data);
    }

    let expected_args = if raw_data { 3 } else { 2 };
    if args.len() != expected_args {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let first_arg = coerce_vreg_to_i64(ctx, builder, args[0]);
    let length_arg = if raw_data {
        Some(coerce_vreg_to_i64(ctx, builder, args[1]))
    } else {
        None
    };
    let xor_value = coerce_vreg_to_i64(ctx, builder, args[if raw_data { 2 } else { 1 }]);
    let zero = builder.ins().iconst(types::I64, 0);
    let min_heap_value = builder.ins().iconst(types::I64, 4096);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = if raw_data {
        first_arg
    } else {
        builder.ins().band(first_arg, ptr_mask)
    };

    let kind_block = builder.create_block();
    let len_block = builder.create_block();
    let loop_block = builder.create_block();
    let chunk_block = builder.create_block();
    let chunk_second_block = builder.create_block();
    let tail_block = builder.create_block();
    let tail_scalar_block = builder.create_block();
    let tail_body_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(loop_block, types::I64X2);
    builder.append_block_param(loop_block, types::I64X2);
    builder.append_block_param(loop_block, types::I64X2);
    builder.append_block_param(loop_block, types::I64X2);
    builder.append_block_param(loop_block, types::I64);
    builder.append_block_param(loop_block, types::I64);
    builder.append_block_param(chunk_second_block, types::I64X2);
    builder.append_block_param(chunk_second_block, types::I64X2);
    builder.append_block_param(chunk_second_block, types::I64X2);
    builder.append_block_param(chunk_second_block, types::I64X2);
    builder.append_block_param(chunk_second_block, types::I64);
    builder.append_block_param(chunk_second_block, types::I64);
    builder.append_block_param(tail_block, types::I64X2);
    builder.append_block_param(tail_block, types::I64X2);
    builder.append_block_param(tail_block, types::I64X2);
    builder.append_block_param(tail_block, types::I64X2);
    builder.append_block_param(tail_block, types::I64);
    builder.append_block_param(tail_block, types::I64);
    builder.append_block_param(tail_scalar_block, types::I64);
    builder.append_block_param(tail_scalar_block, types::I64);
    builder.append_block_param(tail_scalar_block, types::I64);
    builder.append_block_param(done_block, types::I64);

    let xor_vec = builder.ins().splat(types::I64X2, xor_value);

    if raw_data {
        let length = length_arg.expect("raw numeric xor-sum lowering provides length");
        let negative_len = builder.ins().icmp(IntCC::SignedLessThan, length, zero);
        let zero_vec = builder.ins().splat(types::I64X2, zero);
        builder.ins().brif(
            negative_len,
            done_block,
            &[zero],
            loop_block,
            &[zero_vec, zero_vec, zero_vec, zero_vec, zero, ptr_bits],
        );
    } else {
        let too_small = builder.ins().icmp(IntCC::SignedLessThan, first_arg, min_heap_value);
        builder.ins().brif(too_small, done_block, &[zero], kind_block, &[]);

        builder.switch_to_block(kind_block);
        let tag = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
        let tag64 = builder.ins().uextend(types::I64, tag);
        let is_array = builder.ins().icmp_imm(IntCC::Equal, tag64, 2);
        builder.ins().brif(is_array, len_block, &[], done_block, &[zero]);
        builder.seal_block(kind_block);

        builder.switch_to_block(len_block);
        let length = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 8);
        let negative_len = builder.ins().icmp(IntCC::SignedLessThan, length, zero);
        let data_ptr = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 24);
        let zero_vec = builder.ins().splat(types::I64X2, zero);
        builder.ins().brif(
            negative_len,
            done_block,
            &[zero],
            loop_block,
            &[zero_vec, zero_vec, zero_vec, zero_vec, zero, data_ptr],
        );
        builder.seal_block(len_block);
    }

    builder.switch_to_block(loop_block);
    let sum0 = builder.block_params(loop_block)[0];
    let sum1 = builder.block_params(loop_block)[1];
    let sum2 = builder.block_params(loop_block)[2];
    let sum3 = builder.block_params(loop_block)[3];
    let idx = builder.block_params(loop_block)[4];
    let cursor = builder.block_params(loop_block)[5];
    let length = if raw_data {
        length_arg.expect("raw numeric xor-sum lowering provides length")
    } else {
        builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 8)
    };
    let idx_plus_fifteen = builder.ins().iadd_imm(idx, 15);
    let has_chunk = builder.ins().icmp(IntCC::SignedLessThan, idx_plus_fifteen, length);
    builder.ins().brif(
        has_chunk,
        chunk_block,
        &[],
        tail_block,
        &[sum0, sum1, sum2, sum3, idx, cursor],
    );

    builder.switch_to_block(chunk_block);
    let value0 = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 0);
    let value1 = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 16);
    let value2 = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 32);
    let value3 = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 48);
    let xored0 = builder.ins().bxor(value0, xor_vec);
    let xored1 = builder.ins().bxor(value1, xor_vec);
    let xored2 = builder.ins().bxor(value2, xor_vec);
    let xored3 = builder.ins().bxor(value3, xor_vec);
    let next_sum0 = builder.ins().iadd(sum0, xored0);
    let next_sum1 = builder.ins().iadd(sum1, xored1);
    let next_sum2 = builder.ins().iadd(sum2, xored2);
    let next_sum3 = builder.ins().iadd(sum3, xored3);
    let next_idx = builder.ins().iadd_imm(idx, 8);
    let next_cursor = builder.ins().iadd_imm(cursor, 64);
    builder.ins().jump(
        chunk_second_block,
        &[next_sum0, next_sum1, next_sum2, next_sum3, next_idx, next_cursor],
    );
    builder.seal_block(chunk_block);

    builder.switch_to_block(chunk_second_block);
    let sum0 = builder.block_params(chunk_second_block)[0];
    let sum1 = builder.block_params(chunk_second_block)[1];
    let sum2 = builder.block_params(chunk_second_block)[2];
    let sum3 = builder.block_params(chunk_second_block)[3];
    let idx = builder.block_params(chunk_second_block)[4];
    let cursor = builder.block_params(chunk_second_block)[5];
    let value0 = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 0);
    let value1 = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 16);
    let value2 = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 32);
    let value3 = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 48);
    let xored0 = builder.ins().bxor(value0, xor_vec);
    let xored1 = builder.ins().bxor(value1, xor_vec);
    let xored2 = builder.ins().bxor(value2, xor_vec);
    let xored3 = builder.ins().bxor(value3, xor_vec);
    let next_sum0 = builder.ins().iadd(sum0, xored0);
    let next_sum1 = builder.ins().iadd(sum1, xored1);
    let next_sum2 = builder.ins().iadd(sum2, xored2);
    let next_sum3 = builder.ins().iadd(sum3, xored3);
    let next_idx = builder.ins().iadd_imm(idx, 8);
    let next_cursor = builder.ins().iadd_imm(cursor, 64);
    builder.ins().jump(
        loop_block,
        &[next_sum0, next_sum1, next_sum2, next_sum3, next_idx, next_cursor],
    );
    builder.seal_block(chunk_second_block);
    builder.seal_block(loop_block);

    builder.switch_to_block(tail_block);
    let tail_sum_vec0 = builder.block_params(tail_block)[0];
    let tail_sum_vec1 = builder.block_params(tail_block)[1];
    let tail_sum_vec2 = builder.block_params(tail_block)[2];
    let tail_sum_vec3 = builder.block_params(tail_block)[3];
    let tail_idx = builder.block_params(tail_block)[4];
    let tail_cursor = builder.block_params(tail_block)[5];
    let has_tail = builder.ins().icmp(IntCC::SignedLessThan, tail_idx, length);
    let tail_sum_vec01 = builder.ins().iadd(tail_sum_vec0, tail_sum_vec1);
    let tail_sum_vec23 = builder.ins().iadd(tail_sum_vec2, tail_sum_vec3);
    let tail_sum_vec = builder.ins().iadd(tail_sum_vec01, tail_sum_vec23);
    let tail_sum_lo = builder.ins().extractlane(tail_sum_vec, 0);
    let tail_sum_hi = builder.ins().extractlane(tail_sum_vec, 1);
    let tail_sum = builder.ins().iadd(tail_sum_lo, tail_sum_hi);
    let result_sum = if raw_data {
        tail_sum
    } else {
        builder.ins().ishl_imm(tail_sum, 3)
    };
    builder.ins().brif(
        has_tail,
        tail_scalar_block,
        &[tail_sum, tail_idx, tail_cursor],
        done_block,
        &[result_sum],
    );

    builder.switch_to_block(tail_scalar_block);
    let tail_sum = builder.block_params(tail_scalar_block)[0];
    let tail_idx = builder.block_params(tail_scalar_block)[1];
    let tail_cursor = builder.block_params(tail_scalar_block)[2];
    let has_tail = builder.ins().icmp(IntCC::SignedLessThan, tail_idx, length);
    let result_sum = if raw_data {
        tail_sum
    } else {
        builder.ins().ishl_imm(tail_sum, 3)
    };
    builder
        .ins()
        .brif(has_tail, tail_body_block, &[], done_block, &[result_sum]);

    builder.switch_to_block(tail_body_block);
    let value = builder.ins().load(types::I64, MemFlags::new(), tail_cursor, 0);
    let xored = builder.ins().bxor(value, xor_value);
    let next_tail_sum = builder.ins().iadd(tail_sum, xored);
    let next_tail_idx = builder.ins().iadd_imm(tail_idx, 1);
    let next_tail_cursor = builder.ins().iadd_imm(tail_cursor, 8);
    builder
        .ins()
        .jump(tail_scalar_block, &[next_tail_sum, next_tail_idx, next_tail_cursor]);
    builder.seal_block(tail_body_block);
    builder.seal_block(tail_scalar_block);
    builder.seal_block(tail_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

fn vector_compare_mask_i64x2(builder: &mut FunctionBuilder, lhs: Value, rhs: Value) -> Value {
    builder.ins().icmp(IntCC::Equal, lhs, rhs)
}

fn compile_inline_numeric_contains_u64<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    raw_data: bool,
) -> InstrResult<bool> {
    let expected_args = if raw_data { 3 } else { 2 };
    if args.len() != expected_args {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let array_or_data = coerce_vreg_to_i64(ctx, builder, args[0]);
    let length_arg = if raw_data {
        Some(coerce_vreg_to_i64(ctx, builder, args[1]))
    } else {
        None
    };
    let needle_arg = if raw_data { args[2] } else { args[1] };
    let needle = coerce_vreg_to_i64(ctx, builder, needle_arg);
    let zero = builder.ins().iconst(types::I64, 0);
    let one = builder.ins().iconst(types::I64, 1);

    // The chunked path below emits explicit I64X2 SIMD (`vany_true.i64x2` +
    // friends). Cranelift's ISLE lowering for those ops is only implemented on
    // backends with a real 128-bit-capable vector unit; on riscv64 without the
    // V extension (`min_vec_reg_size() == 0`) there is no lowering rule at all
    // and codegen aborts with "should be implemented in ISLE" (see
    // doc/08_tracking/bug/riscv64_kernel_codegen_blocker_2026-07-20.md). x86_64
    // (SSE2 baseline) and aarch64 (NEON baseline) always have hardware support,
    // so restrict the SIMD chunk fast path to those and fall back to the plain
    // scalar per-element loop everywhere else — this was MIR/codegen
    // overgeneration (emitting SIMD unconditionally), not a genuine gap that
    // needs a new ISLE rule for hardware that may not exist.
    let use_simd = matches!(
        ctx.module.isa().triple().architecture,
        target_lexicon::Architecture::X86_64 | target_lexicon::Architecture::Aarch64(_)
    );

    let ptr_bits = if raw_data {
        None
    } else {
        let ptr_mask = builder.ins().iconst(types::I64, !7i64);
        Some(builder.ins().band(array_or_data, ptr_mask))
    };
    let kind_block = if raw_data { None } else { Some(builder.create_block()) };
    let len_block = if raw_data { None } else { Some(builder.create_block()) };
    let loop_block = builder.create_block();
    let chunk_block = if use_simd { Some(builder.create_block()) } else { None };
    let chunk_second_block = if use_simd { Some(builder.create_block()) } else { None };
    let tail_block = builder.create_block();
    let tail_body_block = builder.create_block();
    let found_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(loop_block, types::I64);
    builder.append_block_param(loop_block, types::I64);
    if let Some(chunk_second_block) = chunk_second_block {
        builder.append_block_param(chunk_second_block, types::I64);
        builder.append_block_param(chunk_second_block, types::I64);
    }
    builder.append_block_param(tail_block, types::I64);
    builder.append_block_param(tail_block, types::I64);
    builder.append_block_param(tail_body_block, types::I64);
    builder.append_block_param(tail_body_block, types::I64);
    builder.append_block_param(done_block, types::I64);

    let length: Value;
    if raw_data {
        length = length_arg.unwrap();
        builder.ins().jump(loop_block, &[zero, array_or_data]);
    } else {
        let ptr_bits = ptr_bits.unwrap();
        let kind_block = kind_block.unwrap();
        let len_block = len_block.unwrap();
        let min_heap_value = builder.ins().iconst(types::I64, 4096);
        let too_small = builder.ins().icmp(IntCC::SignedLessThan, array_or_data, min_heap_value);
        builder.ins().brif(too_small, done_block, &[zero], kind_block, &[]);

        builder.switch_to_block(kind_block);
        let tag = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
        let tag64 = builder.ins().uextend(types::I64, tag);
        let is_array = builder.ins().icmp_imm(IntCC::Equal, tag64, 2);
        builder.ins().brif(is_array, len_block, &[], done_block, &[zero]);
        builder.seal_block(kind_block);

        builder.switch_to_block(len_block);
        length = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 8);
        let negative_len = builder.ins().icmp(IntCC::SignedLessThan, length, zero);
        let data_ptr = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 24);
        builder
            .ins()
            .brif(negative_len, done_block, &[zero], loop_block, &[zero, data_ptr]);
        builder.seal_block(len_block);
    }

    builder.switch_to_block(loop_block);
    let idx = builder.block_params(loop_block)[0];
    let cursor = builder.block_params(loop_block)[1];
    if let (Some(chunk_block), Some(chunk_second_block)) = (chunk_block, chunk_second_block) {
        let idx_plus_seven = builder.ins().iadd_imm(idx, 7);
        let has_chunk = builder.ins().icmp(IntCC::SignedLessThan, idx_plus_seven, length);
        builder
            .ins()
            .brif(has_chunk, chunk_block, &[], tail_block, &[idx, cursor]);

        builder.switch_to_block(chunk_block);
        let needle_vec = builder.ins().splat(types::I64X2, needle);
        let first_values = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 0);
        let mut hit_mask = vector_compare_mask_i64x2(builder, first_values, needle_vec);
        for offset in [16, 32, 48] {
            let values = builder.ins().load(types::I64X2, MemFlags::new(), cursor, offset);
            let mask = vector_compare_mask_i64x2(builder, values, needle_vec);
            hit_mask = builder.ins().bor(hit_mask, mask);
        }
        let any_hit = builder.ins().vany_true(hit_mask);
        let chunk_hit = builder.ins().icmp_imm(IntCC::NotEqual, any_hit, 0);
        let next_idx = builder.ins().iadd_imm(idx, 8);
        let next_cursor = builder.ins().iadd_imm(cursor, 64);
        builder.ins().brif(
            chunk_hit,
            found_block,
            &[],
            chunk_second_block,
            &[next_idx, next_cursor],
        );
        builder.seal_block(chunk_block);

        builder.switch_to_block(chunk_second_block);
        let idx = builder.block_params(chunk_second_block)[0];
        let cursor = builder.block_params(chunk_second_block)[1];
        let idx_plus_seven = builder.ins().iadd_imm(idx, 7);
        let has_chunk = builder.ins().icmp(IntCC::SignedLessThan, idx_plus_seven, length);
        let second_test_block = builder.create_block();
        builder
            .ins()
            .brif(has_chunk, second_test_block, &[], tail_block, &[idx, cursor]);
        builder.seal_block(chunk_second_block);

        builder.switch_to_block(second_test_block);
        let first_values = builder.ins().load(types::I64X2, MemFlags::new(), cursor, 0);
        let mut hit_mask = vector_compare_mask_i64x2(builder, first_values, needle_vec);
        for offset in [16, 32, 48] {
            let values = builder.ins().load(types::I64X2, MemFlags::new(), cursor, offset);
            let mask = vector_compare_mask_i64x2(builder, values, needle_vec);
            hit_mask = builder.ins().bor(hit_mask, mask);
        }
        let any_hit = builder.ins().vany_true(hit_mask);
        let chunk_hit = builder.ins().icmp_imm(IntCC::NotEqual, any_hit, 0);
        let next_idx = builder.ins().iadd_imm(idx, 8);
        let next_cursor = builder.ins().iadd_imm(cursor, 64);
        builder
            .ins()
            .brif(chunk_hit, found_block, &[], loop_block, &[next_idx, next_cursor]);
        builder.seal_block(second_test_block);
    } else {
        // No hardware vector support on this target: skip the chunked SIMD
        // fast path entirely and scan every element scalar-wise via tail_block.
        builder.ins().jump(tail_block, &[idx, cursor]);
    }
    builder.seal_block(loop_block);

    builder.switch_to_block(tail_block);
    let tail_idx = builder.block_params(tail_block)[0];
    let tail_cursor = builder.block_params(tail_block)[1];
    let has_tail = builder.ins().icmp(IntCC::SignedLessThan, tail_idx, length);
    builder
        .ins()
        .brif(has_tail, tail_body_block, &[tail_idx, tail_cursor], done_block, &[zero]);

    builder.switch_to_block(tail_body_block);
    let tail_idx = builder.block_params(tail_body_block)[0];
    let tail_cursor = builder.block_params(tail_body_block)[1];
    let value = builder.ins().load(types::I64, MemFlags::new(), tail_cursor, 0);
    let hit = builder.ins().icmp(IntCC::Equal, value, needle);
    let next_tail_idx = builder.ins().iadd_imm(tail_idx, 1);
    let next_tail_cursor = builder.ins().iadd_imm(tail_cursor, 8);
    builder
        .ins()
        .brif(hit, found_block, &[], tail_block, &[next_tail_idx, next_tail_cursor]);
    builder.seal_block(tail_body_block);
    builder.seal_block(tail_block);

    builder.switch_to_block(found_block);
    builder.ins().jump(done_block, &[one]);
    builder.seal_block(found_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

fn compile_inline_typed_bytes_data_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        // Pure read with an unused result: nothing to emit.
        return Ok(true);
    };
    let tagged_ptr = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    // Bit 0 of the pointer is the layout tag computed once per loop by the MIR
    // preheader: set = slot layout (8-byte tagged elements), clear = byte-packed.
    let data_ptr = builder.ins().band_imm(tagged_ptr, !1i64);
    let widened = if ctx.fam_arrays || ctx.baremetal {
        // The hoisted data pointer is the items base (FAM: header+16; non-FAM
        // freestanding: the items pointer); elements are tagged slots on every
        // freestanding runtime, so decode the byte instead of reading raw memory.
        let slot_off = builder.ins().imul_imm(index, 8);
        let slot_ptr = builder.ins().iadd(data_ptr, slot_off);
        let slot = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
        decode_byte_from_slot(builder, slot)
    } else {
        let packed_block = builder.create_block();
        let slot_block = builder.create_block();
        let join_block = builder.create_block();
        builder.append_block_param(join_block, types::I64);
        let is_slot = builder.ins().band_imm(tagged_ptr, 1);
        builder.ins().brif(is_slot, slot_block, &[], packed_block, &[]);

        builder.switch_to_block(packed_block);
        let byte_ptr = builder.ins().iadd(data_ptr, index);
        let loaded = builder.ins().load(types::I8, MemFlags::new(), byte_ptr, 0);
        let packed_value = builder.ins().uextend(types::I64, loaded);
        builder.ins().jump(join_block, &[packed_value]);
        builder.seal_block(packed_block);

        builder.switch_to_block(slot_block);
        let slot_off = builder.ins().imul_imm(index, 8);
        let slot_ptr = builder.ins().iadd(data_ptr, slot_off);
        let slot = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
        let slot_value = decode_byte_from_slot_hosted(ctx, builder, slot);
        builder.ins().jump(join_block, &[slot_value]);
        builder.seal_block(slot_block);

        builder.switch_to_block(join_block);
        builder.seal_block(join_block);
        builder.block_params(join_block)[0]
    };
    ctx.vreg_values.insert(*dest, widened);
    Ok(true)
}

fn compile_inline_typed_words_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        // Pure read with an unused result: nothing to emit.
        return Ok(true);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let zero = builder.ins().iconst(types::I64, 0);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let index_is_unsigned = vreg_is_signed(ctx, args[1]) == Some(false);

    let load_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);

    let ptr_bits = builder.ins().band(array, ptr_mask);
    let normalized_index = brif_word_slot(
        ctx,
        builder,
        array,
        ptr_bits,
        index,
        index_is_unsigned,
        load_block,
        done_block,
        zero,
        false,
    );

    builder.switch_to_block(load_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    let slot_offset = builder.ins().imul_imm(normalized_index, 8);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let raw = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
    // This inliner is reached from typed `[u32]`/`[u64]` array lowering. Values
    // in that lane are stored by the typed push/set paths as tagged integers, so
    // the generated hot path can untag directly instead of rediscovering the slot
    // representation on every read. Generic/mixed arrays still use `rt_index_get`.
    let word = maybe_packed_u64_load_word(ctx, builder, ptr_bits, raw, width);
    builder.ins().jump(done_block, &[word]);
    builder.seal_block(load_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

/// The per-back-edge `rt_pool_safepoint` of an ordinary JIT run, guarded by a
/// flag read once per function activation: `rt_pool_worker_active()` is called
/// at the top of the entry block, and each back edge tests that value and
/// calls the safepoint only on a pool worker (a cold block).
///
/// Sound because a thread's worker status never changes: the runtime sets the
/// flag once, in the worker's thread entry before its first task, and never
/// clears it, and an activation runs on one thread. On every other thread the
/// safepoint is a no-op (`rt_pool_safepoint` returns at its own flag test), so
/// the call, its return and the thread-local load were pure loop overhead.
///
/// Both calls go through the runtime's address as a constant: the JIT runs in
/// the process that holds the runtime, and this needs no symbol in objects
/// built for runtimes that do not define the new entry. Returns false, and
/// the ordinary call is emitted, on every other lane.
/// Record: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 1a)
const AOT_SAFEPOINT_STRIDE: i64 = 1024;

pub(super) fn compile_jit_safepoint<M: Module>(ctx: &mut InstrContext<'_, M>, builder: &mut FunctionBuilder) -> bool {
    use cranelift_codegen::cursor::{Cursor, FuncCursor};
    if !jit_reports_runtime_errors(ctx) {
        let (Some(var), Some(&safepoint_id)) = (ctx.aot_safepoint_var, ctx.runtime_funcs.get("rt_pool_safepoint")) else {
            return false;
        };
        let count = builder.use_var(var);
        let next = builder.ins().iadd_imm(count, -1);
        builder.def_var(var, next);
        let safepoint_block = builder.create_block();
        let continue_block = builder.create_block();
        builder.set_cold_block(safepoint_block);
        builder.ins().brif(next, continue_block, &[], safepoint_block, &[]);

        builder.switch_to_block(safepoint_block);
        builder.seal_block(safepoint_block);
        let safepoint_ref = ctx.module.declare_func_in_func(safepoint_id, builder.func);
        builder.ins().call(safepoint_ref, &[]);
        let reset = builder.ins().iconst(types::I64, AOT_SAFEPOINT_STRIDE);
        builder.def_var(var, reset);
        builder.ins().jump(continue_block, &[]);

        builder.switch_to_block(continue_block);
        builder.seal_block(continue_block);
        return true;
    }
    let (Some(active_addr), Some(safepoint_addr)) = (
        crate::elf_utils::resolve_runtime_symbol("rt_pool_worker_active"),
        crate::elf_utils::resolve_runtime_symbol("rt_pool_safepoint"),
    ) else {
        return false;
    };
    let mut signature = cranelift_codegen::ir::Signature::new(ctx.module.isa().default_call_conv());
    signature.returns.push(cranelift_codegen::ir::AbiParam::new(types::I64));
    let sig_ref = builder.import_signature(signature);

    let flag = match *ctx.pool_worker_flag {
        Some(flag) => flag,
        None => {
            // Top of the entry block: it dominates every back edge, and runs
            // on each activation (and each resume of a state machine).
            let mut cursor = FuncCursor::new(builder.func).at_first_insertion_point(ctx.entry_block);
            let target = cursor.ins().iconst(types::I64, active_addr as i64);
            let call = cursor.ins().call_indirect(sig_ref, target, &[]);
            let flag = cursor.func.dfg.inst_results(call)[0];
            *ctx.pool_worker_flag = Some(flag);
            flag
        }
    };

    let worker_block = builder.create_block();
    let continue_block = builder.create_block();
    builder.set_cold_block(worker_block);
    builder.ins().brif(flag, worker_block, &[], continue_block, &[]);
    builder.switch_to_block(worker_block);
    builder.seal_block(worker_block);
    let target = builder.ins().iconst(types::I64, safepoint_addr as i64);
    builder.ins().call_indirect(sig_ref, target, &[]);
    builder.ins().jump(continue_block, &[]);
    builder.switch_to_block(continue_block);
    builder.seal_block(continue_block);
    true
}

/// Inline `rt_typed_words_i64_at` (`[i64]` signed read). Hot paths, no call and
/// no registry lock: a heap-tagged array, in bounds, then either the packed raw
/// word (flag 0x10) or the tagged inline int (`>> 3`). Only a heap-boxed wide
/// integer in a tagged slot takes the cold runtime call.
fn compile_inline_typed_words_i64_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(true);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let zero = builder.ins().iconst(types::I64, 0);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let index_is_unsigned = vreg_is_signed(ctx, args[1]) == Some(false);

    let load_block = builder.create_block();
    let packed_block = builder.create_block();
    let tagged_block = builder.create_block();
    let inline_block = builder.create_block();
    let cold_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);

    let ptr_bits = builder.ins().band(array, ptr_mask);
    let normalized_index = brif_word_slot(
        ctx,
        builder,
        array,
        ptr_bits,
        index,
        index_is_unsigned,
        load_block,
        done_block,
        zero,
        true,
    );

    builder.switch_to_block(load_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    let slot_offset = builder.ins().imul_imm(normalized_index, 8);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let raw = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
    let is_packed = u64_packed_condition(builder, ptr_bits);
    builder.ins().brif(is_packed, packed_block, &[], tagged_block, &[]);
    builder.seal_block(load_block);

    // An `[i64]` is word-packed only after a wide store; laid out of line, the
    // common tagged read falls through to the join with no taken branch.
    builder.set_cold_block(packed_block);
    builder.switch_to_block(packed_block);
    builder.ins().jump(done_block, &[raw]);
    builder.seal_block(packed_block);

    builder.switch_to_block(tagged_block);
    let slot_tag = builder.ins().band(raw, tag_mask);
    let is_inline_int = builder.ins().icmp_imm(IntCC::Equal, slot_tag, 0);
    builder.ins().brif(is_inline_int, inline_block, &[], cold_block, &[]);
    builder.seal_block(tagged_block);

    builder.switch_to_block(inline_block);
    let payload = builder.ins().sshr_imm(raw, 3);
    builder.ins().jump(done_block, &[payload]);
    builder.seal_block(inline_block);

    builder.set_cold_block(cold_block);
    builder.switch_to_block(cold_block);
    let wide = call_runtime_2(ctx, builder, "rt_typed_words_i64_at", array, index);
    builder.ins().jump(done_block, &[wide]);
    builder.seal_block(cold_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    ctx.vreg_values.insert(*dest, result);
    Ok(true)
}

/// Inline fast path for `rt_typed_words_i64_push(array, value)` on unpacked arrays when
/// `value` fits in inline 61-bit tagged integer range and `len < capacity`.
fn compile_inline_typed_words_i64_push<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let value = coerce_vreg_to_i64(ctx, builder, args[1]);
    let Some(res) = super::helpers::emit_inline_array_push_impl(
        ctx,
        builder,
        "rt_typed_words_i64_push",
        array,
        value,
        true,
        dest.is_some(),
    ) else {
        return Ok(false);
    };
    if let Some(d) = dest {
        ctx.vreg_values.insert(*d, res);
    }
    Ok(true)
}

/// A byte-packed `[u8]` has 1-byte elements, so the 8-byte slot loads of the
/// typed word inliners would read past its data. Such an array only reaches a
/// `[i64]`/`[u64]`/`[u32]` reader through an untyped caller; send it to the
/// byte load (the value the runtime readers return). The current
/// block continues on the word path. FAM targets never byte-pack.
/// Bug: seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27
/// True when this hosted (non-baremetal, non-FAM, unsandboxed) function should
/// report out-of-range array writes, `remove`, and `insert` through
/// `rt_trap_index_oob`. Baremetal/FAM kernel targets and sandboxed JIT modules
/// keep their own conventions.
/// Bug: seed_native_build_drops_out_of_range_write_remove_insert_2026-12-24
fn reports_index_mutation_oob<M: Module>(ctx: &InstrContext<'_, M>) -> bool {
    !ctx.baremetal
        && !ctx.fam_arrays
        && crate::codegen::jit_sandbox::sandbox_state_addr(ctx.func).is_none()
}

/// Branch to `ok_block` when `in_bounds`. Otherwise, when `report_oob` is
/// true, call `rt_trap_index_oob` in a cold block and exit 1; otherwise keep
/// the lane's absent value `oob` on `done_block`.
#[allow(clippy::too_many_arguments)]
fn brif_in_bounds_or_report_if<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    report_oob: bool,
    in_bounds: Value,
    ok_block: Block,
    done_block: Block,
    oob: Value,
    array: Value,
    index: Value,
) {
    if !report_oob {
        builder.ins().brif(in_bounds, ok_block, &[], done_block, &[oob]);
        return;
    }
    let oob_block = builder.create_block();
    builder.set_cold_block(oob_block);
    builder.ins().brif(in_bounds, ok_block, &[], oob_block, &[]);
    builder.switch_to_block(oob_block);
    builder.seal_block(oob_block);
    // The reporter never returns. The block ends in an edge to the reader's
    // `done_block` with a constant made after the call, like the readers' own
    // cold slow path, so nothing is kept live across the call.
    if emit_runtime_error_report(ctx, builder, "rt_trap_index_oob", &[array, index]) {
        let result_type = builder.func.dfg.value_type(oob);
        let unreachable_result = builder.ins().iconst(result_type, 0);
        builder.ins().jump(done_block, &[unreachable_result]);
    }
}

/// Branch to `ok_block` when `in_bounds`. Otherwise an ordinary JIT run
/// reports the interpreter's out-of-bounds error and exits 1 (a cold block);
/// AOT and sandboxed code keep the lane's absent value `oob` on `done_block`.
/// The reporter takes the tagged array and the raw index, the two values the
/// readers already keep live for their slow path, and reads the length itself.
/// The read used to yield nil/0 under the JIT and the program ran on.
/// Bug: doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md
#[allow(clippy::too_many_arguments)]
fn brif_in_bounds_or_report<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    in_bounds: Value,
    ok_block: Block,
    done_block: Block,
    oob: Value,
    array: Value,
    index: Value,
) {
    let report_oob = jit_reports_runtime_errors(ctx);
    brif_in_bounds_or_report_if(ctx, builder, report_oob, in_bounds, ok_block, done_block, oob, array, index);
}

/// The bounds branch of an inlined writer. A writer without a `dest` is the
/// assignment `a[i] = v`: outside the array on hosted targets (JIT and AOT) it
/// reports through `rt_trap_index_oob`. One with a `dest` (`a.set(i, v)`)
/// answers false.
/// Bug: seed_jit_drops_out_of_range_write_remove_insert_2026-12-23
/// Bug: seed_native_build_drops_out_of_range_write_remove_insert_2026-12-24
#[allow(clippy::too_many_arguments)]
fn brif_store_in_bounds<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    in_bounds: Value,
    store_block: Block,
    done_block: Block,
    not_stored: Value,
    array: Value,
    index: Value,
) {
    if dest.is_none() {
        let report_oob = reports_index_mutation_oob(ctx);
        brif_in_bounds_or_report_if(
            ctx,
            builder,
            report_oob,
            in_bounds,
            store_block,
            done_block,
            not_stored,
            array,
            index,
        );
    } else {
        builder.ins().brif(in_bounds, store_block, &[], done_block, &[not_stored]);
    }
}

/// Guard `rt_array_remove`, `rt_array_insert`, and `rt_collection_remove` at
/// the call site on hosted targets so out-of-range array indices trap through
/// `rt_trap_index_oob` instead of silently returning nil/false. Non-array
/// receivers (e.g. nil, dicts) fall through to the runtime function unchanged.
/// Bug: seed_native_build_drops_out_of_range_write_remove_insert_2026-12-24
pub(super) fn guard_array_index_before_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    sffi_name: &str,
    arg_vals: &[Value],
) {
    if !reports_index_mutation_oob(ctx) {
        return;
    }
    let (allow_end, index_is_tagged, array, index) = match (sffi_name, arg_vals) {
        ("rt_array_remove", &[array, index]) => (false, false, array, index),
        ("rt_array_insert", &[array, index, _]) => (true, false, array, index),
        ("rt_collection_remove", &[array, index]) => (false, true, array, index),
        _ => return,
    };

    let header_block = builder.create_block();
    let bounds_block = builder.create_block();
    let oob_block = builder.create_block();
    let call_block = builder.create_block();
    builder.set_cold_block(oob_block);

    let tag = builder.ins().band_imm(array, 7);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
    builder.ins().brif(is_heap, header_block, &[], call_block, &[]);

    builder.switch_to_block(header_block);
    builder.seal_block(header_block);
    let ptr_bits = builder.ins().band_imm(array, !7i64);
    let object_type = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
    let is_array = builder.ins().icmp_imm(IntCC::Equal, object_type, 2);
    builder.ins().brif(is_array, bounds_block, &[], call_block, &[]);

    builder.switch_to_block(bounds_block);
    builder.seal_block(bounds_block);
    let raw_index = if index_is_tagged {
        let key_tag = builder.ins().band_imm(index, 7);
        let is_int = builder.ins().icmp_imm(IntCC::Equal, key_tag, 0);
        let check_block = builder.create_block();
        builder.ins().brif(is_int, check_block, &[], call_block, &[]);
        builder.switch_to_block(check_block);
        builder.seal_block(check_block);
        builder.ins().sshr_imm(index, 3)
    } else {
        index
    };
    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let cc = if allow_end {
        IntCC::UnsignedLessThanOrEqual
    } else {
        IntCC::UnsignedLessThan
    };
    let in_bounds = builder.ins().icmp(cc, raw_index, len);
    builder.ins().brif(in_bounds, call_block, &[], oob_block, &[]);

    builder.switch_to_block(oob_block);
    builder.seal_block(oob_block);
    if emit_runtime_error_report(ctx, builder, "rt_trap_index_oob", &[array, raw_index]) {
        builder.ins().jump(call_block, &[]);
    }

    builder.switch_to_block(call_block);
    builder.seal_block(call_block);
}

/// `a[i] = v` through an out-of-line writer, which answers false when it wrote
/// nothing: outside an array that is the runtime error of the read `a[i]`. A
/// receiver that is not an array keeps the writer's own rule.
/// `rt_index_set` takes the index as a tagged value, the typed writers raw.
/// Bug: seed_jit_drops_out_of_range_write_remove_insert_2026-12-23
fn report_dropped_index_store<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    writer: &str,
    stored: Value,
    array: Value,
    index: Value,
) {
    let index_is_tagged = match writer {
        "rt_index_set" => true,
        "rt_typed_words_u64_set" | "rt_typed_words_i64_set" | "rt_typed_f64_set" => false,
        _ => return,
    };
    if !reports_index_mutation_oob(ctx) {
        return;
    }
    let dropped_block = builder.create_block();
    let heap_block = builder.create_block();
    let report_block = builder.create_block();
    let done_block = builder.create_block();
    for block in [dropped_block, heap_block, report_block] {
        builder.set_cold_block(block);
    }
    builder.ins().brif(stored, done_block, &[], dropped_block, &[]);

    builder.switch_to_block(dropped_block);
    builder.seal_block(dropped_block);
    let tag = builder.ins().band_imm(array, 7);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
    builder.ins().brif(is_heap, heap_block, &[], done_block, &[]);

    builder.switch_to_block(heap_block);
    builder.seal_block(heap_block);
    let ptr_bits = builder.ins().band_imm(array, !7i64);
    let object_type = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
    let is_array = builder.ins().icmp_imm(IntCC::Equal, object_type, 2);
    builder.ins().brif(is_array, report_block, &[], done_block, &[]);

    builder.switch_to_block(report_block);
    builder.seal_block(report_block);
    let raw_index = if index_is_tagged {
        call_runtime_1(ctx, builder, "rt_value_unbox_int", index)
    } else {
        index
    };
    if emit_runtime_error_report(ctx, builder, "rt_trap_index_oob", &[array, raw_index]) {
        builder.ins().jump(done_block, &[]);
    }

    builder.switch_to_block(done_block);
    builder.seal_block(done_block);
}

/// The entry of a typed word reader (`[i64]`, `[u32]`, `[u64]`): branch to
/// `word_block` when `array` is an array of word slots and the index is in
/// bounds, and return the normalized index. Everything else is cold.
///
/// Word path, three branches, none taken, then fallthrough into `word_block`:
/// the heap tag; one compare of the header's object-type and byte-packed bits
/// against "array, not byte-packed"; and one unsigned bounds compare. The
/// header test is what makes that compare sound: a typed reader can be handed
/// anything through an untyped caller (nil, an int, a text, a boxed wide
/// integer or float), and such a value's offset-8 word is not a length (a
/// negative one would pass an unsigned compare and its "data" word would be
/// dereferenced). A real length is never negative, so a negative normalized
/// index is, unsigned, above it.
///
/// Cold side: a receiver that is not an array reports and exits 1 on an
/// ordinary JIT run and yields `absent` on other lanes; a byte-packed `[u8]`
/// (Bug: seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27) gets
/// its own bounds test and a 1-byte load.
///
/// FAM targets have no object-type or flag byte and never byte-pack: they keep
/// the heap-tag test where the reader had one (`fam_tag_check`) and the bounds
/// test (a FAM length is a zero-extended u32).
///
/// An earlier form folded `in_bounds & !is_bytes` into one branch, which
/// reached the word path through a taken branch: 13-24% slower on `[i64]`
/// loops (aarch64). A note here once reported a separate flag branch as 2.9x
/// slower on `[u32]`; that was not reproducible on any measured layout.
/// Record: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 1)
#[allow(clippy::too_many_arguments)]
fn brif_word_slot<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    array: Value,
    ptr_bits: Value,
    index: Value,
    index_is_unsigned: bool,
    word_block: Block,
    done_block: Block,
    absent: Value,
    fam_tag_check: bool,
) -> Value {
    let tag = builder.ins().band_imm(array, 7);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
    if ctx.fam_arrays {
        if fam_tag_check {
            let bounds_block = builder.create_block();
            builder.ins().brif(is_heap, bounds_block, &[], done_block, &[absent]);
            builder.switch_to_block(bounds_block);
            builder.seal_block(bounds_block);
        }
        let (normalized_index, in_bounds) = word_reader_bounds(builder, ptr_bits, index, index_is_unsigned, true);
        brif_in_bounds_or_report(ctx, builder, in_bounds, word_block, done_block, absent, array, index);
        return normalized_index;
    }

    let header_block = builder.create_block();
    let bounds_block = builder.create_block();
    let other_block = builder.create_block();
    builder.set_cold_block(other_block);
    builder.ins().brif(is_heap, header_block, &[], other_block, &[]);

    // Byte 0 is the object type, byte 1 the gc flags (every target is
    // little-endian): `Array` (2) with the byte-packed bit (0x08) clear.
    builder.switch_to_block(header_block);
    builder.seal_block(header_block);
    let header = builder.ins().load(types::I16, MemFlags::new(), ptr_bits, 0);
    let type_and_bytes = builder.ins().band_imm(header, 0x08ff);
    let is_word_array = builder.ins().icmp_imm(IntCC::Equal, type_and_bytes, 0x0002);
    builder.ins().brif(is_word_array, bounds_block, &[], other_block, &[]);

    builder.switch_to_block(bounds_block);
    builder.seal_block(bounds_block);
    let (normalized_index, in_bounds) = word_reader_bounds(builder, ptr_bits, index, index_is_unsigned, false);
    brif_in_bounds_or_report(ctx, builder, in_bounds, word_block, done_block, absent, array, index);

    // Cold: tell a byte-packed array from a receiver that is not an array.
    let other_heap_block = builder.create_block();
    let not_array_block = builder.create_block();
    let bytes_bounds_block = builder.create_block();
    let bytes_block = builder.create_block();
    for block in [other_heap_block, not_array_block, bytes_bounds_block, bytes_block] {
        builder.set_cold_block(block);
    }
    builder.switch_to_block(other_block);
    builder.seal_block(other_block);
    builder.ins().brif(is_heap, other_heap_block, &[], not_array_block, &[]);

    builder.switch_to_block(other_heap_block);
    builder.seal_block(other_heap_block);
    let object_type = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
    let is_array = builder.ins().icmp_imm(IntCC::Equal, object_type, 2);
    builder.ins().brif(is_array, bytes_bounds_block, &[], not_array_block, &[]);

    builder.switch_to_block(not_array_block);
    builder.seal_block(not_array_block);
    if !jit_reports_runtime_errors(ctx) {
        builder.ins().jump(done_block, &[absent]);
    } else if emit_runtime_error_report(ctx, builder, "rt_trap_index_oob", &[array, index]) {
        let unreachable_result = builder.ins().iconst(types::I64, 0);
        builder.ins().jump(done_block, &[unreachable_result]);
    }

    builder.switch_to_block(bytes_bounds_block);
    builder.seal_block(bytes_bounds_block);
    let (byte_index, byte_in_bounds) = word_reader_bounds(builder, ptr_bits, index, index_is_unsigned, false);
    brif_in_bounds_or_report(ctx, builder, byte_in_bounds, bytes_block, done_block, absent, array, index);
    builder.switch_to_block(bytes_block);
    builder.seal_block(bytes_block);
    let base = array_items_base(builder, ptr_bits, false);
    let byte_ptr = builder.ins().iadd(base, byte_index);
    let byte = builder.ins().load(types::I8, MemFlags::new(), byte_ptr, 0);
    let value = builder.ins().uextend(types::I64, byte);
    builder.ins().jump(done_block, &[value]);

    normalized_index
}

/// Length load, negative-index normalization and the single unsigned bounds
/// compare of a typed word reader, for a receiver known to be an array.
fn word_reader_bounds(
    builder: &mut FunctionBuilder,
    ptr_bits: Value,
    index: Value,
    index_is_unsigned: bool,
    fam_arrays: bool,
) -> (Value, Value) {
    let len = array_len_i64(builder, ptr_bits, fam_arrays);
    let normalized_index = if index_is_unsigned {
        index
    } else {
        let index_is_negative = builder.ins().icmp_imm(IntCC::SignedLessThan, index, 0);
        let negative_index = builder.ins().iadd(len, index);
        builder.ins().select(index_is_negative, negative_index, index)
    };
    let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, normalized_index, len);
    (normalized_index, in_bounds)
}

fn branch_byte_packed_to_byte_load<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    header_ptr: Value,
    normalized_index: Value,
    done_block: Block,
) {
    if ctx.fam_arrays {
        return;
    }
    let bytes_block = builder.create_block();
    let words_block = builder.create_block();
    let is_bytes = byte_packed_condition(builder, header_ptr);
    builder.ins().brif(is_bytes, bytes_block, &[], words_block, &[]);
    builder.set_cold_block(bytes_block);
    builder.switch_to_block(bytes_block);
    builder.seal_block(bytes_block);
    let data_ptr = array_items_base(builder, header_ptr, false);
    let byte_ptr = builder.ins().iadd(data_ptr, normalized_index);
    let byte = builder.ins().load(types::I8, MemFlags::new(), byte_ptr, 0);
    let value = builder.ins().uextend(types::I64, byte);
    builder.ins().jump(done_block, &[value]);
    builder.switch_to_block(words_block);
    builder.seal_block(words_block);
}

/// Hoisted `_data_at` loop pointers carry bit 0 = byte-packed (set by the MIR
/// loop hoist). Branch a tagged pointer to a 1-byte load; the current block
/// continues on the word path with bit 0 clear.
/// Bug: seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27
fn branch_tagged_byte_ptr_to_byte_load(
    builder: &mut FunctionBuilder,
    data_ptr: Value,
    index: Value,
    done_block: Block,
) {
    let bytes_block = builder.create_block();
    let words_block = builder.create_block();
    let tag = builder.ins().band_imm(data_ptr, 1);
    let is_bytes = builder.ins().icmp_imm(IntCC::NotEqual, tag, 0);
    builder.ins().brif(is_bytes, bytes_block, &[], words_block, &[]);
    builder.set_cold_block(bytes_block);
    builder.switch_to_block(bytes_block);
    builder.seal_block(bytes_block);
    let base = builder.ins().band_imm(data_ptr, !1i64);
    let byte_ptr = builder.ins().iadd(base, index);
    let byte = builder.ins().load(types::I8, MemFlags::new(), byte_ptr, 0);
    let value = builder.ins().uextend(types::I64, byte);
    builder.ins().jump(done_block, &[value]);
    builder.switch_to_block(words_block);
    builder.seal_block(words_block);
}

/// Finish a straight-line reader that was split by a byte guard.
fn finish_guarded_read(builder: &mut FunctionBuilder, done_block: Block, word: Value) -> Value {
    builder.ins().jump(done_block, &[word]);
    builder.switch_to_block(done_block);
    builder.seal_block(done_block);
    builder.block_params(done_block)[0]
}

fn byte_packed_condition(builder: &mut FunctionBuilder, header_ptr: Value) -> Value {
    let flags = builder.ins().load(types::I8, MemFlags::new(), header_ptr, 1);
    let flags64 = builder.ins().uextend(types::I64, flags);
    let packed = builder.ins().band_imm(flags64, 0x08);
    builder.ins().icmp_imm(IntCC::NotEqual, packed, 0)
}

/// Packed `[f64]` layout bit (`gc_flags::F64_PACKED`, 0x80): `data` holds raw
/// doubles. Always set together with the word-packed bit 0x10.
fn f64_packed_condition(builder: &mut FunctionBuilder, header_ptr: Value) -> Value {
    let flags = builder.ins().load(types::I8, MemFlags::new(), header_ptr, 1);
    let flags64 = builder.ins().uextend(types::I64, flags);
    let packed = builder.ins().band_imm(flags64, 0x80);
    builder.ins().icmp_imm(IntCC::NotEqual, packed, 0)
}

fn u64_packed_condition(builder: &mut FunctionBuilder, header_ptr: Value) -> Value {
    let flags = builder.ins().load(types::I8, MemFlags::new(), header_ptr, 1);
    let flags64 = builder.ins().uextend(types::I64, flags);
    let packed = builder.ins().band_imm(flags64, 0b1_0000);
    builder.ins().icmp_imm(IntCC::NotEqual, packed, 0)
}

/// Emit a branch selecting `fast_val` when `fast_ok` holds, or calling the cold
/// single-argument runtime helper `fallback_fn(arg)` otherwise.
fn fast_value_or_runtime_1<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    fast_ok: Value,
    fast_val: Value,
    fallback_fn: &str,
    arg: Value,
) -> Value {
    let has_fallback = ctx.func_ids.contains_key(fallback_fn) || ctx.runtime_funcs.contains_key(fallback_fn);
    if !has_fallback {
        return fast_val;
    }
    let fallback_block = builder.create_block();
    let merge_block = builder.create_block();
    builder.append_block_param(merge_block, types::I64);
    builder
        .ins()
        .brif(fast_ok, merge_block, &[fast_val], fallback_block, &[]);

    builder.set_cold_block(fallback_block);
    builder.switch_to_block(fallback_block);
    let fallback_val = call_runtime_1(ctx, builder, fallback_fn, arg);
    builder.ins().jump(merge_block, &[fallback_val]);
    builder.seal_block(fallback_block);

    builder.switch_to_block(merge_block);
    builder.seal_block(merge_block);
    builder.block_params(merge_block)[0]
}

fn maybe_packed_u64_load_word<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    header_ptr: Value,
    raw: Value,
    width: i64,
) -> Value {
    let int_payload = builder.ins().sshr_imm(raw, 3);
    if ctx.fam_arrays {
        return match width {
            1 => decode_byte_from_slot(builder, raw),
            4 => builder.ins().band_imm(int_payload, 0xFFFF_FFFF),
            _ => {
                let is_packed = u64_packed_condition(builder, header_ptr);
                builder.ins().select(is_packed, raw, int_payload)
            }
        };
    }
    // Packed `[u64]` arrays hold raw 64-bit words regardless of low tag bits, while
    // unpacked arrays store RuntimeValues (`TAG_INT == 0` inline, `HeapUInt`/`HeapInt` boxed).
    let is_packed = u64_packed_condition(builder, header_ptr);
    let fast_val = builder.ins().select(is_packed, raw, int_payload);
    let tag = builder.ins().band_imm(raw, 7);
    let is_inline_int = builder.ins().icmp_imm(IntCC::Equal, tag, 0);
    let fast_ok = builder.ins().bor(is_packed, is_inline_int);
    let word = fast_value_or_runtime_1(ctx, builder, fast_ok, fast_val, "rt_value_as_u64", raw);
    match width {
        1 => builder.ins().band_imm(word, 0xFF),
        4 => builder.ins().band_imm(word, 0xFFFF_FFFF),
        _ => word,
    }
}

/// A typed integer-word store into a packed `[f64]` array (flag 0x80) is a
/// runtime type error (owner decision 2026-12-01), reachable only through
/// `any`/unsafe: branch cold to `rt_typed_f64_store_type_trap`, which does not
/// return, so no integer word is written into a double slot. FAM runtimes have
/// no packed f64 lane.
fn trap_typed_word_store_into_packed_f64<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    header_ptr: Value,
) {
    const TRAP_FN: &str = "rt_typed_f64_store_type_trap";
    if ctx.fam_arrays || !(ctx.func_ids.contains_key(TRAP_FN) || ctx.runtime_funcs.contains_key(TRAP_FN)) {
        return;
    }
    let is_f64 = f64_packed_condition(builder, header_ptr);
    let trap_block = builder.create_block();
    let store_block = builder.create_block();
    builder.ins().brif(is_f64, trap_block, &[], store_block, &[]);
    builder.set_cold_block(trap_block);
    builder.switch_to_block(trap_block);
    builder.seal_block(trap_block);
    call_runtime_0(ctx, builder, TRAP_FN);
    builder.ins().jump(store_block, &[]);
    builder.switch_to_block(store_block);
    builder.seal_block(store_block);
}

fn maybe_packed_u64_store_word<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    header_ptr: Value,
    value: Value,
    width: i64,
) -> Value {
    trap_typed_word_store_into_packed_f64(ctx, builder, header_ptr);
    let word = if width == 4 {
        builder.ins().band_imm(value, 0xFFFF_FFFF)
    } else {
        value
    };
    let tagged = builder.ins().ishl_imm(word, 3);
    if width != 8 {
        return tagged;
    }
    let is_packed = u64_packed_condition(builder, header_ptr);
    let fast_val = builder.ins().select(is_packed, word, tagged);
    if ctx.fam_arrays {
        return fast_val;
    }
    // Unpacked arrays store RuntimeValues: inline non-negative 60-bit ints (`value < 2^60`,
    // matching `encode_unpacked_u64_slot` / `rt_core_value_u64_compact`), or a boxed `HeapUInt`
    // via `rt_value_u64` so values in `[2^60, u64::MAX]` are never dropped or sign-flipped.
    let high_bits = builder.ins().ushr_imm(word, 60);
    let fits_inline = builder.ins().icmp_imm(IntCC::Equal, high_bits, 0);
    let fast_ok = builder.ins().bor(is_packed, fits_inline);
    fast_value_or_runtime_1(ctx, builder, fast_ok, fast_val, "rt_value_u64", word)
}

fn compile_inline_typed_words_unchecked<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        // Pure read with an unused result: nothing to emit.
        return Ok(true);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);
    branch_byte_packed_to_byte_load(ctx, builder, ptr_bits, index, done_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    let slot_offset = builder.ins().ishl_imm(index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let raw = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
    let word = maybe_packed_u64_load_word(ctx, builder, ptr_bits, raw, width);
    let word = finish_guarded_read(builder, done_block, word);
    ctx.vreg_values.insert(*dest, word);
    Ok(true)
}

fn compile_inline_typed_words_data_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let data_ptr = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);
    branch_tagged_byte_ptr_to_byte_load(builder, data_ptr, index, done_block);
    let slot_offset = builder.ins().ishl_imm(index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let raw = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
    let int_payload = builder.ins().sshr_imm(raw, 3);
    let full_word = if ctx.fam_arrays {
        int_payload
    } else {
        let tag = builder.ins().band_imm(raw, 7);
        let is_inline_int = builder.ins().icmp_imm(IntCC::Equal, tag, 0);
        fast_value_or_runtime_1(ctx, builder, is_inline_int, int_payload, "rt_value_as_u64", raw)
    };
    let word = if width == 4 {
        builder.ins().band_imm(full_word, 0xFFFF_FFFF)
    } else {
        full_word
    };
    let word = finish_guarded_read(builder, done_block, word);
    ctx.vreg_values.insert(*dest, word);
    Ok(true)
}

fn compile_inline_typed_words_data_at_checked<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 3 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let header_or_array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let header_ptr = builder.ins().band(header_or_array, ptr_mask);
    let data_ptr = coerce_vreg_to_i64(ctx, builder, args[1]);
    let index = coerce_vreg_to_i64(ctx, builder, args[2]);
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);
    branch_tagged_byte_ptr_to_byte_load(builder, data_ptr, index, done_block);
    let slot_offset = builder.ins().ishl_imm(index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let raw = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
    let word = maybe_packed_u64_load_word(ctx, builder, header_ptr, raw, 8);
    let word = finish_guarded_read(builder, done_block, word);
    ctx.vreg_values.insert(*dest, word);
    Ok(true)
}

fn compile_inline_typed_words_raw_data_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let data_ptr = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I64);
    branch_tagged_byte_ptr_to_byte_load(builder, data_ptr, index, done_block);
    let slot_offset = builder.ins().ishl_imm(index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let raw = builder.ins().load(types::I64, MemFlags::new(), slot_ptr, 0);
    let raw = finish_guarded_read(builder, done_block, raw);
    ctx.vreg_values.insert(*dest, raw);
    Ok(true)
}

fn compile_inline_typed_words_set<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 3 {
        return Ok(false);
    }

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let raw_index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let index = if width == 4 {
        inline_numeric_arg_typed(ctx, builder, args[1], raw_index)
    } else {
        raw_index
    };
    // The stored value is a raw machine integer in compiled code (user-fn call
    // results carry no vreg_types entry, so the tagged-int heuristic would
    // false-positive on any multiple of 8 — e.g. color3d_pack results written
    // to the engine3d framebuffer arrived as value>>3).
    let value = coerce_vreg_to_i64(ctx, builder, args[2]);
    let index_is_unsigned = vreg_is_signed(ctx, args[1]) == Some(false);
    let false_value = builder.ins().iconst(types::I8, 0);
    let true_value = builder.ins().iconst(types::I8, 1);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);

    let bounds_block = builder.create_block();
    let store_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I8);

    let tag = builder.ins().band_imm(array, 7);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);

    let header64 = if ctx.fam_arrays {
        builder.ins().brif(is_heap, bounds_block, &[], done_block, &[false_value]);
        None
    } else {
        let header_block = builder.create_block();
        let other_header_block = builder.create_block();
        builder.set_cold_block(other_header_block);
        builder.ins().brif(is_heap, header_block, &[], done_block, &[false_value]);

        // Byte 0 is the object type, byte 1 the gc flags (every target is
        // little-endian): `Array` (2) with byte-packed (0x08) and f64-packed
        // (0x80) both clear. One 16-bit load guards all three and also carries
        // the `u64`-packed bit (0x10) for `width == 8`.
        builder.switch_to_block(header_block);
        builder.seal_block(header_block);
        let header = builder.ins().load(types::I16, MemFlags::new(), ptr_bits, 0);
        let header64 = builder.ins().uextend(types::I64, header);
        let has_byte_trap = ctx.func_ids.contains_key("rt_typed_words_byte_write_trap")
            || ctx.runtime_funcs.contains_key("rt_typed_words_byte_write_trap");
        let has_f64_trap = ctx.func_ids.contains_key("rt_typed_f64_store_type_trap")
            || ctx.runtime_funcs.contains_key("rt_typed_f64_store_type_trap");
        let header_mask = 0x00ff
            | if has_byte_trap { 0x0800 } else { 0 }
            | if has_f64_trap { 0x8000 } else { 0 };
        let masked_header = builder.ins().band_imm(header64, header_mask);
        let is_word_array = builder.ins().icmp_imm(IntCC::Equal, masked_header, 0x0002);
        builder
            .ins()
            .brif(is_word_array, bounds_block, &[], other_header_block, &[]);

        builder.switch_to_block(other_header_block);
        builder.seal_block(other_header_block);
        let object_type = builder.ins().band_imm(header64, 0x00ff);
        let is_array = builder.ins().icmp_imm(IntCC::Equal, object_type, 2);
        if has_byte_trap || has_f64_trap {
            let packed_trap_block = builder.create_block();
            builder.set_cold_block(packed_trap_block);
            builder
                .ins()
                .brif(is_array, packed_trap_block, &[], done_block, &[false_value]);
            builder.switch_to_block(packed_trap_block);
            builder.seal_block(packed_trap_block);
            if has_byte_trap && has_f64_trap {
                let byte_trap_block = builder.create_block();
                let f64_trap_block = builder.create_block();
                builder.set_cold_block(byte_trap_block);
                builder.set_cold_block(f64_trap_block);
                let byte_bit = builder.ins().band_imm(header64, 0x0800);
                let is_bytes = builder.ins().icmp_imm(IntCC::NotEqual, byte_bit, 0);
                builder.ins().brif(is_bytes, byte_trap_block, &[], f64_trap_block, &[]);
                builder.switch_to_block(byte_trap_block);
                builder.seal_block(byte_trap_block);
                call_runtime_0(ctx, builder, "rt_typed_words_byte_write_trap");
                builder.ins().jump(done_block, &[false_value]);
                builder.switch_to_block(f64_trap_block);
                builder.seal_block(f64_trap_block);
                call_runtime_0(ctx, builder, "rt_typed_f64_store_type_trap");
                builder.ins().jump(done_block, &[false_value]);
            } else if has_byte_trap {
                call_runtime_0(ctx, builder, "rt_typed_words_byte_write_trap");
                builder.ins().jump(done_block, &[false_value]);
            } else {
                call_runtime_0(ctx, builder, "rt_typed_f64_store_type_trap");
                builder.ins().jump(done_block, &[false_value]);
            }
        } else {
            builder.ins().jump(done_block, &[false_value]);
        }

        Some(header64)
    };

    builder.switch_to_block(bounds_block);
    let (normalized_index, in_bounds) = word_reader_bounds(builder, ptr_bits, index, index_is_unsigned, ctx.fam_arrays);
    brif_store_in_bounds(
        ctx,
        builder,
        dest,
        in_bounds,
        store_block,
        done_block,
        false_value,
        array,
        index,
    );
    builder.seal_block(bounds_block);

    builder.switch_to_block(store_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    let slot_offset = builder.ins().ishl_imm(normalized_index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let stored = if width == 4 {
        let masked = builder.ins().band_imm(value, 0xFFFF_FFFF);
        builder.ins().ishl_imm(masked, 3)
    } else if let Some(header64) = header64 {
        // Reuse the already-loaded header word (bit 12 == gc_flags bit 0x10 == U64_PACKED).
        // Unpacked slots take TAG_INT only for unsigned `value < 2^60` (matching
        // `encode_unpacked_u64_slot` / `rt_core_value_u64_compact`); values `>= 2^60`
        // (including `0xF000_0000_0000_0000..=u64::MAX`) box via `rt_value_u64` so they
        // never sign-flip to negative inline ints.
        let packed_bit = builder.ins().band_imm(header64, 0x1000);
        let is_packed = builder.ins().icmp_imm(IntCC::NotEqual, packed_bit, 0);
        let tagged = builder.ins().ishl_imm(value, 3);
        let fast_val = builder.ins().select(is_packed, value, tagged);
        let high_bits = builder.ins().ushr_imm(value, 60);
        let fits_inline = builder.ins().icmp_imm(IntCC::Equal, high_bits, 0);
        let fast_ok = builder.ins().bor(is_packed, fits_inline);
        fast_value_or_runtime_1(ctx, builder, fast_ok, fast_val, "rt_value_u64", value)
    } else {
        maybe_packed_u64_store_word(ctx, builder, ptr_bits, value, width)
    };
    builder.ins().store(MemFlags::new(), stored, slot_ptr, 0);
    builder.ins().jump(done_block, &[true_value]);
    builder.seal_block(store_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    if let Some(dest) = dest {
        ctx.vreg_values.insert(*dest, result);
    }
    Ok(true)
}

fn compile_inline_typed_words_push<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let runtime_name = if width == 4 {
        "rt_typed_words_u32_push"
    } else {
        "rt_typed_words_u64_push"
    };
    let Some(&runtime_id) = ctx.runtime_funcs.get(runtime_name) else {
        return Ok(false);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let value = coerce_vreg_to_i64(ctx, builder, args[1]);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let capacity = array_cap_i64(builder, ptr_bits, ctx.fam_arrays);
    let has_capacity = builder.ins().icmp(IntCC::UnsignedLessThan, len, capacity);
    let returns_value = dest.is_some();
    // FAM freestanding push ABI: the push returns the possibly realloc-moved
    // header, so `dest` receives the array VALUE (the in-capacity store never
    // moves the header; the grow call returns the new one). Hosted keeps the
    // bool-success ABI. `store_result` exists only when the call has a dest —
    // the done block has no parameter otherwise.
    let result_type = if ctx.fam_arrays { types::I64 } else { types::I8 };
    let store_result = if !returns_value {
        None
    } else if ctx.fam_arrays {
        Some(array)
    } else {
        Some(builder.ins().iconst(types::I8, 1))
    };

    let store_block = builder.create_block();
    let grow_block = builder.create_block();
    let done_block = builder.create_block();
    if returns_value {
        builder.append_block_param(done_block, result_type);
    }
    // A byte-packed `[u8]` has 1-byte elements; its capacity counts bytes, so
    // the in-capacity 8-byte store overran it. The runtime push traps on it.
    // Bug: seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27
    let can_store = if ctx.fam_arrays {
        has_capacity
    } else {
        let is_bytes = byte_packed_condition(builder, ptr_bits);
        builder.ins().band_not(has_capacity, is_bytes)
    };
    builder.ins().brif(can_store, store_block, &[], grow_block, &[]);

    builder.switch_to_block(store_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    let slot_offset = builder.ins().imul_imm(len, 8);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    // maybe_packed_u64_store_word's gc_flags probe reads offset 1, which is 0
    // for every FAM heap object (the u32 type tag's high bytes), so it emits
    // the tagged-int store the FAM C runtime uses.
    let stored = maybe_packed_u64_store_word(ctx, builder, ptr_bits, value, width);
    builder.ins().store(MemFlags::new(), stored, slot_ptr, 0);
    let next_len = builder.ins().iadd_imm(len, 1);
    store_array_len(builder, ptr_bits, next_len, ctx.fam_arrays);
    if let Some(store_result) = store_result {
        builder.ins().jump(done_block, &[store_result]);
    } else {
        builder.ins().jump(done_block, &[]);
    }
    builder.seal_block(store_block);

    builder.switch_to_block(grow_block);
    let runtime_ref = ctx.module.declare_func_in_func(runtime_id, builder.func);
    let adapted = adapt_args_to_signature(builder, runtime_ref, vec![array, value]);
    let call = adapted_call(builder, runtime_ref, &adapted);
    if returns_value {
        let result = builder
            .inst_results(call)
            .first()
            .copied()
            .unwrap_or_else(|| store_result.expect("typed word push result constant"));
        builder.ins().jump(done_block, &[result]);
    } else {
        builder.ins().jump(done_block, &[]);
    }
    builder.seal_block(grow_block);

    builder.switch_to_block(done_block);
    let result = dest.map(|_| builder.block_params(done_block)[0]);
    builder.seal_block(done_block);
    if let (Some(dest), Some(result)) = (dest, result) {
        ctx.vreg_values.insert(*dest, result);
    }
    Ok(true)
}

fn compile_inline_typed_words_push_known_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 3 {
        return Ok(false);
    }

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let value = coerce_vreg_to_i64(ctx, builder, args[2]);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    let slot_offset = builder.ins().ishl_imm(index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let stored = maybe_packed_u64_store_word(ctx, builder, ptr_bits, value, width);
    builder.ins().store(MemFlags::new(), stored, slot_ptr, 0);
    let next_len = builder.ins().iadd_imm(index, 1);
    store_array_len(builder, ptr_bits, next_len, ctx.fam_arrays);
    if let Some(dest) = dest {
        let true_value = builder.ins().iconst(types::I8, 1);
        ctx.vreg_values.insert(*dest, true_value);
    }
    Ok(true)
}

fn compile_inline_typed_words_push_known_data_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 4 {
        return Ok(false);
    }

    let header_ptr = coerce_vreg_to_i64(ctx, builder, args[0]);
    let data_ptr = coerce_vreg_to_i64(ctx, builder, args[1]);
    let index = coerce_vreg_to_i64(ctx, builder, args[2]);
    let value = coerce_vreg_to_i64(ctx, builder, args[3]);
    let slot_offset = builder.ins().ishl_imm(index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let stored = maybe_packed_u64_store_word(ctx, builder, header_ptr, value, width);
    builder.ins().store(MemFlags::new(), stored, slot_ptr, 0);
    let next_len = builder.ins().iadd_imm(index, 1);
    store_array_len(builder, header_ptr, next_len, ctx.fam_arrays);
    if let Some(dest) = dest {
        let true_value = builder.ins().iconst(types::I8, 1);
        ctx.vreg_values.insert(*dest, true_value);
    }
    Ok(true)
}

fn compile_inline_typed_words_store_known_data_at<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 4 {
        return Ok(false);
    }

    let data_ptr = coerce_vreg_to_i64(ctx, builder, args[1]);
    let index = coerce_vreg_to_i64(ctx, builder, args[2]);
    let value = coerce_vreg_to_i64(ctx, builder, args[3]);
    let slot_offset = builder.ins().ishl_imm(index, 3);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let header_ptr = coerce_vreg_to_i64(ctx, builder, args[0]);
    let stored = maybe_packed_u64_store_word(ctx, builder, header_ptr, value, width);
    builder.ins().store(MemFlags::new(), stored, slot_ptr, 0);
    if let Some(dest) = dest {
        let true_value = builder.ins().iconst(types::I8, 1);
        ctx.vreg_values.insert(*dest, true_value);
    }
    Ok(true)
}

fn compile_inline_array_set_len_known<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let header_ptr = coerce_vreg_to_i64(ctx, builder, args[0]);
    let raw_len = coerce_vreg_to_i64(ctx, builder, args[1]);
    let len = inline_numeric_arg_typed(ctx, builder, args[1], raw_len);
    // FAM C runtimes store `u32 len` at offset 8 (mirrors their
    // rt_array_set_len_known_text which writes a->len, not cap).
    store_array_len(builder, header_ptr, len, ctx.fam_arrays);
    if let Some(dest) = dest {
        let true_value = builder.ins().iconst(types::I8, 1);
        ctx.vreg_values.insert(*dest, true_value);
    }
    Ok(true)
}

fn compile_inline_typed_bytes_u8_push<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let Some(&runtime_id) = ctx.runtime_funcs.get("rt_typed_bytes_u8_push") else {
        return Ok(false);
    };

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let value = coerce_vreg_to_i64(ctx, builder, args[1]);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let capacity = array_cap_i64(builder, ptr_bits, ctx.fam_arrays);
    let has_capacity = builder.ins().icmp(IntCC::UnsignedLessThan, len, capacity);
    let returns_value = dest.is_some();
    // FAM freestanding push ABI: the push returns the possibly realloc-moved
    // header, so `dest` receives the array VALUE (the in-capacity store never
    // moves the header; the grow call returns the new one). Hosted keeps the
    // bool-success ABI. `store_result` exists only when the call has a dest —
    // the done block has no parameter otherwise.
    let result_type = if ctx.fam_arrays { types::I64 } else { types::I8 };
    let store_result = if !returns_value {
        None
    } else if ctx.fam_arrays {
        Some(array)
    } else {
        Some(builder.ins().iconst(types::I8, 1))
    };

    let store_block = builder.create_block();
    let grow_block = builder.create_block();
    let done_block = builder.create_block();
    if returns_value {
        builder.append_block_param(done_block, result_type);
    }
    builder.ins().brif(has_capacity, store_block, &[], grow_block, &[]);

    builder.switch_to_block(store_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    // FAM arrays never byte-pack: no packed_block arm, straight to the slot store.
    let packed_block = if ctx.fam_arrays {
        None
    } else {
        Some(builder.create_block())
    };
    let slot_block = builder.create_block();
    if let Some(packed_block) = packed_block {
        let gc_flags = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 1);
        let byte_packed = builder.ins().band_imm(gc_flags, 8);
        let is_byte_packed = builder.ins().icmp_imm(IntCC::NotEqual, byte_packed, 0);
        builder.ins().brif(is_byte_packed, packed_block, &[], slot_block, &[]);
    } else {
        builder.ins().jump(slot_block, &[]);
    }
    builder.seal_block(store_block);

    if let Some(packed_block) = packed_block {
        builder.switch_to_block(packed_block);
        let byte_ptr = builder.ins().iadd(data_ptr, len);
        let byte_value = builder.ins().ireduce(types::I8, value);
        builder.ins().store(MemFlags::new(), byte_value, byte_ptr, 0);
        let next_len = builder.ins().iadd_imm(len, 1);
        store_array_len(builder, ptr_bits, next_len, ctx.fam_arrays);
        if let Some(store_result) = store_result {
            builder.ins().jump(done_block, &[store_result]);
        } else {
            builder.ins().jump(done_block, &[]);
        }
        builder.seal_block(packed_block);
    }

    builder.switch_to_block(slot_block);
    let slot_offset = builder.ins().imul_imm(len, 8);
    let slot_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let byte_mask = builder.ins().iconst(types::I64, 0xff);
    let masked = builder.ins().band(value, byte_mask);
    let tagged = builder.ins().ishl_imm(masked, 3);
    builder.ins().store(MemFlags::new(), tagged, slot_ptr, 0);
    let next_len = builder.ins().iadd_imm(len, 1);
    store_array_len(builder, ptr_bits, next_len, ctx.fam_arrays);
    if let Some(store_result) = store_result {
        builder.ins().jump(done_block, &[store_result]);
    } else {
        builder.ins().jump(done_block, &[]);
    }
    builder.seal_block(slot_block);

    builder.switch_to_block(grow_block);
    let runtime_ref = ctx.module.declare_func_in_func(runtime_id, builder.func);
    let adapted = adapt_args_to_signature(builder, runtime_ref, vec![array, value]);
    let call = adapted_call(builder, runtime_ref, &adapted);
    if returns_value {
        let result = builder
            .inst_results(call)
            .first()
            .copied()
            .unwrap_or_else(|| store_result.expect("typed byte push result constant"));
        builder.ins().jump(done_block, &[result]);
    } else {
        builder.ins().jump(done_block, &[]);
    }
    builder.seal_block(grow_block);

    builder.switch_to_block(done_block);
    let result = dest.map(|_| builder.block_params(done_block)[0]);
    builder.seal_block(done_block);
    if let (Some(dest), Some(result)) = (dest, result) {
        ctx.vreg_values.insert(*dest, result);
    }
    Ok(true)
}

fn multiply_by_15(builder: &mut FunctionBuilder, value: cranelift_codegen::ir::Value) -> cranelift_codegen::ir::Value {
    let times_16 = builder.ins().ishl_imm(value, 4);
    builder.ins().isub(times_16, value)
}

fn compile_inline_adler_reduce<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
) -> InstrResult<bool> {
    if args.len() != 1 {
        return Ok(false);
    }
    let Some(dest) = dest else {
        return Ok(false);
    };

    let value = coerce_vreg_to_i64(ctx, builder, args[0]);
    let low_mask = builder.ins().iconst(types::I64, 0xFFFF);
    let low = builder.ins().band(value, low_mask);
    let high = builder.ins().ushr_imm(value, 16);
    let high_times_15 = multiply_by_15(builder, high);
    let reduced = builder.ins().iadd(low, high_times_15);
    let low = builder.ins().band(reduced, low_mask);
    let high = builder.ins().ushr_imm(reduced, 16);
    let high_times_15 = multiply_by_15(builder, high);
    let reduced = builder.ins().iadd(low, high_times_15);
    let subtract_modulus = builder
        .ins()
        .icmp_imm(IntCC::UnsignedGreaterThanOrEqual, reduced, 65521);
    let minus_modulus = builder.ins().iadd_imm(reduced, -65521);
    let selected = builder.ins().select(subtract_modulus, minus_modulus, reduced);
    ctx.vreg_values.insert(*dest, selected);
    Ok(true)
}

fn compile_inline_typed_bytes_le_set_unchecked<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    width: i64,
) -> InstrResult<bool> {
    if args.len() != 3 {
        return Ok(false);
    }

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let raw_value = coerce_vreg_to_i64(ctx, builder, args[2]);
    let value = inline_numeric_arg_typed(ctx, builder, args[2], raw_value);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let ptr_bits = builder.ins().band(array, ptr_mask);
    if ctx.fam_arrays {
        // FAM byte arrays store each element as a tagged slot at items@16:
        // write ENCODE_INT(byte) = ((value >> 8*i) & 0xff) << 3 per byte.
        let items = array_items_base(builder, ptr_bits, true);
        for i in 0..width {
            let shifted = builder.ins().ushr_imm(value, (i * 8) as i64);
            let byte_val = builder.ins().band_imm(shifted, 0xff);
            let tagged = builder.ins().ishl_imm(byte_val, 3);
            let off = builder.ins().iadd_imm(index, i);
            let slot_off = builder.ins().imul_imm(off, 8);
            let slot_ptr = builder.ins().iadd(items, slot_off);
            builder.ins().store(MemFlags::new(), tagged, slot_ptr, 0);
        }
    } else {
        let data_ptr = builder.ins().load(types::I64, MemFlags::new(), ptr_bits, 24);
        let byte_ptr = builder.ins().iadd(data_ptr, index);
        if width == 8 {
            builder.ins().store(MemFlags::new(), value, byte_ptr, 0);
        } else {
            let narrowed = builder.ins().ireduce(types::I32, value);
            builder.ins().store(MemFlags::new(), narrowed, byte_ptr, 0);
        }
    }
    if let Some(dest) = dest {
        ctx.vreg_values.insert(*dest, builder.ins().iconst(types::I8, 1));
    }
    Ok(true)
}

fn compile_inline_bytes_u8_set<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    args: &[VReg],
    trusted_array: bool,
) -> InstrResult<bool> {
    if args.len() != 3 {
        return Ok(false);
    }

    let array = coerce_vreg_to_i64(ctx, builder, args[0]);
    let index = coerce_vreg_to_i64(ctx, builder, args[1]);
    let value = coerce_vreg_to_i64(ctx, builder, args[2]);
    let zero = builder.ins().iconst(types::I64, 0);
    let false_value = builder.ins().iconst(types::I8, 0);
    let true_value = builder.ins().iconst(types::I8, 1);
    let tag_mask = builder.ins().iconst(types::I64, 7);
    let ptr_mask = builder.ins().iconst(types::I64, !7i64);
    let byte_mask = builder.ins().iconst(types::I64, 0xff);
    let index_is_unsigned = vreg_is_signed(ctx, args[1]) == Some(false);

    let bounds_block = builder.create_block();
    let store_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, types::I8);

    let ptr_bits = builder.ins().band(array, ptr_mask);
    if trusted_array {
        builder.ins().jump(bounds_block, &[]);
    } else {
        let type_block = builder.create_block();
        let tag = builder.ins().band(array, tag_mask);
        let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
        builder.ins().brif(is_heap, type_block, &[], done_block, &[false_value]);

        builder.switch_to_block(type_block);
        let object_type = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 0);
        let is_array = builder.ins().icmp_imm(IntCC::Equal, object_type, 2);
        builder
            .ins()
            .brif(is_array, bounds_block, &[], done_block, &[false_value]);
        builder.seal_block(type_block);
    }

    builder.switch_to_block(bounds_block);
    let len = array_len_i64(builder, ptr_bits, ctx.fam_arrays);
    let (normalized_index, in_bounds) = if index_is_unsigned {
        let lt_len = builder.ins().icmp(IntCC::UnsignedLessThan, index, len);
        (index, lt_len)
    } else {
        let index_is_negative = builder.ins().icmp(IntCC::SignedLessThan, index, zero);
        let negative_index = builder.ins().iadd(len, index);
        let normalized_index = builder.ins().select(index_is_negative, negative_index, index);
        let ge_zero = builder
            .ins()
            .icmp(IntCC::SignedGreaterThanOrEqual, normalized_index, zero);
        let lt_len = builder.ins().icmp(IntCC::SignedLessThan, normalized_index, len);
        let in_bounds = builder.ins().band(ge_zero, lt_len);
        (normalized_index, in_bounds)
    };
    brif_store_in_bounds(
        ctx,
        builder,
        dest,
        in_bounds,
        store_block,
        done_block,
        false_value,
        array,
        index,
    );
    builder.seal_block(bounds_block);

    builder.switch_to_block(store_block);
    let data_ptr = array_items_base(builder, ptr_bits, ctx.fam_arrays);
    let byte = builder.ins().band(value, byte_mask);
    // FAM byte arrays are tagged slots at items@16 — always the slot store,
    // never a raw packed-byte write.
    if ctx.fam_arrays {
        let slot_offset = builder.ins().imul_imm(normalized_index, 8);
        let elem_ptr = builder.ins().iadd(data_ptr, slot_offset);
        let tagged = builder.ins().ishl_imm(byte, 3);
        builder.ins().store(MemFlags::new(), tagged, elem_ptr, 0);
        builder.ins().jump(done_block, &[true_value]);
        builder.seal_block(store_block);

        builder.switch_to_block(done_block);
        let result = builder.block_params(done_block)[0];
        builder.seal_block(done_block);
        if let Some(dest) = dest {
            ctx.vreg_values.insert(*dest, result);
        }
        return Ok(true);
    }
    if trusted_array {
        let byte_value = builder.ins().ireduce(types::I8, byte);
        let byte_ptr = builder.ins().iadd(data_ptr, normalized_index);
        builder.ins().store(MemFlags::new(), byte_value, byte_ptr, 0);
        builder.ins().jump(done_block, &[true_value]);
        builder.seal_block(store_block);

        builder.switch_to_block(done_block);
        let result = builder.block_params(done_block)[0];
        builder.seal_block(done_block);
        if let Some(dest) = dest {
            ctx.vreg_values.insert(*dest, result);
        }
        return Ok(true);
    }

    let packed_block = builder.create_block();
    let slot_block = builder.create_block();
    let gc_flags = builder.ins().load(types::I8, MemFlags::new(), ptr_bits, 1);
    let byte_packed = builder.ins().band_imm(gc_flags, 8);
    let is_byte_packed = builder.ins().icmp_imm(IntCC::NotEqual, byte_packed, 0);
    builder.ins().brif(is_byte_packed, packed_block, &[], slot_block, &[]);
    builder.seal_block(store_block);

    builder.switch_to_block(packed_block);
    let byte_value = builder.ins().ireduce(types::I8, byte);
    let byte_ptr = builder.ins().iadd(data_ptr, normalized_index);
    builder.ins().store(MemFlags::new(), byte_value, byte_ptr, 0);
    builder.ins().jump(done_block, &[true_value]);
    builder.seal_block(packed_block);

    builder.switch_to_block(slot_block);
    let slot_offset = builder.ins().imul_imm(normalized_index, 8);
    let elem_ptr = builder.ins().iadd(data_ptr, slot_offset);
    let tagged = builder.ins().ishl_imm(byte, 3);
    builder.ins().store(MemFlags::new(), tagged, elem_ptr, 0);
    builder.ins().jump(done_block, &[true_value]);
    builder.seal_block(slot_block);

    builder.switch_to_block(done_block);
    let result = builder.block_params(done_block)[0];
    builder.seal_block(done_block);
    if let Some(dest) = dest {
        ctx.vreg_values.insert(*dest, result);
    }
    Ok(true)
}

fn coerce_vreg_to_i64<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    vreg: VReg,
) -> cranelift_codegen::ir::Value {
    let value = get_vreg_or_default(ctx, builder, &vreg);
    let ty = builder.func.dfg.value_type(value);
    if ty == types::I64 {
        return value;
    }
    if !ty.is_int() || ty.bits() >= 64 {
        return value;
    }
    if matches!(
        ctx.vreg_types.get(&vreg).copied(),
        Some(TypeId::I8) | Some(TypeId::I16) | Some(TypeId::I32) | Some(TypeId::I64)
    ) {
        builder.ins().sextend(types::I64, value)
    } else {
        builder.ins().uextend(types::I64, value)
    }
}

/// Get the return type for a runtime SFFI function.
/// Returns None if the function is not found or has no return value.
/// Check if a function needs RuntimeValue tagging for certain argument positions.
/// Currently disabled - tagging must be done at MIR level with type information.
///
/// The issue is that at codegen time we don't know if a value is:
/// - A native integer (needs tagging: value << 3)
/// - A heap object like string/array (already RuntimeValue, tagging would corrupt)
/// - A float (needs different tagging)
///
/// NOTE: MirInst::BoxInt is now implemented and inserted during MIR lowering
/// in lowering_expr.rs when passing native integers to SFFI functions.
fn needs_runtime_value_tagging(_func_name: &str) -> Option<Vec<usize>> {
    // Disabled - tagging is done at MIR level via MirInst::BoxInt
    None
}

/// Tag an integer value as RuntimeValue: (value << 3) | TAG_INT
/// TAG_INT is 0, so this is equivalent to value << 3
fn tag_int_as_runtime_value(
    builder: &mut FunctionBuilder,
    value: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    let three = builder.ins().iconst(types::I64, 3);
    builder.ins().ishl(value, three)
}

fn runtime_payload_value<M: Module>(
    ctx: &InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    arg: VReg,
) -> cranelift_codegen::ir::Value {
    let value = get_vreg_or_default(ctx, builder, &arg);
    if matches!(
        ctx.vreg_types.get(&arg).copied(),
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
    ) {
        tag_int_as_runtime_value(builder, value)
    } else {
        value
    }
}

fn known_enum_variant<'a, M: Module>(ctx: &InstrContext<'_, M>, func_name: &'a str) -> Option<(&'a str, &'a str)> {
    let split = func_name
        .rsplit_once("::")
        .or_else(|| func_name.rsplit_once('.'))
        .or_else(|| func_name.rsplit_once("_dot_"))?;
    let enum_name = split.0;
    let variant_name = split.1;
    let enum_tail = enum_name
        .rsplit_once('.')
        .map(|(_, tail)| tail)
        .unwrap_or_else(|| enum_name.rsplit("__").next().unwrap_or(enum_name));
    let variants = ctx.enum_defs.get(enum_name).or_else(|| ctx.enum_defs.get(enum_tail))?;
    variants
        .iter()
        .any(|(candidate, _)| candidate == variant_name)
        .then_some((enum_name, variant_name))
}

fn unresolved_enum_constructor_variant(func_name: &str) -> Option<(&str, &str)> {
    let (type_name, variant_name) = func_name.rsplit_once("::")?;
    let type_tail = type_name
        .rsplit_once('.')
        .map(|(_, tail)| tail)
        .unwrap_or_else(|| type_name.rsplit("__").next().unwrap_or(type_name));
    let type_head_is_upper = type_tail.chars().next().is_some_and(|c| c.is_ascii_uppercase());
    let variant_head_is_upper = variant_name.chars().next().is_some_and(|c| c.is_ascii_uppercase());
    (type_head_is_upper && variant_head_is_upper).then_some((type_name, variant_name))
}

fn compile_known_enum_constructor_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    enum_name: &str,
    variant_name: &str,
    args: &[VReg],
) -> bool {
    let Some(dest) = dest else {
        return true;
    };

    // MIR did not resolve this constructor to an owning enum (it would have
    // emitted EnumUnit/EnumWith with the declared index), and the global
    // `enum_defs` row may be a merge of same-named enums -- so the owner is
    // unknown here. Name-only, reported (#6953).
    let disc = crate::hir::name_only_variant_discriminant("codegen enum constructor call", variant_name);
    let enum_id_val = builder.ins().iconst(
        types::I32,
        i64::from(crate::codegen::shared::enum_runtime_type_id(enum_name)),
    );
    let disc_val = builder.ins().iconst(types::I32, disc);
    let payload_val = match args {
        [] => builder.ins().iconst(types::I64, 3),
        // Single-payload construction must tag scalars exactly like the
        // multi-arg path (runtime_payload_value) so that extraction — which
        // assumes the tagged convention — recovers the value. Storing a raw
        // scalar here made `Ok(42).unwrap()` untag to 5, floats read as raw
        // bits, bools as nil. Heap payloads (text) pass through unchanged.
        // Task #117 / #109.
        [single] => runtime_payload_value(ctx, builder, *single),
        many => {
            let capacity = builder.ins().iconst(types::I64, many.len() as i64);
            let array = call_runtime_1(ctx, builder, "rt_array_new", capacity);
            for arg in many {
                let payload = runtime_payload_value(ctx, builder, *arg);
                let _ = call_runtime_2(ctx, builder, "rt_array_push", array, payload);
            }
            array
        }
    };
    let ctor = crate::codegen::shared::enum_constructor_symbol(enum_name, variant_name);
    let result = call_runtime_3(ctx, builder, ctor, enum_id_val, disc_val, payload_val);
    ctx.vreg_values.insert(*dest, result);
    true
}

/// Check if a runtime function returns a raw integer that should be tagged as a RuntimeValue.
/// These are runtime functions whose C ABI returns an unboxed integer, while the
/// native Simple value path expects tagged integer values in vregs.
///
/// NOTE: rt_array_get, rt_tuple_get, rt_index_get, rt_dict_get, and rt_pool_join
/// are NOT included here because they return RuntimeValue that could be any type
/// (or a closure result already encoded as a RuntimeValue), not just integers.
/// Untagging should be done based on the expected result type, not the function
/// name. The caller should handle type-specific untagging.
fn needs_runtime_value_result_tagging<M: Module>(ctx: &InstrContext<'_, M>, func_name: &str) -> bool {
    ctx.tag_runtime_pool_join_result && func_name == "rt_pool_join"
}

/// Runtime entry points declared `-> text` in Simple whose C ABI actually
/// returns `*const c_char`, not a tagged RuntimeValue string.
///
/// The list is the intersection of two censuses, both taken 2026-08-20:
/// the 19 `extern "C" fn rt_*(..) -> *const/*mut c_char` definitions under
/// `src/compiler_rust/runtime/src/`, and the `extern fn .. -> text`
/// declarations under `src/lib`, `src/compiler`, `src/app`. The 8 c_char
/// returners with no `-> text` declaration (`rt_diagram_generate_*`,
/// `rt_screenshot_get_*`, `rt_coverage_dump_sdn_cstr`,
/// `rt_resource_registry_leak_report`, `rt_host_gpu_queue_last_payload_text_c`)
/// are deliberately absent — decoding a value the source does not consume as
/// `text` would be a new bug, not a fix.
///
/// Every other `rt_*` text return is already a `RuntimeValue` (e.g.
/// `rt_env_cwd`, which is why it was always correct on this lane) and must NOT
/// be double-decoded — hence an explicit list rather than a prefix rule.
///
/// 2026-11-23: `rt_vulkan_selected_device_identity_v1` (added after the census)
/// was missing, so the GB10 Engine2D capture split a raw pointer and reported
/// "selected Vulkan physical device identity unavailable" (Blocker 9 in
/// doc/08_tracking/bug/linux_gb10_n2_qualification_executable_blockers_2026-11-18.md).
/// Re-run the census whenever a new `-> *const c_char` runtime export lands.
pub(in crate::codegen) const C_STRING_RETURNING_RUNTIME_FNS: &[&str] = &[
    "rt_cuda_device_name",
    "rt_cuda_get_error_string",
    "rt_metal_device_name",
    "rt_metal_get_last_error",
    "rt_vulkan_device_driver_identity",
    "rt_vulkan_device_name",
    "rt_vulkan_device_type",
    "rt_vulkan_get_last_error",
    "rt_vulkan_selected_device_driver_identity",
    "rt_vulkan_selected_device_identity_v1",
    "rt_vulkan_selected_device_name",
    "rt_vulkan_selected_device_type",
];

/// Runtime entry points declared `-> bool` in Simple whose C ABI actually
/// returns a tagged `RuntimeValue` boolean (`RuntimeValue::TRUE`/`FALSE`,
/// where `FALSE` carries a nonzero tag word `SPECIAL_FALSE`) rather than a raw
/// 0/1 scalar. Decode via `rt_value_as_bool` before storing into the MIR bool VReg.
pub(in crate::codegen) const TAGGED_BOOL_RETURNING_RUNTIME_FNS: &[&str] = &[
    "rt_pty_close",
    "rt_pty_is_running",
    "rt_pty_write",
];

pub(in crate::codegen) fn returns_tagged_bool(func_name: &str) -> bool {
    TAGGED_BOOL_RETURNING_RUNTIME_FNS.contains(&func_name)
}

fn returns_c_string(func_name: &str) -> bool {
    C_STRING_RETURNING_RUNTIME_FNS.contains(&func_name)
}

/// Returns which Simple-level argument indices are text parameters for a given
/// runtime SFFI function. Text arguments are RuntimeValue strings that must be
/// expanded to (ptr, len) pairs when calling the C-ABI SFFI function.
///
pub fn text_arg_indices(func_name: &str) -> Option<&'static [usize]> {
    match func_name {
        // Privilege-dropping spawn (runtime_privdrop_v1.c). Twin: 50.mir/text_extern_abi.spl.
        "rt_privspawn_new_v1" | "rt_privcred_from_user_v1" => Some(&[0]),
        "rt_privspawn_arg_v1" | "rt_privspawn_env_v1" => Some(&[1]),
        "rt_privspawn_join_procs_v1" => Some(&[2]),

        // Cache authority text crosses the native ABI as pointer/length pairs.
        // Keep in sync with runtime_sffi.rs and 50.mir/text_extern_abi.spl.
        "rt_cache_host_open_root_v1" => Some(&[0]),
        "rt_cache_host_open_read_v1" => Some(&[1]),
        "rt_cache_host_open_child_v1" => Some(&[1]),
        "rt_cache_host_open_cas_kind_v1" => Some(&[1]),
        "rt_cache_host_open_cas_shard_v1" => Some(&[1]),
        "rt_cache_host_open_cas_leaf_v1" => Some(&[1]),
        "rt_cache_host_open_pinned_cas_v1" => Some(&[1, 2]),
        "rt_cache_host_publish_noreplace_v1" => Some(&[1]),
        "rt_cache_host_publish_retained_noreplace_v2" => Some(&[1]),
        "rt_cache_host_quarantine_v1" => Some(&[2]),
        "rt_cache_daemon_route_v1" | "rt_cache_daemon_serve_v1" => Some(&[0]),
        "rt_shared_parse_cell_read_v1" => Some(&[0]),
        "rt_counterpart_open" => Some(&[0, 1]),
        "rt_counterpart_probe_abi" => Some(&[0]),
        "rt_counterpart_invoke" => Some(&[1, 2]),

        // Host dynamic-library loader (runtime/src/value/wsffi_native.rs): the
        // path and symbol name cross as (ptr, len). Absent here, the JIT passed
        // the boxed text handle as path_ptr and `mode` as path_len, so every JIT
        // `dynlib_open` returned 0 (`loader-failed`) while the interpreter
        // loaded the same DLL. Twin: 50.mir/text_extern_abi.spl. See
        // doc/08_tracking/bug/seed_jit_host_dynlib_open_text_arg_not_split_2026-11-06.md
        "rt_host_dynlib_open" => Some(&[0]),
        "rt_host_dynlib_symbol" => Some(&[1]),
        // `{expr:spec}` lowers to `rt_value_format_string(value, spec)` while
        // both runtimes take `(value, spec_ptr, spec_len)`. Unsplit, the spec
        // handle arrived as the pointer and the length as 0, so every spec was
        // ignored. The LLVM lane reaches this table through its fallback. See
        // doc/08_tracking/bug/native_fstring_format_spec_f64_prints_value_handle_2026-12-01.md
        "rt_value_format_string" => Some(&[1]),

        "rt_linux_group_available_capacity_v1" => Some(&[0]),
        "rt_linux_group_parent_acquire_v1" => Some(&[0, 1]),
        "rt_linux_group_parent_acquire_at_v2" => Some(&[0, 1, 2]),
        "rt_linux_group_launch_broker_v1" => Some(&[0, 1]),
        "rt_linux_group_start_v1" => Some(&[0, 1, 4, 5, 6, 9, 10]),
        // Print/IO (text → ptr, len)
        "rt_print_str" | "rt_println_str" | "rt_eprint_str" | "rt_eprintln_str" => Some(&[0]),

        // Memory-attribution owner tag (heap.rs::rt_mem_attr_set_owner takes
        // (name_ptr, name_len); see matching RUNTIME_FUNCS entry in
        // codegen/runtime_sffi.rs).
        "rt_mem_attr_set_owner" => Some(&[0]),

        // Panic message (contracts.rs::rt_panic takes (message_ptr, message_len);
        // see doc/08_tracking/bug/extern_text_cchar_abi_family_sweep_2026-07-29.md).
        "rt_panic" => Some(&[0]),

        // Environment variables
        "rt_env_get" | "rt_env_get_i64" | "rt_get_env" | "rt_env_exists" | "rt_env_remove" => Some(&[0]),
        "rt_env_set" | "rt_set_env" => Some(&[0, 1]),
        "rt_lexer_source_set" => Some(&[0]),

        // Secure AOT staging accepts two Simple text arguments. Keep both
        // registered so the Rust seed expands each value to its C ABI
        // (ptr, len) pair instead of passing boxed RuntimeValue payloads.
        "rt_secure_temp_dir" | "rt_file_publish_noreplace" => Some(&[0, 1]),

        // NOT listed: rt_secure_temp_dir_set_parent / _set_prefix take ONE
        // boxed text RuntimeValue (runtime_native.c), the generic crossing
        // every seed emits. A (ptr, len) row here made the ABI depend on the
        // seed's table vintage; see doc/08_tracking/bug/
        // tracked_seed_cranelift_split_secure_temp_dir_refuses_20261019.md

        // Package SFFI (runtime/src/value/sffi/package.rs). Every text param is
        // a (ptr, len) pair — the family was converted off `*const c_char`
        // because Simple heap strings carry no trailing NUL, so no sound
        // C-string expansion exists (see expand_text_cstr_args below). Paired
        // with RuntimeFuncSpec entries in codegen/runtime_sffi.rs; without
        // those the `runtime_funcs` branch is never taken and these entries
        // would be dead. See
        // doc/08_tracking/bug/rt_package_chmod_family_fails_from_jit_key_left_world_readable_2026-08-08.md
        // Fast in-memory DB (runtime_db.c). These were the last entries in
        // text_cstr_arg_indices, which passed rt_string_data as a bare
        // `const char*`. That is unsound: alloc_runtime_string allocates
        // size_of::<RuntimeString>() + len with NO trailing NUL, so the C side's
        // strlen/strdup read past the end of the allocation and only appeared to
        // work on allocator luck. Converted to the repo's (ptr, len) convention
        // together with runtime_db.c's boxed-RuntimeValue int ABI, which had
        // also never matched generated code. See doc/08_tracking/bug/
        // rt_package_chmod_family_fails_from_jit_key_left_world_readable_2026-08-08.md
        "rt_db_table_create" => Some(&[0]),   // name
        "rt_db_put" => Some(&[1]),            // pk
        "rt_db_get" => Some(&[1]),            // pk
        "rt_db_delete" => Some(&[1]),         // pk
        "rt_db_put_row3" => Some(&[1]),       // pk
        "rt_db_get_int_by_pk" => Some(&[1]),  // pk
        "rt_db_update_int" => Some(&[1]),     // pk
        "rt_db_update_text" => Some(&[1, 3]), // pk, value
        "rt_db_put_value_text" => Some(&[3]), // value
        // rt_package_sha256 joined the family once its `*mut c_char` RETURN was
        // changed to a RuntimeValue text (an arg table cannot fix a return type).
        "rt_package_sha256"
        | "rt_package_exists"
        | "rt_package_is_dir"
        | "rt_package_file_size"
        | "rt_package_mkdir_all"
        | "rt_package_remove_dir_all"
        // chmod's `mode` sits at Simple index 1 and stays there: expand_text_args
        // inserts each length immediately after its own pointer, so trailing
        // non-text args are not shifted out of position.
        | "rt_package_chmod" => Some(&[0]),
        "rt_package_copy_file"
        | "rt_package_create_symlink"
        | "rt_package_create_tarball"
        | "rt_package_extract_tarball" => Some(&[0, 1]),

        // File I/O (single path)
        "rt_crc32_text"
        | "rt_file_exists"
        | "rt_file_is_regular_no_follow"
        | "rt_file_is_char_device"
        | "rt_file_canonicalize"
        | "rt_file_read_text"
        | "rt_file_read_regular_no_follow_bounded"
        | "rt_file_read_regular_no_follow_bounded_bytes"
        | "rt_file_size"
        | "rt_file_hash_sha256"
        | "rt_file_fsync"
        | "rt_file_fsync_cached"
        | "rt_file_sync"
        | "rt_dir_sync"
        | "rt_file_delete"
        | "rt_file_remove"
        | "rt_file_read_lines"
        | "rt_file_read_bytes"
        | "rt_file_mmap_read_text"
        | "rt_file_mmap_len"
        | "rt_file_mmap_read_bytes"
        // rt_file_lock is (path_ptr, path_len, timeout_secs) — file_ops.rs:679.
        // Missing here meant the `text` path argument was never split into
        // (ptr, len) before the call, misaligning the (ptr, len, timeout)
        // ABI. Mirrors the LLVM backend fix in
        // codegen/llvm/functions/calls.rs.
        | "rt_file_lock" | "rt_file_lock_owned_acquire_v2" => Some(&[0]),
        // File I/O (two text params: path + content, or src + dest)
        // rt_file_write_text / rt_file_append_text take (ptr,len) PAIRS
        // (see runtime file_ops.rs); they were wrongly in text_cstr_arg_indices,
        // which passes ptr-only and made every JIT write_file return false.
        "rt_file_write_text"
        | "rt_file_append_text"
        | "rt_file_copy"
        | "rt_file_rename"
        | "rt_file_move"
        | "rt_file_wrap_smf_dynlib"
        | "rt_file_extract_smf_dynlib"
        | "rt_file_create_excl"
        // rt_file_copy_create_excl_no_follow / rt_file_link_create_excl_no_follow
        // are (source_ptr, source_len, destination_ptr, destination_len) --
        // same (ptr, len) x2 shape, see runtime/src/value/sffi/file_io/file_ops.rs
        // and the pure-Simple twin table text_extern_abi.spl.
        | "rt_file_copy_create_excl_no_follow"
        | "rt_file_read_under_root_bytes"
        | "rt_file_link_create_excl_no_follow"
        | "rt_file_clone_extents" => Some(&[0, 1]),
        // Stage-3 memory-evidence sink (runtime.c rt_mem_snapshot_*): the C
        // ABI is (path_ptr, path_len) / (fd, seq, event_ptr, event_len,
        // phase_ptr, phase_len, source_index, path_ptr, path_len, ...).
        // Missing here => single-word collapse, path_len=0, open returns -1
        // and native stage2 fails HIR with "SIMPLE_MEM_SNAPSHOT_FILE could
        // not be established safely".
        "rt_mem_snapshot_open" => Some(&[0]),
        "rt_mem_snapshot_record" => Some(&[2, 3, 5]),
        "rt_file_write_bytes" => Some(&[0]),
        "rt_hosted_safe_artifact_bundle_begin_v1" => Some(&[0, 1, 2, 3, 4]),
        "rt_hosted_safe_artifact_bundle_stage_scr1_v1" => Some(&[1]),
        // rt_file_open is (path_ptr, path_len, mode: i32) — descriptor.rs:19.
        "rt_file_open" => Some(&[0]),
        // rt_process_run_with_limits: cmd is (ptr, len) — env_process.rs:1269.
        // Length-safe pinning likewise takes (path_ptr, path_len), rejecting
        // embedded NUL in the native provider without requiring C-string text.
        "rt_process_run_with_limits" | "rt_process_run_bounded_bytes"
        | "rt_process_pin_executable_owned_value"
        // The V4 cwd pin is (path_ptr, path_len) too; the pure-Simple table
        // (50.mir/text_extern_abi.spl) already lists it. Missing here, JIT
        // passed the string handle as path_ptr and every cwd pin was refused.
        | "rt_process_observation_v4_pin_cwd_value" => Some(&[0]),
        // rt_io_file_open/exists/delete take (path_ptr, path_len[, mode]) —
        // runtime/src/value/sffi/file_io/io_file.rs:82,331,340. They were absent
        // from every text-arg table, so JIT/native passed the RuntimeString
        // handle as `path_ptr` and whatever sat in the next register as
        // `path_len`: `rt_io_file_exists` returned false for files that exist
        // and `rt_io_file_open` returned -1, silently, at exit 0 — while the
        // interpreter path (interpreter_extern/io_file.rs) was correct, so the
        // whole `FileHandle`/`File` API of src/lib/nogc_sync_mut/io/file.spl
        // was engine-dependent. Same class as the rt_file_write_text and
        // rt_dir_create fixes above. See doc/08_tracking/bug/
        // rt_io_file_family_undefined_stubbed_silent_data_loss_2026-08-05.md
        "rt_io_file_open" | "rt_io_file_exists" | "rt_io_file_delete" => Some(&[0]),

        // Directory operations
        "rt_dir_list" | "rt_dir_remove_all" | "rt_dir_walk" | "rt_set_current_dir"
        | "rt_dir_exists"
        | "rt_dir_is_real_no_follow" => Some(&[0]),
        // rt_dir_glob takes (dir, pattern) — the ONLY implementation
        // (runtime/src/value/sffi/file_io/directory.rs:199) has four params.
        "rt_dir_glob" => Some(&[0, 1]),
        // rt_dir_create/rt_dir_create_all/rt_dir_remove take (path_ptr, path_len[, recursive]) —
        // the linked runtime (runtime/src/value/sffi/file_io/directory.rs) needs
        // the explicit length, not just a null-terminated pointer. These were
        // wrongly in text_cstr_arg_indices below, which dropped path_len and
        // shifted `recursive` into the length's register slot (same class of
        // bug as the rt_process_run arg-shift fix in expand_process_c_runtime_args).
        "rt_dir_create" | "rt_dir_create_all" | "rt_dir_remove" => Some(&[0]),
        "rt_file_find" => Some(&[0, 1]),

        // Async I/O driver text arguments
        "rt_driver_submit_open" => Some(&[1]),
        "rt_driver_submit_connect" | "rt_driver_submit_send" | "rt_driver_submit_write" => Some(&[2]),

        // Path operations (single path)
        "rt_path_basename" | "rt_path_dirname" | "rt_path_ext" | "rt_path_absolute" | "rt_path_stem"
        | "rt_path_parent" => Some(&[0]),
        // Path operations (two paths)
        "rt_path_relative" | "rt_path_join" => Some(&[0, 1]),

        // Contract checking (func_name is text at different positions)
        "simple_contract_check" => Some(&[2]),
        "simple_contract_check_msg" => Some(&[2, 3]),
        "rt_contract_violation_new" => Some(&[1, 2]),

        // Interpreter bridge
        "rt_interp_call" => Some(&[0]),

        // SFFI object system (method name at index 1)
        "rt_sffi_call_method" | "rt_sffi_has_method" | "rt_sffi_object_call_method" | "rt_sffi_object_has_method" => {
            Some(&[1])
        }
        "rt_sffi_type_register" => Some(&[0]),

        // BDD test framework
        "rt_bdd_describe_start" | "rt_bdd_it_start" | "rt_bdd_expect_fail" => Some(&[0]),

        // Networking (address is text)
        "native_tcp_bind" | "native_tcp_connect" | "native_udp_bind" => Some(&[0]),
        "native_tcp_connect_timeout" => Some(&[0]),
        "native_tcp_read"
        | "native_tcp_write"
        | "native_tcp_peek"
        | "native_udp_recv_from"
        | "native_udp_recv"
        | "native_udp_send"
        | "native_udp_peek_from"
        | "native_udp_peek" => Some(&[1]),
        "native_udp_connect" => Some(&[1]),
        "native_udp_send_to" => Some(&[1, 2]),

        // Regex (pattern and text)
        "sffi_regex_is_match"
        | "sffi_regex_find"
        | "sffi_regex_find_all"
        | "sffi_regex_captures"
        | "sffi_regex_split" => Some(&[0, 1]),
        "sffi_regex_replace" | "sffi_regex_replace_all" => Some(&[0, 1, 2]),
        "sffi_regex_split_n" => Some(&[0, 1]),

        // File stat (path is text, rest are output pointers)
        "rt_file_stat" => Some(&[0]),

        // Hosted compositor (Cocoa / Win32 windows take title text at index 2)
        "rt_cocoa_window_new" | "rt_win32_window_new" => Some(&[2]),

        // CUDA (function/module names and PTX source as text)
        "rt_cuda_launch_kernel" => Some(&[1]),      // func_name
        "rt_cuda_module_load" => Some(&[0]),        // path
        "rt_cuda_module_load_data" => Some(&[0]),   // ptx

        // Profiler (function name as text)
        "rt_profiler_record_call" => Some(&[0]), // name

        // Sandbox text-to-(ptr, len) setters (runtime/src/value/sffi/sandbox.rs)
        "rt_sandbox_add_allowed_domain"
        | "rt_sandbox_add_blocked_domain"
        | "rt_sandbox_add_read_path"
        | "rt_sandbox_add_write_path" => Some(&[0]),

        // Unix domain socket connect/listen/send (runtime/src/value/net_uds.rs)
        "rt_unix_socket_connect" | "rt_unix_socket_listen" => Some(&[0]),
        "rt_unix_socket_send" => Some(&[1]),

        // OpenCL program/kernel text-to-(ptr, len) creators (runtime_simd_dispatch.c)
        "rt_opencl_create_program" | "rt_opencl_create_kernel" => Some(&[1]),

        _ => None,
    }
}

/// RuntimeValue-text arguments that must remain one word, but need explicit
/// boxing because native Simple text can arrive as its raw pointer lane.
pub fn boxed_text_arg_indices(func_name: &str) -> Option<&'static [usize]> {
    match func_name {
        "rt_string_builder_push" => Some(&[1]),
        "rt_pty_write" => Some(&[1]),
        // Both atomic runtime owners consume tagged path/content values;
        // mode remains a scalar argument at index 2.
        "rt_file_atomic_write" | "rt_file_atomic_write_mode" | "rt_file_write_under_root_bytes" | "rt_file_apply_under_root_mode_tagged_v1" => Some(&[0, 1]),
        "rt_dir_is_root_owned_no_follow_tagged_v1" | "rt_file_read_root_owned_no_follow_bounded_tagged_v1" => Some(&[0]),
        "rt_path_normalize" => Some(&[0]),
        _ => None,
    }
}

/// Callees whose boxed text copies (`box_text_args`) are freed right after
/// the call. `rt_string_builder_push` copies the bytes into the builder's own
/// buffer and keeps no reference (Rust `string_builder.rs`, C
/// `runtime_native.c`), so its copy has no other holder; left alone it leaked
/// one string per push of a piece of two or more bytes (todo 878). The other
/// `boxed_text_arg_indices` callees are not listed: nothing shows they do not
/// keep or return their argument.
pub fn boxed_text_copy_freed_after_call(func_name: &str) -> bool {
    func_name == "rt_string_builder_push"
}

/// Text args that need only a null-terminated C pointer (no length).
/// These functions accept `*const c_char` and the runtime guarantees null termination.
// UNSOUND MECHANISM — do not add new entries here.
//
// expand_text_cstr_args passes `rt_string_data(v)` as a bare pointer, but
// Simple heap strings are allocated by the runtime's `alloc_runtime_string` as
// `size_of::<RuntimeString>() + len` with NO trailing NUL byte. Any callee that
// does `CStr::from_ptr` on that pointer reads past the end of the allocation
// and only appears to work when the adjacent heap bytes happen to be zero.
// The sound convention is text_arg_indices above — an explicit (ptr, len) pair.
// The rt_db_* entries below predate this finding and sit on the same unsound
// footing; converting them is filed separately, not done here. The
// rt_package_* family was moved to (ptr, len) rather than added here:
// doc/08_tracking/bug/rt_package_chmod_family_fails_from_jit_key_left_world_readable_2026-08-08.md
pub fn text_cstr_arg_indices(func_name: &str) -> Option<&'static [usize]> {
    match func_name {
        // NOTE: rt_process_run/rt_process_spawn/rt_process_execute/rt_process_run_timeout
        // are intentionally NOT listed here — they are handled by
        // process_c_runtime_arg_indices (checked before this table), which now
        // expands cmd to a (ptr, len) pair to match the linked runtime's actual
        // signature (compiler_rust/runtime/src/value/sffi/env_process.rs).
        // NOTE: rt_cuda_launch_kernel, rt_cuda_module_load, rt_cuda_module_load_data,
        // and rt_profiler_record_call are in text_arg_indices now (not text_cstr)
        // because they take (ptr, len) pairs; see doc/08_tracking/bug/extern_text_cchar_abi_family_sweep_2026-07-29.md
        // THIS TABLE IS NOW EMPTY, AND MUST STAY EMPTY.
        // The rt_db_* family was the last occupant and has moved to
        // text_arg_indices. There is no sound way to satisfy a `*const c_char`
        // parameter from generated code: alloc_runtime_string allocates
        // size_of::<RuntimeString>() + len with NO trailing NUL, so the pointer
        // rt_string_data hands out is never null-terminated and any CStr /
        // strlen / strdup on the callee side reads past the allocation. It only
        // ever appeared to work on allocator luck.
        //
        // Do NOT add entries here. Give the runtime function an explicit
        // (ptr, len) pair and list it in text_arg_indices instead. The function
        // is kept (rather than deleted with its call site) so that this
        // reasoning stays attached to the mechanism it is about.
        _ => None,
    }
}

// pub(crate): called cross-module by the llvm-feature-gated backend
// (codegen/llvm/functions.rs and codegen/llvm/functions/calls.rs); private
// visibility broke every `--features llvm` seed build with E0603 — the
// canonical bootstrap seed recipe — while default-feature builds stayed
// green, so CI-less feature lanes never caught it.
pub(crate) fn process_c_runtime_arg_indices(func_name: &str) -> Option<(&'static [usize], &'static [usize])> {
    match func_name {
        "rt_process_run"
        | "rt_process_run_inherit"
        | "rt_process_spawn"
        | "rt_process_spawn_async"
        | "rt_process_spawn_guarded"
        | "rt_process_execute"
        | "rt_process_run_timeout"
        | "rt_process_run_bounded"
        // Owned bounded capsules (runtime_process_owned.c) take the same
        // (cmd_ptr, cmd_len, SplArray* args, ...) shape. Unlisted, the observed
        // variant was called with the Simple-level 4 words, every argument
        // after cmd shifted, the owner refused at arg validation before any
        // fork, and every self-hosted `simple test` child reported
        // `Resource limit exceeded (infrastructure)` (2026-10-20).
        | "rt_process_run_owned_bounded_value"
        | "rt_process_run_owned_observed_bounded_value"
        | "rt_process_run_owned_contained_bounded_v2_value"
        | "rt_process_owned_v3_start_value" => Some((&[0], &[1])),
        _ => None,
    }
}

/// Expand text RuntimeValue arguments to (ptr, len) pairs for SFFI calls.
///
/// Given the original Simple-level argument values and the text_indices specification,
/// this expands each text argument into two values by calling rt_string_data and
/// rt_string_len at runtime. Non-text arguments are passed through unchanged.
fn expand_text_args<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    arg_vals: &[cranelift_codegen::ir::Value],
    text_indices: &[usize],
) -> Vec<cranelift_codegen::ir::Value> {
    let string_data_id = ctx.runtime_funcs["rt_string_data"];
    let string_len_id = ctx.runtime_funcs["rt_string_len"];
    let string_data_ref = ctx.module.declare_func_in_func(string_data_id, builder.func);
    let string_len_ref = ctx.module.declare_func_in_func(string_len_id, builder.func);

    let mut expanded = Vec::with_capacity(arg_vals.len() + text_indices.len());
    for (i, &val) in arg_vals.iter().enumerate() {
        if text_indices.contains(&i) {
            // Expand text RuntimeValue to (ptr, len) pair
            let ptr_call = adapted_call(builder, string_data_ref, &[val]);
            let ptr = builder.inst_results(ptr_call)[0];
            let len_call = adapted_call(builder, string_len_ref, &[val]);
            let len = builder.inst_results(len_call)[0];
            expanded.push(ptr);
            expanded.push(len);
        } else {
            expanded.push(val);
        }
    }
    expanded
}

fn box_text_args<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    arg_vals: &[Value],
    text_indices: &[usize],
) -> Vec<Value> {
    let string_data_ref = ctx
        .module
        .declare_func_in_func(ctx.runtime_funcs["rt_string_data"], builder.func);
    let string_len_ref = ctx
        .module
        .declare_func_in_func(ctx.runtime_funcs["rt_string_len"], builder.func);
    let string_new_ref = ctx
        .module
        .declare_func_in_func(ctx.runtime_funcs["rt_string_new"], builder.func);
    arg_vals
        .iter()
        .enumerate()
        .map(|(i, &value)| {
            if !text_indices.contains(&i) {
                return value;
            }
            let ptr_call = adapted_call(builder, string_data_ref, &[value]);
            let ptr = builder.inst_results(ptr_call)[0];
            let len_call = adapted_call(builder, string_len_ref, &[value]);
            let len = builder.inst_results(len_call)[0];
            let boxed_call = adapted_call(builder, string_new_ref, &[ptr, len]);
            builder.inst_results(boxed_call)[0]
        })
        .collect()
}

/// Expand text RuntimeValue arguments to just a C-string pointer (no length).
/// For functions that accept `*const c_char` — strings are null-terminated by the runtime.
fn expand_text_cstr_args<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    arg_vals: &[cranelift_codegen::ir::Value],
    cstr_indices: &[usize],
) -> Vec<cranelift_codegen::ir::Value> {
    let string_data_id = ctx.runtime_funcs["rt_string_data"];
    let string_data_ref = ctx.module.declare_func_in_func(string_data_id, builder.func);

    let mut expanded = Vec::with_capacity(arg_vals.len());
    for (i, &val) in arg_vals.iter().enumerate() {
        if cstr_indices.contains(&i) {
            let ptr_call = adapted_call(builder, string_data_ref, &[val]);
            let ptr = builder.inst_results(ptr_call)[0];
            expanded.push(ptr);
        } else {
            expanded.push(val);
        }
    }
    expanded
}

fn expand_process_c_runtime_args<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    arg_vals: &[cranelift_codegen::ir::Value],
    cstr_indices: &[usize],
    _array_indices: &[usize],
) -> Vec<cranelift_codegen::ir::Value> {
    // The cmd argument is a Simple `text` value; the linked native runtime
    // (compiler_rust/runtime/src/value/sffi/env_process.rs, e.g. rt_process_run)
    // takes an explicit (ptr, len) pair for it, not a bare null-terminated C
    // string. Using expand_text_cstr_args here dropped the length argument
    // entirely, shifting every later argument into the wrong register and
    // leaving the final register uninitialized — manifesting as an
    // exit_group(-8) crash on `simple -c` (self-exec-guard shells out via
    // rt_process_run). Use the normal (ptr, len) expansion instead.
    //
    // The args array argument is passed through UNMASKED (2026-07-11 fix):
    // it previously had its low 3 tag bits stripped (`& !7`), which turned
    // the TAG_HEAP(0b001) RuntimeValue into a TAG_INT value — the Rust
    // runtime's rt_process_run (args: RuntimeValue → rt_array_len →
    // as_typed_ptr) then rejected it and silently ran the command with ZERO
    // args (stage4 full-CLI `run`/`-c` fell through to the interactive
    // REPL because delegation to the sibling seed lost its argv). The
    // core-C runtime needs no mask either: rt_core_as_array accepts both
    // tagged and raw aligned pointers (runtime_native.c).
    expand_text_args(ctx, builder, arg_vals, cstr_indices)
}

/// Adapt argument values to match a function's expected signature.
/// Handles count mismatches (padding/truncating) and type mismatches (casting).
///
/// Backward-compatible wrapper: widens narrow integers via `uextend` (the old
/// behavior). For signedness-aware widening, call
/// [`adapt_args_to_signature_with_signedness`] and pass per-arg signedness
/// hints from `vreg_types`.
pub(crate) fn adapt_args_to_signature(
    builder: &mut FunctionBuilder,
    func_ref: cranelift_codegen::ir::FuncRef,
    arg_vals: Vec<cranelift_codegen::ir::Value>,
) -> Vec<cranelift_codegen::ir::Value> {
    adapt_args_to_signature_with_signedness(builder, func_ref, arg_vals, None)
}

/// FR-DRIVER-0002b: VReg-aware variant of [`adapt_args_to_signature`].
///
/// `arg_signed[i] == Some(true)` → widen arg `i` via `sextend`. `Some(false)`
/// or missing → widen via `uextend` (the legacy default). Pass the slice from
/// a per-call `vreg_is_signed` lookup when the call site has VRegs in scope.
pub(crate) fn adapt_args_to_signature_with_signedness(
    builder: &mut FunctionBuilder,
    func_ref: cranelift_codegen::ir::FuncRef,
    arg_vals: Vec<cranelift_codegen::ir::Value>,
    arg_signed: Option<&[Option<bool>]>,
) -> Vec<cranelift_codegen::ir::Value> {
    let sig_ref = builder.func.dfg.ext_funcs[func_ref].signature;
    let sig = &builder.func.dfg.signatures[sig_ref];
    let expected_count = sig.params.len();
    // Collect expected types before mutating builder
    let expected_types: Vec<_> = sig.params.iter().map(|p| p.value_type).collect();

    // Diagnostic: missing args are about to be padded (once per call, gated on
    // the same debug env as strict vreg checks). Only the FuncRef/signature is
    // in scope here, so report counts rather than a callee name.
    if arg_vals.len() < expected_count && std::env::var("SIMPLE_STRICT_VREG").is_ok() {
        eprintln!(
            "[codegen-warn] call arity mismatch: got {} args, callee signature expects {} — padding missing args with tagged nil",
            arg_vals.len(),
            expected_count
        );
    }

    let mut adapted = Vec::with_capacity(expected_count);
    for i in 0..expected_count {
        let expected_ty = expected_types[i];
        if i < arg_vals.len() {
            let val = arg_vals[i];
            let actual_ty = builder.func.dfg.value_type(val);
            if actual_ty == expected_ty {
                adapted.push(val);
            } else if actual_ty.is_int() && expected_ty.is_int() {
                // Integer width conversion. FR-DRIVER-0002b: pick sextend for
                // signed VRegs, uextend otherwise (or when no hint is given —
                // preserves legacy unsigned-widen default for runtime/SFFI
                // boundaries).
                if actual_ty.bits() < expected_ty.bits() {
                    let signed = arg_signed.and_then(|s| s.get(i).copied()).flatten().unwrap_or(false);
                    if signed {
                        adapted.push(builder.ins().sextend(expected_ty, val));
                    } else {
                        adapted.push(builder.ins().uextend(expected_ty, val));
                    }
                } else {
                    adapted.push(builder.ins().ireduce(expected_ty, val));
                }
            } else if actual_ty.is_int() && expected_ty.is_float() {
                // Int to float conversion — honor unsigned VRegs (e.g. u64 > 2^63).
                let signed = arg_signed.and_then(|s| s.get(i).copied()).flatten();
                adapted.push(super::core::int_to_float(builder, val, expected_ty, signed));
            } else if actual_ty.is_float() && expected_ty.is_int() {
                // Float to int: bitcast to preserve bits (for RuntimeValue tagging)
                if actual_ty == types::F64 && expected_ty == types::I64 {
                    adapted.push(builder.ins().bitcast(types::I64, MemFlags::new(), val));
                } else if actual_ty == types::F32 && expected_ty == types::I64 {
                    // Widen first — an i64 param here is a RuntimeValue slot,
                    // so preserve bits (promote+bitcast), don't value-convert.
                    let promoted = builder.ins().fpromote(types::F64, val);
                    adapted.push(builder.ins().bitcast(types::I64, MemFlags::new(), promoted));
                } else {
                    // Narrow int slot: saturate like an explicit cast, never trap.
                    adapted.push(super::helpers::float_to_int_saturating(builder, val, expected_ty, true));
                }
            } else if actual_ty.is_float() && expected_ty.is_float() {
                // Float width conversion
                if actual_ty.bits() < expected_ty.bits() {
                    adapted.push(builder.ins().fpromote(expected_ty, val));
                } else {
                    adapted.push(builder.ins().fdemote(expected_ty, val));
                }
            } else {
                // Fallback: use the value as-is and hope for the best
                adapted.push(val);
            }
        } else {
            // Padding: create default value for missing argument.
            // I64 params are uniform tagged RuntimeValue slots — pad with
            // tagged nil (TAG_SPECIAL=0b011 | SPECIAL_NIL=0 = 3) so callees
            // see a valid nil instead of raw 0 (which reads as tagged int 0
            // and silently produced wrong results / garbage-arg symptoms).
            // Narrow ints and floats are runtime/SFFI-boundary raw values
            // where tagged nil is meaningless — keep 0 for those.
            if expected_ty == types::I64 {
                adapted.push(builder.ins().iconst(types::I64, 3));
            } else if expected_ty.is_int() {
                adapted.push(builder.ins().iconst(expected_ty, 0));
            } else if expected_ty == types::F32 {
                adapted.push(builder.ins().f32const(0.0));
            } else if expected_ty == types::F64 {
                adapted.push(builder.ins().f64const(0.0));
            } else {
                adapted.push(builder.ins().iconst(types::I64, 3));
            }
        }
    }
    adapted
}

/// Strip a `prefix__` module qualifier from a call name, keeping any leading
/// underscores of the bare name.
///
/// `rsplit_once("__")` splits inside an underscore run, so a qualified name
/// whose bare part starts with `_` lost it: the flattened private helper
/// `__spl_flat_<stem>_<hash>__` + `_i64` = `..._<hash>___i64` came back as
/// `i64`, which `compile_call` then routed to the lenient `i64(text)` builtin
/// and every `_i64(width)` in engine2d returned 0 under the JIT. The separator
/// is the FIRST two underscores of the last underscore run; the rest belongs
/// to the name. When the run starts the string (`__module_init`) there is no
/// qualifier to strip, and the previous `rsplit_once` result is kept exactly.
pub(crate) fn strip_call_module_prefix(raw: &str) -> &str {
    let Some(last) = raw.rfind("__") else {
        return raw;
    };
    let bytes = raw.as_bytes();
    let mut run_start = last;
    while run_start > 0 && bytes[run_start - 1] == b'_' {
        run_start -= 1;
    }
    if run_start == 0 {
        return &raw[last + 2..];
    }
    &raw[run_start + 2..]
}

/// Map a Simple-facing call name to its canonical runtime SFFI name.
///
/// Returns `Some(canonical)` when the name is an alias that should be
/// resolved to a different runtime symbol (e.g., `rt_file_delete` →
/// `rt_file_remove`).  Returns `None` when no alias applies.
///
/// This table must stay in sync with the `sffi_name` match in
/// `compile_call` below and with the alias wrappers in
/// `simple_common::runtime_symbols::RUNTIME_SYMBOL_NAMES`.
pub fn sffi_alias_target(name: &str) -> Option<&'static str> {
    match name {
        "sys_get_args" => Some("rt_get_args"),
        "sys_exit" => Some("rt_exit"),
        "rt_file_read_text" => Some("rt_file_read_text_rv"),
        "rt_file_write_bytes" => Some("rt_file_write_bytes_array"),
        "rt_file_delete" => Some("rt_file_remove"),
        "rt_string_contains" => Some("rt_contains"),
        "rt_dict_insert" => Some("rt_dict_set"),
        "rt_println" => Some("rt_println_value"),
        "rt_print" => Some("rt_print_value"),
        // `std.sffi.system` is commonly imported as
        // `env_get_i64 as sffi_env_get_i64`.  Flattened JIT modules preserve
        // that import alias at the call site, but it is only a Simple-facing
        // spelling: its ABI is exactly the registered `(text, i64) -> i64`
        // `rt_env_get_i64` runtime provider.
        "sffi_env_get_i64" => Some("rt_env_get_i64"),
        "dealloc" | "free" => Some("rt_free"),
        "len" | "length" => Some("rt_len"),
        "to_text" | "to_string" | "str" => Some("rt_to_string"),
        "to_int" | "to_i64" => Some("rt_string_to_int"),
        "to_int_any_opt" => Some("rt_any_to_int_opt"),
        "parse_int" | "parse_i32" | "parse_i64" => Some("rt_string_parse_int"),
        "to_float" | "to_f64" | "parse_float" | "parse_f64" | "parse_f64_safe" => Some("rt_string_to_float"),
        _ => None,
    }
}

/// `sffi_alias_target`, gated on user-function precedence.
///
/// A user-defined function of the same name wins over a builtin alias
/// (`len` -> `rt_len`, ...), matching the interpreter's Priority-2 rule.
/// Without this, a module-level `fn len(xs)` was silently replaced by the
/// `rt_len` inline fast path in `compile_call`, which runs BEFORE the
/// `ctx.func_ids.get(func_name)` user-function branch. Process-control names in
/// `PRELUDE_UNSHADOWABLE` keep builtin precedence.
/// See doc/08_tracking/bug/module_fn_shadowed_by_builtin_name_2026-08-21.md
pub fn sffi_alias_target_shadowed(name: &str, user_defined: bool) -> Option<&'static str> {
    if user_defined && !crate::interpreter::PRELUDE_UNSHADOWABLE.contains(&name) {
        return None;
    }
    sffi_alias_target(name)
}

/// Compile Call instruction: dispatches to user-defined, built-in I/O, or runtime SFFI functions
///
/// This handles three types of function calls:
/// 1. Built-in I/O functions (print, println, etc.) - handled via compile_builtin_io_call
/// 2. User-defined functions - looked up in func_ids
/// 3. Runtime SFFI functions - looked up in runtime_funcs
/// Runtime byte/word accessors that this Cranelift backend always lowers
/// inline (see the `compile_inline_bytes_u8_at` /
/// `compile_inline_typed_bytes_le_unchecked` / `compile_inline_typed_bytes_data_at`
/// / `compile_inline_typed_words_*` dispatch in `compile_call`). The JIT
/// runtime does not export symbols for most of them, so a source-level
/// `extern fn` declaration of one must NOT be treated as an unresolvable
/// extern: doing so splices every call through the interpreter bridge
/// instead of the inline load (wrong values and an O(n) array conversion per
/// call — see doc/08_tracking/bug/jit_typed_bytes_extern_spliced_to_interpreter_2026-10-05.md).
pub fn is_inline_lowered_byte_accessor(name: &str) -> bool {
    matches!(
        name,
        "rt_typed_bytes_u8_at"
            | "rt_bytes_u8_at"
            | "rt_typed_bytes_u8_unchecked"
            | "rt_typed_bytes_u8_data_at"
            | "rt_typed_bytes_u32_le_at"
            | "rt_typed_bytes_u64_le_at"
            | "rt_typed_bytes_u32_le_unchecked"
            | "rt_typed_bytes_u64_le_unchecked"
            | "rt_typed_words_u32_at"
            | "rt_typed_words_u64_at"
            | "rt_typed_words_u32_unchecked"
            | "rt_typed_words_u64_unchecked"
            // Layout probe the MIR emits ahead of every hoisted `[u8]` read
            // (lowering_stmt.rs); `compile_inline_array_is_byte_packed` reads the
            // gc_flags bit, and it is not in RUNTIME_SYMBOL_NAMES. Unlisted, the
            // b52cbe7a2b7 resolver tightening de-JITted every module with a
            // hoisted byte loop (pixel_diff.spl at 4x: <90 s -> >30 min, 4 GB).
            | "rt_array_is_byte_packed"
            // Float-bit reinterpretation intrinsics: a bare bitcast in
            // `compile_simple_runtime_memory_intrinsic`. Unlisted, the driver spliced every
            // caller through the interpreter bridge. See doc/08_tracking/bug/
            // seed_jit_spl_f64_to_bits_miscompile_2026-07-23.md
            | "spl_f64_to_bits"
            | "spl_bits_to_f64"
    )
}

pub fn compile_call<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    target: &CallTarget,
    args: &[VReg],
) -> InstrResult<()> {
    let func_name_raw = target.name();
    // For runtime SFFI matching only, strip module prefix to find the base function name.
    // e.g., "compiler__driver__driver_types__rt_file_read_text" → "rt_file_read_text"
    let func_name_for_sffi = strip_call_module_prefix(func_name_raw);
    // Map Simple builtin names to runtime SFFI function names (for SFFI lookup only)
    // Note: "str", "int", "input" are handled in compile_builtin_io_call, not here
    // The alias table is shared with referenced_call_names via sffi_alias_target().
    // A user-defined function of the same name wins over a builtin alias
    // (`len` -> `rt_len`, ...), matching the interpreter's Priority-2 rule.
    // Without this, a module-level `fn len(xs)` was silently replaced by the
    // `rt_len` inline fast path below, which runs BEFORE the
    // `ctx.func_ids.get(func_name)` user-function branch. Process-control
    // names in PRELUDE_UNSHADOWABLE keep builtin precedence.
    // See doc/08_tracking/bug/module_fn_shadowed_by_builtin_name_2026-08-21.md
    //
    // The shadow test must be "is there a locally DEFINED function body of this
    // name", not merely "is this name in func_ids": an `extern fn rt_x(...)`
    // declaration is also registered in `func_ids`, with `Linkage::Import`. A
    // user re-declaring a runtime symbol is not overriding it, so counting the
    // declaration as a shadow suppressed the alias and emitted a direct call to
    // the raw symbol under the SFFI calling convention — e.g.
    // `extern fn rt_file_write_bytes(path: text, data: [u8])` lowered to a
    // 3-argument call (path_ptr, path_len, array) against the 4-argument C ABI
    // `rt_file_write_bytes(path_ptr, path_len, data_ptr, data_len)`, so the
    // length came from a stale register and the file got garbage bytes.
    let has_local_fn = has_defined_local_function(ctx, func_name_raw);
    let has_imported_fn = !has_local_fn && has_imported_user_function(ctx, func_name_raw);
    let user_fn_shadows_builtin = (has_local_fn || has_imported_fn)
        && !crate::interpreter::PRELUDE_UNSHADOWABLE.contains(&func_name_for_sffi);
    let sffi_name: &str =
        sffi_alias_target_shadowed(func_name_for_sffi, has_local_fn || has_imported_fn)
            .unwrap_or(func_name_for_sffi);
    // Use raw name for user-function lookups (func_ids, use_map, import_map)
    // but mapped SFFI name for runtime_funcs and builtin I/O checks
    let func_name: &str = func_name_raw;
    // Defer `rt_array_copy` feeding a proven dead indexed-reader factory call
    // into its `!accepted` fallback branch so the inline-scalar fast path does
    // not allocate an extra copy and the fallback copy is freed with the closure.
    if func_name == "rt_array_copy"
        && !has_local_fn
        && !has_imported_fn
        && !ctx.func.deferred_reader_copies.is_empty()
        && jit_reports_runtime_errors(ctx)
    {
        if let (Some(copy_dest), [src_vreg]) = (dest, args) {
            if let Some((&factory_dest, &(_, expected_src, _))) = ctx
                .func
                .deferred_reader_copies
                .iter()
                .find(|(_, (c, _, _))| c == copy_dest)
            {
                let factory_active = expected_src == *src_vreg
                    && ctx.closure_release_plan.dead_closures.contains(&factory_dest)
                    && ctx
                        .func
                        .fresh_closure_call_ids
                        .as_ref()
                        .and_then(|calls| calls.get(&factory_dest))
                        .is_some_and(|(_, len)| len.is_some());
                if factory_active {
                    let src_val = get_vreg_or_default(ctx, builder, src_vreg);
                    ctx.vreg_values.insert(*copy_dest, src_val);
                    return Ok(());
                }
            }
        }
    }
    // Handle only the true Result/Option constructors. A custom enum may use
    // the same variant leaves and must retain its qualified custom type ID.
    let split_variant = func_name.rsplit_once("::").or_else(|| func_name.rsplit_once('.'));
    let (enum_owner, variant_name) = split_variant
        .map(|(owner, variant)| (Some(owner), variant))
        .unwrap_or((None, func_name));
    let builtin_enum_id = match (enum_owner, variant_name) {
        (None | Some("Result"), "Ok" | "Err") => Some(0),
        (None | Some("Option"), "Some" | "None") => Some(1),
        _ => None,
    };
    if let Some(builtin_enum_id) = builtin_enum_id {
        if let Some(d) = dest {
            // Use hashed discriminants consistently with pattern matching
            let disc = {
                simple_runtime::value::hash_variant_discriminant(variant_name) as i64
            };
            let enum_id_val = builder.ins().iconst(types::I32, builtin_enum_id);
            let disc_val = builder.ins().iconst(types::I32, disc);
            let payload_val = if !args.is_empty() {
                // Tag scalar payloads (Ok/Err/Some) to match the multi-arg /
                // extraction convention; heap payloads pass through. Task #117.
                runtime_payload_value(ctx, builder, args[0])
            } else {
                // Empty payload uses tagged nil (3), not raw 0
                builder.ins().iconst(types::I64, 3)
            };
            let result = call_runtime_3(ctx, builder, "rt_enum_new", enum_id_val, disc_val, payload_val);
            ctx.vreg_values.insert(*d, result);
        }
        return Ok(());
    }

    if compile_simple_runtime_memory_intrinsic(ctx, builder, dest, func_name_for_sffi, args)? {
        return Ok(());
    }
    if compile_inline_ctype_call(ctx, builder, dest, func_name, sffi_name, args)? {
        return Ok(());
    }
    if sffi_name == "rt_array_is_byte_packed" && compile_inline_array_is_byte_packed(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_array_data_ptr" && compile_inline_array_data_ptr(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_array_header_ptr" && compile_inline_array_header_ptr(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_array_push" && compile_inline_array_push(ctx, builder, dest, args)? {
        return Ok(());
    }
    if matches!(sffi_name, "rt_any_add" | "rt_any_sub" | "rt_any_mul")
        && compile_inline_any_int_binop(ctx, builder, dest, args, sffi_name)?
    {
        return Ok(());
    }
    if sffi_name == "rt_array_get" && compile_inline_array_get(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_array_get_text" && compile_inline_array_get_word(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_array_set" && compile_inline_array_set(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_array_set_text" && compile_inline_array_set_word(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_numeric_xor_sum_u64_data" && compile_inline_numeric_xor_sum_u64(ctx, builder, dest, args, true)?
    {
        return Ok(());
    }
    if sffi_name == "rt_numeric_xor_sum_u64" && compile_inline_numeric_xor_sum_u64(ctx, builder, dest, args, false)? {
        return Ok(());
    }
    if sffi_name == "rt_numeric_contains_u64_data"
        && compile_inline_numeric_contains_u64(ctx, builder, dest, args, true)?
    {
        return Ok(());
    }
    if sffi_name == "rt_numeric_contains_u64" && compile_inline_numeric_contains_u64(ctx, builder, dest, args, false)? {
        return Ok(());
    }
    // NOTE: rt_hash_text deliberately has NO inline Cranelift fast path.
    // It previously reimplemented the string heap layout by hand
    // (compile_inline_hash_text, removed 2026-09-07) with a DJB2 algorithm
    // that both disagreed with the canonical FNV-1a in the C/Rust runtimes
    // AND silently fell back to a content-independent 0 whenever its
    // hand-rolled precondition checks (tag/kind-marker match) didn't hold —
    // which they didn't, for every real string tested. Falling through to
    // the ordinary ctx.runtime_funcs call below links directly to the real
    // rt_hash_text symbol (Rust runtime or C runtime, per build), which is
    // both correct and already cross-lane consistent.
    // See doc/08_tracking/bug/rt_hash_text_cross_lane_disagreement_2026-09-07.md.
    if matches!(sffi_name, "rt_array_set_len_known" | "rt_array_set_len_known_text")
        && compile_inline_array_set_len_known(ctx, builder, dest, args)?
    {
        return Ok(());
    }
    if matches!(sffi_name, "rt_len" | "rt_array_len")
        && compile_inline_len(ctx, builder, dest, args, sffi_name == "rt_array_len")?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u8_at" && compile_inline_bytes_u8_at(ctx, builder, dest, args, true)? {
        return Ok(());
    }
    if sffi_name == "rt_bytes_u8_at" && compile_inline_bytes_u8_at(ctx, builder, dest, args, false)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u32_le_at" && compile_inline_typed_bytes_le_unchecked(ctx, builder, dest, args, 4)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u64_le_at" && compile_inline_typed_bytes_le_unchecked(ctx, builder, dest, args, 8)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u32_le_unchecked"
        && compile_inline_typed_bytes_le_unchecked(ctx, builder, dest, args, 4)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u64_le_unchecked"
        && compile_inline_typed_bytes_le_unchecked(ctx, builder, dest, args, 8)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u8_unchecked"
        && compile_inline_typed_bytes_le_unchecked(ctx, builder, dest, args, 1)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u8_data_at" && compile_inline_typed_bytes_data_at(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_pool_safepoint" && dest.is_none() && compile_jit_safepoint(ctx, builder) {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u32_at" && compile_inline_typed_words_at(ctx, builder, dest, args, 4)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_i64_at" && compile_inline_typed_words_i64_at(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_i64_push" && compile_inline_typed_words_i64_push(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_at" && compile_inline_typed_words_at(ctx, builder, dest, args, 8)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u32_unchecked" && compile_inline_typed_words_unchecked(ctx, builder, dest, args, 4)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_unchecked" && compile_inline_typed_words_unchecked(ctx, builder, dest, args, 8)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u32_data_at" && compile_inline_typed_words_data_at(ctx, builder, dest, args, 4)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_data_at" && compile_inline_typed_words_data_at(ctx, builder, dest, args, 8)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_data_at_checked"
        && compile_inline_typed_words_data_at_checked(ctx, builder, dest, args)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_raw_data_at"
        && compile_inline_typed_words_raw_data_at(ctx, builder, dest, args)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u32_set" && compile_inline_typed_words_set(ctx, builder, dest, args, 4)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_set" && compile_inline_typed_words_set(ctx, builder, dest, args, 8)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u32_push" && compile_inline_typed_words_push(ctx, builder, dest, args, 4)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_push" && compile_inline_typed_words_push(ctx, builder, dest, args, 8)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u32_push_known_at"
        && compile_inline_typed_words_push_known_at(ctx, builder, dest, args, 4)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_push_known_at"
        && compile_inline_typed_words_push_known_at(ctx, builder, dest, args, 8)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u32_push_known_data_at"
        && compile_inline_typed_words_push_known_data_at(ctx, builder, dest, args, 4)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_push_known_data_at"
        && compile_inline_typed_words_push_known_data_at(ctx, builder, dest, args, 8)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u32_store_known_data_at"
        && compile_inline_typed_words_store_known_data_at(ctx, builder, dest, args, 4)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_words_u64_store_known_data_at"
        && compile_inline_typed_words_store_known_data_at(ctx, builder, dest, args, 8)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u8_push" && compile_inline_typed_bytes_u8_push(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "_adler_reduce" && compile_inline_adler_reduce(ctx, builder, dest, args)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u32_le_set"
        && compile_inline_typed_bytes_le_set_unchecked(ctx, builder, dest, args, 4)?
    {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u64_le_set"
        && compile_inline_typed_bytes_le_set_unchecked(ctx, builder, dest, args, 8)?
    {
        return Ok(());
    }
    if sffi_name == "rt_bytes_u32_le_at" && compile_inline_bytes_le_at(ctx, builder, dest, args, 4)? {
        return Ok(());
    }
    if sffi_name == "rt_bytes_u64_le_at" && compile_inline_bytes_le_at(ctx, builder, dest, args, 8)? {
        return Ok(());
    }
    if sffi_name == "rt_typed_bytes_u8_set" && compile_inline_bytes_u8_set(ctx, builder, dest, args, false)? {
        return Ok(());
    }
    if sffi_name == "rt_bytes_u8_set" && compile_inline_bytes_u8_set(ctx, builder, dest, args, false)? {
        return Ok(());
    }

    // Handle __get_global_<name> calls (from lower_lvalue GPU path)
    // These return the ADDRESS of the global data object for subsequent Store.
    if let Some(global_name) = func_name.strip_prefix("__get_global_") {
        if let Some(global_id) = ctx.global_ids.get(global_name) {
            let global_ref = ctx.module.declare_data_in_func(*global_id, builder.func);
            let global_addr = builder.ins().global_value(types::I64, global_ref);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, global_addr);
            }
            return Ok(());
        }
        // Try with module prefix (mangled globals: "module__varname")
        let mangled_suffix = format!("__{}", global_name);
        let found = ctx.global_ids.iter().find(|(key, _)| key.ends_with(&mangled_suffix));
        if let Some((_, id)) = found {
            let global_ref = ctx.module.declare_data_in_func(*id, builder.func);
            let global_addr = builder.ins().global_value(types::I64, global_ref);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, global_addr);
            }
            return Ok(());
        }
        // Fall through to normal call resolution (will auto-stub if not found)
    }

    // Check if this is a built-in I/O function (print, println, etc.)
    // Use sffi_name for builtin/runtime checks since these match on short names.
    // A locally defined or explicitly imported user function wins over the
    // builtin/runtime dispatch tables (except PRELUDE_UNSHADOWABLE names).
    // Bug: imported_function_loses_to_seed_name_list_2026-12-25
    if let Some(result) = if user_fn_shadows_builtin {
        None
    } else {
        compile_builtin_io_call(ctx, builder, sffi_name, args, dest)?
    } {
        if let Some(d) = dest {
            ctx.vreg_values.insert(*d, result);
        }
    } else if has_local_fn {
        // Compiler-owned intrinsics above remain authoritative because MIR
        // does not yet carry call origin. For the ordinary SFFI path, a
        // source-defined body owns its name and ABI; empty extern declarations
        // remain imports and continue through the runtime path below.
        let callee_id = *ctx.func_ids.get(func_name).expect("has_defined_local_function checked func_ids");
        compile_user_function_call(ctx, builder, dest, func_name, args, callee_id)?;
    } else if let Some(&runtime_id) = if user_fn_shadows_builtin {
        None
    } else {
        ctx.runtime_funcs.get(sffi_name)
    } {
        // Runtime imports need SFFI-specific tagging and text expansion.
        if !is_profiler_function(sffi_name) {
            emit_profiler_call(ctx, builder, sffi_name)?;
        }
        let runtime_ref = ctx.module.declare_func_in_func(runtime_id, builder.func);

        // Check if this function needs RuntimeValue tagging for certain arguments
        let tagging_indices = needs_runtime_value_tagging(sffi_name);
        // Check if this function returns a raw value that needs Simple tagging.
        let needs_tagging = needs_runtime_value_result_tagging(ctx, sffi_name);

        // First collect VReg values with defaults
        let mut arg_vals = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let val = get_vreg_or_default(ctx, builder, a);
            // Tag the value if this argument position needs RuntimeValue
            let val = if let Some(ref indices) = &tagging_indices {
                if indices.contains(&i) {
                    tag_int_as_runtime_value(builder, val)
                } else {
                    val
                }
            } else {
                val
            };
            arg_vals.push(val);
        }
        let mut arg_vals = reinterpret_float_bit_args(ctx, builder, args, arg_vals);
        // The packed `[f64]` store/push take a raw double. MIR only emits them
        // for a statically-f64 value, so an i64 here is that double's bit
        // pattern (an untyped cross-block value): bitcast it, as BoxFloat does,
        // rather than letting signature adaptation value-convert the bits.
        let raw_f64_arg = match sffi_name {
            "rt_typed_f64_set" => Some(2),
            "rt_typed_f64_push" => Some(1),
            _ => None,
        };
        if let Some(val) = raw_f64_arg.and_then(|i| arg_vals.get_mut(i)) {
            if builder.func.dfg.value_type(*val) == types::I64 {
                *val = builder.ins().bitcast(types::F64, MemFlags::new(), *val);
            }
        }

        // Expand text RuntimeValue arguments for C-ABI SFFI calls.
        // Two modes: (ptr, len) for Rust-style APIs, or ptr-only for C-string APIs.
        let mut freed_text_copies: Vec<Value> = Vec::new();
        let arg_vals = if let Some((cstr_indices, array_indices)) = process_c_runtime_arg_indices(sffi_name) {
            expand_process_c_runtime_args(ctx, builder, &arg_vals, cstr_indices, array_indices)
        } else if let Some(text_indices) = boxed_text_arg_indices(sffi_name) {
            let boxed = box_text_args(ctx, builder, &arg_vals, text_indices);
            if boxed_text_copy_freed_after_call(sffi_name) {
                freed_text_copies = text_indices.iter().filter_map(|&i| boxed.get(i).copied()).collect();
            }
            boxed
        } else if let Some(text_indices) = text_arg_indices(sffi_name) {
            expand_text_args(ctx, builder, &arg_vals, text_indices)
        } else if let Some(cstr_indices) = text_cstr_arg_indices(sffi_name) {
            expand_text_cstr_args(ctx, builder, &arg_vals, cstr_indices)
        } else {
            arg_vals
        };

        let arg_signed: Vec<Option<bool>> = args.iter().map(|arg| super::core::vreg_is_signed(ctx, *arg)).collect();
        let arg_vals = adapt_args_to_signature_with_signedness(builder, runtime_ref, arg_vals, Some(&arg_signed));
        guard_array_index_before_call(ctx, builder, sffi_name, &arg_vals);
        let call = adapted_call(builder, runtime_ref, &arg_vals);
        if let (None, Some(&stored), &[array, index, _]) =
            (dest, builder.inst_results(call).first(), arg_vals.as_slice())
        {
            report_dropped_index_store(ctx, builder, sffi_name, stored, array, index);
        }
        if !freed_text_copies.is_empty() {
            // `rt_string_free` leaves shared strings (the len <= 1 cache) alone.
            let free_ref = ctx
                .module
                .declare_func_in_func(ctx.runtime_funcs["rt_string_free"], builder.func);
            for copy in freed_text_copies {
                adapted_call(builder, free_ref, &[copy]);
            }
        }
        if let Some(d) = dest {
            let results = builder.inst_results(call);
            if !results.is_empty() {
                let mut result = results[0];

                // Extend smaller return types to i64 (the standard vreg type)
                // This is needed because some SFFI functions return i32 (e.g., rt_exec)
                // but all vregs are expected to be i64.
                //
                // FR-DRIVER-0002b: if the destination VReg is declared signed,
                // use `sextend` so negative runtime-returned narrow values keep
                // their sign. Unsigned and unknown destinations keep the old
                // `uextend` (zero-extend) behavior — this preserves Rust-SFFI
                // contracts where values like `u32 = 0xFFFFFFFF` must not
                // sign-extend to `-1` when consumed as `i64`.
                let dest_signed = super::core::vreg_is_signed(ctx, *d) == Some(true);
                if let Some(ret_type) = crate::codegen::runtime_sffi::fam_aware_return_type(ctx.fam_arrays, sffi_name)
                {
                    if ret_type == types::I32 || ret_type == types::I8 || ret_type == types::I16 {
                        result = if dest_signed {
                            builder.ins().sextend(types::I64, result)
                        } else {
                            builder.ins().uextend(types::I64, result)
                        };
                    }
                }

                // A handful of runtime entry points return a raw `*const
                // c_char` rather than a tagged RuntimeValue, while their Simple
                // declaration says `-> text`. Storing the pointer verbatim
                // makes every consumer read it as a heap-string handle:
                // `print` renders `<invalid-heap:0x..>` and `.len()` answers
                // -1. Decode it into a real Simple string here — the
                // interpreter path already does this (see
                // `interpreter_extern/vulkan.rs::text_from_ptr`), which is why
                // `simple test` was correct while `simple run` was not.
                // See doc/08_tracking/bug/run_path_extern_text_corruption_causes_false_gpu_skip_2026-08-20.md
                if returns_c_string(sffi_name) {
                    let Some(&decode_id) = ctx.runtime_funcs.get("rt_cstring_to_text") else {
                        return Err(format!(
                            "{sffi_name} returns *const c_char but rt_cstring_to_text was not \
                             declared; it is a codegen root in \
                             codegen/common_backend.rs::runtime_symbol_is_codegen_root"
                        ));
                    };
                    let decode_ref = ctx.module.declare_func_in_func(decode_id, builder.func);
                    let decode_call = builder.ins().call(decode_ref, &[result]);
                    result = builder.inst_results(decode_call)[0];
                }
                if returns_tagged_bool(sffi_name) {
                    let Some(&unbox_id) = ctx.runtime_funcs.get("rt_value_as_bool") else {
                        return Err(format!(
                            "{sffi_name} returns tagged RuntimeValue bool but rt_value_as_bool was not \
                             declared; it is a codegen root in \
                             codegen/common_backend.rs::runtime_symbol_is_codegen_root"
                        ));
                    };
                    let unbox_ref = ctx.module.declare_func_in_func(unbox_id, builder.func);
                    let unbox_call = builder.ins().call(unbox_ref, &[result]);
                    let raw_i8 = builder.inst_results(unbox_call)[0];
                    result = builder.ins().uextend(types::I64, raw_i8);
                }

                // Tag the result if needed.
                let final_result = if needs_tagging {
                    tag_int_as_runtime_value(builder, result)
                } else {
                    result
                };
                ctx.vreg_values.insert(*d, final_result);
            } else {
                ctx.vreg_values.insert(*d, builder.ins().iconst(types::I64, 0));
            }
        }
        if !is_profiler_function(sffi_name) {
            emit_profiler_return(ctx, builder)?;
        }
    } else if let Some(&callee_id) = ctx.func_ids.get(func_name) {
        compile_user_function_call(ctx, builder, dest, func_name, args, callee_id)?;
    } else {
        if let Some((enum_name, variant_name)) = known_enum_variant(ctx, func_name) {
            if compile_known_enum_constructor_call(ctx, builder, dest, enum_name, variant_name, args) {
                return Ok(());
            }
        } else if let Some((enum_name, variant_name)) = unresolved_enum_constructor_variant(func_name) {
            if compile_known_enum_constructor_call(ctx, builder, dest, enum_name, variant_name, args) {
                return Ok(());
            }
        }

        // Builtin `text` statics. Without this the call fell through with its
        // dotted name, sanitized to `text_dot_from_char_code`, a legacy
        // export deliberately absent from the static provider manifest: the
        // JIT panicked "can't resolve symbol" (2026-09-04) and later died with
        // SIGSEGV. Route to the canonical runtime ABI, as the LLVM backend
        // (codegen/llvm/functions/calls.rs) and the pure-Simple backend do.
        // doc/08_tracking/bug/seed_jit_cannot_resolve_text_dot_from_char_code_2026-09-04.md
        let text_static = match func_name {
            "text.from_char_code" => Some("rt_char_from_code"),
            "text.from_bytes" => Some("rt_bytes_to_text"),
            _ => None,
        };
        if let (Some(rt_name), [arg]) = (text_static, args) {
            let func_id = if let Some(&id) = ctx.runtime_funcs.get(rt_name) {
                id
            } else if let Some(&id) = ctx.func_ids.get(rt_name) {
                id
            } else {
                let mut sig = ctx.module.make_signature();
                sig.params.push(cranelift_codegen::ir::AbiParam::new(types::I64));
                sig.returns.push(cranelift_codegen::ir::AbiParam::new(types::I64));
                let id = ctx
                    .module
                    .declare_function(rt_name, Linkage::Import, &sig)
                    .map_err(|e| format!("declare {rt_name} for {func_name}: {e}"))?;
                ctx.func_ids.insert(rt_name.to_string(), id);
                id
            };
            let arg_val = get_vreg_or_default(ctx, builder, arg);
            let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
            let call = adapted_call(builder, func_ref, &[arg_val]);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, builder.inst_results(call)[0]);
            }
            return Ok(());
        }

        // Before falling through to cross-module import, check if this is a qualified
        // builtin method call like "ALPHA_LOWER.contains" or "items.push".
        // The parser sometimes treats `val.method(args)` as a qualified function call
        // when it can't resolve the receiver type. Map the method part to the
        // corresponding runtime function.
        // Skip erased-receiver builtin dispatch when `func_name` resolves to an
        // explicitly imported user function.
        if let Some(dot_pos) = func_name.rfind('.').filter(|_| !has_imported_fn) {
            let method_part = &func_name[dot_pos + 1..];
            if method_part == "merge" && args.len() == 2 {
                let receiver_val = get_vreg_or_default(ctx, builder, &args[0]);
                let other_val = get_vreg_or_default(ctx, builder, &args[1]);
                let count = inline_runtime_array_len_value(builder, other_val, ctx.fam_arrays);
                if let Some(&func_id) = ctx.runtime_funcs.get("rt_array_extend_i64") {
                    let runtime_ref = ctx.module.declare_func_in_func(func_id, builder.func);
                    adapted_call(builder, runtime_ref, &[receiver_val, other_val, count]);
                    if let Some(d) = dest {
                        ctx.vreg_values.insert(*d, receiver_val);
                    }
                    return Ok(());
                }
            }
            let runtime_func: Option<&str> = match method_part {
                "contains" | "contains_key" | "has_key" => Some("rt_contains"),
                "len" | "length" => Some("rt_len"),
                "starts_with" => Some("rt_string_starts_with"),
                "ends_with" => Some("rt_string_ends_with"),
                "concat" => Some("rt_string_concat"),
                "char_at" => Some("rt_string_char_at"),
                // `at` must NOT go straight to the text path: with an array
                // receiver that silently returned `nil` for every index.
                // `rt_at` tests the receiver and returns a real `Option` for
                // arrays while leaving text behaviour unchanged.
                "at" => Some("rt_at"),
                "char_code_at" => Some("rt_string_char_code_at"),
                "byte_at" => Some("rt_string_byte_at"),
                // Receiver-polymorphic, same reason as `at`/`sort`/`reverse`
                // above: this table cannot see the receiver's type, and
                // `rt_array_push` / `rt_array_pop` / `rt_array_clear` all fail
                // CLOSED on a text receiver (`false` / nil / `false`) instead
                // of doing the documented text thing. Measured on text before
                // this change (JIT / interpreter): `push` `0` / `"abcd"`,
                // `pop` `nil` / `Some("c")`, `clear` `"abc"` / `""`. The
                // `rt_*` helpers dispatch on the receiver and keep the array
                // contract byte-for-byte.
                "push" => Some("rt_push"),
                "pop" => Some("rt_pop"),
                "sum" if args.len() == 1 => Some("rt_array_sum"),
                // Bulk in-place span copy — JIT counterpart of the interpreter's
                // `arr.write_span(src, dst_off, src_off, count)` mutating method.
                // Array-only name (no text/dict method shares it), so a plain
                // mapping cannot mis-route another receiver.
                "write_span" => Some("rt_array_write_span"),
                // Bulk in-place volatile fill — JIT counterpart of the
                // interpreter's `arr.fill_span(dst_off, count, value)` mutating
                // method. Array-only name, same raw-count contract as write_span.
                "fill_span" => Some("rt_array_fill_span"),
                "clear" => Some("rt_clear"),
                "join" => Some("rt_string_join"),
                // `strip`/`trimmed` are interpreter-level aliases of `trim`
                // (interpreter_method/string.rs: `"trim" | "trimmed" | "strip"`).
                // Without them here `text.strip()` raised "Function 'str.strip'
                // not found" and still exited 0.
                "trim" | "trimmed" | "strip" => Some("rt_string_trim"),
                // `trim_left`/`trim_right` share the interpreter's arm with
                // `trim_start`/`trim_end` (interpreter_method/string.rs:118-119)
                // but had no arm here, so they raised "Function 'str.trim_left'
                // not found" on the JIT while working on the interpreter.
                "trim_start" | "trim_left" if args.len() >= 2 => Some("rt_string_trim_start_matches"),
                "trim_start" | "trim_left" => Some("rt_string_trim_start"),
                "trim_end" | "trim_right" if args.len() >= 2 => Some("rt_string_trim_end_matches"),
                "trim_end" | "trim_right" => Some("rt_string_trim_end"),
                // Arity-aware, same as `substr` below and the
                // `try_compile_builtin_method_call` table: a two-argument
                // `split(sep, limit)` must reach `rt_string_split_limit` or the
                // bound is silently dropped (the runtime never read the third
                // arg). `args` here includes the receiver.
                // doc/08_tracking/bug/text_split_limit_ignored_2026-07-20.md
                "split" if args.len() >= 3 => Some("rt_string_split_limit"),
                "split" => Some("rt_string_split"),
                // `to_bytes` is the interpreter's alias of `bytes`
                // (interpreter_method/string.rs: `"bytes" | "to_bytes"` and
                // interpreter_helpers/method_dispatch.rs), and the LLVM lane
                // maps it too (codegen/llvm/functions.rs). Only this JIT table
                // lacked it, so `"ok".to_bytes()` raised
                // "Function 'str.to_bytes' not found" under `run` while working
                // on the interpreter. Text-only name (no array/dict `to_bytes`
                // method exists), so the alias cannot mis-route another
                // receiver. See doc/08_tracking/bug/text_to_bytes_method_missing_on_text_receiver_2026-09-06.md
                "bytes" | "to_bytes" => Some("rt_string_bytes"),
                "chars" => Some("rt_string_chars"),
                "lines" | "split_lines" => Some("rt_string_lines"),
                "replace" => Some("rt_string_replace"),
                // `rt_string_repeat` had no definition in EITHER runtime, so
                // `" ".repeat(n)` raised "Function 'str.repeat' not found",
                // substituted the SPECIAL_ERROR sentinel (which stringifies as
                // `error`), and still exited 0 -- corrupting every indentation
                // string built that way, including EasyFix replacement text.
                "repeat" => Some("rt_string_repeat"),
                // Character-class predicates. The interpreter gives `is_numeric`
                // and `is_digit` the same ASCII-digit body, and pairs
                // `is_alpha`/`is_alphabetic` and `is_alphanumeric`/`is_alnum`,
                // so seven spellings share four runtime entry points.
                "is_digit" | "is_numeric" => Some("rt_string_is_digit"),
                "is_alpha" | "is_alphabetic" => Some("rt_string_is_alpha"),
                "is_alphanumeric" | "is_alnum" => Some("rt_string_is_alnum"),
                "is_whitespace" => Some("rt_string_is_whitespace"),
                // Text methods that had no runtime definition in EITHER runtime
                // until now, so every one of them raised
                // "Function 'str.X' not found". Each mirrors its arm in
                // interpreter_method/string.rs; see the block comment on
                // `string_as_str` in runtime/src/value/collections.rs.
                //
                // None of these names is shared with an array/dict receiver
                // (checked against interpreter_method/collections.rs), so a
                // plain text mapping cannot mis-route a non-text receiver the
                // way `index_of` and `at` did.
                "char_count" => Some("rt_string_char_count"),
                "to_digit" => Some("rt_string_to_digit"),
                "byte_len" => Some("rt_string_len"),
                "capitalize" => Some("rt_string_capitalize"),
                "swapcase" => Some("rt_string_swapcase"),
                "title" | "titlecase" => Some("rt_string_title"),
                "chomp" => Some("rt_string_chomp"),
                "trim_start_matches" => Some("rt_string_trim_start_matches"),
                "trim_end_matches" => Some("rt_string_trim_end_matches"),
                "removeprefix" | "remove_prefix" => Some("rt_string_remove_prefix"),
                "removesuffix" | "remove_suffix" => Some("rt_string_remove_suffix"),
                // The optional character-set argument is padded with tagged nil
                // by `adapt_args_to_signature` when it is absent; the runtime
                // reads that as "squeeze everything".
                "squeeze" => Some("rt_string_squeeze"),
                "replace_first" => Some("rt_string_replace_first"),
                // `push_str` appends and returns a NEW string (text is
                // immutable here) -- exactly `rt_string_concat`, which already
                // exists. Note `push` stays on `rt_array_push`: it is
                // receiver-polymorphic and out of scope here.
                "push_str" => Some("rt_string_concat"),
                // Pad family. The optional pad-character argument is padded
                // with tagged nil when absent, which the runtime reads as
                // "use a space" -- unambiguous because that parameter is a TEXT
                // slot. Width is a CHARACTER count in both engines.
                "pad_left" | "pad_start" => Some("rt_string_pad_left"),
                "pad_right" | "pad_end" => Some("rt_string_pad_right"),
                "center" => Some("rt_string_center"),
                "zfill" => Some("rt_string_zfill"),
                "find_all" | "find_indices" => Some("rt_string_find_all"),
                // `substr` needs ARITY-AWARE dispatch, not a default argument:
                // its optional parameter is an INT, and the tagged-nil bit
                // pattern used to pad a missing argument IS the integer 3, so a
                // one-argument `substr(3)` and a two-argument `substr(x, 3)`
                // would be indistinguishable inside the callee. `args` here
                // includes the receiver.
                "substr" if args.len() >= 3 => Some("rt_string_substr"),
                "substr" => Some("rt_string_substr_from"),
                // Receiver-polymorphic names: `rev`/`reversed`, `take`/`taken`
                // and `drop`/`dropped`/`skip` are ALSO array methods
                // (interpreter_method/collections.rs), and this table is keyed
                // on the method name with no receiver type. The runtime
                // functions therefore dispatch on the receiver themselves, the
                // rt_at/rt_array_at precedent. `reverse` is deliberately NOT
                // rerouted -- it still points at rt_array_reverse below, which
                // is a separate known-wrong mapping (in-place, returns bool,
                // for every receiver) tracked in the bug doc; changing it here
                // would also change `arr.reverse()`'s return value.
                "rev" | "reversed" => Some("rt_reverse"),
                "take" | "taken" => Some("rt_take"),
                "drop" | "dropped" | "skip" => Some("rt_drop"),
                // TEXT-ONLY, and loud on any other receiver rather than
                // guessing. `sorted` would need a comparator over tag-boxed
                // values that the C runtime does not have, and the array
                // `partition` takes a PREDICATE and returns [passing, failing]
                // -- a different arity, argument type and result shape.
                "sorted" => Some("rt_string_sorted"),
                "partition" => Some("rt_string_partition"),
                "rpartition" => Some("rt_string_rpartition"),
                // The interpreter folds five spellings into one arm each
                // (interpreter_method/string.rs:76-77); only two of each were
                // wired here, so `up`/`uppercase`/`to_uppercase` and their
                // lowercase counterparts failed on the JIT alone.
                "to_upper" | "upper" | "up" | "uppercase" | "to_uppercase" => Some("rt_string_to_upper"),
                "to_lower" | "lower" | "down" | "lowercase" | "to_lowercase" => Some("rt_string_to_lower"),
                // FIXED 2026-08-17. This arm used to route only `parse_int`, and
                // onto `rt_string_to_int`, which returns a raw i64 -- so the JIT
                // STRIPPED the Option the interpreter returns
                // (`Value::some`/`Value::none`, interpreter_method/string.rs).
                // `"42".parse_int()` evaluated to the plain integer `42` and
                // `.is_some()` on it died with `Function 'i64.is_some' not
                // found`. `parse_i64` was left unrouted on purpose so the defect
                // would not spread to a second spelling before someone fixed the
                // first. Both now route to `rt_string_parse_int`, which returns a
                // TAGGED value (NIL on failure) the way the already-correct
                // `parse_float` family does, so all three spellings agree with
                // the interpreter. `to_int`/`to_i64` stay on the bare-i64 symbol:
                // they are specified to be total and yield 0 on failure.
                "to_int" | "to_i64" => Some("rt_string_to_int"),
                "to_int_any_opt" => Some("rt_any_to_int_opt"),
                "parse_int" | "parse_i32" | "parse_i64" => Some("rt_string_parse_int"),
                "to_float" | "to_f64" | "parse_float" | "parse_f64" | "parse_f64_safe" => Some("rt_string_to_float"),
                // `index_of` is receiver-polymorphic (array or text): routing it
                // to rt_string_find made every `[T].index_of(v)` return -1.
                "index_of" => Some("rt_index_of"),
                // Receiver-polymorphic, like `index_of` above. This match used
                // to hold TWO `"find"` arms — this one and `"find" =>
                // rt_array_find` further down — and Rust `match` is
                // first-match-wins, so the array arm was UNREACHABLE and every
                // `arr.find(pred)` answered the -1 receiver-mismatch sentinel
                // of the string-only helper, including when the match sat at
                // index 0. `rt_find` tests the receiver AND the argument:
                // array + callable closure gets the element, everything else
                // keeps `rt_string_find`'s exact raw-index answer. The return
                // SHAPE therefore differs by receiver, which is the contract
                // hir/lower/expr/mod.rs already encodes (`find` is typed I64
                // only inside its `if is_string` arm).
                "find" => Some("rt_find"),
                // `find_str` is text-only in the interpreter
                // (interpreter_method/string.rs `"find_str" | "find" |
                // "index_of"`), so it keeps the direct string route.
                "find_str" => Some("rt_string_find"),
                "rfind" | "last_index_of" => Some("rt_string_rfind"),
                "to_string" | "to_text" | "str" => Some("rt_to_string"),
                "slice" | "substring" => Some("rt_slice_text_bytes"),
                "get" => Some("rt_get"),
                "keys" => Some("rt_dict_keys"),
                "values" => Some("rt_dict_values"),
                "filter" => Some("rt_array_filter"),
                // `sort` used to route to `rt_array_sort` for EVERY receiver.
                // That helper sorts IN PLACE and returns a bool, so text got
                // the `false` receiver-mismatch answer, an array had its
                // receiver mutated, and on the native lane the symbol did not
                // exist in runtime_native.c at all. Identical in shape to the
                // `reverse` defect below. `rt_sort` copies, matching the
                // interpreter, and refuses any other receiver loudly. `sort`
                // is also removed from the codegen `in_place` sets — leaving it
                // there would discard the new collection and yield the
                // unmodified receiver.
                "sort" => Some("rt_sort"),
                // `reverse` used to route to `rt_array_reverse` for EVERY
                // receiver. That helper reverses IN PLACE and returns a bool,
                // so text got the `false` receiver-mismatch answer and an array
                // had its receiver mutated. The interpreter is the spec and
                // mutates nothing: `interpreter_method/collections.rs`
                // `"rev" | "reverse"` copies then reverses, and the string arm
                // builds a new text. `rt_reverse` does exactly that and refuses
                // any other receiver loudly.
                // `reverse` is the MUTATING spelling and does NOT share a
                // runtime helper with `rev`/`reversed` above. `interpreter_method/
                // mod.rs` lists `"reverse"` in `MUTATING_METHODS` and omits
                // `"rev"`/`"reversed"`, so the interpreter rebinds the receiver
                // for `reverse` only. Both spellings share ONE arm in
                // `interpreter_method/collections.rs`, which is why they look
                // identical there and are not. Routing `reverse` to the copying
                // `rt_reverse` left the receiver unmodified here while the
                // interpreter rebound it. Measured: `a.reverse()` leaves
                // `a == [3,2,1]`; `a.rev()` leaves `a == [1,2,3]`.
                "reverse" => Some("rt_reverse_mut"),
                "first" => Some("rt_array_first"),
                "last" => Some("rt_array_last"),
                // (The dead second `"find" => rt_array_find` arm that used to
                // sit here was unreachable behind the `"find"` arm above; the
                // live route is now the receiver-polymorphic `rt_find`.)
                "any" => Some("rt_array_any"),
                "all" => Some("rt_array_all"),
                // `rt_array_enumerate` has always existed in the runtime
                // (runtime/src/value/collections.rs) but had no dispatch arm, so
                // `arr.enumerate()` raised "Function 'Array.enumerate' not
                // found" and still exited 0. It returns an array of
                // (index, item) tuples, matching the interpreter.
                "ptr"
                    if args.len() == 1
                        && ctx.vreg_types.get(&args[0]).copied() == Some(crate::hir::TypeId::STRING) =>
                {
                    Some("rt_string_data")
                }
                "enumerate" => Some("rt_array_enumerate"),
                _ => None,
            };
            if let Some(rt_name) = runtime_func {
                if rt_name == "rt_len" && compile_inline_len(ctx, builder, dest, args, false)? {
                    return Ok(());
                }
                let func_id = if let Some(&fid) = ctx.runtime_funcs.get(rt_name) {
                    Some(fid)
                } else {
                    // On-demand declaration: MIR referenced "str.starts_with" etc.
                    // but referenced_names only had the dotted form, not the rt_ name.
                    let call_conv = ctx.module.isa().default_call_conv();
                    let mut sig = cranelift_codegen::ir::Signature::new(call_conv);
                    let param_count = args.len();
                    for _ in 0..param_count {
                        sig.params.push(cranelift_codegen::ir::AbiParam::new(types::I64));
                    }
                    sig.returns.push(cranelift_codegen::ir::AbiParam::new(types::I64));
                    ctx.module
                        .declare_function(rt_name, cranelift_module::Linkage::Import, &sig)
                        .ok()
                        .map(|fid| {
                            // Do not replace a local body with an on-demand
                            // runtime import before that body is compiled.
                            ctx.func_ids.or_insert(rt_name.to_string(), fid);
                            fid
                        })
                };
                if let Some(func_id) = func_id {
                    let runtime_ref = ctx.module.declare_func_in_func(func_id, builder.func);
                    let arg_vals: Vec<_> = args.iter().map(|a| get_vreg_or_default(ctx, builder, a)).collect();
                    let arg_vals = adapt_args_to_signature(builder, runtime_ref, arg_vals);
                    guard_array_index_before_call(ctx, builder, sffi_name, &arg_vals);
        let call = adapted_call(builder, runtime_ref, &arg_vals);
                    if let Some(d) = dest {
                        let results = builder.inst_results(call);
                        if !results.is_empty() {
                            let mut value = results[0];
                            if rt_name == "rt_array_write_span" || rt_name == "rt_array_fill_span" {
                                // The runtimes return the RAW i64 count (C twin,
                                // pure-Simple lowering and this seed's runtime all
                                // agree). This erased-receiver path hands results on
                                // as tagged values, so tag it here: the int tag is
                                // `(v << 3) | 0`, exactly `rt_value_int(v)`.
                                // doc/08_tracking/bug/native_write_span_return_count_decoded_as_tagged_2026-10-05.md
                                value = builder.ins().ishl_imm(value, 3);
                            }
                            ctx.vreg_values.insert(*d, value);
                        }
                    }
                    return Ok(());
                }
            }
        }

        // Cross-module function: declare as import, resolve at link time.
        // Resolution order: 1) per-module use_map (from `use` statements),
        // 2) global import_map (unique names), 3) raw name fallback.
        let mut resolved_name = ctx
            .use_map
            .get(func_name)
            .or_else(|| ctx.import_map.get(func_name))
            .map(|s| s.as_str());

        // If not found and func_name contains '.', try additional name variants.
        // Prefer qualified/type-specific spellings before the bare method name;
        // otherwise common factory names like `create` can incorrectly bind to an
        // unrelated imported symbol from another type/module.
        let mut type_prefixed_storage;
        let mut dunder_storage;
        if resolved_name.is_none() {
            if let Some(dot_pos) = func_name.rfind('.') {
                let type_name = &func_name[..dot_pos];
                let method = &func_name[dot_pos + 1..];

                // Try: Type__method (double underscore variant)
                dunder_storage = format!("{}__{}", type_name, method);
                resolved_name = ctx
                    .use_map
                    .get(&dunder_storage)
                    .or_else(|| ctx.import_map.get(&dunder_storage))
                    .map(|s| s.as_str());

                // Try: lowercase_type_method (Simple convention)
                if resolved_name.is_none() {
                    type_prefixed_storage = format!("{}_{}", type_name.to_lowercase(), method);
                    resolved_name = ctx
                        .use_map
                        .get(&type_prefixed_storage)
                        .or_else(|| ctx.import_map.get(&type_prefixed_storage))
                        .map(|s| s.as_str());
                }

                // Last resort: bare method name
                if resolved_name.is_none() {
                    resolved_name = ctx
                        .use_map
                        .get(method)
                        .or_else(|| ctx.import_map.get(method))
                        .map(|s| s.as_str());
                }
            }
        }

        // Try: TypeName__method → typename_method (factory/constructor convention)
        // e.g., TreeSitter__new → treesitter_new
        if resolved_name.is_none() {
            if let Some((type_part, method_part)) = func_name.split_once("__") {
                if type_part.chars().next().is_some_and(|c| c.is_uppercase()) {
                    type_prefixed_storage = format!("{}_{}", type_part.to_lowercase(), method_part);
                    resolved_name = ctx
                        .use_map
                        .get(&type_prefixed_storage)
                        .or_else(|| ctx.import_map.get(&type_prefixed_storage))
                        .map(|s| s.as_str());
                }
            }
        }

        let has_resolved_name = resolved_name.is_some();
        let resolved_name = resolved_name.unwrap_or(func_name);

        // Sanitize symbol name: replace dots with _dot_ for linker compatibility.
        // Mach-O does not support dots in symbols; keeping this unconditional
        // ensures definition-side and reference-side names always match.
        let resolved_name = if resolved_name.contains('.') {
            std::borrow::Cow::Owned(resolved_name.replace('.', "_dot_"))
        } else {
            std::borrow::Cow::Borrowed(resolved_name)
        };

        let arg_vals: Vec<_> = args.iter().map(|a| get_vreg_or_default(ctx, builder, a)).collect();
        let arg_vals = reinterpret_float_bit_args(ctx, builder, args, arg_vals);
        // Single source of truth for the callee arity: consult fn_arities ONCE,
        // keyed by the SAME sanitized resolved name used for func_ids lookup /
        // declare_function below. The receiver-strip decision and the
        // synthesized import signature must agree on this key; independent
        // lookups here can drift and silently truncate/pad call arguments.
        let callee_arity: Option<usize> = ctx.fn_arities.get(resolved_name.as_ref()).copied();
        if std::env::var("SIMPLE_STRICT_VREG").is_ok() {
            // Mis-key detector: if the arity registry answers differently under
            // the pre-resolution (ladder) spelling than under the resolved key,
            // arities were registered under a different key than the one symbol
            // resolution produced — the silent truncate/pad bug class.
            let ladder_key: std::borrow::Cow<'_, str> = if func_name.contains('.') {
                std::borrow::Cow::Owned(func_name.replace('.', "_dot_"))
            } else {
                std::borrow::Cow::Borrowed(func_name)
            };
            if ladder_key.as_ref() != resolved_name.as_ref() {
                if let Some(&ladder_arity) = ctx.fn_arities.get(ladder_key.as_ref()) {
                    if callee_arity != Some(ladder_arity) {
                        eprintln!(
                            "[strict-vreg] fn_arities key drift for call '{}': resolved key '{}' -> {:?}, ladder key '{}' -> {}",
                            func_name, resolved_name, callee_arity, ladder_key, ladder_arity
                        );
                        debug_assert!(
                            false,
                            "fn_arities key drift for call '{}' (resolved '{}' vs ladder '{}')",
                            func_name, resolved_name, ladder_key
                        );
                    }
                }
            }
        }
        // Strip spurious nil receiver from module-qualified free function calls.
        // HIR→MIR lowers `mod.func(args)` as [nil_receiver, args...]; when
        // fn_arities proves the callee expects fewer params, drop the leading nil.
        let arg_vals = if let Some(arity) = callee_arity {
            if arg_vals.len() > arity && arg_vals.len() == arity + 1 {
                arg_vals[1..].to_vec()
            } else {
                arg_vals
            }
        } else {
            arg_vals
        };
        if !has_resolved_name {
            if let Some((type_name, "new")) = func_name.rsplit_once('.') {
                if arg_vals.len() == 1 && type_name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    // Historically this call was silently ELIDED (dest = arg0), so
                    // the constructor body never executed — passing a raw scalar
                    // where the callee expects a struct (the SymbolId segfault
                    // family). If the callee symbol exists via any legitimate
                    // path, fall through and emit the real call; otherwise fail
                    // loudly instead of miscompiling.
                    let symbol_known = ctx.func_ids.contains_key(resolved_name.as_ref())
                        || callee_arity.is_some()
                        || matches!(
                            ctx.module.get_name(resolved_name.as_ref()),
                            Some(cranelift_module::FuncOrDataId::Func(_))
                        );
                    if !symbol_known {
                        return Err(format!(
                            "unresolved constructor call '{}' ({} arg): no function symbol '{}' \
                             in use/import maps, declared functions, or arity registry; \
                             refusing to silently elide the call. Constructor calls should \
                             lower to StructInit before codegen.",
                            func_name,
                            arg_vals.len(),
                            resolved_name
                        ));
                    }
                }
            }
        }
        let func_id: Result<cranelift_module::FuncId, cranelift_module::ModuleError> = if let Some(&existing) =
            ctx.func_ids.get(resolved_name.as_ref())
        {
            Ok(existing)
        } else {
            // A glob-imported PRIVATE fn reaches here as a bare name the maps
            // deliberately refuse to serve (glob bindings skip `_`-prefixed
            // names; ambiguous private names keep no first-wins fallback), and
            // every co-compiled definition is module-mangled, so the bare name
            // has no definition. Fabricating an Import under the raw name would
            // emit an unmangled extern that only fails at link time
            // (glob_imported_private_fn_lowers_to_unmangled_extern_2026-09-13).
            // The globals lane already fails closed the same way
            // (common_backend.rs `declare_globals`: "ambiguous private global
            // must be imported explicitly"); calls take the identical guard.
            if !has_resolved_name && func_name.starts_with('_') && ctx.ambiguous_names.contains(func_name) {
                return Err(format!(
                    "ambiguous private call `{func_name}` must be imported explicitly: a glob \
                     import never binds `_`-private functions, the bare name has no definition, \
                     and lowering it would emit an unmangled extern that fails at link time. \
                     Import the intended definition selectively (`use <module>.{{name}}`) or \
                     rename the duplicate definitions. [compiler_cross_module_private_symbol_collision]"
                ));
            }
            if is_cross_module_data_export(ctx, func_name, resolved_name.as_ref()) {
                return Err(format!(
                    "cross-module call '{}' resolved to data/type export '{}'; expected a function. \
                     Constructor calls should lower to StructInit before codegen.",
                    func_name, resolved_name
                ));
            }
            let call_conv = ctx.module.isa().default_call_conv();
            let mut sig = cranelift_codegen::ir::Signature::new(call_conv);
            // Same single-source-of-truth arity as the receiver-strip above:
            // never re-key this lookup independently of `callee_arity`.
            let param_count = callee_arity.unwrap_or(arg_vals.len());
            for _ in 0..param_count {
                sig.params.push(cranelift_codegen::ir::AbiParam::new(types::I64));
            }
            sig.returns.push(cranelift_codegen::ir::AbiParam::new(types::I64));
            match ctx
                .module
                .declare_function(&resolved_name, cranelift_module::Linkage::Import, &sig)
            {
                Ok(id) => {
                    ctx.func_ids.insert(resolved_name.to_string(), id);
                    Ok(id)
                }
                Err(_) => {
                    // Fallback: name may already be declared (e.g., imported impl method
                    // declared as Export via declare_functions). Use get_name to find it.
                    match ctx.module.get_name(&resolved_name) {
                        Some(cranelift_module::FuncOrDataId::Func(id)) => {
                            ctx.func_ids.insert(resolved_name.to_string(), id);
                            Ok(id)
                        }
                        Some(cranelift_module::FuncOrDataId::Data(_)) => {
                            return Err(format!(
                                "cross-module call '{}' resolved to data/type export '{}'; expected a function. \
                                 Constructor calls should lower to StructInit before codegen.",
                                func_name, resolved_name
                            ));
                        }
                        _ => {
                            if is_cross_module_data_export(ctx, func_name, resolved_name.as_ref()) {
                                return Err(format!(
                                    "cross-module call '{}' resolved to data/type export '{}'; expected a function. \
                                     Constructor calls should lower to StructInit before codegen.",
                                    func_name, resolved_name
                                ));
                            }
                            // Truly unresolved — return NIL
                            eprintln!("[CODEGEN-WARN] Failed to declare cross-module function '{}' (resolved: '{}'): IncompatibleDeclaration", func_name, resolved_name);
                            if let Some(d) = dest {
                                let nil = builder.ins().iconst(types::I64, 3);
                                ctx.vreg_values.insert(*d, nil);
                            }
                            return Ok(());
                        }
                    }
                }
            }
        };

        match func_id {
            Ok(func_id) => {
                let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
                let adapted = adapt_args_to_signature(builder, func_ref, arg_vals);
                let call = adapted_call(builder, func_ref, &adapted);
                if let Some(d) = dest {
                    let results = builder.inst_results(call);
                    if !results.is_empty() {
                        ctx.vreg_values.insert(*d, results[0]);
                    }
                }
            }
            Err(e) => {
                eprintln!(
                    "[CODEGEN-WARN] Failed to declare cross-module function '{}' (resolved: '{}'): {}",
                    func_name, resolved_name, e
                );
                if let Some(d) = dest {
                    let nil = builder.ins().iconst(types::I64, 3);
                    ctx.vreg_values.insert(*d, nil);
                }
            }
        }
    }

    Ok(())
}
