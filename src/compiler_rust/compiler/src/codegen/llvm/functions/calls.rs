use super::{LlvmBackend, VRegMap};
use crate::error::{codes, CompileError, ErrorContext};

#[cfg(feature = "llvm")]
use inkwell::builder::Builder;
#[cfg(feature = "llvm")]
use inkwell::module::Module;
#[cfg(feature = "llvm")]
use inkwell::types::{BasicType, BasicTypeEnum};
#[cfg(feature = "llvm")]
use inkwell::values::BasicValue;
#[cfg(feature = "llvm")]
use inkwell::IntPredicate;

/// Map Simple builtin names to runtime SFFI function names.
/// Mirrors the Cranelift backend's name mapping in codegen/instr/calls.rs.
fn map_sffi_name(func_name: &str) -> &str {
    // Strip module prefix to find the base function name
    let base = func_name.rsplit_once("__").map(|(_, tail)| tail).unwrap_or(func_name);
    match base {
        "sys_get_args" => "rt_get_args",
        "sys_exit" => "rt_exit",
        "rt_file_read_text" => "rt_file_read_text_rv",
        "rt_file_write_bytes" => "rt_file_write_bytes_array",
        "rt_file_delete" => "rt_file_remove",
        "rt_dict_insert" => "rt_dict_set",
        "rt_println" => "rt_println_value",
        "rt_print" => "rt_print_value",
        "rt_string_contains" => "rt_contains",
        _ => base,
    }
}

/// Does the owner part of an `Owner.leaf` symbol denote the primitive receiver
/// type `recv`?
///
/// Owners are emitted either bare (`text.bytes`) or module-mangled
/// (`lib__common__target__PointerSize.bytes`), so only the LAST path component
/// is compared. `string`/`text` are two spellings of one type.
///
/// Generalises the STRING-receiver guard: an `f64` receiver must not bind
/// `Vec4f.to_f32` just because it is the only `.to_f32` in the module.
pub(crate) fn suffix_owner_matches(owner_head: &str, recv: &str) -> bool {
    let last = owner_head
        .rsplit("__")
        .next()
        .unwrap_or(owner_head)
        .rsplit('.')
        .next()
        .unwrap_or(owner_head);
    match recv {
        "string" => last == "string" || last == "text" || last == "str",
        _ => last == recv,
    }
}

/// Is there any `Owner.<leaf>` method symbol in the module for this leaf name?
/// Distinguishes a genuine free function from a bare method leaf whose owner
/// was erased by an earlier lowering stage.
#[cfg(feature = "llvm")]
fn module_has_method_leaf(module: &Module<'static>, leaf: &str) -> bool {
    let suffix = format!(".{}", leaf);
    let mut func_opt = module.get_first_function();
    while let Some(f) = func_opt {
        if f.get_name().to_string_lossy().ends_with(&suffix) {
            return true;
        }
        func_opt = f.get_next_function();
    }
    false
}


/// Does the module define or declare a USER `byte_len` (free function or a
/// non-text-owner method)? Text-owner spellings (`str.byte_len`, ...) are the
/// builtin itself and do not count. A bare `byte_len` may only be rebound to
/// `rt_string_len` when this is false, mirroring the #7873 owner gate:
/// `src/os/kernel/loader/byte_utils.spl` defines `fn byte_len(data: [u8])`.
#[cfg(feature = "llvm")]
pub(crate) fn module_has_user_byte_len(module: &Module<'static>) -> bool {
    let mut func_opt = module.get_first_function();
    while let Some(f) = func_opt {
        let name = f.get_name().to_string_lossy().into_owned();
        let leaf_hit = name == "byte_len" || name.ends_with(".byte_len") || name.ends_with("_dot_byte_len");
        if leaf_hit && super::super::resolved_text_runtime_method(&name) != Some("rt_string_len") {
            return true;
        }
        func_opt = f.get_next_function();
    }
    false
}

/// A bare `byte_len` redirect needs a text-or-erased receiver; anything else
/// falls through to normal resolution instead of failing the build.
/// Legacy MIR can carry an unresolved type here. Recognize that existing
/// boundary input through `is_known`; this does not create an inference fallback.
pub(crate) fn byte_len_receiver_is_text_or_erased(ty: Option<crate::hir::TypeId>) -> bool {
    ty.map_or(true, |t| {
        t == crate::hir::TypeId::STRING || t == crate::hir::TypeId::ANY || !t.is_known()
    })
}

fn qualified_runtime_arity(method: &str, rt_name: &str) -> Option<usize> {
    match rt_name {
        "rt_len"
        | "rt_to_string"
        | "rt_string_to_int"
        | "rt_string_parse_int"
        | "rt_string_to_float"
        | "rt_string_to_upper"
        | "rt_string_to_lower"
        | "rt_string_trim"
        | "rt_string_bytes"
        | "rt_string_chars"
        | "rt_string_lines"
        | "rt_string_is_digit"
        | "rt_string_is_alpha"
        | "rt_string_is_alnum"
        | "rt_string_is_whitespace"
        | "rt_array_pop"
        | "rt_array_sort"
        | "rt_array_reverse"
        | "rt_array_clear"
        | "rt_clear"
        | "rt_dict_keys"
        | "rt_dict_values"
        | "rt_is_none"
        | "rt_is_none_variant"
        | "rt_is_some"
        | "rt_is_present"
        | "rt_enum_payload"
        | "rt_enum_payload_tagged"
        | "rt_unwrap_or_trap_tagged" => Some(1),
        "rt_string_starts_with"
        | "rt_string_ends_with"
        | "rt_contains"
        | "rt_string_split"
        | "rt_string_concat"
        | "rt_string_rfind"
        | "rt_string_partition"
        | "rt_string_rpartition"
        | "rt_array_push"
        | "rt_array_reserve"
        | "rt_index_get"
        | "rt_get"
        | "rt_at"
        | "rt_index_set"
        | "rt_enum_check_discriminant"
        | "rt_struct_check_type"
        | "rt_unwrap_or_value"
        | "rt_unwrap_or_else"
        | "lib__common__string_core__str_repeat" => Some(2),
        "rt_enum_check_variant" | "rt_try_is_absent" => Some(3),
        _ if matches!(method, "slice" | "substring") => Some(2),
        _ => None,
    }
}

/// Returns which Simple-level argument indices are text parameters for a given
/// runtime SFFI function. Text arguments are RuntimeValue strings that must be
/// expanded to (ptr, len) pairs when calling the C-ABI SFFI function.
/// Mirrors the Cranelift backend's text_arg_indices in codegen/instr/calls.rs.
fn text_arg_indices(func_name: &str) -> Option<&'static [usize]> {
    match func_name {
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
        // Host dynamic-library loader: path / symbol name are (ptr, len).
        // Mirrors codegen/instr/calls.rs; see doc/08_tracking/bug/
        // seed_jit_host_dynlib_open_text_arg_not_split_2026-11-06.md
        "rt_host_dynlib_open" => Some(&[0]),
        "rt_host_dynlib_symbol" => Some(&[1]),

        "rt_linux_group_available_capacity_v1" => Some(&[0]),
        "rt_linux_group_parent_acquire_v1" => Some(&[0, 1]),
        "rt_linux_group_parent_acquire_at_v2" => Some(&[0, 1, 2]),
        "rt_linux_group_launch_broker_v1" => Some(&[0, 1]),
        "rt_linux_group_start_v1" => Some(&[0, 1, 4, 5, 6, 9, 10]),
        // Print/IO (text → ptr, len)
        "rt_print_str" | "rt_println_str" | "rt_eprint_str" | "rt_eprintln_str" => Some(&[0]),

        // Environment variables
        "rt_env_get" | "rt_env_get_i64" | "rt_get_env" | "rt_env_exists" | "rt_env_remove" => Some(&[0]),
        "rt_env_set" | "rt_set_env" => Some(&[0, 1]),
        "rt_lexer_source_set" => Some(&[0]),

        // Package SFFI — parity with the Cranelift table. See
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
        // rt_file_lock is (path_ptr, path_len, timeout_secs) —
        // file_ops.rs:679. Missing from this table meant the `text` path
        // argument was never split into (ptr, len) before the call, so the
        // second Simple-level argument (timeout_secs) landed in the ABI slot
        // the callee reads as path_len, and the callee's third slot
        // (timeout_secs) was left with whatever was in that register —
        // corrupting the pointer/length pair fed to UTF-8 validation deeper
        // in the call chain. See
        // doc/08_tracking/bug/windows_stage2_parse_shard_file_lock_arg_corruption_2026-08-31.md.
        | "rt_file_lock" | "rt_file_lock_owned_acquire_v2" => Some(&[0]),
        // File I/O (two text params: path + content, or src + dest)
        "rt_file_copy"
        | "rt_file_rename"
        | "rt_file_move"
        | "rt_file_wrap_smf_dynlib"
        | "rt_file_extract_smf_dynlib"
        | "rt_file_read_under_root_bytes"
        | "rt_file_create_excl" => Some(&[0, 1]),
        "rt_hosted_safe_artifact_root_open_v1" => Some(&[0]),
        "rt_hosted_safe_artifact_read_v1" | "rt_hosted_safe_artifact_publish_v1" => Some(&[1]),
        "rt_file_write_bytes" => Some(&[0]),
        "rt_hosted_safe_artifact_bundle_begin_v1" => Some(&[1, 2, 3, 4]),
        "rt_hosted_safe_artifact_bundle3_begin_v1" => Some(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
        // rt_file_open is (path_ptr, path_len, mode: i32) — descriptor.rs:19.
        "rt_file_open" => Some(&[0]),
        // rt_process_run_with_limits: cmd is (ptr, len) — env_process.rs:1269.
        "rt_process_run_with_limits" | "rt_process_run_bounded_bytes" => Some(&[0]),

        // Directory operations
        "rt_dir_list" | "rt_dir_remove" | "rt_dir_remove_all" | "rt_dir_walk" | "rt_set_current_dir"
        | "rt_dir_exists"
        | "rt_dir_is_real_no_follow" => Some(&[0]),
        "rt_dir_glob" => Some(&[0, 1]),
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

        // Native build (takes args RuntimeValue, not text)
        // rt_native_build does NOT have text args — its single arg is a RuntimeValue array
        _ => None,
    }
}

impl LlvmBackend {
    // ============================================================================
    // Call Instructions
    // ============================================================================

    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn compile_inline_len(
        &self,
        dest: Option<crate::mir::VReg>,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
        trusted_array: bool,
    ) -> Result<bool, CompileError> {
        if args.len() != 1 {
            return Ok(false);
        }
        let Some(dest) = dest else {
            return Ok(false);
        };

        let current_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM builder has no insert block for rt_len".to_string()))?;
        let function = current_block
            .get_parent()
            .ok_or_else(|| CompileError::semantic("LLVM insert block has no parent function".to_string()))?;

        let i64_type = self.runtime_int_type();
        let i8_type = self.context_ref().i8_type();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let invalid = i64_type.const_int((-1i64) as u64, true);

        let value = self
            .coerce_value_to_type(self.get_vreg(&args[0], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        if trusted_array {
            let fam_arrays = self.target.uses_fam_array_abi();
            let ptr_bits = builder
                .build_and(value, i64_type.const_int(!7u64, false), "array_len_ptr_bits")
                .map_err(|e| crate::error::factory::llvm_build_failed("array len ptr bits", &e))?;
            let is_null = builder
                .build_int_compare(IntPredicate::EQ, ptr_bits, i64_type.const_zero(), "array_len_is_null")
                .map_err(|e| crate::error::factory::llvm_build_failed("array len null check", &e))?;
            let len_block = self.context_ref().append_basic_block(function, "array_len_load");
            let done_block = self.context_ref().append_basic_block(function, "array_len_done");
            builder
                .build_conditional_branch(is_null, done_block, len_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("array len null branch", &e))?;

            builder.position_at_end(len_block);
            let object_ptr = builder
                .build_int_to_ptr(ptr_bits, ptr_type, "array_len_object_ptr")
                .map_err(|e| crate::error::factory::llvm_build_failed("array len int_to_ptr", &e))?;
            let len_ptr = unsafe {
                builder
                    .build_gep(i8_type, object_ptr, &[i64_type.const_int(8, false)], "array_len_ptr")
                    .map_err(|e| crate::error::factory::llvm_build_failed("array len gep", &e))?
            };
            // FAM baremetal arrays store u32 len at offset 8; an i64 load there
            // returns len|cap<<32 (see Target::uses_fam_array_abi).
            let len = if fam_arrays {
                let i32_type = self.context_ref().i32_type();
                let len32 = builder
                    .build_load(i32_type, len_ptr, "array_len_value32")
                    .map_err(|e| crate::error::factory::llvm_build_failed("array len load32", &e))?
                    .into_int_value();
                builder
                    .build_int_z_extend(len32, i64_type, "array_len_value_zext")
                    .map_err(|e| crate::error::factory::llvm_build_failed("array len zext", &e))?
            } else {
                builder
                    .build_load(i64_type, len_ptr, "array_len_value")
                    .map_err(|e| crate::error::factory::llvm_build_failed("array len load", &e))?
                    .into_int_value()
            };
            builder
                .build_unconditional_branch(done_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("array len done branch", &e))?;
            let loaded_block = builder
                .get_insert_block()
                .ok_or_else(|| CompileError::semantic("LLVM array len load block missing".to_string()))?;

            builder.position_at_end(done_block);
            let phi = builder
                .build_phi(i64_type, "array_len_inline")
                .map_err(|e| crate::error::factory::llvm_build_failed("array len phi", &e))?;
            let zero = i64_type.const_zero();
            phi.add_incoming(&[(&zero, current_block), (&len, loaded_block)]);
            vreg_map.insert(dest, phi.as_basic_value());
            return Ok(true);
        }
        let tag = builder
            .build_and(value, i64_type.const_int(7, false), "len_tag")
            .map_err(|e| crate::error::factory::llvm_build_failed("len tag", &e))?;
        let is_heap = builder
            .build_int_compare(IntPredicate::EQ, tag, i64_type.const_int(1, false), "len_is_heap")
            .map_err(|e| crate::error::factory::llvm_build_failed("len heap check", &e))?;

        let type_block = self.context_ref().append_basic_block(function, "len_type");
        let len_block = self.context_ref().append_basic_block(function, "len_load");
        let done_block = self.context_ref().append_basic_block(function, "len_done");
        builder
            .build_conditional_branch(is_heap, type_block, done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("len heap branch", &e))?;

        builder.position_at_end(type_block);
        let ptr_bits = builder
            .build_and(value, i64_type.const_int(!7u64, false), "len_ptr_bits")
            .map_err(|e| crate::error::factory::llvm_build_failed("len ptr bits", &e))?;
        let object_ptr = builder
            .build_int_to_ptr(ptr_bits, ptr_type, "len_object_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("len int_to_ptr", &e))?;
        // RtCoreString.kind is uint32_t = 0x53545231 ("STR1" magic), not a single byte.
        // Load 4 bytes as i32 and compare to the string magic to detect strings.
        // RtCoreArray.kind is uint8_t = 0x02, so load i8 for non-string heap objects.
        let i32_type = self.context_ref().i32_type();
        let kind_u32 = builder
            .build_load(i32_type, object_ptr, "len_kind_u32")
            .map_err(|e| crate::error::factory::llvm_build_failed("len kind u32 load", &e))?
            .into_int_value();
        // RT_VALUE_HEAP_STRING = 0x53545231U
        let is_string = builder
            .build_int_compare(
                IntPredicate::EQ,
                kind_u32,
                i32_type.const_int(0x53545231u64, false),
                "len_is_string",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("len string check", &e))?;
        // For array/enum, use the first byte (uint8_t kind field).
        let object_type = builder
            .build_load(i8_type, object_ptr, "len_object_type")
            .map_err(|e| crate::error::factory::llvm_build_failed("len object type load", &e))?
            .into_int_value();
        // RT_VALUE_HEAP_ARRAY = 0x02
        let is_array = builder
            .build_int_compare(
                IntPredicate::EQ,
                object_type,
                i8_type.const_int(2, false),
                "len_is_array",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("len array check", &e))?;
        // The freestanding/kernel runtime (riscv64-unknown-none, etc.) tags strings
        // with a single-byte object_type == RT_HEAP_STRING (0x01) instead of the
        // hosted 4-byte "STR1" magic (0x53545231). No hosted heap kind uses byte0 == 1
        // (STRING=0x31, ARRAY=0x02, ENUM=0x04, DICT=0x03), so this extra check is safe
        // on both tiers and lets text.len() reach the len load instead of returning -1.
        let is_string_byte = builder
            .build_int_compare(
                IntPredicate::EQ,
                object_type,
                i8_type.const_int(1, false),
                "len_is_string_byte",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("len string byte check", &e))?;
        let is_string_any = builder
            .build_or(is_string, is_string_byte, "len_is_string_any")
            .map_err(|e| crate::error::factory::llvm_build_failed("len string or", &e))?;
        let string_or_array = builder
            .build_or(is_string_any, is_array, "len_string_or_array")
            .map_err(|e| crate::error::factory::llvm_build_failed("len collection or", &e))?;
        // Only string and array have known kind constants; dict/tuple lack rt_len inline support.
        let is_collection = string_or_array;
        // FAM baremetal arrays store u32 len at offset 8 while RuntimeString
        // keeps u64 len — split the offset-8 load by width there. Non-FAM
        // targets keep the historical shared i64 load.
        let fam_arrays = self.target.uses_fam_array_abi();
        let kind_block = if fam_arrays {
            self.context_ref().append_basic_block(function, "len_kind")
        } else {
            len_block
        };
        let collection_block = self.context_ref().append_basic_block(function, "len_collection");
        builder
            .build_conditional_branch(is_collection, collection_block, done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("len type branch", &e))?;
        let type_loaded_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM len type block missing".to_string()))?;

        // Text: a user-facing `.len()` counts CODE POINTS (ADR-005 item 5), so
        // the string arm calls rt_string_char_count (ASCII fast path inside)
        // instead of loading the offset-8 BYTE length; arrays keep the inline
        // element-count load. Bug:
        // text_len_bytes_vs_codepoint_index_bound_disagree_2026_11_03.
        let string_cp_block = self.context_ref().append_basic_block(function, "len_string_cp");
        builder.position_at_end(collection_block);
        builder
            .build_conditional_branch(is_string_any, string_cp_block, kind_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("len string branch", &e))?;
        builder.position_at_end(string_cp_block);
        let string_cp_fn = {
            let module_ref = self.module.borrow();
            let module = module_ref.as_ref().unwrap();
            module.get_function("rt_string_char_count").unwrap_or_else(|| {
                let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                module.add_function("rt_string_char_count", fn_type, None)
            })
        };
        let string_cp_call = builder
            .build_call(string_cp_fn, &[value.into()], "len_string_cp_call")
            .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_char_count", &e))?;
        let string_cp_len = string_cp_call
            .try_as_basic_value()
            .basic()
            .unwrap_or_else(|| invalid.into())
            .into_int_value();
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("len string cp done branch", &e))?;
        let string_cp_loaded_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM len string cp block missing".to_string()))?;

        // FAM dispatch: arrays take the u32 load, strings the u64 load.
        let array_len_block = if fam_arrays {
            let array_len_block = self.context_ref().append_basic_block(function, "len_array_load");
            builder.position_at_end(kind_block);
            builder
                .build_conditional_branch(is_array, array_len_block, len_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("len kind branch", &e))?;
            array_len_block
        } else {
            len_block
        };

        // String arm: u64 length at offset 8 (also the shared arm on non-FAM).
        builder.position_at_end(len_block);
        let len_ptr = unsafe {
            builder
                .build_gep(i8_type, object_ptr, &[i64_type.const_int(8, false)], "len_ptr")
                .map_err(|e| crate::error::factory::llvm_build_failed("len gep", &e))?
        };
        let len = builder
            .build_load(i64_type, len_ptr, "len_value")
            .map_err(|e| crate::error::factory::llvm_build_failed("len load", &e))?
            .into_int_value();
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("len done branch", &e))?;
        let len_loaded_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM len load block missing".to_string()))?;

        // FAM array arm: u32 length at offset 8, zero-extended.
        if fam_arrays {
            builder.position_at_end(array_len_block);
            let i32_type = self.context_ref().i32_type();
            let len_ptr = unsafe {
                builder
                    .build_gep(i8_type, object_ptr, &[i64_type.const_int(8, false)], "len_array_ptr")
                    .map_err(|e| crate::error::factory::llvm_build_failed("len array gep", &e))?
            };
            let len32 = builder
                .build_load(i32_type, len_ptr, "len_array_value32")
                .map_err(|e| crate::error::factory::llvm_build_failed("len array load32", &e))?
                .into_int_value();
            let array_len = builder
                .build_int_z_extend(len32, i64_type, "len_array_value_zext")
                .map_err(|e| crate::error::factory::llvm_build_failed("len array zext", &e))?;
            builder
                .build_unconditional_branch(done_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("len array done branch", &e))?;
            let array_len_loaded_block = builder
                .get_insert_block()
                .ok_or_else(|| CompileError::semantic("LLVM len array block missing".to_string()))?;

            builder.position_at_end(done_block);
            let phi = builder
                .build_phi(i64_type, "rt_len_inline")
                .map_err(|e| crate::error::factory::llvm_build_failed("len phi", &e))?;
            phi.add_incoming(&[
                (&invalid, current_block),
                (&invalid, type_loaded_block),
                (&string_cp_len, string_cp_loaded_block),
                (&len, len_loaded_block),
                (&array_len, array_len_loaded_block),
            ]);
            vreg_map.insert(dest, phi.as_basic_value());
            return Ok(true);
        }

        builder.position_at_end(done_block);
        let phi = builder
            .build_phi(i64_type, "rt_len_inline")
            .map_err(|e| crate::error::factory::llvm_build_failed("len phi", &e))?;
        phi.add_incoming(&[
            (&invalid, current_block),
            (&invalid, type_loaded_block),
            (&string_cp_len, string_cp_loaded_block),
            (&len, len_loaded_block),
        ]);
        vreg_map.insert(dest, phi.as_basic_value());
        Ok(true)
    }

    /// Expand text RuntimeValue arguments to (ptr, len) pairs for SFFI calls.
    /// Calls rt_string_data and rt_string_len at runtime on each text argument.
    #[cfg(feature = "llvm")]
    fn expand_text_args_llvm(
        &self,
        arg_vals: &[inkwell::values::BasicMetadataValueEnum<'static>],
        text_indices: &[usize],
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<Vec<inkwell::values::BasicMetadataValueEnum<'static>>, CompileError> {
        let i64_type = self.runtime_int_type();

        // Declare rt_string_data and rt_string_len if not already declared
        let string_data_fn = self.declare_rt_string_data(module);
        let string_len_fn = module.get_function("rt_string_len").unwrap_or_else(|| {
            let fn_type = i64_type.fn_type(&[i64_type.into()], false);
            module.add_function("rt_string_len", fn_type, None)
        });

        let mut expanded = Vec::with_capacity(arg_vals.len() + text_indices.len());
        for (i, val) in arg_vals.iter().enumerate() {
            if text_indices.contains(&i) {
                // Expand text RuntimeValue to (ptr, len) pair
                let ptr_call = builder
                    .build_call(string_data_fn, &[*val], "str_data")
                    .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_data", &e))?;
                let ptr = ptr_call
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_type.const_int(0, false).into());

                let len_call = builder
                    .build_call(string_len_fn, &[*val], "str_len")
                    .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_len", &e))?;
                let len = len_call
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| i64_type.const_int(0, false).into());

                expanded.push(ptr.into());
                expanded.push(len.into());
            } else {
                expanded.push(*val);
            }
        }
        Ok(expanded)
    }

    #[cfg(feature = "llvm")]
    fn compile_inline_bytes_u8_at(
        &self,
        dest: Option<crate::mir::VReg>,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        vreg_types: &super::VRegTypes,
        builder: &Builder<'static>,
        trusted_array: bool,
    ) -> Result<bool, CompileError> {
        if args.len() != 2 {
            return Ok(false);
        }
        let Some(dest) = dest else {
            return Ok(false);
        };

        let current_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM builder has no insert block for rt_bytes_u8_at".to_string()))?;
        let function = current_block
            .get_parent()
            .ok_or_else(|| CompileError::semantic("LLVM insert block has no parent function".to_string()))?;

        let i64_type = self.runtime_int_type();
        let i8_type = self.context_ref().i8_type();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());

        let array = self
            .coerce_value_to_type(self.get_vreg(&args[0], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let index = self
            .coerce_value_to_type(self.get_vreg(&args[1], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();

        let tag_mask = i64_type.const_int(7, false);
        let bounds_block = self.context_ref().append_basic_block(function, "bytes_bounds");
        let load_block = self.context_ref().append_basic_block(function, "bytes_load");
        let done_block = self.context_ref().append_basic_block(function, "bytes_done");
        let ptr_bits = builder
            .build_and(array, i64_type.const_int(!7u64, false), "bytes_ptr_bits")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes ptr bits", &e))?;
        let array_ptr = builder
            .build_int_to_ptr(ptr_bits, ptr_type, "bytes_array_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes int_to_ptr", &e))?;
        let type_block = if trusted_array {
            builder
                .build_unconditional_branch(bounds_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes bounds branch", &e))?;
            None
        } else {
            let heap_tag = i64_type.const_int(1, false);
            let tag = builder
                .build_and(array, tag_mask, "bytes_tag")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes tag", &e))?;
            let is_heap = builder
                .build_int_compare(IntPredicate::EQ, tag, heap_tag, "bytes_is_heap")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes heap check", &e))?;
            let type_block = self.context_ref().append_basic_block(function, "bytes_type");
            builder
                .build_conditional_branch(is_heap, type_block, done_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes heap branch", &e))?;

            builder.position_at_end(type_block);
            let object_type = builder
                .build_load(i8_type, array_ptr, "bytes_object_type")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes object type load", &e))?
                .into_int_value();
            let is_array = builder
                .build_int_compare(
                    IntPredicate::EQ,
                    object_type,
                    i8_type.const_int(2, false),
                    "bytes_is_array",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes array check", &e))?;
            builder
                .build_conditional_branch(is_array, bounds_block, done_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes type branch", &e))?;
            Some(type_block)
        };

        builder.position_at_end(bounds_block);
        let len_ptr = unsafe {
            builder
                .build_gep(i8_type, array_ptr, &[i64_type.const_int(8, false)], "bytes_len_ptr")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes len gep", &e))?
        };
        let len = builder
            .build_load(i64_type, len_ptr, "bytes_len")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes len load", &e))?
            .into_int_value();
        let zero = i64_type.const_zero();
        let index_is_unsigned = super::vreg_is_signed(vreg_types, args[1]) == Some(false);
        let (normalized_index, in_bounds) = if index_is_unsigned {
            let lt_len = builder
                .build_int_compare(IntPredicate::ULT, index, len, "bytes_ult_len")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes ult len", &e))?;
            (index, lt_len)
        } else {
            let index_is_negative = builder
                .build_int_compare(IntPredicate::SLT, index, zero, "bytes_index_negative")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes index compare", &e))?;
            let negative_index = builder
                .build_int_add(len, index, "bytes_negative_index")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes negative index", &e))?;
            let normalized_index = builder
                .build_select(index_is_negative, negative_index, index, "bytes_index")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes index select", &e))?
                .into_int_value();
            let ge_zero = builder
                .build_int_compare(IntPredicate::SGE, normalized_index, zero, "bytes_ge_zero")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes ge zero", &e))?;
            let lt_len = builder
                .build_int_compare(IntPredicate::SLT, normalized_index, len, "bytes_lt_len")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes lt len", &e))?;
            let in_bounds = builder
                .build_and(ge_zero, lt_len, "bytes_in_bounds")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes bounds and", &e))?;
            (normalized_index, in_bounds)
        };
        builder
            .build_conditional_branch(in_bounds, load_block, done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes bounds branch", &e))?;

        builder.position_at_end(load_block);
        let data_field_ptr = unsafe {
            builder
                .build_gep(i8_type, array_ptr, &[i64_type.const_int(24, false)], "bytes_data_field")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes data gep", &e))?
        };
        let data_ptr = builder
            .build_load(ptr_type, data_field_ptr, "bytes_data")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes data load", &e))?
            .into_pointer_value();
        let packed_block = self.context_ref().append_basic_block(function, "bytes_packed_load");
        let slot_block = self.context_ref().append_basic_block(function, "bytes_slot_load");
        let gc_flags_ptr = unsafe {
            builder
                .build_gep(
                    i8_type,
                    array_ptr,
                    &[i64_type.const_int(1, false)],
                    "bytes_gc_flags_ptr",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes gc flags gep", &e))?
        };
        let gc_flags = builder
            .build_load(i8_type, gc_flags_ptr, "bytes_gc_flags")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes gc flags load", &e))?
            .into_int_value();
        let byte_packed = builder
            .build_and(gc_flags, i8_type.const_int(8, false), "bytes_packed_flag")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes packed flag", &e))?;
        let is_byte_packed = builder
            .build_int_compare(IntPredicate::NE, byte_packed, i8_type.const_zero(), "bytes_is_packed")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes packed check", &e))?;
        builder
            .build_conditional_branch(is_byte_packed, packed_block, slot_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes packed branch", &e))?;

        builder.position_at_end(packed_block);
        let packed_ptr = unsafe {
            builder
                .build_gep(i8_type, data_ptr, &[normalized_index], "bytes_packed_elem")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes packed gep", &e))?
        };
        let packed_byte = builder
            .build_load(i8_type, packed_ptr, "bytes_packed_byte")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes packed load", &e))?
            .into_int_value();
        let packed_value = builder
            .build_int_z_extend(packed_byte, i64_type, "bytes_packed_value")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes packed zext", &e))?;
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes packed done branch", &e))?;
        let packed_loaded_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM bytes packed load block missing".to_string()))?;

        builder.position_at_end(slot_block);
        let elem_ptr = unsafe {
            builder
                .build_gep(i64_type, data_ptr, &[normalized_index], "bytes_elem")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes elem gep", &e))?
        };
        let raw = builder
            .build_load(i64_type, elem_ptr, "bytes_raw")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes raw load", &e))?
            .into_int_value();
        let raw_tag = builder
            .build_and(raw, tag_mask, "bytes_raw_tag")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes raw tag", &e))?;
        let raw_is_int = builder
            .build_int_compare(IntPredicate::EQ, raw_tag, zero, "bytes_raw_is_int")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes raw int check", &e))?;
        let int_payload = builder
            .build_right_shift(raw, i64_type.const_int(3, false), true, "bytes_int_payload")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes int payload", &e))?;
        let int_byte = builder
            .build_and(int_payload, i64_type.const_int(0xff, false), "bytes_int_byte")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes int mask", &e))?;
        let raw_byte = builder
            .build_and(raw, i64_type.const_int(0xff, false), "bytes_raw_byte")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes raw mask", &e))?;
        let value = builder
            .build_select(raw_is_int, int_byte, raw_byte, "bytes_value")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes value select", &e))?
            .into_int_value();
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes done branch", &e))?;
        let loaded_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM bytes load block missing".to_string()))?;

        builder.position_at_end(done_block);
        let phi = builder
            .build_phi(i64_type, "bytes_u8_at")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes phi", &e))?;
        if let Some(type_block) = type_block {
            phi.add_incoming(&[
                (&zero, current_block),
                (&zero, type_block),
                (&zero, bounds_block),
                (&packed_value, packed_loaded_block),
                (&value, loaded_block),
            ]);
        } else {
            phi.add_incoming(&[
                (&zero, bounds_block),
                (&packed_value, packed_loaded_block),
                (&value, loaded_block),
            ]);
        }
        vreg_map.insert(dest, phi.as_basic_value());
        Ok(true)
    }

    /// Little-endian `width`-byte value at byte `index` of a hosted `[u8]`,
    /// for either element layout: byte-packed (gc_flags bit 3) or slot layout
    /// (8-byte tagged elements, e.g. a `[]` literal in a struct field). Bytes
    /// are composed with shifts, so the result does not depend on the target's
    /// byte order (LLVM folds the packed arm into one load on LE targets).
    /// Bug: jit_hoisted_u8_data_ptr_ignores_slot_layout_2026-10-19.
    #[cfg(feature = "llvm")]
    fn build_le_bytes_compose(
        &self,
        builder: &Builder<'static>,
        array_ptr: inkwell::values::PointerValue<'static>,
        data_ptr: inkwell::values::PointerValue<'static>,
        index: inkwell::values::IntValue<'static>,
        width: u64,
    ) -> Result<inkwell::values::IntValue<'static>, CompileError> {
        let i64_type = self.runtime_int_type();
        let i8_type = self.context_ref().i8_type();
        let fail = |what: &str, e: &dyn std::fmt::Display| crate::error::factory::llvm_build_failed(what, e);
        // Never wider than the runtime int (i32 on freestanding 32-bit, i64 otherwise), matching
        // the width of the single load this replaces.
        let bytes = width.min(u64::from(i64_type.get_bit_width() / 8));
        let function = builder
            .get_insert_block()
            .and_then(|b| b.get_parent())
            .ok_or_else(|| CompileError::semantic("LLVM le compose has no function".to_string()))?;
        let packed_block = self.context_ref().append_basic_block(function, "le_compose_packed");
        let slot_block = self.context_ref().append_basic_block(function, "le_compose_slot");
        let done_block = self.context_ref().append_basic_block(function, "le_compose_done");

        let flags_ptr = unsafe {
            builder
                .build_gep(i8_type, array_ptr, &[i64_type.const_int(1, false)], "le_compose_flags_ptr")
                .map_err(|e| fail("le compose flags gep", &e))?
        };
        let flags = builder
            .build_load(i8_type, flags_ptr, "le_compose_flags")
            .map_err(|e| fail("le compose flags load", &e))?
            .into_int_value();
        let packed_bit = builder
            .build_and(flags, i8_type.const_int(8, false), "le_compose_packed_bit")
            .map_err(|e| fail("le compose packed bit", &e))?;
        let is_packed = builder
            .build_int_compare(IntPredicate::NE, packed_bit, i8_type.const_zero(), "le_compose_is_packed")
            .map_err(|e| fail("le compose packed check", &e))?;
        builder
            .build_conditional_branch(is_packed, packed_block, slot_block)
            .map_err(|e| fail("le compose branch", &e))?;

        builder.position_at_end(packed_block);
        let mut packed_value = i64_type.const_zero();
        for offset in 0..bytes {
            let at = builder
                .build_int_add(index, i64_type.const_int(offset, false), "le_compose_packed_index")
                .map_err(|e| fail("le compose packed index", &e))?;
            let byte_ptr = unsafe {
                builder
                    .build_gep(i8_type, data_ptr, &[at], "le_compose_gep")
                    .map_err(|e| fail("le compose gep", &e))?
            };
            let byte = builder
                .build_load(i8_type, byte_ptr, "le_compose_byte")
                .map_err(|e| fail("le compose load", &e))?
                .into_int_value();
            let wide = builder
                .build_int_z_extend(byte, i64_type, "le_compose_wide")
                .map_err(|e| fail("le compose zext", &e))?;
            let shifted = if offset == 0 {
                wide
            } else {
                builder
                    .build_left_shift(wide, i64_type.const_int(offset * 8, false), "le_compose_shift")
                    .map_err(|e| fail("le compose shift", &e))?
            };
            packed_value = builder
                .build_or(packed_value, shifted, "le_compose_or")
                .map_err(|e| fail("le compose or", &e))?;
        }
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| fail("le compose packed done", &e))?;

        builder.position_at_end(slot_block);
        let slot_type = self.context_ref().i64_type();
        let mut slot_value = i64_type.const_zero();
        for offset in 0..bytes {
            let at = builder
                .build_int_add(index, i64_type.const_int(offset, false), "le_compose_slot_index")
                .map_err(|e| fail("le compose slot index", &e))?;
            let slot_ptr = unsafe {
                builder
                    .build_gep(slot_type, data_ptr, &[at], "le_compose_slot_gep")
                    .map_err(|e| fail("le compose slot gep", &e))?
            };
            let raw = builder
                .build_load(slot_type, slot_ptr, "le_compose_raw")
                .map_err(|e| fail("le compose slot load", &e))?
                .into_int_value();
            let tag = builder
                .build_and(raw, slot_type.const_int(7, false), "le_compose_tag")
                .map_err(|e| fail("le compose tag", &e))?;
            let is_int = builder
                .build_int_compare(IntPredicate::EQ, tag, slot_type.const_zero(), "le_compose_is_int")
                .map_err(|e| fail("le compose int check", &e))?;
            let payload = builder
                .build_right_shift(raw, slot_type.const_int(3, false), true, "le_compose_payload")
                .map_err(|e| fail("le compose payload", &e))?;
            let picked = builder
                .build_select(is_int, payload, raw, "le_compose_pick")
                .map_err(|e| fail("le compose select", &e))?
                .into_int_value();
            let byte64 = builder
                .build_and(picked, slot_type.const_int(0xff, false), "le_compose_slot_byte")
                .map_err(|e| fail("le compose slot mask", &e))?;
            let byte = builder
                .build_int_truncate_or_bit_cast(byte64, i64_type, "le_compose_slot_narrow")
                .map_err(|e| fail("le compose slot narrow", &e))?;
            let shifted = if offset == 0 {
                byte
            } else {
                builder
                    .build_left_shift(byte, i64_type.const_int(offset * 8, false), "le_compose_slot_shift")
                    .map_err(|e| fail("le compose slot shift", &e))?
            };
            slot_value = builder
                .build_or(slot_value, shifted, "le_compose_slot_or")
                .map_err(|e| fail("le compose slot or", &e))?;
        }
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| fail("le compose slot done", &e))?;

        builder.position_at_end(done_block);
        let phi = builder
            .build_phi(i64_type, "le_compose")
            .map_err(|e| fail("le compose phi", &e))?;
        phi.add_incoming(&[(&packed_value, packed_block), (&slot_value, slot_block)]);
        Ok(phi.as_basic_value().into_int_value())
    }

    #[cfg(feature = "llvm")]
    fn compile_inline_typed_bytes_le_unchecked(
        &self,
        dest: Option<crate::mir::VReg>,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
        width: u64,
    ) -> Result<bool, CompileError> {
        if args.len() != 2 {
            return Ok(false);
        }
        let Some(dest) = dest else {
            return Ok(false);
        };

        let i64_type = self.runtime_int_type();
        let i8_type = self.context_ref().i8_type();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let array = self
            .coerce_value_to_type(self.get_vreg(&args[0], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let index = self
            .coerce_value_to_type(self.get_vreg(&args[1], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let ptr_bits = builder
            .build_and(
                array,
                i64_type.const_int(!7u64, false),
                "typed_bytes_unchecked_ptr_bits",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes unchecked ptr bits", &e))?;
        let array_ptr = builder
            .build_int_to_ptr(ptr_bits, ptr_type, "typed_bytes_unchecked_array_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes unchecked int_to_ptr", &e))?;
        let data_field_ptr = unsafe {
            builder
                .build_gep(
                    i8_type,
                    array_ptr,
                    &[i64_type.const_int(24, false)],
                    "typed_bytes_unchecked_data_field",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes unchecked data gep", &e))?
        };
        let data_ptr = builder
            .build_load(ptr_type, data_field_ptr, "typed_bytes_unchecked_data")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes unchecked data load", &e))?
            .into_pointer_value();
        let value = self.build_le_bytes_compose(builder, array_ptr, data_ptr, index, width)?;
        vreg_map.insert(dest, value.into());
        Ok(true)
    }

    #[cfg(feature = "llvm")]
    fn compile_inline_adler_reduce(
        &self,
        dest: Option<crate::mir::VReg>,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
    ) -> Result<bool, CompileError> {
        if args.len() != 1 {
            return Ok(false);
        }
        let Some(dest) = dest else {
            return Ok(false);
        };

        let i64_type = self.runtime_int_type();
        let value = self
            .coerce_value_to_type(self.get_vreg(&args[0], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let low_mask = i64_type.const_int(0xFFFF, false);
        let low = builder
            .build_and(value, low_mask, "adler_reduce_low")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce low", &e))?;
        let high = builder
            .build_right_shift(value, i64_type.const_int(16, false), false, "adler_reduce_high")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce high", &e))?;
        let high_times_16 = builder
            .build_left_shift(high, i64_type.const_int(4, false), "adler_reduce_high16")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce high16", &e))?;
        let high_times_15 = builder
            .build_int_sub(high_times_16, high, "adler_reduce_high15")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce high15", &e))?;
        let reduced = builder
            .build_int_add(low, high_times_15, "adler_reduce_sum")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce sum", &e))?;
        let low = builder
            .build_and(reduced, low_mask, "adler_reduce_low2")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce low2", &e))?;
        let high = builder
            .build_right_shift(reduced, i64_type.const_int(16, false), false, "adler_reduce_high2")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce high2", &e))?;
        let high_times_16 = builder
            .build_left_shift(high, i64_type.const_int(4, false), "adler_reduce_high16_2")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce high16 2", &e))?;
        let high_times_15 = builder
            .build_int_sub(high_times_16, high, "adler_reduce_high15_2")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce high15 2", &e))?;
        let reduced = builder
            .build_int_add(low, high_times_15, "adler_reduce_sum2")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce sum2", &e))?;
        let subtract_modulus = builder
            .build_int_compare(
                IntPredicate::UGE,
                reduced,
                i64_type.const_int(65521, false),
                "adler_reduce_ge_mod",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce compare", &e))?;
        let minus_modulus = builder
            .build_int_sub(reduced, i64_type.const_int(65521, false), "adler_reduce_minus_mod")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce subtract", &e))?;
        let selected = builder
            .build_select(subtract_modulus, minus_modulus, reduced, "adler_reduce_select")
            .map_err(|e| crate::error::factory::llvm_build_failed("adler reduce select", &e))?;
        vreg_map.insert(dest, selected);
        Ok(true)
    }

    #[cfg(feature = "llvm")]
    fn compile_inline_typed_bytes_le_set_unchecked(
        &self,
        dest: Option<crate::mir::VReg>,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
        width: u64,
    ) -> Result<bool, CompileError> {
        if args.len() != 3 {
            return Ok(false);
        }

        let i64_type = self.runtime_int_type();
        let i8_type = self.context_ref().i8_type();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let array = self
            .coerce_value_to_type(self.get_vreg(&args[0], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let index = self
            .coerce_value_to_type(self.get_vreg(&args[1], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let value = self
            .coerce_value_to_type(self.get_vreg(&args[2], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let ptr_bits = builder
            .build_and(array, i64_type.const_int(!7u64, false), "typed_bytes_set_ptr_bits")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set ptr bits", &e))?;
        let array_ptr = builder
            .build_int_to_ptr(ptr_bits, ptr_type, "typed_bytes_set_array_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set int_to_ptr", &e))?;
        let data_field_ptr = unsafe {
            builder
                .build_gep(
                    i8_type,
                    array_ptr,
                    &[i64_type.const_int(24, false)],
                    "typed_bytes_set_data_field",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set data gep", &e))?
        };
        let data_ptr = builder
            .build_load(ptr_type, data_field_ptr, "typed_bytes_set_data")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set data load", &e))?
            .into_pointer_value();
        let ptr = unsafe {
            builder
                .build_gep(i8_type, data_ptr, &[index], "typed_bytes_set_elem")
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set gep", &e))?
        };
        let store = if width == 8 {
            builder
                .build_store(ptr, value)
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set u64 store", &e))?
        } else {
            let i32_type = self.context_ref().i32_type();
            let narrowed = builder
                .build_int_truncate(value, i32_type, "typed_bytes_set_u32")
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set u32 trunc", &e))?;
            builder
                .build_store(ptr, narrowed)
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set u32 store", &e))?
        };
        store
            .set_alignment(1)
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set align", &e))?;
        if let Some(dest) = dest {
            vreg_map.insert(dest, self.context_ref().bool_type().const_int(1, false).into());
        }
        Ok(true)
    }

    #[cfg(feature = "llvm")]
    fn compile_inline_typed_bytes_le_at(
        &self,
        dest: Option<crate::mir::VReg>,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
        width: u64,
    ) -> Result<bool, CompileError> {
        if args.len() != 2 {
            return Ok(false);
        }
        let Some(dest) = dest else {
            return Ok(false);
        };

        let current_block = builder.get_insert_block().ok_or_else(|| {
            CompileError::semantic("LLVM builder has no insert block for rt_typed_bytes_le_at".to_string())
        })?;
        let function = current_block
            .get_parent()
            .ok_or_else(|| CompileError::semantic("LLVM insert block has no parent function".to_string()))?;

        let i64_type = self.runtime_int_type();
        let i8_type = self.context_ref().i8_type();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let zero = i64_type.const_zero();

        let array = self
            .coerce_value_to_type(self.get_vreg(&args[0], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let index = self
            .coerce_value_to_type(self.get_vreg(&args[1], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let ptr_bits = builder
            .build_and(array, i64_type.const_int(!7u64, false), "typed_bytes_le_ptr_bits")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le ptr bits", &e))?;
        let array_ptr = builder
            .build_int_to_ptr(ptr_bits, ptr_type, "typed_bytes_le_array_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le int_to_ptr", &e))?;

        let load_block = self.context_ref().append_basic_block(function, "typed_bytes_le_load");
        let done_block = self.context_ref().append_basic_block(function, "typed_bytes_le_done");

        let len_ptr = unsafe {
            builder
                .build_gep(
                    i8_type,
                    array_ptr,
                    &[i64_type.const_int(8, false)],
                    "typed_bytes_le_len_ptr",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le len gep", &e))?
        };
        let len = builder
            .build_load(i64_type, len_ptr, "typed_bytes_le_len")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le len load", &e))?
            .into_int_value();
        let ge_zero = builder
            .build_int_compare(IntPredicate::SGE, index, zero, "typed_bytes_le_ge_zero")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le ge zero", &e))?;
        let end = builder
            .build_int_add(index, i64_type.const_int(width, false), "typed_bytes_le_end")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le end", &e))?;
        let le_len = builder
            .build_int_compare(IntPredicate::SLE, end, len, "typed_bytes_le_in_len")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le len check", &e))?;
        let in_bounds = builder
            .build_and(ge_zero, le_len, "typed_bytes_le_in_bounds")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le bounds and", &e))?;
        builder
            .build_conditional_branch(in_bounds, load_block, done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le bounds branch", &e))?;

        builder.position_at_end(load_block);
        let data_field_ptr = unsafe {
            builder
                .build_gep(
                    i8_type,
                    array_ptr,
                    &[i64_type.const_int(24, false)],
                    "typed_bytes_le_data_field",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le data gep", &e))?
        };
        let data_ptr = builder
            .build_load(ptr_type, data_field_ptr, "typed_bytes_le_data")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le data load", &e))?
            .into_pointer_value();
        let value = self.build_le_bytes_compose(builder, array_ptr, data_ptr, index, width)?;
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le done branch", &e))?;
        let loaded_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM typed bytes le block missing".to_string()))?;

        builder.position_at_end(done_block);
        let phi = builder
            .build_phi(i64_type, "typed_bytes_le_at")
            .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes le phi", &e))?;
        phi.add_incoming(&[(&zero, current_block), (&value, loaded_block)]);
        vreg_map.insert(dest, phi.as_basic_value());
        Ok(true)
    }

    #[cfg(feature = "llvm")]
    fn compile_inline_bytes_le_at(
        &self,
        dest: Option<crate::mir::VReg>,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
        width: u64,
    ) -> Result<bool, CompileError> {
        if args.len() != 2 {
            return Ok(false);
        }
        let Some(dest) = dest else {
            return Ok(false);
        };

        let current_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM builder has no insert block for rt_bytes_le_at".to_string()))?;
        let function = current_block
            .get_parent()
            .ok_or_else(|| CompileError::semantic("LLVM insert block has no parent function".to_string()))?;

        let i64_type = self.runtime_int_type();
        let i8_type = self.context_ref().i8_type();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let zero = i64_type.const_zero();
        let tag_mask = i64_type.const_int(7, false);

        let array = self
            .coerce_value_to_type(self.get_vreg(&args[0], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let index = self
            .coerce_value_to_type(self.get_vreg(&args[1], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();

        let type_block = self.context_ref().append_basic_block(function, "bytes_le_type");
        let bounds_block = self.context_ref().append_basic_block(function, "bytes_le_bounds");
        let load_block = self.context_ref().append_basic_block(function, "bytes_le_load");
        let packed_block = self.context_ref().append_basic_block(function, "bytes_le_packed");
        let slot_block = self.context_ref().append_basic_block(function, "bytes_le_slots");
        let done_block = self.context_ref().append_basic_block(function, "bytes_le_done");

        let ptr_bits = builder
            .build_and(array, i64_type.const_int(!7u64, false), "bytes_le_ptr_bits")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le ptr bits", &e))?;
        let array_ptr = builder
            .build_int_to_ptr(ptr_bits, ptr_type, "bytes_le_array_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le int_to_ptr", &e))?;
        let tag = builder
            .build_and(array, tag_mask, "bytes_le_tag")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le tag", &e))?;
        let is_heap = builder
            .build_int_compare(IntPredicate::EQ, tag, i64_type.const_int(1, false), "bytes_le_is_heap")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le heap check", &e))?;
        builder
            .build_conditional_branch(is_heap, type_block, done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le heap branch", &e))?;

        builder.position_at_end(type_block);
        let object_type = builder
            .build_load(i8_type, array_ptr, "bytes_le_object_type")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le object type load", &e))?
            .into_int_value();
        let is_array = builder
            .build_int_compare(
                IntPredicate::EQ,
                object_type,
                i8_type.const_int(2, false),
                "bytes_le_is_array",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le array check", &e))?;
        builder
            .build_conditional_branch(is_array, bounds_block, done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le type branch", &e))?;

        builder.position_at_end(bounds_block);
        let len_ptr = unsafe {
            builder
                .build_gep(i8_type, array_ptr, &[i64_type.const_int(8, false)], "bytes_le_len_ptr")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le len gep", &e))?
        };
        let len = builder
            .build_load(i64_type, len_ptr, "bytes_le_len")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le len load", &e))?
            .into_int_value();
        let index_is_negative = builder
            .build_int_compare(IntPredicate::SLT, index, zero, "bytes_le_index_negative")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le index compare", &e))?;
        let negative_index = builder
            .build_int_add(len, index, "bytes_le_negative_index")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le negative index", &e))?;
        let normalized_index = builder
            .build_select(index_is_negative, negative_index, index, "bytes_le_index")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le index select", &e))?
            .into_int_value();
        let ge_zero = builder
            .build_int_compare(IntPredicate::SGE, normalized_index, zero, "bytes_le_ge_zero")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le ge zero", &e))?;
        let end = builder
            .build_int_add(normalized_index, i64_type.const_int(width, false), "bytes_le_end")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le end", &e))?;
        let le_len = builder
            .build_int_compare(IntPredicate::SLE, end, len, "bytes_le_in_len")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le len check", &e))?;
        let in_bounds = builder
            .build_and(ge_zero, le_len, "bytes_le_in_bounds")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le bounds and", &e))?;
        builder
            .build_conditional_branch(in_bounds, load_block, done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le bounds branch", &e))?;

        builder.position_at_end(load_block);
        let data_field_ptr = unsafe {
            builder
                .build_gep(
                    i8_type,
                    array_ptr,
                    &[i64_type.const_int(24, false)],
                    "bytes_le_data_field",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le data gep", &e))?
        };
        let data_ptr = builder
            .build_load(ptr_type, data_field_ptr, "bytes_le_data")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le data load", &e))?
            .into_pointer_value();
        let gc_flags_ptr = unsafe {
            builder
                .build_gep(
                    i8_type,
                    array_ptr,
                    &[i64_type.const_int(1, false)],
                    "bytes_le_gc_flags_ptr",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le gc flags gep", &e))?
        };
        let gc_flags = builder
            .build_load(i8_type, gc_flags_ptr, "bytes_le_gc_flags")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le gc flags load", &e))?
            .into_int_value();
        let byte_packed = builder
            .build_and(gc_flags, i8_type.const_int(8, false), "bytes_le_packed_flag")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed flag", &e))?;
        let is_byte_packed = builder
            .build_int_compare(
                IntPredicate::NE,
                byte_packed,
                i8_type.const_zero(),
                "bytes_le_is_packed",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed check", &e))?;
        builder
            .build_conditional_branch(is_byte_packed, packed_block, slot_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed branch", &e))?;

        builder.position_at_end(packed_block);
        let mut packed_value = zero;
        for offset in 0..width {
            let elem_index = builder
                .build_int_add(
                    normalized_index,
                    i64_type.const_int(offset, false),
                    "bytes_le_packed_index",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed index", &e))?;
            let ptr = unsafe {
                builder
                    .build_gep(i8_type, data_ptr, &[elem_index], "bytes_le_packed_elem")
                    .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed gep", &e))?
            };
            let byte = builder
                .build_load(i8_type, ptr, "bytes_le_packed_byte")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed load", &e))?
                .into_int_value();
            let widened = builder
                .build_int_z_extend(byte, i64_type, "bytes_le_packed_wide")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed zext", &e))?;
            let shifted = if offset == 0 {
                widened
            } else {
                builder
                    .build_left_shift(widened, i64_type.const_int(offset * 8, false), "bytes_le_packed_shift")
                    .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed shift", &e))?
            };
            packed_value = builder
                .build_or(packed_value, shifted, "bytes_le_packed_acc")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed or", &e))?;
        }
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le packed done branch", &e))?;
        let packed_loaded_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM bytes le packed block missing".to_string()))?;

        builder.position_at_end(slot_block);
        let mut slot_value = zero;
        for offset in 0..width {
            let elem_index = builder
                .build_int_add(
                    normalized_index,
                    i64_type.const_int(offset, false),
                    "bytes_le_slot_index",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le slot index", &e))?;
            let elem_ptr = unsafe {
                builder
                    .build_gep(i64_type, data_ptr, &[elem_index], "bytes_le_slot_elem")
                    .map_err(|e| crate::error::factory::llvm_build_failed("bytes le slot gep", &e))?
            };
            let raw = builder
                .build_load(i64_type, elem_ptr, "bytes_le_raw")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le raw load", &e))?
                .into_int_value();
            let raw_tag = builder
                .build_and(raw, tag_mask, "bytes_le_raw_tag")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le raw tag", &e))?;
            let raw_is_int = builder
                .build_int_compare(IntPredicate::EQ, raw_tag, zero, "bytes_le_raw_is_int")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le raw int check", &e))?;
            let int_payload = builder
                .build_right_shift(raw, i64_type.const_int(3, false), true, "bytes_le_int_payload")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le int payload", &e))?;
            let int_byte = builder
                .build_and(int_payload, i64_type.const_int(0xff, false), "bytes_le_int_byte")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le int mask", &e))?;
            let raw_byte = builder
                .build_and(raw, i64_type.const_int(0xff, false), "bytes_le_raw_byte")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le raw mask", &e))?;
            let byte = builder
                .build_select(raw_is_int, int_byte, raw_byte, "bytes_le_byte")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le byte select", &e))?
                .into_int_value();
            let shifted = if offset == 0 {
                byte
            } else {
                builder
                    .build_left_shift(byte, i64_type.const_int(offset * 8, false), "bytes_le_slot_shift")
                    .map_err(|e| crate::error::factory::llvm_build_failed("bytes le slot shift", &e))?
            };
            slot_value = builder
                .build_or(slot_value, shifted, "bytes_le_slot_acc")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes le slot or", &e))?;
        }
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le slot done branch", &e))?;
        let slot_loaded_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM bytes le slot block missing".to_string()))?;

        builder.position_at_end(done_block);
        let phi = builder
            .build_phi(i64_type, "bytes_le_at")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes le phi", &e))?;
        phi.add_incoming(&[
            (&zero, current_block),
            (&zero, type_block),
            (&zero, bounds_block),
            (&packed_value, packed_loaded_block),
            (&slot_value, slot_loaded_block),
        ]);
        vreg_map.insert(dest, phi.as_basic_value());
        Ok(true)
    }

    #[cfg(feature = "llvm")]
    fn compile_inline_bytes_u8_set(
        &self,
        dest: Option<crate::mir::VReg>,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        vreg_types: &super::VRegTypes,
        builder: &Builder<'static>,
        trusted_array: bool,
    ) -> Result<bool, CompileError> {
        if args.len() != 3 {
            return Ok(false);
        }

        let current_block = builder.get_insert_block().ok_or_else(|| {
            CompileError::semantic("LLVM builder has no insert block for rt_bytes_u8_set".to_string())
        })?;
        let function = current_block
            .get_parent()
            .ok_or_else(|| CompileError::semantic("LLVM insert block has no parent function".to_string()))?;

        let i64_type = self.runtime_int_type();
        let i8_type = self.context_ref().i8_type();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());

        let array = self
            .coerce_value_to_type(self.get_vreg(&args[0], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let index = self
            .coerce_value_to_type(self.get_vreg(&args[1], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();
        let value = self
            .coerce_value_to_type(self.get_vreg(&args[2], vreg_map)?, Some(i64_type.into()), builder)?
            .into_int_value();

        let tag_mask = i64_type.const_int(7, false);
        let bounds_block = self.context_ref().append_basic_block(function, "bytes_set_bounds");
        let store_block = self.context_ref().append_basic_block(function, "bytes_set_store");
        let done_block = self.context_ref().append_basic_block(function, "bytes_set_done");
        let ptr_bits = builder
            .build_and(array, i64_type.const_int(!7u64, false), "bytes_set_ptr_bits")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set ptr bits", &e))?;
        let array_ptr = builder
            .build_int_to_ptr(ptr_bits, ptr_type, "bytes_set_array_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set int_to_ptr", &e))?;
        let type_block = if trusted_array {
            builder
                .build_unconditional_branch(bounds_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("typed bytes set bounds branch", &e))?;
            None
        } else {
            let heap_tag = i64_type.const_int(1, false);
            let tag = builder
                .build_and(array, tag_mask, "bytes_set_tag")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set tag", &e))?;
            let is_heap = builder
                .build_int_compare(IntPredicate::EQ, tag, heap_tag, "bytes_set_is_heap")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set heap check", &e))?;
            let type_block = self.context_ref().append_basic_block(function, "bytes_set_type");
            builder
                .build_conditional_branch(is_heap, type_block, done_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set heap branch", &e))?;

            builder.position_at_end(type_block);
            let object_type = builder
                .build_load(i8_type, array_ptr, "bytes_set_object_type")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set object type load", &e))?
                .into_int_value();
            let is_array = builder
                .build_int_compare(
                    IntPredicate::EQ,
                    object_type,
                    i8_type.const_int(2, false),
                    "bytes_set_is_array",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set array check", &e))?;
            builder
                .build_conditional_branch(is_array, bounds_block, done_block)
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set type branch", &e))?;
            Some(type_block)
        };

        builder.position_at_end(bounds_block);
        let len_ptr = unsafe {
            builder
                .build_gep(i8_type, array_ptr, &[i64_type.const_int(8, false)], "bytes_set_len_ptr")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set len gep", &e))?
        };
        let len = builder
            .build_load(i64_type, len_ptr, "bytes_set_len")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set len load", &e))?
            .into_int_value();
        let zero = i64_type.const_zero();
        let index_is_unsigned = super::vreg_is_signed(vreg_types, args[1]) == Some(false);
        let (normalized_index, in_bounds) = if index_is_unsigned {
            let lt_len = builder
                .build_int_compare(IntPredicate::ULT, index, len, "bytes_set_ult_len")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set ult len", &e))?;
            (index, lt_len)
        } else {
            let index_is_negative = builder
                .build_int_compare(IntPredicate::SLT, index, zero, "bytes_set_index_negative")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set index compare", &e))?;
            let negative_index = builder
                .build_int_add(len, index, "bytes_set_negative_index")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set negative index", &e))?;
            let normalized_index = builder
                .build_select(index_is_negative, negative_index, index, "bytes_set_index")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set index select", &e))?
                .into_int_value();
            let ge_zero = builder
                .build_int_compare(IntPredicate::SGE, normalized_index, zero, "bytes_set_ge_zero")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set ge zero", &e))?;
            let lt_len = builder
                .build_int_compare(IntPredicate::SLT, normalized_index, len, "bytes_set_lt_len")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set lt len", &e))?;
            let in_bounds = builder
                .build_and(ge_zero, lt_len, "bytes_set_in_bounds")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set bounds and", &e))?;
            (normalized_index, in_bounds)
        };
        builder
            .build_conditional_branch(in_bounds, store_block, done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set bounds branch", &e))?;

        builder.position_at_end(store_block);
        let data_field_ptr = unsafe {
            builder
                .build_gep(
                    i8_type,
                    array_ptr,
                    &[i64_type.const_int(24, false)],
                    "bytes_set_data_field",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set data gep", &e))?
        };
        let data_ptr = builder
            .build_load(ptr_type, data_field_ptr, "bytes_set_data")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set data load", &e))?
            .into_pointer_value();
        let byte = builder
            .build_and(value, i64_type.const_int(0xff, false), "bytes_set_byte")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set byte mask", &e))?;
        let packed_block = self
            .context_ref()
            .append_basic_block(function, "bytes_set_packed_store");
        let slot_block = self.context_ref().append_basic_block(function, "bytes_set_slot_store");
        let gc_flags_ptr = unsafe {
            builder
                .build_gep(
                    i8_type,
                    array_ptr,
                    &[i64_type.const_int(1, false)],
                    "bytes_set_gc_flags_ptr",
                )
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set gc flags gep", &e))?
        };
        let gc_flags = builder
            .build_load(i8_type, gc_flags_ptr, "bytes_set_gc_flags")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set gc flags load", &e))?
            .into_int_value();
        let byte_packed = builder
            .build_and(gc_flags, i8_type.const_int(8, false), "bytes_set_packed_flag")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set packed flag", &e))?;
        let is_byte_packed = builder
            .build_int_compare(
                IntPredicate::NE,
                byte_packed,
                i8_type.const_zero(),
                "bytes_set_is_packed",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set packed check", &e))?;
        builder
            .build_conditional_branch(is_byte_packed, packed_block, slot_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set packed branch", &e))?;

        builder.position_at_end(packed_block);
        let packed_ptr = unsafe {
            builder
                .build_gep(i8_type, data_ptr, &[normalized_index], "bytes_set_packed_elem")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set packed gep", &e))?
        };
        let byte_value = builder
            .build_int_truncate(byte, i8_type, "bytes_set_packed_byte")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set packed trunc", &e))?;
        builder
            .build_store(packed_ptr, byte_value)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set packed store", &e))?;
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set packed done branch", &e))?;
        let packed_stored_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM bytes set packed block missing".to_string()))?;

        builder.position_at_end(slot_block);
        let elem_ptr = unsafe {
            builder
                .build_gep(i64_type, data_ptr, &[normalized_index], "bytes_set_elem")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set elem gep", &e))?
        };
        let tagged = builder
            .build_left_shift(byte, i64_type.const_int(3, false), "bytes_set_tagged_int")
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set tagged int", &e))?;
        builder
            .build_store(elem_ptr, tagged)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set store", &e))?;
        builder
            .build_unconditional_branch(done_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("bytes set done branch", &e))?;
        let stored_block = builder
            .get_insert_block()
            .ok_or_else(|| CompileError::semantic("LLVM bytes set block missing".to_string()))?;

        builder.position_at_end(done_block);
        if let Some(dest) = dest {
            let false_value = i64_type.const_zero();
            let true_value = i64_type.const_int(1, false);
            let phi = builder
                .build_phi(i64_type, "bytes_u8_set")
                .map_err(|e| crate::error::factory::llvm_build_failed("bytes set phi", &e))?;
            if let Some(type_block) = type_block {
                phi.add_incoming(&[
                    (&false_value, current_block),
                    (&false_value, type_block),
                    (&false_value, bounds_block),
                    (&true_value, packed_stored_block),
                    (&true_value, stored_block),
                ]);
            } else {
                phi.add_incoming(&[
                    (&false_value, bounds_block),
                    (&true_value, packed_stored_block),
                    (&true_value, stored_block),
                ]);
            }
            vreg_map.insert(dest, phi.as_basic_value());
        }
        Ok(true)
    }

    #[cfg(feature = "llvm")]
    fn compile_simple_runtime_memory_intrinsic(
        &self,
        name: &str,
        dest: Option<crate::mir::VReg>,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
    ) -> Result<bool, CompileError> {
        let intrinsic = name.rsplit_once("__").map(|(_, tail)| tail).unwrap_or(name);
        if !matches!(
            intrinsic,
            "spl_load_i64" | "spl_store_i64" | "spl_load_u8" | "spl_store_u8" | "spl_f64_to_bits"
        ) {
            return Ok(false);
        }

        let i64_type = self.runtime_int_type();
        if intrinsic == "spl_f64_to_bits" {
            if args.len() != 1 {
                return Err(crate::error::factory::llvm_build_failed(
                    "simple runtime f64 bitcast intrinsic",
                    &format!("{intrinsic} expects 1 args, got {}", args.len()),
                ));
            }
            if let Some(d) = dest {
                let value = self.get_vreg(&args[0], vreg_map)?;
                let bits = self.coerce_value_to_type(value, Some(i64_type.into()), builder)?;
                vreg_map.insert(d, bits);
            }
            return Ok(true);
        }

        let expected_args = if intrinsic.starts_with("spl_load_") { 2 } else { 3 };
        if args.len() != expected_args {
            return Err(crate::error::factory::llvm_build_failed(
                "simple runtime memory intrinsic",
                &format!("{intrinsic} expects {expected_args} args, got {}", args.len()),
            ));
        }

        let i8_type = self.context_ref().i8_type();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let base = self.get_vreg(&args[0], vreg_map)?;
        let base = self
            .coerce_value_to_type(base, Some(i64_type.into()), builder)?
            .into_int_value();
        let offset = self.get_vreg(&args[1], vreg_map)?;
        let offset = self
            .coerce_value_to_type(offset, Some(i64_type.into()), builder)?
            .into_int_value();
        let base_ptr = builder
            .build_int_to_ptr(base, ptr_type, "spl_mem_base")
            .map_err(|e| crate::error::factory::llvm_build_failed("simple runtime memory int_to_ptr", &e))?;
        let addr = unsafe {
            builder
                .build_gep(i8_type, base_ptr, &[offset], "spl_mem_addr")
                .map_err(|e| crate::error::factory::llvm_build_failed("simple runtime memory gep", &e))?
        };

        match intrinsic {
            "spl_load_i64" => {
                let loaded = builder
                    .build_load(i64_type, addr, "spl_load_i64")
                    .map_err(|e| crate::error::factory::llvm_build_failed("simple runtime load_i64", &e))?;
                if let Some(d) = dest {
                    vreg_map.insert(d, loaded);
                }
            }
            "spl_load_u8" => {
                let loaded = builder
                    .build_load(i8_type, addr, "spl_load_u8")
                    .map_err(|e| crate::error::factory::llvm_build_failed("simple runtime load_u8", &e))?
                    .into_int_value();
                let widened = builder
                    .build_int_z_extend(loaded, i64_type, "spl_load_u8_zext")
                    .map_err(|e| crate::error::factory::llvm_build_failed("simple runtime load_u8 zext", &e))?;
                if let Some(d) = dest {
                    vreg_map.insert(d, widened.into());
                }
            }
            "spl_store_i64" | "spl_store_u8" => {
                let value = self.get_vreg(&args[2], vreg_map)?;
                let value = self
                    .coerce_value_to_type(value, Some(i64_type.into()), builder)?
                    .into_int_value();
                let store_value: inkwell::values::BasicValueEnum = if intrinsic == "spl_store_u8" {
                    builder
                        .build_int_truncate(value, i8_type, "spl_store_u8_trunc")
                        .map_err(|e| crate::error::factory::llvm_build_failed("simple runtime store_u8 trunc", &e))?
                        .into()
                } else {
                    value.into()
                };
                builder
                    .build_store(addr, store_value)
                    .map_err(|e| crate::error::factory::llvm_build_failed("simple runtime store", &e))?;
                if let Some(d) = dest {
                    vreg_map.insert(d, i64_type.const_int(0, false).into());
                }
            }
            _ => unreachable!(),
        }

        Ok(true)
    }

    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn compile_call(
        &self,
        dest: Option<crate::mir::VReg>,
        target: &crate::mir::CallTarget,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        vreg_types: &super::VRegTypes,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<(), CompileError> {
        let func_name_raw = target.name();
        // Native import resolution has already selected the Simple provider
        // when its C namesake also exists. Keep that module-qualified symbol
        // through intrinsic dispatch, declaration lookup, and ABI selection.
        let sffi_name = if self.runtime_shadow_exports.contains(func_name_raw)
            || self.bodied_functions.borrow().contains(func_name_raw)
        {
            func_name_raw
        } else {
            map_sffi_name(func_name_raw)
        };
        let i64_type = self.runtime_int_type();
        let resolved_name = self
            .use_map
            .get(func_name_raw)
            .or_else(|| self.import_map.get(func_name_raw))
            .map(|s| s.as_str())
            .unwrap_or(func_name_raw);
        let resolved_text_runtime = super::super::resolved_text_runtime_method(resolved_name);
        let resolved_dotted = resolved_name.replace("_dot_", ".");
        let exact_builtin_byte_len = resolved_dotted.rsplit_once('.').is_some_and(|(owner, method)| {
            method == "byte_len"
                && !owner.contains("__")
                && !owner.contains('.')
                && super::super::qualified_runtime_method_owner_is_builtin(resolved_name)
        });
        if exact_builtin_byte_len && resolved_text_runtime != Some("rt_string_len") {
            return Err(CompileError::semantic("byte_len requires a text receiver"));
        }
        let receiver_is_exact_string = args
            .first()
            .and_then(|receiver| vreg_types.get(receiver))
            .is_some_and(|ty| *ty == crate::hir::TypeId::STRING);
        let direct_leaf_is_bytes = |name: &str| {
            name.rsplit("_dot_")
                .next()
                .unwrap_or(name)
                .rsplit('.')
                .next()
                .is_some_and(|leaf| leaf == "bytes")
        };
        // A STRING receiver is authoritative even when an earlier lowering
        // stage supplied only the method leaf (or, due to the historical
        // collision, an unrelated owner). Resolve before *all* module-name and
        // suffix lookups so the safety net cannot merely turn the bad callee
        // into a newly-declared unresolved symbol.
        let exact_string_bytes_runtime = (receiver_is_exact_string
            && args.len() == 1
            && (direct_leaf_is_bytes(func_name_raw) || direct_leaf_is_bytes(resolved_name)))
        .then_some("rt_string_bytes");

        if sffi_name == "rt_typed_bytes_u8_at"
            && self.compile_inline_bytes_u8_at(dest, args, vreg_map, vreg_types, builder, true)?
        {
            return Ok(());
        }
        if sffi_name == "rt_bytes_u8_at"
            && self.compile_inline_bytes_u8_at(dest, args, vreg_map, vreg_types, builder, false)?
        {
            return Ok(());
        }
        if sffi_name == "rt_typed_bytes_u32_le_at"
            && self.compile_inline_typed_bytes_le_unchecked(dest, args, vreg_map, builder, 4)?
        {
            return Ok(());
        }
        if sffi_name == "rt_typed_bytes_u64_le_at"
            && self.compile_inline_typed_bytes_le_unchecked(dest, args, vreg_map, builder, 8)?
        {
            return Ok(());
        }
        if sffi_name == "rt_typed_bytes_u32_le_unchecked"
            && self.compile_inline_typed_bytes_le_unchecked(dest, args, vreg_map, builder, 4)?
        {
            return Ok(());
        }
        if sffi_name == "rt_typed_bytes_u64_le_unchecked"
            && self.compile_inline_typed_bytes_le_unchecked(dest, args, vreg_map, builder, 8)?
        {
            return Ok(());
        }
        if sffi_name == "rt_typed_bytes_u8_unchecked"
            && self.compile_inline_typed_bytes_le_unchecked(dest, args, vreg_map, builder, 1)?
        {
            return Ok(());
        }
        // Checked typed-word reads belong to the provider: boxed RuntimeValue
        // slots need decoding, while packed word lanes must remain raw.
        // Fall through to the canonical runtime call below for both layouts.
        if sffi_name == "_adler_reduce" && self.compile_inline_adler_reduce(dest, args, vreg_map, builder)? {
            return Ok(());
        }
        if sffi_name == "rt_typed_bytes_u32_le_set"
            && self.compile_inline_typed_bytes_le_set_unchecked(dest, args, vreg_map, builder, 4)?
        {
            return Ok(());
        }
        if sffi_name == "rt_typed_bytes_u64_le_set"
            && self.compile_inline_typed_bytes_le_set_unchecked(dest, args, vreg_map, builder, 8)?
        {
            return Ok(());
        }
        if sffi_name == "rt_bytes_u32_le_at" && self.compile_inline_bytes_le_at(dest, args, vreg_map, builder, 4)? {
            return Ok(());
        }
        if sffi_name == "rt_bytes_u64_le_at" && self.compile_inline_bytes_le_at(dest, args, vreg_map, builder, 8)? {
            return Ok(());
        }
        if sffi_name == "rt_typed_bytes_u8_set"
            && self.compile_inline_bytes_u8_set(dest, args, vreg_map, vreg_types, builder, true)?
        {
            return Ok(());
        }
        if sffi_name == "rt_bytes_u8_set"
            && self.compile_inline_bytes_u8_set(dest, args, vreg_map, vreg_types, builder, false)?
        {
            return Ok(());
        }

        if matches!(sffi_name, "rt_len" | "rt_array_len")
            && self.compile_inline_len(dest, args, vreg_map, builder, sffi_name == "rt_array_len")?
        {
            return Ok(());
        }

        if self.compile_simple_runtime_memory_intrinsic(func_name_raw, dest, args, vreg_map, builder)? {
            return Ok(());
        }

        // Built-in I/O: redirect print/println/eprint/eprintln to runtime functions.
        // Accepts both bare names and spl_ prefixed names (safe symbol exports).
        if matches!(
            func_name_raw,
            "print"
                | "println"
                | "eprint"
                | "eprintln"
                | "print_raw"
                | "eprint_raw"
                | "dprint"
                | "spl_print"
                | "spl_println"
                | "spl_eprint"
                | "spl_eprintln"
                | "spl_print_raw"
                | "spl_eprint_raw"
                | "spl_dprint"
        ) {
            let (value_fn, ln_value_fn) = match func_name_raw {
                "print" | "println" | "spl_print" | "spl_println" => ("rt_print_value", "rt_println_value"),
                "eprint" | "eprintln" | "spl_eprint" | "spl_eprintln" => ("rt_eprint_value", "rt_eprintln_value"),
                "print_raw" | "spl_print_raw" => ("rt_print_value", "rt_print_value"),
                "eprint_raw" | "spl_eprint_raw" => ("rt_eprint_value", "rt_eprint_value"),
                "dprint" | "spl_dprint" => ("rt_print_value", "rt_println_value"),
                _ => unreachable!(),
            };

            for (i, arg) in args.iter().enumerate() {
                let val = self.get_vreg(arg, vreg_map)?;
                let casted = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
                let is_last = i == args.len() - 1;
                let rt_name = if is_last { ln_value_fn } else { value_fn };

                let rt_func = module.get_function(rt_name).unwrap_or_else(|| {
                    let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                    module.add_function(rt_name, fn_type, None)
                });
                builder
                    .build_call(rt_func, &[casted.into()], "")
                    .map_err(|e| crate::error::factory::llvm_build_failed("print call", &e))?;
            }

            if let Some(d) = dest {
                vreg_map.insert(d, i64_type.const_int(0, false).into());
            }
            return Ok(());
        }

        // Special case: substring(text, start[, end]) → rt_slice_text_bytes(text, start, end, 1)
        // (BYTE offsets). The open-end form passes i64::MAX, clamped by the runtime.
        if (func_name_raw == "substring" || resolved_text_runtime == Some("rt_slice_text_bytes")) && matches!(args.len(), 2 | 3) {
            let text_val = self.get_vreg(&args[0], vreg_map)?;
            let text_casted = self.coerce_value_to_type(text_val, Some(i64_type.into()), builder)?;
            let start_val = self.get_vreg(&args[1], vreg_map)?;
            let start_casted = self.coerce_value_to_type(start_val, Some(i64_type.into()), builder)?;
            let end_val = if args.len() == 3 {
                let value = self.get_vreg(&args[2], vreg_map)?;
                self.coerce_value_to_type(value, Some(i64_type.into()), builder)?
            } else {
                // Open end: BYTE offsets (owner decision 2026-11-07); the runtime
                // clamps i64::MAX to `byte_len()`. `rt_len` counts code points.
                i64_type.const_int(i64::MAX as u64, false).into()
            };
            let step_val = i64_type.const_int(1, false);
            // Call rt_slice(text, start, end, step) — 4 args
            let slice_fn_type = i64_type.fn_type(
                &[i64_type.into(), i64_type.into(), i64_type.into(), i64_type.into()],
                false,
            );
            let slice_func = module
                .get_function("rt_slice_text_bytes")
                .unwrap_or_else(|| module.add_function("rt_slice_text_bytes", slice_fn_type, None));
            let slice_args = &[text_casted.into(), start_casted.into(), end_val.into(), step_val.into()];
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
                    vreg_map.insert(d, ret_val);
                } else {
                    vreg_map.insert(d, i64_type.const_int(0, false).into());
                }
            }
            return Ok(());
        }

        // Redirect bare builtin method names to runtime functions.
        // When MIR emits Call { target: "starts_with" } instead of BuiltinMethod,
        // we must map these to rt_* functions. The first arg is the receiver.
        let bare_rt_redirect: Option<&str> = match func_name_raw {
            // String methods (all verified as T symbols in runtime)
            // Bare `byte_len` is the text byte-length builtin ONLY when the module
            // defines no user `byte_len` (src/os/kernel/loader/byte_utils.spl does)
            // and the single receiver is text-or-erased; else normal resolution.
            "byte_len"
                if !module_has_user_byte_len(module)
                    && args.len() == 1
                    && byte_len_receiver_is_text_or_erased(vreg_types.get(&args[0]).copied()) =>
            {
                Some("rt_string_len")
            }
            "starts_with" => Some("rt_string_starts_with"),
            "ends_with" => Some("rt_string_ends_with"),
            "contains" => Some("rt_contains"),
            "split" => Some("rt_string_split"),
            // "strip"/"trimmed" synonyms for "trim" — see interpreter_method/
            // string.rs; missing here left bare `.strip()` unresolved.
            "trim" | "trimmed" | "strip" => Some("rt_string_trim"),
            "trim_start" => Some("rt_string_trim_start"),
            "trim_end" => Some("rt_string_trim_end"),
            "replace" => Some("rt_string_replace"),
            "to_upper" | "upper" => Some("rt_string_to_upper"),
            "to_lower" | "lower" => Some("rt_string_to_lower"),
            "char_at" => Some("rt_string_char_at"),
            "char_code_at" => Some("rt_string_char_code_at"),
            "byte_at" => Some("rt_string_byte_at"),
            "to_text" | "to_string" => Some("rt_to_string"),
            "to_int" | "to_i64" => Some("rt_string_to_int"),
            "to_int_any_opt" => Some("rt_any_to_int_opt"),
            "parse_int" | "parse_i32" | "parse_i64" => Some("rt_string_parse_int"),
            "to_float" | "to_f64" | "parse_float" | "parse_f64" | "parse_f64_safe" => Some("rt_string_to_float"),
            "concat" => Some("rt_string_concat"),
            // Array methods (verified as T symbols)
            "push" => Some("rt_array_push"),
            "pop" => Some("rt_array_pop"),
            "sum" => Some("rt_array_sum"),
            "sort" => Some("rt_array_sort"),
            "reverse" => Some("rt_array_reverse"),
            "join" => Some("rt_string_join"),
            "clear" => Some("rt_clear"),
            "reserve" => Some("rt_array_reserve"),
            "slice" => Some("rt_slice_text_bytes"),
            // Collection methods (verified as T symbols)
            "len" => Some("rt_len"),
            "get" => Some("rt_get"),
            "set" => Some("rt_index_set"),
            "keys" => Some("rt_dict_keys"),
            "values" => Some("rt_dict_values"),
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
            _ => None,
        }
        .or(exact_string_bytes_runtime)
        .or(resolved_text_runtime);

        if let Some(rt_fn_name) = bare_rt_redirect {
            if rt_fn_name == "rt_string_len" {
                // byte_len is text-only and accepts exactly the receiver.
                // Do not let a malformed call declare a different runtime ABI.
                if args.len() != 1 {
                    return Err(CompileError::semantic("text.byte_len expects one receiver and no arguments"));
                }
                if vreg_types.get(&args[0]).is_some_and(|ty| {
                    *ty != crate::hir::TypeId::STRING
                        && *ty != crate::hir::TypeId::ANY
                        && *ty != crate::hir::TypeId::UNKNOWN
                }) {
                    return Err(CompileError::semantic("text.byte_len requires a text receiver"));
                }
            }
            let needs_receiver = !matches!(rt_fn_name, "rt_enum_payload" | "rt_enum_payload_tagged" | "rt_enum_check_discriminant");
            if needs_receiver && args.is_empty() {
                return Err(crate::error::factory::llvm_build_failed(
                    "rt redirect call",
                    &format!("missing receiver for runtime redirect {}", rt_fn_name),
                ));
            }
            if matches!(rt_fn_name, "rt_len" | "rt_array_len")
                && self.compile_inline_len(dest, args, vreg_map, builder, rt_fn_name == "rt_array_len")?
            {
                return Ok(());
            }
            let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = Vec::new();
            for (arg_idx, arg) in args.iter().enumerate() {
                let mut val = self.get_vreg(arg, vreg_map)?;
                // args[0] is the receiver; the membership needle / `rt_get` index (args[1])
                // must be boxed to match the tagged store — see
                // llvm_rt_arg_is_tagged_value (functions.rs).
                if super::llvm_rt_arg_is_tagged_value(rt_fn_name, arg_idx, vreg_types.get(arg).copied()) {
                    val = self.build_wrap_membership_needle(*arg, val, vreg_types, builder, module)?;
                }
                let casted = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
                arg_vals.push(casted.into());
            }
            let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
                arg_vals.iter().map(|_| i64_type.into()).collect();
            // FAM freestanding push ABI: rt_array_push returns the possibly
            // realloc-moved header (i64), not a bool — declare the import to
            // match or a captured return reads a truncated bool.
            let fam_push_returns_header = self.target.array_push_returns_header();
            let returns_bool = matches!(
                rt_fn_name,
                "rt_array_clear" | "rt_array_reverse" | "rt_array_sort" | "rt_index_set"
            ) || (rt_fn_name == "rt_array_push" && !fam_push_returns_header);
            let fn_type = if returns_bool {
                self.context_ref().bool_type().fn_type(&param_types, false)
            } else {
                i64_type.fn_type(&param_types, false)
            };
            let rt_func = module
                .get_function(rt_fn_name)
                .unwrap_or_else(|| module.add_function(rt_fn_name, fn_type, None));
            let call_site = builder
                .build_call(rt_func, &arg_vals, "rt_redirect")
                .map_err(|e| crate::error::factory::llvm_build_failed("rt redirect call", &e))?;
            if let Some(d) = dest {
                if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                    let ret_val = if returns_bool {
                        self.coerce_value_to_type(ret_val, Some(i64_type.into()), builder)?
                    } else {
                        ret_val
                    };
                    vreg_map.insert(d, ret_val);
                } else {
                    vreg_map.insert(d, i64_type.const_int(0, false).into());
                }
            }
            return Ok(());
        }

        let qualified_name = func_name_raw.replace("_dot_", ".");
        if let Some(dot_pos) = qualified_name.rfind('.') {
            let method = &qualified_name[dot_pos + 1..];

            // Builtin `text` statics. Without this the call fell through with
            // its dotted name (`text.from_char_code` / `text.from_bytes`), which
            // no runtime defines: the Windows stage-2 links trap-stubbed both
            // (2026-09-25). Route to the canonical runtime ABI -- the same
            // targets the pure-Simple backend uses (core_codegen.spl).
            if &qualified_name[..dot_pos] == "text"
                && matches!(method, "from_char_code" | "from_bytes")
                && args.len() == 1
            {
                let rt_name = if method == "from_char_code" {
                    "rt_char_from_code"
                } else {
                    "rt_bytes_to_text"
                };
                let arg = self.get_vreg(&args[0], vreg_map)?;
                let arg = self.coerce_value_to_type(arg, Some(i64_type.into()), builder)?;
                let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                let rt_func = module
                    .get_function(rt_name)
                    .unwrap_or_else(|| module.add_function(rt_name, fn_type, None));
                let call_site = builder
                    .build_call(rt_func, &[arg.into()], "text_static")
                    .map_err(|e| crate::error::factory::llvm_build_failed("text static builtin call", &e))?;
                if let Some(d) = dest {
                    if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                        vreg_map.insert(d, ret_val);
                    }
                }
                return Ok(());
            }

            if matches!(method, "min" | "max") && args.len() >= 2 {
                let is_unsigned = matches!(
                    vreg_types.get(&args[0]).copied(),
                    Some(
                        crate::hir::TypeId::U8
                            | crate::hir::TypeId::U16
                            | crate::hir::TypeId::U32
                            | crate::hir::TypeId::U64
                    )
                ) || matches!(
                    vreg_types.get(&args[1]).copied(),
                    Some(
                        crate::hir::TypeId::U8
                            | crate::hir::TypeId::U16
                            | crate::hir::TypeId::U32
                            | crate::hir::TypeId::U64
                    )
                );
                let lhs = self.get_vreg(&args[0], vreg_map)?;
                let rhs = self.get_vreg(&args[1], vreg_map)?;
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
                    .build_int_compare(pred, lhs, rhs, "call_int_minmax_cmp")
                    .map_err(|e| crate::error::factory::llvm_build_failed("qualified int min/max compare", &e))?;
                let selected = builder
                    .build_select(cmp, lhs, rhs, "call_int_minmax_select")
                    .map_err(|e| crate::error::factory::llvm_build_failed("qualified int min/max select", &e))?;
                if let Some(d) = dest {
                    vreg_map.insert(d, selected);
                }
                return Ok(());
            }

            if matches!(method, "chr" | "to_char") && !args.is_empty() {
                let recv = self.get_vreg(&args[0], vreg_map)?;
                let code_type = self.context_ref().i64_type();
                let recv = self.coerce_value_to_type(recv, Some(code_type.into()), builder)?;
                let fn_type = i64_type.fn_type(&[code_type.into()], false);
                let rt_func = module
                    .get_function("text_dot_from_char_code")
                    .unwrap_or_else(|| module.add_function("text_dot_from_char_code", fn_type, None));
                let call_site = builder
                    .build_call(rt_func, &[recv.into()], "qualified_text_dot_from_char_code")
                    .map_err(|e| {
                        crate::error::factory::llvm_build_failed("qualified text_dot_from_char_code call", &e)
                    })?;
                if let Some(d) = dest {
                    if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                        vreg_map.insert(d, ret_val);
                    }
                }
                return Ok(());
            }

            if matches!(method, "ord" | "codepoint" | "code_point") && args.len() == 1 {
                let recv = self.get_vreg(&args[0], vreg_map)?;
                let recv = self.coerce_value_to_type(recv, Some(i64_type.into()), builder)?;
                let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                let rt_func = module
                    .get_function("rt_string_char_code_at")
                    .unwrap_or_else(|| module.add_function("rt_string_char_code_at", fn_type, None));
                let zero = i64_type.const_zero();
                let call_site = builder
                    .build_call(rt_func, &[recv.into(), zero.into()], "qualified_ord")
                    .map_err(|e| crate::error::factory::llvm_build_failed("qualified ord call", &e))?;
                if let Some(d) = dest {
                    if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                        vreg_map.insert(d, ret_val);
                    }
                }
                return Ok(());
            }

            let qualified_rt_redirect: Option<&str> = match method {
                "starts_with" => Some("rt_string_starts_with"),
                "ends_with" => Some("rt_string_ends_with"),
                "contains" | "contains_key" | "has_key" | "has" => Some("rt_contains"),
                "split" => Some("rt_string_split"),
                "bytes" => Some("rt_string_bytes"),
                "chars" => Some("rt_string_chars"),
                "lines" | "split_lines" => Some("rt_string_lines"),
                // Same alias groups as the Cranelift table and the
                // MethodCallStatic table in functions.rs. `partition` is
                // TEXT-ONLY (the array partition takes a predicate — different
                // arity and shape); the predicates return i64 0/1.
                "partition" => Some("rt_string_partition"),
                "rpartition" => Some("rt_string_rpartition"),
                "is_digit" | "is_numeric" => Some("rt_string_is_digit"),
                "is_alpha" | "is_alphabetic" => Some("rt_string_is_alpha"),
                "is_alphanumeric" | "is_alnum" => Some("rt_string_is_alnum"),
                "is_whitespace" => Some("rt_string_is_whitespace"),
                // "strip"/"trimmed" synonyms for "trim" — the qualified
                // (`str.strip`) path had no entry, leaving the Stage-4 macOS
                // final link with undefined `_str.strip` (2026-09-07).
                "trim" | "trimmed" | "strip" => Some("rt_string_trim"),
                "trim_start" => Some("rt_string_trim_start"),
                "trim_end" => Some("rt_string_trim_end"),
                "repeat" => Some("lib__common__string_core__str_repeat"),
                "replace" => Some("rt_string_replace"),
                "to_upper" | "upper" => Some("rt_string_to_upper"),
                "to_lower" | "lower" => Some("rt_string_to_lower"),
                "char_at" => Some("rt_string_char_at"),
                // Receiver-polymorphic; see emitter.rs. Routing `at` to the
                // string-only `rt_string_char_at` made every `[T].at(i)` read
                // as absent under LLVM. `rt_at` dispatches on the receiver.
                "at" => Some("rt_at"),
                "char_code_at" => Some("rt_string_char_code_at"),
                "byte_at" => Some("rt_string_byte_at"),
                "to_text" | "to_string" | "str" => Some("rt_to_string"),
                "to_int" | "to_i64" => Some("rt_string_to_int"),
                "parse_int" | "parse_i32" | "parse_i64" => Some("rt_string_parse_int"),
                "to_float" | "to_f64" | "parse_float" | "parse_f64" | "parse_f64_safe" => Some("rt_string_to_float"),
                "concat" => Some("rt_string_concat"),
                "rfind" | "last_index_of" => Some("rt_string_rfind"),
                "push" => Some("rt_array_push"),
                "pop" => Some("rt_array_pop"),
                "sum" => Some("rt_array_sum"),
                "sort" => Some("rt_array_sort"),
                "reverse" => Some("rt_array_reverse"),
                "clear" => Some("rt_clear"),
                "reserve" => Some("rt_array_reserve"),
                "slice" => Some("rt_slice_text_bytes"),
                "len" => Some("rt_len"),
                "get" if super::llvm_get_owner_is_array(&qualified_name) => Some("rt_at"),
                "get" => Some("rt_get"),
                "set" => Some("rt_index_set"),
                "keys" => Some("rt_dict_keys"),
                "values" => Some("rt_dict_values"),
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
                "is_ok" | "is_err" => Some("rt_enum_check_variant"),
                _ => None,
            };

            if method == "merge" && args.len() == 2 {
                let recv = self.get_vreg(&args[0], vreg_map)?;
                let recv = self.coerce_value_to_type(recv, Some(i64_type.into()), builder)?;
                let other = self.get_vreg(&args[1], vreg_map)?;
                let other = self.coerce_value_to_type(other, Some(i64_type.into()), builder)?;

                let len_type = i64_type.fn_type(&[i64_type.into()], false);
                let len_func = module
                    .get_function("rt_len")
                    .unwrap_or_else(|| module.add_function("rt_len", len_type, None));
                let len_call = builder
                    .build_call(len_func, &[other.into()], "array_merge_len")
                    .map_err(|e| crate::error::factory::llvm_build_failed("array merge len call", &e))?;
                let count = len_call.try_as_basic_value().basic().ok_or_else(|| {
                    crate::error::factory::llvm_build_failed("array merge len value", "rt_len returned no value")
                })?;

                let merge_type = self
                    .context_ref()
                    .bool_type()
                    .fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
                let merge_func = module
                    .get_function("rt_array_extend_i64")
                    .unwrap_or_else(|| module.add_function("rt_array_extend_i64", merge_type, None));
                builder
                    .build_call(
                        merge_func,
                        &[recv.into(), other.into(), count.into()],
                        "array_merge_extend",
                    )
                    .map_err(|e| crate::error::factory::llvm_build_failed("array merge extend call", &e))?;
                if let Some(d) = dest {
                    vreg_map.insert(d, recv);
                }
                return Ok(());
            }

            if super::super::qualified_runtime_method_owner_is_builtin(func_name_raw) {
                if let Some(rt_fn_name) = qualified_rt_redirect {
                    let expected_arity = qualified_runtime_arity(method, rt_fn_name);
                    if expected_arity == Some(args.len()) {
                        if matches!(rt_fn_name, "rt_len" | "rt_array_len")
                            && self.compile_inline_len(dest, args, vreg_map, builder, rt_fn_name == "rt_array_len")?
                        {
                            return Ok(());
                        }
                        let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = Vec::new();
                        for (arg_idx, arg) in args.iter().enumerate() {
                            let mut val = self.get_vreg(arg, vreg_map)?;
                            // args[0] is the receiver; the membership needle / `rt_get` index
                            // (args[1]) must be boxed to match the tagged store —
                            // see llvm_rt_arg_is_tagged_value (functions.rs).
                            if super::llvm_rt_arg_is_tagged_value(rt_fn_name, arg_idx, vreg_types.get(arg).copied()) {
                                val = self.build_wrap_membership_needle(*arg, val, vreg_types, builder, module)?;
                            }
                            let casted = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
                            arg_vals.push(casted.into());
                        }
                        let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
                            arg_vals.iter().map(|_| i64_type.into()).collect();
                        // FAM freestanding push ABI: rt_array_push returns the
                        // possibly realloc-moved header (i64), not a bool.
                        let fam_push_returns_header = self.target.array_push_returns_header();
                        let returns_bool = matches!(
                            rt_fn_name,
                            "rt_array_clear"
                                | "rt_array_reserve"
                                | "rt_array_reverse"
                                | "rt_array_sort"
                                | "rt_index_set"
                                | "rt_contains"
                                | "rt_is_none"
                                | "rt_is_none_variant"
                                | "rt_is_some"
                                | "rt_is_present"
                                | "rt_enum_check_discriminant"
                                | "rt_enum_check_variant"
                                | "rt_struct_check_type"
                        ) || (rt_fn_name == "rt_array_push" && !fam_push_returns_header);
                        let fn_type = if returns_bool {
                            self.context_ref().bool_type().fn_type(&param_types, false)
                        } else {
                            i64_type.fn_type(&param_types, false)
                        };
                        let rt_func = module
                            .get_function(rt_fn_name)
                            .unwrap_or_else(|| module.add_function(rt_fn_name, fn_type, None));
                        let call_site = builder
                            .build_call(rt_func, &arg_vals, "qualified_rt_redirect")
                            .map_err(|e| crate::error::factory::llvm_build_failed("qualified rt redirect call", &e))?;
                        if let Some(d) = dest {
                            if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                                let ret_val = if returns_bool {
                                    self.coerce_value_to_type(ret_val, Some(i64_type.into()), builder)?
                                } else {
                                    ret_val
                                };
                                vreg_map.insert(d, ret_val);
                            } else {
                                vreg_map.insert(d, i64_type.const_int(0, false).into());
                            }
                        }
                        return Ok(());
                    }
                }
            }
        }

        // Resolve through use_map/import_map before declaring (matches Cranelift behavior)
        let resolved_dotted = resolved_name.replace("_dot_", ".");
        let raw_dotted = func_name_raw.replace("_dot_", ".");
        let direct_method_name = resolved_dotted
            .rsplit('.')
            .next()
            .or_else(|| raw_dotted.rsplit('.').next());

        if let Some(method_name) = direct_method_name {
            if matches!(method_name, "unwrap" | "unwrap_err") && args.len() == 1 {
                // See the redirect table above: `rt_enum_payload` returns NIL
                // for a FLAT nullable, so `.unwrap()` must go to
                // `rt_unwrap_or_trap`. `unwrap_err` keeps the raw reader.
                let tagged_enum = !self.target.is_baremetal() && !self.target.is_wasm();
                let helper = if method_name == "unwrap" { if tagged_enum { "rt_unwrap_or_trap_tagged" } else { "rt_unwrap_or_trap" } } else if tagged_enum { "rt_enum_payload_tagged" } else { "rt_enum_payload" };
                let rt_func = module.get_function(helper).unwrap_or_else(|| {
                    let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                    module.add_function(helper, fn_type, None)
                });
                let recv = self.get_vreg(&args[0], vreg_map)?;
                let recv = self.coerce_value_to_type(recv, Some(i64_type.into()), builder)?;
                let call_site = builder
                    .build_call(rt_func, &[recv.into()], "direct_enum_payload")
                    .map_err(|e| crate::error::factory::llvm_build_failed("direct enum payload call", &e))?;
                if let Some(d) = dest {
                    if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                        vreg_map.insert(d, ret_val);
                    } else {
                        vreg_map.insert(d, i64_type.const_int(0, false).into());
                    }
                }
                return Ok(());
            }

            if matches!(method_name, "is_ok" | "is_err") && args.len() == 1 {
                let rt_func = module.get_function("rt_enum_check_variant").unwrap_or_else(|| {
                    let fn_type = self
                        .context_ref()
                        .bool_type()
                        .fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
                    module.add_function("rt_enum_check_variant", fn_type, None)
                });
                let recv = self.get_vreg(&args[0], vreg_map)?;
                let recv = self.coerce_value_to_type(recv, Some(i64_type.into()), builder)?;
                let variant = if method_name == "is_ok" { "Ok" } else { "Err" };
                let enum_id = i64_type.const_zero();
                // Untyped receiver: MIR already lowered typed (incl. user-enum)
                // receivers with the owner's index, so this is builtin Result (#6953).
                let disc = i64_type
                    .const_int(crate::hir::builtin_owner_discriminant("Result", variant).unwrap_or(0) as u64, false);
                let call_site = builder
                    .build_call(rt_func, &[recv.into(), enum_id.into(), disc.into()], "direct_enum_variant")
                    .map_err(|e| crate::error::factory::llvm_build_failed("direct enum variant call", &e))?;
                if let Some(d) = dest {
                    if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                        let ret_val = self.coerce_value_to_type(ret_val, Some(i64_type.into()), builder)?;
                        vreg_map.insert(d, ret_val);
                    } else {
                        vreg_map.insert(d, i64_type.const_int(0, false).into());
                    }
                }
                return Ok(());
            }
        }

        // A BARE leaf name carries no owner type. Accepting a same-named free
        // function for it is only safe when the arity agrees; otherwise the
        // callee reads arguments the call site never passed. `max` is the
        // measured shape: a zero-arg `T.max()` leaf binding to the free
        // `fn max(a: i64, b: i64)`. Only rejected when the module also holds a
        // real `Owner.<leaf>` method, i.e. the name is recognisably a method
        // leaf rather than an ordinary free-function call with defaults.
        // doc/08_tracking/bug/stage3_selfhost_segv_bare_leaf_bytes_hijacked_to_pointersize_bytes_2026-08-09.md
        let bare_leaf = !func_name_raw.contains('.') && !func_name_raw.contains("_dot_");
        let bare_leaf_arity_ok = |f: &inkwell::values::FunctionValue<'static>, name: &str| {
            !bare_leaf
                || name != func_name_raw
                || f.get_type().get_param_types().len() == args.len()
                || !module_has_method_leaf(module, func_name_raw)
        };
        let lookup_guarded = |name: &str| module.get_function(name).filter(|f| bare_leaf_arity_ok(f, name));
        // A call mangle_mir bound to this unit's OWN body (`<prefix>__rt_*`,
        // todo 927 / todo 1112 / TODO 1384) must reach that body, not the
        // prefix-stripped runtime symbol an earlier call or pre-declaration created.
        let own_variant_body = (func_name_raw != sffi_name
            && (crate::mir::VARIANT_TESTS.contains(&sffi_name)
                || self.bodied_functions.borrow().contains(func_name_raw)))
            .then(|| lookup_guarded(func_name_raw))
            .flatten();
        // Get or declare the called function (with suffix matching safety net)
        let called_func = own_variant_body
            .or_else(|| lookup_guarded(sffi_name))
            .or_else(|| lookup_guarded(resolved_name))
            .or_else(|| lookup_guarded(&resolved_dotted))
            .or_else(|| lookup_guarded(func_name_raw))
            // `raw_dotted == func_name_raw` for a bare leaf, so an unguarded
            // lookup here would simply re-find what `exact_bare` just rejected.
            .or_else(|| lookup_guarded(&raw_dotted))
            .or_else(|| {
                // Suffix matching: scan module for functions ending with ".{func_name}"
                //
                // VERIFIED. This scan keys on the LEAF NAME ONLY, so every symbol
                // ending in `.<leaf>` collides regardless of receiver type, and
                // taking the shortest hit unverified is a wrong-callee MISCOMPILE
                // rather than a safety net (`text.bytes()` -> `PointerSize.bytes`,
                // a constant-8 accessor whose result was then used as a pointer:
                // Stage-3 SIGSEGV at si_addr 0x10). Beyond the STRING-receiver
                // builtin guard below, a candidate must now also agree on ARITY,
                // and on OWNER whenever the receiver's type is a known primitive.
                // If verification leaves nothing, resolution FAILS CLOSED: the
                // call falls through to the declare path and surfaces as a loud
                // undefined symbol instead of silent garbage.
                let suffix_name = if raw_dotted != func_name_raw {
                    raw_dotted.as_str()
                } else {
                    func_name_raw
                };
                let suffix = format!(".{}", suffix_name);
                let recv_primitive = args
                    .first()
                    .and_then(|r| vreg_types.get(r).copied())
                    .and_then(super::primitive_type_symbol_name);
                let mut func_opt = module.get_first_function();
                let mut best: Option<inkwell::values::FunctionValue> = None;
                while let Some(f) = func_opt {
                    let name = f.get_name().to_string_lossy();
                    if name.ends_with(&suffix) {
                        if receiver_is_exact_string && !super::super::string_receiver_suffix_candidate_is_builtin(&name)
                        {
                            func_opt = f.get_next_function();
                            continue;
                        }
                        // Arity must agree exactly (receiver included).
                        if f.get_type().get_param_types().len() != args.len() {
                            func_opt = f.get_next_function();
                            continue;
                        }
                        // Owner must be the receiver's type when that is known.
                        if let Some(recv) = recv_primitive {
                            let owner_ok = name
                                .strip_suffix(&suffix)
                                .is_some_and(|head| suffix_owner_matches(head, recv));
                            if !owner_ok && !name.starts_with("rt_") {
                                func_opt = f.get_next_function();
                                continue;
                            }
                        }
                        if best
                            .as_ref()
                            .map_or(true, |b| name.len() < b.get_name().to_bytes().len())
                        {
                            best = Some(f);
                        }
                    }
                    func_opt = f.get_next_function();
                }
                best
            })
            .or_else(|| {
                // Split at underscores right-to-left: "tokens_push" → try ".push"
                // A candidate is only accepted when its name contains the prefix part.
                // This prevents extern fn names like "c_pcimgr_init" from matching a
                // local method "CNvmeBlockAdapter.init" via the bare suffix "init" when
                // no prefix relationship exists.
                for (i, _) in func_name_raw.match_indices('_').rev() {
                    let method = &func_name_raw[i + 1..];
                    if method.is_empty() {
                        continue;
                    }
                    let suffix = format!(".{}", method);
                    let prefix_part = func_name_raw[..i].to_lowercase();
                    let mut func_opt = module.get_first_function();
                    let mut best: Option<inkwell::values::FunctionValue> = None;
                    while let Some(f) = func_opt {
                        let name = f.get_name().to_string_lossy();
                        if name.ends_with(&suffix) {
                            if receiver_is_exact_string
                                && !super::super::string_receiver_suffix_candidate_is_builtin(&name)
                            {
                                func_opt = f.get_next_function();
                                continue;
                            }
                            let has_prefix = prefix_part.is_empty() || name.to_lowercase().contains(&prefix_part);
                            if !has_prefix {
                                func_opt = f.get_next_function();
                                continue;
                            }
                            let dominated = best.as_ref().map_or(true, |b| {
                                let bname = b.get_name().to_string_lossy();
                                let best_has = bname.to_lowercase().contains(&prefix_part);
                                (has_prefix && !best_has) || (has_prefix == best_has && name.len() < bname.len())
                            });
                            if dominated {
                                best = Some(f);
                            }
                        }
                        func_opt = f.get_next_function();
                    }
                    if best.is_some() {
                        return best;
                    }
                }
                None
            })
            .unwrap_or_else(|| {
                let context = self.context_ref();
                let i8_type = context.i8_type();
                let i32_type = context.i32_type();
                if sffi_name == "rt_string_data" {
                    self.declare_rt_string_data(module)
                } else if sffi_name == "rt_string_new" {
                    self.declare_rt_string_new(module)
                } else if let Some(spec) = crate::codegen::runtime_sffi::spec_for_target(&self.target, sffi_name) {
                    // An `F64` slot is a C `double`: declared as a word, the argument
                    // travels in an integer register while the callee reads a float
                    // register (`rt_cranelift_fconst` got every constant as garbage).
                    // The same holds for an `F64` return (`sqrt(1.25)` gave 1.25).
                    // Scope: `I64`/`F64` params, `I64`/`F64` return. See
                    // doc/08_tracking/bug/seed_llvm_extern_f64_param_passed_in_integer_register_2026-12-01.md
                    let f64_as_double = {
                        use cranelift_codegen::ir::types::{F64, I64};
                        self.runtime_int_type().get_bit_width() == 64
                            && spec.returns.len() == 1
                            && (spec.returns[0] == F64
                                || (spec.returns[0] == I64 && spec.params.iter().any(|ty| *ty == F64)))
                            && spec.params.iter().all(|ty| *ty == I64 || *ty == F64)
                    };
                    let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> = spec
                        .params
                        .iter()
                        .map(|ty| {
                            if *ty == cranelift_codegen::ir::types::I8 {
                                i8_type.into()
                            } else if *ty == cranelift_codegen::ir::types::I16 {
                                context.i16_type().into()
                            } else if *ty == cranelift_codegen::ir::types::I32 {
                                i32_type.into()
                            } else if f64_as_double && *ty == cranelift_codegen::ir::types::F64 {
                                context.f64_type().into()
                            } else {
                                i64_type.into()
                            }
                        })
                        .collect();
                    let fn_type = match spec.returns {
                        [] => context.void_type().fn_type(&param_types, false),
                        [ret] if *ret == cranelift_codegen::ir::types::I8 => i8_type.fn_type(&param_types, false),
                        [ret] if *ret == cranelift_codegen::ir::types::I16 => context.i16_type().fn_type(&param_types, false),
                        [ret] if *ret == cranelift_codegen::ir::types::I32 => i32_type.fn_type(&param_types, false),
                        [ret] if f64_as_double && *ret == cranelift_codegen::ir::types::F64 => {
                            context.f64_type().fn_type(&param_types, false)
                        }
                        _ => i64_type.fn_type(&param_types, false),
                    };
                    module.add_function(sffi_name, fn_type, None)
                } else {
                    let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
                        args.iter().map(|_| i64_type.into()).collect();
                    let fn_type = i64_type.fn_type(&param_types, false);
                    // Declare using `resolved_name` (the already-correct,
                    // fully-mangled cross-module symbol), NOT `resolved_dotted`.
                    // Every prior lookup in this chain already tried the dotted
                    // spelling and failed to find it IN-MODULE (expected: the
                    // real definition lives in a different LLVM module/.o and
                    // must be an extern declaration) -- reaching here means "no
                    // RUNTIME_FUNCS spec matched", not "the dotted spelling was
                    // ever confirmed correct". Blindly declaring `resolved_dotted`
                    // corrupted any real symbol that merely CONTAINS "_dot_" as
                    // ordinary text (e.g. `cosine_from_dot_and_magnitudes` ->
                    // `cosine_from.and_magnitudes`), producing an undefined
                    // symbol at the Stage-4 macOS final link (2026-09-07) even
                    // though the correct name was available the whole time.
                    module.add_function(resolved_name, fn_type, None)
                }
            });

        // Collect argument values as i64
        let mut raw_arg_vals: Vec<inkwell::values::IntValue> = Vec::new();
        for arg in args.iter() {
            let val = self.get_vreg(arg, vreg_map)?;
            let casted = self.coerce_value_to_type(val, Some(i64_type.into()), builder)?;
            raw_arg_vals.push(casted.into_int_value());
        }

        // Non-inlined position-indexed array runtime calls take a signed `int64_t`
        // index (where negative values count from the end). MIR skips
        // `position_of_index` for calls that Cranelift inlines with an unsigned
        // bounds check; when LLVM emits those as C runtime calls instead, clamp
        // a u64 index >= 2^60 past the end here so it never wraps negative.
        if matches!(
            sffi_name,
            "rt_typed_words_u32_at"
                | "rt_typed_words_u64_at"
                | "rt_typed_words_i64_at"
                | "rt_array_get"
                | "rt_array_get_text"
                | "rt_typed_words_u32_set"
                | "rt_typed_words_u64_set"
                | "rt_array_set"
                | "rt_array_set_text"
        ) && args.len() >= 2
            && vreg_types.get(&args[1]).copied() == Some(crate::hir::TypeId::U64)
        {
            if let Some(idx) = raw_arg_vals.get_mut(1) {
                let below = i64_type.const_int((1u64 << 60) - 1, false);
                let low = builder
                    .build_and(*idx, below, "u64_pos_low")
                    .map_err(|e| crate::error::factory::llvm_build_failed("u64 pos low", &e))?;
                let moved = builder
                    .build_right_shift(*idx, i64_type.const_int(4, false), false, "u64_pos_shr")
                    .map_err(|e| crate::error::factory::llvm_build_failed("u64 pos shr", &e))?;
                let high = i64_type.const_int(0xFu64 << 56, false);
                let top = builder
                    .build_and(moved, high, "u64_pos_top")
                    .map_err(|e| crate::error::factory::llvm_build_failed("u64 pos top", &e))?;
                *idx = builder
                    .build_or(low, top, "u64_pos")
                    .map_err(|e| crate::error::factory::llvm_build_failed("u64 pos or", &e))?;
            }
        }

        // Native scalar booleans are raw 0/1, while values obtained from a
        // runtime container may still carry RuntimeValue tags (true = 11,
        // false = 19). rt_value_bool accepts an unboxed C boolean: preserve
        // raw inputs and decode tagged inputs at this explicit boxing boundary.
        if sffi_name == "rt_value_bool" {
            if let Some(value) = raw_arg_vals.first_mut() {
                let is_tagged_false = builder
                    .build_int_compare(
                        IntPredicate::EQ,
                        *value,
                        i64_type.const_int(19, false),
                        "bool_is_false_tag",
                    )
                    .map_err(|e| crate::error::factory::llvm_build_failed("compare false bool tag", &e))?;
                let without_false_tag = builder
                    .build_select(is_tagged_false, i64_type.const_zero(), *value, "bool_without_false_tag")
                    .map_err(|e| crate::error::factory::llvm_build_failed("normalize false bool tag", &e))?
                    .into_int_value();
                let is_tagged_true = builder
                    .build_int_compare(
                        IntPredicate::EQ,
                        *value,
                        i64_type.const_int(11, false),
                        "bool_is_true_tag",
                    )
                    .map_err(|e| crate::error::factory::llvm_build_failed("compare true bool tag", &e))?;
                *value = builder
                    .build_select(
                        is_tagged_true,
                        i64_type.const_int(1, false),
                        without_false_tag,
                        "bool_raw",
                    )
                    .map_err(|e| crate::error::factory::llvm_build_failed("normalize true bool tag", &e))?
                    .into_int_value();
            }
        }

        // Expand text RuntimeValue arguments to (ptr, len) pairs for SFFI calls.
        // This handles the ABI mismatch between Simple (text = RuntimeValue i64)
        // and Rust SFFI (text = *const u8 + u64 len).
        let mut freed_text_copies: Vec<inkwell::values::BasicValueEnum<'static>> = Vec::new();
        let arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> =
            if let Some(text_indices) = crate::codegen::instr::calls::boxed_text_arg_indices(sffi_name) {
                let rt_string_data = self.declare_rt_string_data(module);
                let rt_string_len = module.get_function("rt_string_len").unwrap_or_else(|| {
                    module.add_function("rt_string_len", i64_type.fn_type(&[i64_type.into()], false), None)
                });
                let rt_string_new = self.declare_rt_string_new(module);
                let mut boxed = Vec::with_capacity(raw_arg_vals.len());
                for (i, val) in raw_arg_vals.iter().enumerate() {
                    if text_indices.contains(&i) {
                        let ptr = builder
                            .build_call(rt_string_data, &[(*val).into()], "boxed_text_ptr")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_data", &e))?
                            .try_as_basic_value()
                            .basic()
                            .unwrap();
                        let len = builder
                            .build_call(rt_string_len, &[(*val).into()], "boxed_text_len")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_len", &e))?
                            .try_as_basic_value()
                            .basic()
                            .unwrap()
                            .into_int_value();
                        let value = builder
                            .build_call(rt_string_new, &[ptr.into(), len.into()], "boxed_text_value")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_new", &e))?
                            .try_as_basic_value()
                            .basic()
                            .unwrap();
                        if crate::codegen::instr::calls::boxed_text_copy_freed_after_call(sffi_name) {
                            freed_text_copies.push(value);
                        }
                        boxed.push(value.into());
                    } else {
                        boxed.push((*val).into());
                    }
                }
                boxed
            } else if let Some(text_indices) = crate::codegen::instr::calls::process_c_runtime_arg_indices(sffi_name)
                .map(|(indices, _)| indices)
                .or_else(|| crate::codegen::instr::calls::text_arg_indices(sffi_name))
            {
                let rt_string_data = self.declare_rt_string_data(module);
                let rt_string_len = module.get_function("rt_string_len").unwrap_or_else(|| {
                    let fn_type = i64_type.fn_type(&[i64_type.into()], false);
                    module.add_function("rt_string_len", fn_type, None)
                });
                let mut expanded = Vec::with_capacity(raw_arg_vals.len() + text_indices.len());
                for (i, val) in raw_arg_vals.iter().enumerate() {
                    if text_indices.contains(&i) {
                        // Expand text RuntimeValue to (ptr, len)
                        let ptr_call = builder
                            .build_call(rt_string_data, &[(*val).into()], "str_ptr")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_data", &e))?;
                        let ptr_val = ptr_call
                            .try_as_basic_value()
                            .basic()
                            .unwrap_or_else(|| i64_type.const_int(0, false).into());
                        let len_call = builder
                            .build_call(rt_string_len, &[(*val).into()], "str_len")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_len", &e))?;
                        let len_val = len_call
                            .try_as_basic_value()
                            .basic()
                            .unwrap_or_else(|| i64_type.const_int(0, false).into());
                        expanded.push(ptr_val.into());
                        expanded.push(len_val.into());
                    } else {
                        expanded.push((*val).into());
                    }
                }
                expanded
            } else {
                raw_arg_vals.iter().map(|v| (*v).into()).collect()
            };

        // Check if declared param count matches expanded arg count
        let declared_param_types = called_func.get_type().get_param_types();
        let declared_params = declared_param_types.len();
        let typed = Self::ptr_arg_needs_typed_call(&declared_param_types, &arg_vals);
        let call_site = if called_func.get_call_conventions() == 64 {
            self.build_system_abi_call(called_func, &arg_vals, builder, "call")?
        } else if declared_params != arg_vals.len() || typed {
            // Arity mismatch or a real pointer arg vs a word param: call through a
            // fn type built from the actual args (pointers stay pointers).
            let fn_type = if typed {
                self.call_type_from_args(called_func.get_type(), &arg_vals)
            } else {
                let param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
                    arg_vals.iter().map(|_| i64_type.into()).collect();
                i64_type.fn_type(&param_types, false)
            };
            let fn_ptr = called_func.as_global_value().as_pointer_value();
            builder
                .build_indirect_call(fn_type, fn_ptr, &arg_vals, "call")
                .map_err(|e| crate::error::factory::llvm_build_failed("indirect call (arity)", &e))?
        } else {
            let mut adapted_args = Vec::with_capacity(arg_vals.len());
            for (arg, target_ty) in arg_vals.into_iter().zip(declared_param_types) {
                let value = inkwell::values::BasicValueEnum::try_from(arg)
                    .map_err(|_| CompileError::semantic("metadata value used as a runtime call argument"))?;
                let target_ty = inkwell::types::BasicTypeEnum::try_from(target_ty)
                    .map_err(|_| CompileError::semantic("metadata type used as a runtime call parameter"))?;
                adapted_args.push(self.coerce_value_to_type(value, Some(target_ty), builder)?.into());
            }
            builder
                .build_call(called_func, &adapted_args, "call")
                .map_err(|e| crate::error::factory::llvm_build_failed("call", &e))?
        };

        // A call-site convention that differs from the callee's miscompiles
        // silently (stdcall `@abi("system")` externs declare cc 64).
        call_site.set_call_convention(called_func.get_call_conventions());
        self.free_boxed_text_copies(module, builder, &freed_text_copies)?;

        // Store result if there's a destination
        if let Some(d) = dest {
            if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                let ret_val = self.widen_system_abi_return(&called_func, ret_val, builder)?;
                // rt_pool_join returns the task's raw i64 result (runtime_pool.c
                // rt_pool_join; a boxed closure's tagged return is unboxed by the
                // pool, PR #5507). A `<< 3` here turned `7` into `56`. No tagging
                // shift, matching Cranelift, whose
                // `tag_runtime_pool_join_result` defaults to false and is
                // forced false for native-project builds.
                let mut final_ret = self.ptr_result_to_word(ret_val, builder)?;
                if crate::codegen::instr::calls::returns_tagged_bool(sffi_name) {
                    let i8_type = self.context_ref().i8_type();
                    let rt_value_as_bool = module.get_function("rt_value_as_bool").unwrap_or_else(|| {
                        module.add_function("rt_value_as_bool", i8_type.fn_type(&[i64_type.into()], false), None)
                    });
                    let bool_i8 = builder
                        .build_call(rt_value_as_bool, &[ret_val.into()], "tagged_bool_raw")
                        .map_err(|e| crate::error::factory::llvm_build_failed("rt_value_as_bool", &e))?
                        .try_as_basic_value()
                        .basic()
                        .ok_or_else(|| CompileError::semantic("rt_value_as_bool returned void"))?
                        .into_int_value();
                    final_ret = builder
                        .build_int_z_extend(bool_i8, i64_type, "tagged_bool_i64")
                        .map_err(|e| crate::error::factory::llvm_build_failed("zext tagged_bool", &e))?
                        .into();
                }
                vreg_map.insert(d, final_ret);
            } else {
                let default_val = i64_type.const_int(0, false);
                vreg_map.insert(d, default_val.into());
            }
        }

        Ok(())
    }

    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn compile_indirect_call(
        &self,
        dest: Option<crate::mir::VReg>,
        callee: crate::mir::VReg,
        param_types: &[crate::hir::TypeId],
        return_type: &crate::hir::TypeId,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<(), CompileError> {
        use crate::hir::TypeId;

        let i8_type = self.context_ref().i8_type();
        let i8_ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let rv_type = self.runtime_int_type();

        let callee_val = self.get_vreg(&callee, vreg_map)?;
        let callee_rv = self.coerce_value_to_type(callee_val, Some(rv_type.into()), builder)?;
        let callee_int = callee_rv.into_int_value();

        let parent = builder
            .get_insert_block()
            .and_then(|block| block.get_parent())
            .ok_or_else(|| CompileError::semantic("indirect call has no enclosing function"))?;

        // Uniform RuntimeClosure dispatch first: `rt_closure_func_ptr` returns
        // the `$boxed` entry for every `rt_closure_new` closure/function value
        // (and 0 for non-closures such as `extern fn` direct records).
        let closure_func_ptr_fn = self.declare_rt_closure_func_ptr(module);
        let rt_fn_call = builder
            .build_call(closure_func_ptr_fn, &[callee_rv.into()], "rt_closure_fn_i64")
            .map_err(|e| crate::error::factory::llvm_build_failed("rt_closure_func_ptr call", &e))?;
        let rt_fn_i64 = rt_fn_call
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| CompileError::semantic("rt_closure_func_ptr returned void"))?
            .into_int_value();
        let is_rt_closure = builder
            .build_int_compare(IntPredicate::NE, rt_fn_i64, rv_type.const_zero(), "is_rt_closure")
            .map_err(|e| crate::error::factory::llvm_build_failed("compare rt_closure_func_ptr", &e))?;

        let rt_closure_block = self.context_ref().append_basic_block(parent, "call_rt_closure");
        let legacy_check_block = self.context_ref().append_basic_block(parent, "call_legacy_check");
        let legacy_valid_block = self.context_ref().append_basic_block(parent, "call_legacy_valid");
        let direct_block = self.context_ref().append_basic_block(parent, "call_direct");
        let closure_block = self.context_ref().append_basic_block(parent, "call_closure");
        let legacy_null_block = self.context_ref().append_basic_block(parent, "call_legacy_null");
        let merge_block = self.context_ref().append_basic_block(parent, "call_result");

        builder
            .build_conditional_branch(is_rt_closure, rt_closure_block, legacy_check_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("branch closure kind", &e))?;

        // --- Branch 1: Registered RuntimeClosure pointing to `$boxed` entry ---
        builder.position_at_end(rt_closure_block);
        let rt_fn_ptr = builder
            .build_int_to_ptr(rt_fn_i64, i8_ptr_type, "rt_fn_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("int_to_ptr rt_fn", &e))?;
        let mut boxed_arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = vec![callee_rv.into()];
        let mut boxed_param_tys: Vec<inkwell::types::BasicMetadataTypeEnum> = vec![rv_type.into()];
        for (i, arg) in args.iter().enumerate() {
            let raw = self.get_vreg(arg, vreg_map)?;
            let ty = param_types.get(i).copied().unwrap_or(TypeId::ANY);
            let boxed = self.box_closure_boundary_value(raw, ty, builder, module)?;
            boxed_arg_vals.push(boxed.into());
            boxed_param_tys.push(rv_type.into());
        }
        let boxed_fn_type = rv_type.fn_type(&boxed_param_tys, false);
        let rt_call = builder
            .build_indirect_call(boxed_fn_type, rt_fn_ptr, &boxed_arg_vals, "rt_closure_call")
            .map_err(|e| crate::error::factory::llvm_build_failed("rt closure call", &e))?;
        let rt_unboxed = if dest.is_some() && *return_type != TypeId::VOID {
            let tagged = rt_call
                .try_as_basic_value()
                .basic()
                .unwrap_or_else(|| rv_type.const_zero().into());
            self.unbox_closure_boundary_value(tagged, *return_type, builder, module)?
        } else {
            rv_type.const_zero().into()
        };
        let rt_exit_block = builder
            .get_insert_block()
            .unwrap_or(rt_closure_block);
        builder
            .build_unconditional_branch(merge_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("merge rt closure call", &e))?;

        // --- Branch 2: Legacy direct-fn record (`rt_alloc([fn_ptr, 0x5344_4952_4543_5446])`) ---
        builder.position_at_end(legacy_check_block);
        let non_zero = builder
            .build_int_compare(IntPredicate::NE, callee_int, rv_type.const_zero(), "legacy_non_null")
            .map_err(|e| crate::error::factory::llvm_build_failed("compare legacy non_null", &e))?;
        let tag_bits = builder
            .build_and(callee_int, rv_type.const_int(0x7, false), "legacy_tag_bits")
            .map_err(|e| crate::error::factory::llvm_build_failed("and tag bits", &e))?;
        let is_aligned = builder
            .build_int_compare(IntPredicate::EQ, tag_bits, rv_type.const_zero(), "legacy_aligned")
            .map_err(|e| crate::error::factory::llvm_build_failed("compare legacy aligned", &e))?;
        let valid_legacy = builder
            .build_and(non_zero, is_aligned, "valid_legacy_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("and valid legacy", &e))?;
        builder
            .build_conditional_branch(valid_legacy, legacy_valid_block, legacy_null_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("branch legacy ptr", &e))?;

        builder.position_at_end(legacy_valid_block);
        let base_ptr = builder
            .build_int_to_ptr(callee_int, i8_ptr_type, "legacy_base_ptr")
            .map_err(|e| crate::error::factory::llvm_build_failed("int_to_ptr legacy", &e))?;
        let ptr_slot_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let offset_zero = self.context_ref().i32_type().const_int(0, false);
        let fn_ptr_slot = unsafe { builder.build_gep(i8_type, base_ptr, &[offset_zero], "fn_ptr_slot") }
            .map_err(|e| crate::error::factory::llvm_build_failed("gep", &e))?;
        let fn_ptr_slot_cast = builder
            .build_pointer_cast(fn_ptr_slot, ptr_slot_type, "fn_ptr_slot_cast")
            .map_err(|e| crate::error::factory::llvm_cast_failed("cast fn slot ptr", &e))?;
        let func_ptr = builder
            .build_load(i8_ptr_type, fn_ptr_slot_cast, "loaded_func")
            .map_err(|e| crate::error::factory::llvm_build_failed("load", &e))?
            .into_pointer_value();

        let mut arg_vals: Vec<inkwell::values::BasicMetadataValueEnum> = vec![callee_rv.into()];
        for arg in args {
            let val = self.get_vreg(arg, vreg_map)?;
            let casted = self.coerce_value_to_type(val, Some(rv_type.into()), builder)?;
            arg_vals.push(casted.into());
        }
        let llvm_param_types: Vec<inkwell::types::BasicMetadataTypeEnum> =
            (0..(1 + args.len())).map(|_| rv_type.into()).collect();
        let fn_type = if *return_type == TypeId::VOID {
            self.context_ref().void_type().fn_type(&llvm_param_types, false)
        } else {
            rv_type.fn_type(&llvm_param_types, false)
        };

        let marker_ptr = unsafe {
            builder.build_gep(
                i8_type,
                base_ptr,
                &[self.context_ref().i32_type().const_int(8, false)],
                "call_marker_ptr",
            )
        }
        .map_err(|e| crate::error::factory::llvm_build_failed("gep marker", &e))?;
        let marker = builder
            .build_load(rv_type, marker_ptr, "call_marker")
            .map_err(|e| crate::error::factory::llvm_build_failed("load marker", &e))?
            .into_int_value();
        let is_direct = builder
            .build_int_compare(
                IntPredicate::EQ,
                marker,
                rv_type.const_int(0x5344_4952_4543_5446, false),
                "is_direct_function",
            )
            .map_err(|e| crate::error::factory::llvm_build_failed("compare marker", &e))?;
        builder
            .build_conditional_branch(is_direct, direct_block, closure_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("branch callable kind", &e))?;

        builder.position_at_end(direct_block);
        let direct_type = match fn_type.get_return_type() {
            Some(result) => result.fn_type(&llvm_param_types[1..], false),
            None => self.context_ref().void_type().fn_type(&llvm_param_types[1..], false),
        };
        let direct_call = builder
            .build_indirect_call(direct_type, func_ptr, &arg_vals[1..], "direct_call")
            .map_err(|e| crate::error::factory::llvm_build_failed("direct function call", &e))?;
        builder
            .build_unconditional_branch(merge_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("merge direct call", &e))?;

        builder.position_at_end(closure_block);
        let closure_call = builder
            .build_indirect_call(fn_type, func_ptr, &arg_vals, "closure_call")
            .map_err(|e| crate::error::factory::llvm_build_failed("closure call", &e))?;
        builder
            .build_unconditional_branch(merge_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("merge closure call", &e))?;

        builder.position_at_end(legacy_null_block);
        builder
            .build_unconditional_branch(merge_block)
            .map_err(|e| crate::error::factory::llvm_build_failed("merge null call", &e))?;

        builder.position_at_end(merge_block);
        if let Some(d) = dest {
            if *return_type == TypeId::VOID {
                vreg_map.insert(d, rv_type.const_zero().into());
            } else {
                let direct_result = direct_call
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| rv_type.const_zero().into());
                let closure_result = closure_call
                    .try_as_basic_value()
                    .basic()
                    .unwrap_or_else(|| rv_type.const_zero().into());
                let null_result: inkwell::values::BasicValueEnum = rv_type.const_zero().into();
                let phi = builder
                    .build_phi(rv_type, "call_value")
                    .map_err(|e| crate::error::factory::llvm_build_failed("call result phi", &e))?;
                phi.add_incoming(&[
                    (&rt_unboxed, rt_exit_block),
                    (&direct_result, direct_block),
                    (&closure_result, closure_block),
                    (&null_result, legacy_null_block),
                ]);
                vreg_map.insert(d, phi.as_basic_value());
            }
        }

        Ok(())
    }

    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn compile_interp_call(
        &self,
        dest: Option<crate::mir::VReg>,
        func_name: &str,
        args: &[crate::mir::VReg],
        vreg_map: &mut VRegMap,
        vreg_types: &super::VRegTypes,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<(), CompileError> {
        // Call interpreter bridge function rt_interp_call
        let i64_type = self.runtime_int_type();
        let i8_type = self.context_ref().i8_type();
        let i8_ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());
        let slot_bytes = (i64_type.get_bit_width() / 8) as u64;

        let interp_call = self.declare_rt_interp_call(module);

        // Create string constant for function name
        let name_bytes = func_name.as_bytes();
        let name_const = self.context_ref().const_string(name_bytes, false);
        let name_global = module.add_global(name_const.get_type(), None, "func_name");
        name_global.set_initializer(&name_const);
        name_global.set_constant(true);
        name_global.set_linkage(inkwell::module::Linkage::Private);
        let name_ptr = name_global.as_pointer_value();
        let name_len = i64_type.const_int(name_bytes.len() as u64, false);

        let argc = i64_type.const_int(args.len() as u64, false);
        let argv = if args.is_empty() {
            i8_ptr_type.const_null()
        } else {
            let alloc_fn_type = i64_type.fn_type(&[i64_type.into()], false);
            let alloc_fn = module
                .get_function("rt_alloc")
                .unwrap_or_else(|| module.add_function("rt_alloc", alloc_fn_type, None));
            let total_bytes = i64_type.const_int(args.len() as u64 * slot_bytes, false);
            let alloc_call = builder
                .build_call(alloc_fn, &[total_bytes.into()], "interp_argv_alloc")
                .map_err(|e| crate::error::factory::llvm_build_failed("rt_alloc call", &e))?;
            let argv_raw = alloc_call
                .try_as_basic_value()
                .basic()
                .ok_or_else(|| crate::error::factory::llvm_build_failed("rt_alloc result", &"missing return value"))?
                .into_int_value();
            let argv_ptr = builder
                .build_int_to_ptr(argv_raw, i8_ptr_type, "interp_argv_ptr")
                .map_err(|e| crate::error::factory::llvm_build_failed("int_to_ptr", &e))?;

            for (index, arg) in args.iter().enumerate() {
                let mut value = self.get_vreg(arg, vreg_map)?;

                // Box scalar arguments using rt_value_* helpers (NaN-box encoding)
                // to match Cranelift's implementation and avoid interpreter corruption
                if let Some(arg_type) = vreg_types.get(arg).copied() {
                    use crate::hir::TypeId;
                    match arg_type {
                        TypeId::BOOL => {
                            // Call rt_value_bool to box boolean
                            let bool_fn_type = i64_type.fn_type(&[i64_type.into()], false);
                            let bool_fn = module
                                .get_function("rt_value_bool")
                                .unwrap_or_else(|| module.add_function("rt_value_bool", bool_fn_type, None));
                            let call_result = builder
                                .build_call(bool_fn, &[value.into()], "boxed_bool")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_value_bool call", &e))?;
                            value = call_result.try_as_basic_value().basic().ok_or_else(|| {
                                crate::error::factory::llvm_build_failed(
                                    "rt_value_bool result",
                                    &"missing return value",
                                )
                            })?;
                        }
                        TypeId::I8 | TypeId::I16 | TypeId::I32 => {
                            // Sign-extend to i64, then call rt_value_int
                            let extended = builder
                                .build_int_s_extend(value.into_int_value(), i64_type, "sext_arg")
                                .map_err(|e| crate::error::factory::llvm_build_failed("sext", &e))?;
                            let int_fn_type = i64_type.fn_type(&[i64_type.into()], false);
                            let int_fn = module
                                .get_function("rt_value_int")
                                .unwrap_or_else(|| module.add_function("rt_value_int", int_fn_type, None));
                            let call_result = builder
                                .build_call(int_fn, &[extended.into()], "boxed_int")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_value_int call", &e))?;
                            value = call_result.try_as_basic_value().basic().ok_or_else(|| {
                                crate::error::factory::llvm_build_failed("rt_value_int result", &"missing return value")
                            })?;
                        }
                        TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::CHAR => {
                            // Zero-extend to i64, then call rt_value_int
                            let extended = builder
                                .build_int_z_extend(value.into_int_value(), i64_type, "zext_arg")
                                .map_err(|e| crate::error::factory::llvm_build_failed("zext", &e))?;
                            let int_fn_type = i64_type.fn_type(&[i64_type.into()], false);
                            let int_fn = module
                                .get_function("rt_value_int")
                                .unwrap_or_else(|| module.add_function("rt_value_int", int_fn_type, None));
                            let call_result = builder
                                .build_call(int_fn, &[extended.into()], "boxed_int")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_value_int call", &e))?;
                            value = call_result.try_as_basic_value().basic().ok_or_else(|| {
                                crate::error::factory::llvm_build_failed("rt_value_int result", &"missing return value")
                            })?;
                        }
                        TypeId::I64 | TypeId::U64 => {
                            // Call rt_value_int to box
                            let int_fn_type = i64_type.fn_type(&[i64_type.into()], false);
                            let int_fn = module
                                .get_function("rt_value_int")
                                .unwrap_or_else(|| module.add_function("rt_value_int", int_fn_type, None));
                            let call_result = builder
                                .build_call(int_fn, &[value.into()], "boxed_int")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_value_int call", &e))?;
                            value = call_result.try_as_basic_value().basic().ok_or_else(|| {
                                crate::error::factory::llvm_build_failed("rt_value_int result", &"missing return value")
                            })?;
                        }
                        TypeId::F32 | TypeId::F64 => {
                            // Call rt_value_float(double) -> RuntimeValue to box float
                            let f64_type = self.context_ref().f64_type();
                            let f64_val = match value {
                                inkwell::values::BasicValueEnum::FloatValue(fv) if fv.get_type() == f64_type => fv,
                                inkwell::values::BasicValueEnum::FloatValue(fv) => builder
                                    .build_float_ext(fv, f64_type, "interp_fext")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("float_ext", &e))?,
                                _ => self
                                    .coerce_value_to_type(value, Some(f64_type.into()), builder)?
                                    .into_float_value(),
                            };
                            let float_fn_type = i64_type.fn_type(&[f64_type.into()], false);
                            let float_fn = module
                                .get_function("rt_value_float")
                                .unwrap_or_else(|| module.add_function("rt_value_float", float_fn_type, None));
                            let call_result = builder
                                .build_call(float_fn, &[f64_val.into()], "boxed_float")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_value_float call", &e))?;
                            value = call_result.try_as_basic_value().basic().ok_or_else(|| {
                                crate::error::factory::llvm_build_failed(
                                    "rt_value_float result",
                                    &"missing return value",
                                )
                            })?;
                        }
                        _ => {
                            // For unknown types, store raw (matches Cranelift fallthrough)
                        }
                    }
                }

                // Coerce to i64 if needed (for non-boxed types or fallthrough)
                let casted = self.coerce_value_to_type(value, Some(i64_type.into()), builder)?;
                let offset = self
                    .context_ref()
                    .i32_type()
                    .const_int((index as u64) * slot_bytes, false);
                let slot_ptr = unsafe { builder.build_gep(i8_type, argv_ptr, &[offset], "interp_argv_slot") }
                    .map_err(|e| crate::error::factory::llvm_build_failed("gep", &e))?;
                let typed_ptr = builder
                    .build_pointer_cast(
                        slot_ptr,
                        self.context_ref().ptr_type(inkwell::AddressSpace::default()),
                        "interp_argv_typed_ptr",
                    )
                    .map_err(|e| crate::error::factory::llvm_cast_failed("cast argv ptr", &e))?;
                builder
                    .build_store(typed_ptr, casted)
                    .map_err(|e| crate::error::factory::llvm_build_failed("store", &e))?;
            }

            argv_ptr
        };

        let call_args = [name_ptr.into(), name_len.into(), argc.into(), argv.into()];

        let call_site = builder
            .build_call(interp_call, &call_args, "interp_call")
            .map_err(|e| crate::error::factory::llvm_build_failed("call", &e))?;

        if let Some(d) = dest {
            if let Some(ret_val) = call_site.try_as_basic_value().basic() {
                vreg_map.insert(d, ret_val);
            } else {
                let default_val = self.runtime_int_type().const_int(0, false);
                vreg_map.insert(d, default_val.into());
            }
        }

        Ok(())
    }

    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn compile_interp_eval(
        &self,
        dest: crate::mir::VReg,
        expr_index: usize,
        vreg_map: &mut VRegMap,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<(), CompileError> {
        // Call interpreter to evaluate expression by index
        let i64_type = self.runtime_int_type();

        // Declare rt_interp_eval if not exists
        let interp_eval = module.get_function("rt_interp_eval").unwrap_or_else(|| {
            let fn_type = i64_type.fn_type(&[i64_type.into()], false);
            module.add_function("rt_interp_eval", fn_type, None)
        });

        let expr_index_val = i64_type.const_int(expr_index as u64, true);
        let call_site = builder
            .build_call(interp_eval, &[expr_index_val.into()], "eval")
            .map_err(|e| crate::error::factory::llvm_build_failed("call", &e))?;

        if let Some(ret_val) = call_site.try_as_basic_value().basic() {
            vreg_map.insert(dest, ret_val);
        } else {
            let default_val = self.runtime_int_type().const_int(0, false);
            vreg_map.insert(dest, default_val.into());
        }

        Ok(())
    }
}

#[cfg(all(test, feature = "llvm"))]
mod tests {
    use crate::codegen::llvm::LlvmBackend;
    use crate::hir::TypeId as T;
    use crate::mir::{MirFunction, MirInst, MirModule, Terminator, VReg};
    use simple_common::target::Target;
    use simple_parser::ast::Visibility;

    fn interp_call_function(name: &str) -> MirFunction {
        let mut func = MirFunction::new(name.to_string(), T::I64, Visibility::Public);
        func.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(0), value: 42 });
        func.blocks[0].instructions.push(MirInst::InterpCall {
            dest: Some(VReg(1)),
            func_name: "complex_fn".to_string(),
            args: vec![VReg(0)],
            boxed_result: false,
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        func
    }

    fn assert_interp_call_abi(ir: &str) {
        assert!(
            ir.contains("declare i64 @rt_interp_call(ptr, i64, i64, ptr)"),
            "rt_interp_call must match the C prototype (pointer name, pointer argv): {ir}"
        );
        assert!(!ir.contains("func_name_ptr"), "name pointer must not be ptrtoint'd: {ir}");
    }

    /// rt_interp_call's name is a real C pointer: on i686 Windows it must be
    /// `ptr` (32-bit), not the 64-bit RuntimeValue word.
    #[test]
    fn interp_call_i686_windows_pointer_params() {
        let backend = LlvmBackend::new(Target::parse("i686-pc-windows-gnu").unwrap()).unwrap();
        backend.create_module("interp_i686").unwrap();
        backend.compile_function(&interp_call_function("test")).unwrap();

        assert_interp_call_abi(&backend.get_ir().unwrap());
        backend.verify().unwrap();
    }

    /// `compile()` pre-declares codegen-root runtime functions before any
    /// function body is lowered; that declaration must be the one the
    /// InterpCall site calls, or module verification rejects the call.
    #[test]
    fn interp_call_agrees_with_predeclared_runtime_function() {
        use crate::codegen::backend_trait::NativeBackend;

        let mut backend = LlvmBackend::new(Target::parse("x86_64-unknown-linux-gnu").unwrap()).unwrap();
        let mut mir_module = MirModule::new();
        mir_module.name = Some("interp_predeclared".to_string());
        mir_module.functions.push(interp_call_function("main"));

        // compile() runs the pre-declare pass and verifies the module.
        backend.compile(&mir_module).unwrap();
        assert_interp_call_abi(&backend.get_ir().unwrap());
    }

    fn string_literal_function(name: &str, value: &str) -> MirFunction {
        let mut func = MirFunction::new(name.to_string(), T::I64, Visibility::Public);
        func.blocks[0].instructions.push(MirInst::ConstString {
            dest: VReg(0),
            value: value.to_string(),
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(0)));
        func
    }

    fn assert_string_literal_abi(ir: &str) {
        assert!(
            ir.contains("declare i64 @rt_string_new_literal(ptr, i64)"),
            "rt_string_new_literal bytes must be a real pointer: {ir}"
        );
        assert!(!ir.contains("ptrtoint"), "literal pointer must not be ptrtoint'd: {ir}");
    }

    /// i686 printed "" for `print "hello i686"`: the literal pointer went out
    /// as a 64-bit word, so the 32-bit callee read `len` from the pointer's
    /// zero high half. Covers the pre-declare pass and both literal shapes.
    #[test]
    fn string_literal_i686_windows_pointer_param() {
        use crate::codegen::backend_trait::NativeBackend;

        for value in ["hello i686", ""] {
            let mut backend = LlvmBackend::new(Target::parse("i686-pc-windows-gnu").unwrap()).unwrap();
            let mut mir_module = MirModule::new();
            mir_module.name = Some("strlit_i686".to_string());
            mir_module.functions.push(string_literal_function("main", value));
            backend.compile(&mir_module).unwrap();
            assert_string_literal_abi(&backend.get_ir().unwrap());
        }
    }

    /// Text args to SFFI runtime fns expand to `(ptr, len)`. On i686 the
    /// pointer must stay a 4-byte `ptr` all the way to the callee: an i64
    /// `rt_string_data` return reads garbage EDX, and an i64 call slot shifts
    /// `len` (same shape as the empty-print literal bug).
    #[test]
    fn direct_rt_string_data_and_new_calls_verify_on_i686() {
        use crate::mir::CallTarget;
        let backend = LlvmBackend::new(Target::parse("i686-pc-windows-gnu").unwrap()).unwrap();
        backend.create_module("direct_str_i686").unwrap();
        let mut func = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
        let b = &mut func.blocks[0].instructions;
        b.push(MirInst::ConstString { dest: VReg(0), value: "hi".to_string() });
        b.push(MirInst::Call { dest: Some(VReg(1)), target: CallTarget::from_name("rt_string_data"), args: vec![VReg(0)] });
        b.push(MirInst::ConstInt { dest: VReg(2), value: 2 });
        b.push(MirInst::Call { dest: Some(VReg(3)), target: CallTarget::from_name("rt_string_new"), args: vec![VReg(1), VReg(2)] });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(3)));
        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_string_new(ptr %"), "{ir}");
        backend.verify().unwrap();
    }

    /// todo 878: `rt_string_builder_push` copies the pushed bytes, so the boxed
    /// text copy made for it is freed right after the call, as in the
    /// cranelift lane. Other boxed callees keep their copy.
    #[test]
    fn boxed_text_copy_freed_after_builder_push_only() {
        use crate::codegen::backend_trait::NativeBackend;
        use crate::mir::CallTarget;
        let lines_after = |callee: &str| -> Vec<String> {
            let mut backend = LlvmBackend::new(Target::parse("x86_64-unknown-linux-gnu").unwrap()).unwrap();
            let mut func = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
            let b = &mut func.blocks[0].instructions;
            b.push(MirInst::ConstInt { dest: VReg(0), value: 0 });
            b.push(MirInst::ConstString { dest: VReg(1), value: "éé".to_string() });
            b.push(MirInst::Call { dest: None, target: CallTarget::from_name(callee), args: vec![VReg(0), VReg(1)] });
            b.push(MirInst::ConstInt { dest: VReg(2), value: 0 });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(2)));
            let mut mir_module = MirModule::new();
            mir_module.name = Some("boxed_free".to_string());
            mir_module.functions.push(func);
            backend.compile(&mir_module).unwrap();
            let ir = backend.get_ir().unwrap();
            let main = ir
                .split("define")
                .find(|d| d.contains("@main("))
                .unwrap_or_else(|| panic!("{ir}"))
                .to_string();
            let at = main
                .find(&format!("@{callee}("))
                .unwrap_or_else(|| panic!("no {callee} call: {main}"));
            main[at..].lines().map(str::to_string).collect()
        };
        let push = lines_after("rt_string_builder_push");
        // The freed value is the `rt_string_new` copy (named `boxed_text_value`),
        // never the caller's own string.
        let freed = push
            .iter()
            .any(|l| l.contains("call") && l.contains("@rt_string_free(i64 %boxed_text_value"));
        assert!(freed, "{push:?}");
        let pty = lines_after("rt_pty_write");
        assert!(!pty.iter().any(|l| l.contains("@rt_string_free(")), "{pty:?}");
    }

    #[test]
    fn text_arg_expansion_i686_windows_passes_real_pointer() {
        use crate::mir::CallTarget;

        let backend = LlvmBackend::new(Target::parse("i686-pc-windows-gnu").unwrap()).unwrap();
        backend.create_module("textarg_i686").unwrap();
        let mut func = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
        func.blocks[0].instructions.push(MirInst::ConstString {
            dest: VReg(0),
            value: "hi".to_string(),
        });
        func.blocks[0].instructions.push(MirInst::Call {
            dest: None,
            target: CallTarget::from_name("rt_println_str"),
            args: vec![VReg(0)],
        });
        func.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(1), value: 0 });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();

        assert!(
            ir.contains("declare ptr @rt_string_data(i64)"),
            "rt_string_data returns a real pointer: {ir}"
        );
        let call = ir
            .lines()
            .find(|l| l.contains("call") && l.contains("rt_println_str"))
            .unwrap_or_else(|| panic!("no rt_println_str call: {ir}"));
        assert!(call.contains("(ptr %"), "expanded text ptr must be passed as ptr: {call}\n{ir}");
        backend.verify().unwrap();
    }

    fn system_abi_module() -> (MirModule, MirFunction) {
        use crate::mir::CallTarget;
        let mut func = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
        func.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(0), value: 10 });
        func.blocks[0].instructions.push(MirInst::Call {
            dest: None,
            target: CallTarget::from_name("Sleep"),
            args: vec![VReg(0)],
        });
        func.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(1)),
            target: CallTarget::from_name("GetLastError"),
            args: vec![],
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        let mut mir = MirModule::new();
        mir.functions = vec![func.clone()];
        for name in ["Sleep", "GetLastError"] {
            mir.extern_fn_names.insert(name.to_string());
        }
        mir.extern_system_abi.insert("Sleep".to_string(), (vec![T::U32], T::VOID));
        mir.extern_system_abi.insert("GetLastError".to_string(), (vec![], T::U32));
        (mir, func)
    }

    #[test]
    fn system_abi_extern_is_stdcall_with_real_types_on_i686_windows() {
        let backend = LlvmBackend::new(Target::parse("i686-pc-windows-gnu").unwrap()).unwrap();
        backend.create_module("system_abi_i686").unwrap();
        let (mir, func) = system_abi_module();
        backend.declare_system_abi_externs(&mir).unwrap();
        backend.declare_globals(&mir);
        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();

        assert!(ir.contains("declare x86_stdcallcc void @Sleep(i32)"), "{ir}");
        assert!(ir.contains("declare x86_stdcallcc i32 @GetLastError()"), "{ir}");
        let sleep_call = ir
            .lines()
            .find(|l| l.contains("call") && l.contains("@Sleep("))
            .unwrap_or_else(|| panic!("no Sleep call: {ir}"));
        assert!(sleep_call.contains("x86_stdcallcc"), "{sleep_call}");
        let err_call = ir
            .lines()
            .find(|l| l.contains("call") && l.contains("@GetLastError("))
            .unwrap_or_else(|| panic!("no GetLastError call: {ir}"));
        assert!(err_call.contains("x86_stdcallcc i32 @GetLastError()"), "{err_call}");
        assert!(ir.contains("zext i32"), "u32 return must be zero-extended: {ir}");
        assert!(!ir.contains("@Sleep.1") && !ir.contains("@GetLastError.1"), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn system_abi_extern_is_plain_c_on_x86_64_windows() {
        let ir_for = |with_abi: bool| {
            let backend = LlvmBackend::new(Target::parse("x86_64-pc-windows-gnu").unwrap()).unwrap();
            backend.create_module("system_abi_x64").unwrap();
            let (mut mir, func) = system_abi_module();
            if !with_abi {
                mir.extern_system_abi.clear();
            }
            backend.declare_system_abi_externs(&mir).unwrap();
            backend.declare_globals(&mir);
            backend.compile_function(&func).unwrap();
            backend.verify().unwrap();
            backend.get_ir().unwrap()
        };
        let with_abi = ir_for(true);
        assert!(!with_abi.contains("x86_stdcallcc"), "no-op off x86 windows: {with_abi}");
        let sorted = |s: &str| {
            let mut l: Vec<String> = s.lines().map(str::to_string).collect();
            l.sort();
            l
        };
        // vreg alloca order is HashMap-driven, so compare the line multiset.
        assert_eq!(sorted(&with_abi), sorted(&ir_for(false)), "extern_system_abi must not change x86_64 IR");
    }

    #[test]
    fn system_abi_method_call_path_is_stdcall_with_truncated_args() {
        use crate::mir::CallTarget;
        let backend = LlvmBackend::new(Target::parse("i686-pc-windows-gnu").unwrap()).unwrap();
        backend.create_module("system_abi_mcall").unwrap();
        let mut func = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
        func.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(0), value: 10 });
        func.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(1)),
            receiver: VReg(0),
            func_name: "SleepEx2".to_string(),
            args: vec![],
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
        let mut mir = MirModule::new();
        mir.functions = vec![func.clone()];
        mir.extern_fn_names.insert("SleepEx2".to_string());
        mir.extern_system_abi.insert("SleepEx2".to_string(), (vec![T::U32], T::U32));
        backend.declare_system_abi_externs(&mir).unwrap();
        backend.declare_globals(&mir);
        backend.compile_function(&func).unwrap();
        let ir = backend.get_ir().unwrap();
        let call = ir
            .lines()
            .find(|l| l.contains("= call ") && l.contains("@SleepEx2("))
            .unwrap_or_else(|| panic!("no SleepEx2 call: {ir}"));
        assert!(call.contains("x86_stdcallcc i32 @SleepEx2(i32 "), "{call}\n{ir}");
        assert!(ir.contains("trunc i64"), "i64 word arg must be truncated to i32: {ir}");
        assert!(ir.contains("zext i32"), "u32 return widened: {ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn system_abi_arity_mismatch_is_a_compile_error() {
        use crate::mir::CallTarget;
        let backend = LlvmBackend::new(Target::parse("i686-pc-windows-gnu").unwrap()).unwrap();
        backend.create_module("system_abi_arity").unwrap();
        let (mir, _) = system_abi_module();
        let mut func = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
        func.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(0), value: 10 });
        func.blocks[0].instructions.push(MirInst::Call {
            dest: None,
            target: CallTarget::from_name("Sleep"),
            args: vec![VReg(0), VReg(0)],
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(0)));
        backend.declare_system_abi_externs(&mir).unwrap();
        backend.declare_globals(&mir);
        let err = backend.compile_function(&func).expect_err("stdcall arity mismatch must fail");
        assert!(err.to_string().contains("Sleep"), "{err}");
    }

    #[test]
    fn system_abi_rejects_non_scalar_param_and_return_types() {
        let backend = LlvmBackend::new(Target::parse("i686-pc-windows-gnu").unwrap()).unwrap();
        backend.create_module("system_abi_text").unwrap();
        for (params, ret) in [(vec![T::STRING], T::VOID), (vec![], T::STRING), (vec![T::ANY], T::I32)] {
            let mut mir = MirModule::new();
            mir.extern_fn_names.insert("PutsLike".to_string());
            mir.extern_system_abi.insert("PutsLike".to_string(), (params, ret));
            let err = backend
                .declare_system_abi_externs(&mir)
                .expect_err("non-scalar system extern type must be rejected");
            assert!(err.to_string().contains("PutsLike"), "{err}");
        }
    }

    /// `InterpCall` with an `f64` argument must declare `rt_value_float(double)`
    /// (matching `BoxFloat` and `runtime.h:424`), never `rt_value_float(i64)` /
    /// `rt_value_float(i32)`.
    #[test]
    fn interp_call_f64_arg_uses_double_rt_value_float_signature() {
        use simple_common::target::{TargetArch, TargetOS};

        for (target, expected_decl) in [
            (
                Target::new(TargetArch::Riscv32, TargetOS::SimpleOS),
                "declare i32 @rt_value_float(double)",
            ),
            (
                Target::parse("x86_64-unknown-linux-gnu").unwrap(),
                "declare i64 @rt_value_float(double)",
            ),
        ] {
            let backend = LlvmBackend::new(target).unwrap();
            backend.create_module("interp_f64").unwrap();

            let mut func = MirFunction::new("test_f64".to_string(), T::I64, Visibility::Public);
            func.blocks[0].instructions.push(MirInst::ConstFloat { dest: VReg(0), value: 3.25 });
            func.blocks[0].instructions.push(MirInst::BoxFloat { dest: VReg(1), value: VReg(0) });
            func.blocks[0].instructions.push(MirInst::InterpCall {
                dest: Some(VReg(2)),
                func_name: "float_sink".to_string(),
                args: vec![VReg(0)],
                boxed_result: false,
            });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(2)));

            backend.compile_function(&func).unwrap();
            let ir = backend.get_ir().unwrap();
            assert!(ir.contains(expected_decl), "expected `{expected_decl}` in IR:\n{ir}");
            backend.verify().unwrap();
        }
    }

    /// todo 1112: once the untyped `is_ok` fallback (or a raw call) has
    /// declared the runtime variant test, a call that mangle_mir bound to this
    /// unit's OWN body (`m__rt_*`, todo 927) must still reach that body, not
    /// the prefix-stripped runtime symbol. Covers all three `VARIANT_TESTS`
    /// and both an i64- and a bool-returning own body; failures are collected
    /// so a red run reports every case.
    #[test]
    fn variant_test_call_binds_own_mangled_body_over_runtime() {
        use crate::codegen::backend_trait::NativeBackend;
        use crate::mir::{CallTarget, LocalKind, MirLocal};
        let mut failures: Vec<String> = Vec::new();
        // (runtime name, call that declares the runtime first, its arity)
        for (rt, first_call, arity) in [
            ("rt_enum_check_variant", "is_ok", 3),
            ("rt_is_some", "rt_is_some", 1),
            ("rt_is_none", "rt_is_none", 1),
        ] {
            for ret_bool in [false, true] {
                let own = format!("m__{rt}");
                let ret_ty = if ret_bool { T::BOOL } else { T::I64 };
                let mut body = MirFunction::new(own.clone(), ret_ty, Visibility::Public);
                for i in 0..arity {
                    body.params.push(MirLocal { name: format!("p{i}"), ty: T::I64, kind: LocalKind::Parameter, is_ghost: false });
                }
                let rv = VReg(arity as u32);
                body.blocks[0].instructions.push(if ret_bool {
                    MirInst::ConstBool { dest: rv, value: true }
                } else {
                    MirInst::ConstInt { dest: rv, value: 7 }
                });
                body.blocks[0].terminator = Terminator::Return(Some(rv));

                let mut main = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
                let b = &mut main.blocks[0].instructions;
                b.push(MirInst::ConstInt { dest: VReg(0), value: 0 });
                b.push(MirInst::Call { dest: Some(VReg(1)), target: CallTarget::from_name(first_call), args: vec![VReg(0)] });
                b.push(MirInst::Call { dest: Some(VReg(2)), target: CallTarget::from_name(&own), args: vec![VReg(0); arity] });
                main.blocks[0].terminator = Terminator::Return(Some(VReg(2)));

                // `main` first: its calls are lowered before the own body's definition.
                let mut backend = LlvmBackend::new(Target::parse("x86_64-unknown-linux-gnu").unwrap()).unwrap();
                let mut mir_module = MirModule::new();
                mir_module.name = Some("own_variant_body".to_string());
                mir_module.functions = vec![main, body];
                backend.compile(&mir_module).unwrap();
                if let Err(e) = backend.verify() {
                    failures.push(format!("{rt} bool={ret_bool}: verify failed: {e:?}"));
                    continue;
                }

                let ir = backend.get_ir().unwrap();
                let main_ir = ir.split("define").find(|d| d.contains("@main(")).unwrap_or_else(|| panic!("{ir}"));
                let calls = |callee: &str| main_ir.lines().filter(|l| l.contains("call") && l.contains(callee)).count();
                if calls(&format!("@{rt}(")) != 1 {
                    failures.push(format!("{rt} bool={ret_bool}: expected exactly 1 runtime call: {main_ir}"));
                }
                // The optimiser may inline the own body: then main returns its constant.
                let inlined_ret = if ret_bool { "ret i64 1" } else { "ret i64 7" };
                if calls(&format!("@{own}(")) != 1 && !main_ir.contains(inlined_ret) {
                    failures.push(format!("{rt} bool={ret_bool}: own body must be called: {main_ir}"));
                }
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
    }

    /// Build `main` with v0 = receiver text, v1 = an index, then `inst` -> v2,
    /// and return the emitted IR. `len_index` makes v1 `rt_array_len(v0) - 1`
    /// (an untyped runtime-call result in the LLVM vreg map) instead of `1`.
    fn array_get_ir(label: &str, inst: MirInst, len_index: bool) -> String {
        use crate::mir::CallTarget;
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module(&format!("array_get_{label}")).unwrap();
        let mut func = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
        let body = &mut func.blocks[0].instructions;
        body.push(MirInst::ConstString {
            dest: VReg(0),
            value: "recv".to_string(),
        });
        if len_index {
            body.push(MirInst::Call {
                dest: Some(VReg(3)),
                target: CallTarget::from_name("rt_array_len"),
                args: vec![VReg(0)],
            });
            body.push(MirInst::ConstInt { dest: VReg(4), value: 1 });
            body.push(MirInst::BinOp {
                dest: VReg(1),
                op: crate::hir::BinOp::Sub,
                left: VReg(3),
                right: VReg(4),
            });
        } else {
            body.push(MirInst::ConstInt { dest: VReg(1), value: 1 });
        }
        body.push(inst);
        func.blocks[0].terminator = Terminator::Return(Some(VReg(2)));
        backend.compile_function(&func).unwrap();
        backend.get_ir().unwrap()
    }

    /// `[T].get(i)` is the same operation as `[T].at(i)` (owner decision
    /// 2026-11-09). Both runtimes' `rt_get` read a TAGGED index
    /// (`(idx & 7) == INT`, then `idx >> 3`), while `rt_at` reads a RAW one.
    /// The LLVM backend sent `Array.get` to `rt_get` with the raw i64: index 0
    /// worked, 1..7 answered None, and 8 read element 1
    /// (doc/08_tracking/bug/seed_native_text_array_get_index1_none_2026-12-09.md).
    /// Every statically-Array `get` path must call `rt_at` with the raw
    /// index, including an index that the LLVM vreg map leaves untyped.
    #[test]
    fn array_get_routes_to_raw_index_rt_at_on_every_llvm_dispatch_path() {
        use crate::mir::CallTarget;
        let mut failures = Vec::new();
        for len_index in [false, true] {
            let shapes: Vec<(&str, MirInst)> = vec![
                (
                    "method_call_static",
                    MirInst::MethodCallStatic {
                        dest: Some(VReg(2)),
                        receiver: VReg(0),
                        func_name: "Array.get".to_string(),
                        args: vec![VReg(1)],
                    },
                ),
                (
                    "method_call_static_dot_",
                    MirInst::MethodCallStatic {
                        dest: Some(VReg(2)),
                        receiver: VReg(0),
                        func_name: "Array_dot_get".to_string(),
                        args: vec![VReg(1)],
                    },
                ),
                (
                    "builtin_method",
                    MirInst::BuiltinMethod {
                        dest: Some(VReg(2)),
                        receiver: VReg(0),
                        receiver_type: "Array".to_string(),
                        method: "get".to_string(),
                        args: vec![VReg(1)],
                    },
                ),
                (
                    "qualified_call",
                    MirInst::Call {
                        dest: Some(VReg(2)),
                        target: CallTarget::from_name("Array.get"),
                        args: vec![VReg(0), VReg(1)],
                    },
                ),
            ];
            for (label, inst) in shapes {
                let label = format!("{label}_len{len_index}");
                let ir = array_get_ir(&label, inst, len_index);
                if ir.lines().any(|l| l.contains("call") && l.contains("@rt_get(")) {
                    failures.push(format!("{label}: Array.get still calls tagged-index rt_get\n{ir}"));
                    continue;
                }
                let Some(call) = ir.lines().find(|l| l.contains("call") && l.contains("@rt_at(")) else {
                    failures.push(format!("{label}: no rt_at call\n{ir}"));
                    continue;
                };
                if ir.contains("@rt_value_int(") {
                    failures.push(format!("{label}: rt_at index must stay raw: {call}\n{ir}"));
                }
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
    }

    /// A name-only `get` (receiver type erased) still reaches the
    /// receiver-dispatched `rt_get`, which needs a tagged index: a statically
    /// int index is boxed through `rt_value_int`, as Cranelift's
    /// `box_dict_key` does. See `llvm_rt_arg_is_tagged_value`.
    #[test]
    fn erased_get_boxes_static_int_index_for_rt_get() {
        use crate::mir::CallTarget;
        let shapes: Vec<(&str, MirInst)> = vec![
            (
                "method_call_static",
                MirInst::MethodCallStatic {
                    dest: Some(VReg(2)),
                    receiver: VReg(0),
                    func_name: "get".to_string(),
                    args: vec![VReg(1)],
                },
            ),
            (
                "bare_call",
                MirInst::Call {
                    dest: Some(VReg(2)),
                    target: CallTarget::from_name("get"),
                    args: vec![VReg(0), VReg(1)],
                },
            ),
        ];
        let mut failures = Vec::new();
        for (label, inst) in shapes {
            let ir = array_get_ir(label, inst, false);
            let Some(call) = ir.lines().find(|l| l.contains("call") && l.contains("@rt_get(")) else {
                failures.push(format!("{label}: no rt_get call\n{ir}"));
                continue;
            };
            let Some(boxed) = ir
                .lines()
                .find(|l| l.contains("call") && l.contains("@rt_value_int(i64 "))
            else {
                failures.push(format!("{label}: index not boxed via rt_value_int: {call}\n{ir}"));
                continue;
            };
            let boxed_name = boxed.trim().split(' ').next().unwrap_or("");
            if !call.contains(&format!("i64 {boxed_name})")) {
                failures.push(format!("{label}: rt_get index is not {boxed_name}: {call}\n{ir}"));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
    }

    /// Only an INT index is boxed for `rt_get`, as Cranelift's `box_dict_key`
    /// gates on `key_is_int`. Dict float keys are stored raw
    /// (mir/lower/lowering_expr_method.rs, dict `set`/`insert` arm), so boxing
    /// an f64 key made an erased-receiver `d.get(x)` miss a stored entry.
    #[test]
    fn erased_get_keeps_f64_index_raw_for_rt_get() {
        use crate::mir::CallTarget;
        let shapes: Vec<(&str, MirInst)> = vec![
            (
                "method_call_static",
                MirInst::MethodCallStatic {
                    dest: Some(VReg(2)),
                    receiver: VReg(0),
                    func_name: "get".to_string(),
                    args: vec![VReg(1)],
                },
            ),
            (
                "bare_call",
                MirInst::Call {
                    dest: Some(VReg(2)),
                    target: CallTarget::from_name("get"),
                    args: vec![VReg(0), VReg(1)],
                },
            ),
        ];
        let mut failures = Vec::new();
        for (label, inst) in shapes {
            let backend = LlvmBackend::new(Target::host()).unwrap();
            backend.create_module(&format!("erased_get_f64_{label}")).unwrap();
            let mut func = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
            func.blocks[0].instructions.push(MirInst::ConstString {
                dest: VReg(0),
                value: "recv".to_string(),
            });
            func.blocks[0].instructions.push(MirInst::ConstFloat { dest: VReg(1), value: 1.5 });
            func.blocks[0].instructions.push(inst);
            func.blocks[0].terminator = Terminator::Return(Some(VReg(2)));
            backend.compile_function(&func).unwrap();
            let ir = backend.get_ir().unwrap();
            let Some(call) = ir.lines().find(|l| l.contains("call") && l.contains("@rt_get(")) else {
                failures.push(format!("{label}: no rt_get call\n{ir}"));
                continue;
            };
            if ir.contains("%box_float") || ir.contains("@rt_value_float(") {
                failures.push(format!("{label}: f64 index must reach rt_get raw: {call}\n{ir}"));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
    }

    #[test]
    fn erased_clear_calls_rt_clear_and_returns_i64_result() {
        use super::qualified_runtime_arity;
        use crate::mir::CallTarget;
        assert_eq!(qualified_runtime_arity("clear", "rt_clear"), Some(1));

        let shapes: Vec<(&str, MirInst)> = vec![
            (
                "method_call_static",
                MirInst::MethodCallStatic {
                    dest: Some(VReg(1)),
                    receiver: VReg(0),
                    func_name: "clear".to_string(),
                    args: vec![],
                },
            ),
            (
                "bare_call",
                MirInst::Call {
                    dest: Some(VReg(1)),
                    target: CallTarget::from_name("clear"),
                    args: vec![VReg(0)],
                },
            ),
            (
                "qualified_str_call",
                MirInst::Call {
                    dest: Some(VReg(1)),
                    target: CallTarget::from_name("str.clear"),
                    args: vec![VReg(0)],
                },
            ),
        ];

        let mut failures = Vec::new();
        for (label, inst) in shapes {
            let backend = LlvmBackend::new(Target::host()).unwrap();
            backend.create_module(&format!("erased_clear_{label}")).unwrap();
            let mut func = MirFunction::new("main".to_string(), T::I64, Visibility::Public);
            func.blocks[0].instructions.push(MirInst::ConstString {
                dest: VReg(0),
                value: "abc".to_string(),
            });
            func.blocks[0].instructions.push(inst);
            func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&func).unwrap();
            let ir = backend.get_ir().unwrap();
            if ir.contains("@rt_array_clear") {
                failures.push(format!("{label}: must dispatch to rt_clear, not rt_array_clear\n{ir}"));
                continue;
            }
            let Some(call_line) = ir.lines().find(|l| l.contains("@rt_clear(")) else {
                failures.push(format!("{label}: missing @rt_clear call\n{ir}"));
                continue;
            };
            if !call_line.contains("call i64 @rt_clear(i64 ") {
                failures.push(format!("{label}: rt_clear must have i64 -> i64 ABI, got: {call_line}\n{ir}"));
                continue;
            }
            if !ir.contains("declare i64 @rt_clear(i64)") {
                failures.push(format!("{label}: missing `declare i64 @rt_clear(i64)`\n{ir}"));
                continue;
            }
            let call_lhs = call_line.trim().split(" = ").next().unwrap_or("");
            let expected_store = format!("store i64 {call_lhs}, ptr %v1");
            if call_lhs.is_empty() || !ir.contains(&expected_store) {
                failures.push(format!(
                    "{label}: must store rt_clear result ({call_lhs}) into %v1 (not discard it for receiver)\n{ir}"
                ));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
    }
}
