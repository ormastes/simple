// Tree-walking interpreter for the Simple language.
//
// This module provides runtime interpretation of AST nodes, including:
// - Expression evaluation
// - Statement execution
// - Control flow handling
// - Built-in methods for arrays, dicts, strings, etc.
// - User-defined function and lambda execution
// - Actor/future/generator support

use std::collections::HashMap;

use simple_parser::ast::{ClassDef, FunctionDef};

use crate::aop_config::AopConfig;
use crate::di::DiConfig;
pub use crate::effects::{check_effect_violations, clear_effects_state};
use crate::error::CompileError;
pub use crate::value::BUILTIN_CHANNEL;
use crate::value::{Env, Value};

// Unit system support (SI prefixes, dimensional analysis, constraints)
pub(crate) use crate::interpreter_unit::*;

// State management (thread-local state, execution mode, signal handling)
#[path = "../interpreter_state.rs"]
mod interpreter_state;
pub(crate) use interpreter_state::{
    decode_import_binding_marker, decode_module_namespace_marker, flatten_owner_mangled_name, flatten_owner_source_name, FLATTEN_OWNER_SYMBOL_PREFIX, clear_moved_vars, const_trace, const_trace_target,
    get_aop_config, get_di_config, mark_as_moved, set_aop_config, set_di_config, ExecutionMode,
    debug_call_stack_snapshot, field_access_debug_enabled, note_enum_payload_function, note_enum_payload_function_opt,
};
pub use interpreter_state::{
    AMBIGUOUS_PRIVATE_GLOBAL_MARKER,
    UNLISTED_SELECTIVE_IMPORT_TAG,
    flatten_statement_owner_marker,
    tag_flattened_statement_carrier,
    check_execution_limit,
    clear_interpreter_state,
    get_current_file,
    get_current_node_span,
    get_execution_count,
    get_interpreter_args,
    init_signal_handlers,
    is_debug_mode,
    is_execution_limit_enabled,
    is_interrupted,
    reset_execution_count,
    reset_interrupt,
    set_current_file,
    set_current_node_span,
    set_debug_mode,
    set_execution_limit,
    set_execution_limit_enabled,
    set_interpreter_args,
    // Stack overflow detection
    is_stack_overflow_detection_enabled,
    push_call_depth,
    recursion_depth_budget,
    set_max_recursion_depth,
    set_stack_overflow_detection_enabled,
    reset_recursion_depth,
    RecursionGuard,
    // Timeout detection
    is_timeout_exceeded,
    reset_timeout,
    timeout_limit_secs,
};
pub(crate) use interpreter_state::{
    ACTOR_INBOX, ACTOR_OUTBOX, ACTOR_SPAWNER, AOP_CONFIG, BASE_UNIT_DIMENSIONS, BDD_REGISTRY_CONTEXTS,
    BDD_REGISTRY_GROUPS, BDD_REGISTRY_SHARED, BITFIELDS, BLANKET_IMPL_METHODS, BLOCK_SCOPED_ENUMS,
    BlockEnumScopeGuard, enter_block_enum_scope, in_local_block_scope, insert_block_global_enum,
    insert_block_scoped_enum,
    COMPOUND_UNIT_DIMENSIONS, CONST_NAMES, CONTEXT_OBJECT, CONTEXT_VAR_NAME, CURRENT_FILE, DI_CONFIG, DI_SINGLETONS,
    EXECUTION_MODE, EXTERN_FUNCTIONS, extern_link_target, extern_link_target_of, is_extern_alias, record_extern_reexport, register_extern_decl, GENERATOR_YIELDS, GLOBAL_ENUMS, GLOBAL_IMPL_METHODS, IMMUTABLE_MODULE_GLOBALS, IMMUTABLE_VARS,
    IN_IMMUTABLE_FN_METHOD, INTERFACE_BINDINGS, INTERPRETER_ARGS, INTERRUPT_REQUESTED, MACRO_DEFINITION_ORDER,
    MODULE_ENV_BY_OWNER, MODULE_GLOBALS, MODULE_GLOBAL_BINDINGS_BY_OWNER, MODULE_GLOBALS_BY_OWNER,
    MODULE_GLOBALS_INITIAL_BY_OWNER, MOVED_VARS, SI_BASE_UNITS, USER_SI_BASE_UNITS, USER_UNIT_SUFFIX_TO_FAMILY,
    TIMEOUT_EXCEEDED, TRAIT_IMPLS, TRAITS, MIXINS, UNIT_FAMILY_ARITHMETIC, UNIT_FAMILY_CONVERSIONS,
    UNIT_SUFFIX_TO_FAMILY, USER_MACROS, FUNCTION_OVERLOADS, CLASS_OVERLOADS, FUNCTION_MODULE_OWNER,
    CURRENT_EXEC_MODULE, FLATTEN_GLOBAL_OWNER_MARKER_PREFIX, FLATTEN_IMPORT_BINDING_MARKER_PREFIX, FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX,
    FLATTEN_MODULE_OWNER_ATTR_PREFIX, FLATTEN_STATEMENT_OWNER_MARKER_PREFIX, tag_function_module_owner, report_globals_census, owned_globals_snapshot,
    owned_global, owned_global_present, owner_has_globals, steal_owned_global, set_owned_global, seed_owner_globals, is_flattened_owner, FLATTENED_OWNERS,
    reset_owned_globals_from_initial, owner_bindings, owner_glob_sources, record_owner_binding, record_owner_binding_layer, record_owner_glob_binding,
    record_selective_import_source, lexical_exec_owner, is_bound_imported_global, check_unlisted_selective_global,
    record_owner_explicit_source, global_declarers_from,
    ambiguous_private_global_message, is_ambiguous_private_global_error, check_ambiguous_private_global,
    reset_eval_unit_functions, note_eval_unit_function, note_active_eval_owner, is_active_eval_owner,
    GENERIC_TYPE_BINDINGS, GenericTypeBindingsGuard, PendingCallGenerics, PendingCallGenericsGuard,
    push_method_call_generics, push_method_call_generics_with_method, take_pending_call_generics,
    resolve_generic_type_in_scope, unify_generic_type_value,
    push_expected_target_type, current_expected_target_type, push_current_fn_return_type, current_fn_return_type,
    record_global_declared_slot_type, global_declared_slot_type,
    record_declared_type_alias, resolve_declared_type_alias,
    clear_overload_table_tracking, note_colliding_fn_name, note_colliding_fn_bloom_bit, colliding_fn_bloom,
    record_overload_in_map, mark_overload_table_registered, MergedFnTablesGuard, MergedFnState,
    with_current_merged_fn_state, merged_fn_table_is_clean, set_merged_fn_table_clean, insert_global_fn,
    note_merged_fn_dirty_bit,
};

// Core types and utilities
mod core_types;
pub(crate) use core_types::{
    get_identifier_name, get_pattern_name, is_immutable_by_pattern, visit_pattern_binding_names, Classes, Control,
    Enums, ExternFunctions, ImplMethods, Macros, Traits, TraitImpls, UnitFamilies, UnitFamilyInfo, Units,
};

// Async/await support
mod async_support;
pub(crate) use async_support::await_value;

// Error handling macros
#[macro_use]
mod error_macros;

// Coverage instrumentation helpers
mod coverage_helpers;
pub(crate) use coverage_helpers::{
    current_coverage_file, extract_node_location, record_node_coverage, is_coverage_enabled, eval_and_or_decision,
    eval_decision_cond, if_expr_site, record_decision_site, sub_elif, swap_fn_anchor, SUB_GUARD, SUB_STMT,
};
// Static enumeration of decision/condition sites for coverage denominators.
mod coverage_sites;
pub(crate) use coverage_sites::register_module_sites;

// Place (lvalue) model: identifier root + arbitrary field/index projections.
// Backs both deep field assignment and mutating-method receivers.
pub(crate) mod place;

// Node execution
pub(crate) mod numeric_array;
mod node_exec;
pub(crate) use node_exec::{
    coerce_to_array_element_type, coerce_to_declared_field_init_of, coerce_to_declared_field_of,
    coerce_to_declared_float, coerce_to_declared_signed_type, coerce_to_declared_type,
    coerce_to_named_list_element, coerce_let_value,
    coerce_to_declared_unsigned, expr_is_optional_scalar_for_bare_display, flat_optional_inner,
    has_coercible_slot_type, normalize_optional_array_element, open_present_option, resolve_assign_slot_type,
    should_record_declared_slot_type, unwrap_optional_scalar_for_bare_display,
    exec_assignment, lazy_assign_target,
    bind_block_enum_statics, block_enum_def_in_scope, block_enum_frame, block_enum_static_frame, block_enum_static_frame_named,
    block_enum_uninitialized, block_enum_uninitialized_error, block_enum_uninitialized_named, block_enum_visible,
    check_pattern_uninitialized_block_enum, exec_block_enum_decl, is_enum_static, BLOCK_ENUMS, block_enum_static,
    block_enum_static_named, block_enum_masked_named,
    exec_augmented_assignment, exec_local_use_stmt, exec_node, fixed_array_zero_element, mark_local_let,
    record_let_declared_width,
    sync_module_global_write,
    noinit_named_type_default_decl as node_exec_noinit_named_type_default_decl,
};

// Block execution
mod block_exec;
pub(crate) use block_exec::{
    assert_dirty_names_invariant, capture_block_enum_cell, capture_node_scope_shadows, exec_block, exec_block_fn,
    exec_block_fn_with_target, exec_macro_emit_block, exec_unsafe_block, bind_block_scope_shadows,
    capture_scoped_user_shadow, restore_block_enum_state, restore_block_enums_entry, restore_block_scope_shadows,
    restore_block_use_scope, restore_scoped_user_shadow, restore_scoped_user_shadows, save_block_enum_state,
    ScopedUserShadow,
    save_block_use_scope,
};

// Public API
mod public_api;
pub use public_api::{evaluate_module, evaluate_module_owned, evaluate_module_with_di, evaluate_module_with_di_and_aop};
pub(crate) use public_api::exec_method_function;

// Pattern matching functions for match expressions
#[path = "../interpreter_patterns.rs"]
mod interpreter_patterns;
pub(crate) use interpreter_patterns::{
    check_enum_exhaustiveness, collect_covered_variants, declared_variant_arity, is_catch_all_pattern, pattern_matches,
};

// Control flow functions (if, while, loop, for, match)
#[path = "../interpreter_control.rs"]
mod interpreter_control;
use interpreter_control::{exec_context, exec_for, exec_if, exec_loop, exec_match, exec_while};
pub(crate) use interpreter_control::{exec_if_expr, exec_if_core, exec_match_expr, exec_match_core};
pub(crate) use interpreter_control::exec_with;
// Restored 2026-08-22: 13d09a45d80 removed this declaration while
// `expr.rs` still calls `crate::interpreter::dispatch_profile::record`, which
// left the seed unbuildable (E0433).
pub(crate) mod dispatch_profile;
pub mod sampler;
mod expr;
pub(crate) use expr::{
    evaluate_expr, is_high_bit_unsuffixed_int_literal, numeric_float_equality, uint64_literal_word_eq, uint64_word_eq,
};

mod bitfield_runtime;
pub(crate) use bitfield_runtime::{instantiate_bitfield, register_bitfield, update_bitfield_field};

// Helper functions (method dispatch, array/dict ops, pattern binding, slicing)
#[path = "../interpreter_helpers/mod.rs"]
mod interpreter_helpers;
pub(crate) use interpreter_helpers::{
    bind_pattern, bind_pattern_value, comprehension_for_each, control_to_value, create_range_object,
    create_range_object_opt, create_range_object_step, create_range_object_values, eval_arg, eval_arg_int, eval_arg_usize, eval_array_all,
    eval_array_any, eval_array_filter, eval_array_find, eval_array_map, eval_array_reduce, eval_dict_filter,
    eval_dict_for_each, eval_dict_map_values, eval_option_and_then, eval_option_filter, eval_option_map,
    eval_option_or_else, eval_result_and_then, eval_result_map, eval_result_map_err, eval_result_or_else,
    find_and_exec_method, handle_functional_update, handle_method_call_with_self_update, iter_to_vec, message_to_value,
    normalize_index, slice_collection, slice_collection_by, spawn_actor_with_expr, spawn_future_with_callable,
    spawn_future_with_callable_and_env, spawn_future_with_expr, try_method_missing, with_effect_context,
};

// Include the rest of the interpreter functions
#[path = "../interpreter_call/mod.rs"]
pub(crate) mod interpreter_call;
pub(crate) use interpreter_call::IN_NEW_METHOD;
pub(crate) use interpreter_call::exec_block_value;
pub(crate) use interpreter_call::exec_function_with_values as exec_function_with_value_args;
pub(crate) use interpreter_call::{
    captured_env_with_live_globals, execute_function_body, publish_and_repoint, publish_live_bound_globals,
    sync_owned_captured_globals,
};
pub use interpreter_call::{clear_bdd_state, clear_class_instantiation_state, get_blocked_test_count, get_ignored_tests, get_test_results, record_external_test_result};
use interpreter_call::{
    bind_args, bind_args_with_injected, evaluate_call, exec_function,
    exec_function_with_captured_env, exec_function_with_values, exec_lambda, instantiate_class, instantiate_class_with_def, BDD_AFTER_ALL,
    BDD_AFTER_EACH, BDD_BEFORE_EACH, BDD_CONTEXT_DEFS, BDD_COUNTS, BDD_INDENT, BDD_LAZY_VALUES, BDD_SHARED_EXAMPLES,
};

// Module caching and loading state
#[path = "../module_cache.rs"]
mod module_cache;
pub(crate) use module_cache::bump_registry_generation;
pub use module_cache::{
    class_declaring_module, clear_entry_owner_classes, owner_module_class, owner_module_enum, record_entry_owner_class, record_entry_owner_enum, record_flattened_owner_class,
    record_flattened_owner_enum, refresh_cached_class, resolve_class_for_instance, resolve_class_for_receiver,
    resolve_class_in_scope, resolve_namespace_class, owner_qualified_class_symbol, owner_qualified_classes_enabled, owner_qualified_namespace_class_symbol,
};
pub(crate) use module_cache::{class_identity_matches, note_renamed_class, renamed_classes_present, class_name_owned_elsewhere, class_name_is_shared, scoped_shared_class_def, ambiguous_shared_class_owners, note_enum_owner, enum_name_owned_elsewhere, enum_name_is_shared, enum_name_declared, enum_declared_by, enum_static_key, shared_enum_statics_present, note_shared_enum_static, is_shared_enum_static, owner_module_def, class_slot_key, with_exec_owner, clear_owner_qualified_classes, enable_owner_qualified_classes};
pub(crate) use module_cache::owned_class_candidates;
pub(crate) use module_cache::{module_namespace_source, record_module_namespaces};
pub use module_cache::clear_module_cache;
pub use module_cache::{
    clear_probe_source_cache, probe_source_cache_compile_max, probe_source_cache_len, probe_source_cache_set_limit,
    probe_source_cached,
};
pub use module_cache::{
    clear_parsed_source_cache, parsed_source_cache_len, shared_source, shared_source_for_target, shared_source_reuse, shared_source_seed,
    shared_source_lookup, shared_source_lookup_for_target, SharedSource,
};
pub(crate) use module_cache::take_shared_ast;
pub use module_cache::{parsed_source_cache_compile_max, parsed_source_cache_set_limit};
pub use module_cache::clear_module_cache_selective;
pub(crate) use module_cache::normalize_path_key;
pub(crate) use module_cache::{
    filter_functions_from_value, module_dict_contains, module_dict_flat, module_dict_for_each_visible, module_dict_get,
    module_dict_len, module_dict_make_mut, layered_view as module_dict_layers, is_module_namespace_dict,
    module_namespace_name,
};

// Module loading and resolution
#[path = "../interpreter_module/mod.rs"]
pub(crate) mod interpreter_module;
pub use interpreter_module::print_resolve_stats;
pub use interpreter_module::{FRIEND_SYMBOL_VISIBILITY_HINT, PRIVATE_FN_VISIBILITY_HINT};
use interpreter_module::{
    evaluate_module_exports, get_import_alias, load_and_merge_module, merge_module_definitions, resolve_module_path,
};

// Type-related utilities
#[path = "../interpreter_types.rs"]
mod interpreter_types;
use interpreter_types::{register_trait_impl, TraitImplRegistry};
pub(crate) use interpreter_types::get_type_name;

// Core module evaluation logic
#[path = "../interpreter_eval.rs"]
mod interpreter_eval;
pub use interpreter_eval::PRELUDE_UNSHADOWABLE;
// Re-exported so crate::decorator_apply can invoke a Value as a callable when
// applying runtime function decorators.
pub(crate) use interpreter_eval::call_value_with_args;
pub(crate) use interpreter_eval::initialize_extern_functions;
pub(crate) use interpreter_eval::record_resolved_import_binding;

#[path = "../interpreter_method/mod.rs"]
mod interpreter_method;
use interpreter_method::{evaluate_method_call, evaluate_method_call_with_self_update};
pub(crate) use interpreter_method::{
    call_callable_field, eval_bdd_matcher_on_values, evaluate_call_args, find_and_exec_method_with_self,
    find_and_exec_method_with_self_owned, exec_resolved_method_with_self_owned_values, resolve_object_method,
    ResolvedMethod, shared_text_is_ascii, text_cp_len,
};
pub(crate) use interpreter_method::{dict_read_method_on_values, lookup_class_method_index, lookup_impl_method_index};
use interpreter_method::{evaluate_negated_bdd_matcher, is_argless_bdd_matcher, peel_bdd_matcher_receiver};
pub use interpreter_method::clear_pinned_strings;
mod macros;
pub use macros::{clear_macro_state, set_macro_trace};
pub(crate) use macros::{
    enter_block_scope, enter_class_scope, evaluate_macro_invocation, exit_block_scope, exit_class_scope,
    preprocess_macro_contract_at_definition, queue_tail_injection, take_macro_introduced_symbols,
};
// Native I/O helper utilities
#[path = "../interpreter_native_io.rs"]
mod interpreter_native_io;
#[path = "../native_io_helpers.rs"]
mod native_io_helpers;
// Re-export all native I/O functions
pub use interpreter_native_io::*;
#[path = "../interpreter_native_net.rs"]
mod interpreter_native_net;
// Re-export all native networking functions
pub use interpreter_native_net::*;
#[path = "../interpreter_event_loop.rs"]
mod interpreter_event_loop;
// Re-export all event loop functions
pub use interpreter_event_loop::*;
#[path = "../interpreter_context.rs"]
mod interpreter_context;
use interpreter_context::dispatch_context_method;
#[path = "../interpreter_extern/mod.rs"]
pub(crate) mod interpreter_extern;
pub(crate) use interpreter_extern::call_extern_function;
pub use interpreter_extern::collections::clear_collection_registries;
pub use interpreter_extern::ast_sffi::clear_ast_sffi_registries;
pub use interpreter_extern::env_sffi::clear_env_sffi_registry;
pub use interpreter_extern::error_sffi::clear_error_sffi_registry;
pub use interpreter_extern::span_sffi::clear_span_sffi_registry;
pub use interpreter_extern::concurrency::clear_concurrency_registries;
pub use interpreter_extern::dynamic_sffi::{clear_linked_libraries, register_linked_library};
