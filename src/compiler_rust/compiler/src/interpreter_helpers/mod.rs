//! Helper functions to reduce duplication across interpreter modules
//!
//! This module provides utility functions for:
//! - Method dispatch and method_missing hooks
//! - Range object creation
//! - Actor spawning
//! - Lambda and functional programming utilities
//! - Pattern matching and binding
//! - Collection operations (map, filter, reduce, etc.)

pub mod args;
pub mod collections;
pub mod lambda_body;
pub mod method_dispatch;
pub mod objects;
pub mod patterns;
pub mod utilities;

// Re-export public API
pub(crate) use method_dispatch::{
    build_method_missing_args, call_method_on_value, find_and_exec_method, try_method_missing,
};

pub(crate) use collections::{open_range_values, range_fields_values, range_object_values};
pub(crate) use objects::{
    create_range_object, create_range_object_opt, create_range_object_step, create_range_object_values,
    spawn_actor_with_expr,
};

pub(crate) use lambda_body::{bind_lambda_params, convert_lambda_return_value, eval_lambda_body};

pub(crate) use args::{
    counted_from_end, counted_store_index, eval_arg, eval_arg_int, eval_arg_usize, index_out_of_bounds, write_index,
    write_index_value,
};

pub(crate) use collections::{
    call_callable, eval_array_all, eval_array_any, eval_array_filter, eval_array_find, eval_array_map, eval_array_reduce,
    eval_dict_filter, eval_dict_for_each, eval_dict_map_values, eval_option_and_then, eval_option_filter,
    eval_option_map, eval_option_or_else, eval_result_and_then, eval_result_map, eval_result_map_err,
    eval_result_or_else, iter_to_vec, message_to_value, OptionResultEvalContext,
};

pub(crate) use patterns::{
    bind_for_pattern, bind_for_pattern_value, bind_pattern, bind_pattern_value, handle_functional_update,
    handle_method_call_with_self_update, owns_global_binding, release_global_aliases, restore_pattern_scope,
    save_pattern_scope, sync_flat_global,
};

pub(crate) use utilities::{
    comprehension_for_each, control_to_value, normalize_index, slice_collection, slice_collection_by,
    spawn_future_with_callable, spawn_future_with_callable_and_env, spawn_future_with_expr, with_effect_context,
};
