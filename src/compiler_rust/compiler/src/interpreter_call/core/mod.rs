// Core function execution for interpreter
// Modular structure - each module < 300 lines

// Helper macros
pub(crate) mod macros;

// Async/Promise support
pub(crate) mod async_support;

// Argument binding and validation
pub(crate) mod arg_binding;

// Argument evaluation helpers
pub(crate) mod arg_eval;

// Lambda execution
pub(crate) mod lambda;

// Core function execution logic
pub(crate) mod fast_fn;
pub(crate) mod function_exec;

// Class instantiation and initialization
pub(crate) mod class_instantiation;

// Bitfield construction helpers
pub(crate) mod bitfield_support;

// Dependency injection resolution
pub(crate) mod di_injection;

// AOP around advice support
pub(crate) mod aop_advice;
pub(crate) mod aop_runtime;

// Re-export public interface for backward compatibility
pub(crate) use arg_binding::{
    bind_args, bind_args_with_injected, bind_args_with_values, bind_args_with_values_named, name_callee,
    reject_accessor_args, reject_accessor_payload, stop_absent_accessor, reject_typed_literal_args_for_slice, reject_typed_literal_args_with_self,
};
pub(crate) use arg_eval::{eval_arg, eval_arg_int};
pub(crate) use class_instantiation::{instantiate_class, instantiate_class_with_def, noinit_named_type_default};
pub(crate) use function_exec::{
    captured_env_with_live_globals, evaluate_default, with_definition_env, exec_function, exec_function_with_captured_env,
    exec_function_with_values, exec_function_with_values_and_captured_env, exec_function_with_values_and_self, exec_ufcs_function_with_values,
    exec_function_with_values_and_writeback, evaluate_arguments_with_places, evaluate_arguments_with_places_for_candidates,
    execute_function_body, write_back_borrow_arguments, mark_nodes_locals, publish_and_repoint, publish_before_block_clone, publish_live_bound_globals, refresh_live_bound_globals,
    sync_live_bound_globals, sync_owned_captured_globals,
};
pub(crate) use lambda::{exec_lambda, exec_lambda_with_values};

// Re-export types that are part of the public interface
pub(crate) use aop_advice::ProceedContext;
pub(crate) use class_instantiation::IN_NEW_METHOD;

// Clear functions for memory leak prevention
pub use class_instantiation::clear_class_instantiation_state;
