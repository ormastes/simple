// Module lowering implementation split into focused sub-modules
//
// This module provides the `lower_module` function which converts an AST module
// into a HIR module through multiple passes:
//
// 1. Type and function declaration collection
// 2. Function body and method lowering
// 3. AOP construct lowering (advice, DI bindings, architecture rules, mocks)
// 4. Import statement processing
// 5. Sync/async call validation
// 6. Promise auto-wrapping for async functions

mod aop;
mod contract;
mod flatten_global_owner;
mod flatten_struct_owner;
mod function;
mod import;
mod mock;
mod module_pass;
mod nested_def_hoist;
mod trait_impl_conformance;
mod validation;

// Re-export the main entry point
pub use module_pass::*;
pub use nested_def_hoist::module_with_hoisted_defs;
pub(crate) use flatten_global_owner::{
    all_global_owners, const_literal_census, flattened_global_symbol, imported_call_site_defaults, ConstLiteralCensus,
};
pub(crate) use flatten_struct_owner::{
    interpreter_class_collisions, qualify_flattened_classes_for_interpreter, resolve_owned_struct, struct_scope_for, FlattenStructOwners,
    FlattenStructScope,
};
pub(crate) use function::{ast_extern_runtime_target, extern_attribute_link_target, ast_function_abi_override, block_uses_self, expr_any, is_erased_runtime_value_extern, is_erased_runtime_value_wrapper, node_any, AstFnAbiOverride, AstProbe};
