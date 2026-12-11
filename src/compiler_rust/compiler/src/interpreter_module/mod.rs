//! Module loading and resolution for the Simple interpreter.
//!
//! This module is organized into focused submodules:
//! - `path_resolution`: Resolving module paths from import statements
//! - `module_loader`: Loading and parsing module files
//! - `module_evaluator`: Evaluating module statements and collecting exports
//! - `export_handler`: Handling re-export statements
//! - `module_merger`: Merging module definitions into global state
//!
//! All public functions are re-exported for backward compatibility.

// Import module cache from parent
use super::module_cache;

// Submodules
mod export_handler;
pub(crate) mod module_evaluator;
pub(crate) mod lazy_imports;
mod module_loader;
mod module_merger;
mod path_resolution;

// Note: evaluation_helpers is a private submodule of module_evaluator

// Re-export public functions for backward compatibility
pub use module_evaluator::evaluate_module_exports;
pub use module_loader::{get_import_alias, load_and_merge_module};
pub(crate) use module_loader::{
    capture_env_with_origin, check_private_call_visibility, closure_created_in_test, is_fn_visible_to,
    is_private_fn_of,
    owner_written_in_test,
    register_module_private_fns, check_unprovided_use_in_resolved_module,
    stamp_closure_origin,
    private_call_caller,
    ClosureOriginGuard,
};
pub use module_loader::{FRIEND_SYMBOL_VISIBILITY_HINT, PRIVATE_FN_VISIBILITY_HINT};
pub use module_loader::{aggregate_ctor_visibility_message, AGGREGATE_CTOR_VISIBILITY_TAIL};
pub(crate) use module_loader::{aggregate_ctor_denied, gate_aggregate_ctor, AggregateCtorGateSuspend};
pub use module_merger::merge_module_definitions;
pub(crate) use lazy_imports::{
    capture_lazy_imports, clear_lazy_imports, force_lazy_import_bound_here, force_lazy_import_for, install_lazy_imports,
    lazy_init_enter_module, lazy_init_failure_events, lazy_init_record_failure, lazy_init_strict, register_lazy_import, LazyImportsSnapshot,
    LazyInitSuspend,
};
pub use path_resolution::{resolve_module_path, clear_path_resolution_cache, print_resolve_stats, reset_resolve_stats};
