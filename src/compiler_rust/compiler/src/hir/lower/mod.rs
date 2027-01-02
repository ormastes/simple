mod context;
pub mod deprecation_warning;
mod error;
mod lambda_local_inference;
pub(crate) mod implicit_generic;
pub(crate) mod expr;
pub(crate) mod import_loader;
pub mod lenient_global_diag;
mod lowerer;
mod memory_check;
pub mod memory_warning;
pub(crate) mod module_lowering;
pub(crate) mod option_pattern_shape_diag;
pub mod parallel;
pub(crate) mod readonly_params;
mod stmt_lowering;
mod type_registration;
mod type_resolver;

pub use deprecation_warning::{DeprecationWarning, DeprecationWarningCollector};
pub use error::{
    explicit_type_args_on_value_message, is_nil_method_error_message, named_arg_function_value_message,
    type_arg_names_value_message, value_named_type_arg, LowerError, LowerResult, IS_NIL_BUILTIN_DIAGNOSTIC,
    LOWERING_TYPE_ERROR_TAG, NAMED_ARG_FUNCTION_VALUE_MARKER, OPTION_VS_BARE_EQ_MARKER, SCALAR_FOR_STRUCT_SLOT_MARKER,
};
pub use memory_warning::{MemoryWarning, MemoryWarningCode, MemoryWarningCollector, WarningSummary};
pub(crate) use lowerer::{BorrowedParam, BorrowedParams};
pub(crate) use readonly_params::FileReadonlyIndex;
pub use lowerer::{set_entry_script_mode, take_private_ref_violations, Lowerer, PrivateRefViolation};
pub use module_lowering::module_with_hoisted_defs;
pub(crate) use module_lowering::dynamic_module_initializer_name;
pub(crate) use module_lowering::block_uses_self;
pub(crate) use stmt_lowering::{
    accessor_binding, accessor_binding_with_oracle, collection_element_is_optional_ast_type, is_optional_ast_type,
    AccessorBinding, OptionalPlaceOracle,
};

use super::lifetime::LifetimeViolation;
use super::types::HirModule;

/// Result of lowering that includes both the module and memory warnings
#[derive(Debug)]
pub struct LoweringOutput {
    /// The lowered HIR module
    pub module: HirModule,
    /// Memory safety warnings collected during lowering
    pub warnings: MemoryWarningCollector,
    /// Lean 4 verification code for lifetime constraints (if any)
    pub lifetime_lean4: Option<String>,
    /// Lifetime violations detected (stored for reporting even if lowering succeeds)
    pub lifetime_violations: Vec<LifetimeViolation>,
    /// Names that `lenient_types` lowered to `HirExprKind::Global` because they
    /// resolved to nothing during this lowering run.
    ///
    /// Each of these becomes a `GlobalLoad` and, unless some other module
    /// defines the symbol, an undeclared symbol that fails at LINK time with no
    /// source location at all. Surfaced here so a linker-reported symbol can be
    /// mapped back to the file and function that emitted it, and so the
    /// population can be counted. See `lenient_global_diag`.
    pub lenient_globals: lenient_global_diag::LenientGlobalCollector,
    /// Import cycles walked while loading this module's imports, each as the
    /// closed path `a -> b -> c -> a`.
    ///
    /// The loader has always detected these -- re-entering a module that is
    /// still on the active import path is exactly a cycle -- but absorbed them
    /// silently, and the dedicated reporter
    /// (`ModuleResolver::check_circular_dependencies`) is unreachable because
    /// its graph is only populated by unit tests. Surfaced here so cycles can
    /// be reported and counted. Recording them does not change whether a module
    /// compiles: cycles remain tolerated.
    pub import_cycles: Vec<String>,
}

impl LoweringOutput {
    /// Create a new lowering output
    pub fn new(module: HirModule, warnings: MemoryWarningCollector) -> Self {
        Self {
            module,
            warnings,
            lifetime_lean4: None,
            lifetime_violations: Vec::new(),
            lenient_globals: lenient_global_diag::LenientGlobalCollector::new(),
            import_cycles: Vec::new(),
        }
    }

    /// Create a new lowering output with lifetime information
    pub fn with_lifetime(
        module: HirModule,
        warnings: MemoryWarningCollector,
        lifetime_lean4: String,
        lifetime_violations: Vec<LifetimeViolation>,
    ) -> Self {
        Self {
            module,
            warnings,
            lifetime_lean4: Some(lifetime_lean4),
            lifetime_violations,
            lenient_globals: lenient_global_diag::LenientGlobalCollector::new(),
            import_cycles: Vec::new(),
        }
    }

    /// Check if there are any warnings
    pub fn has_warnings(&self) -> bool {
        self.warnings.has_warnings()
    }

    /// Get the warning count
    pub fn warning_count(&self) -> usize {
        self.warnings.count()
    }

    /// Get the warning summary
    pub fn summary(&self) -> WarningSummary {
        self.warnings.summary()
    }

    /// Check if there are any lifetime violations
    pub fn has_lifetime_violations(&self) -> bool {
        !self.lifetime_violations.is_empty()
    }

    /// Get lifetime violation count
    pub fn lifetime_violation_count(&self) -> usize {
        self.lifetime_violations.len()
    }

    /// Get Lean 4 lifetime verification code
    pub fn get_lifetime_lean4(&self) -> Option<&str> {
        self.lifetime_lean4.as_deref()
    }
}

/// Convenience function to lower an AST module to HIR with warnings
pub fn lower_with_warnings(module: &simple_parser::Module) -> LowerResult<LoweringOutput> {
    Lowerer::new().lower_module_with_warnings(module)
}

pub use parallel::{
    lower_modules_parallel, lower_modules_parallel_with_config, BatchLowerer, LoweringStats, ParallelLowerConfig,
    ParallelModuleLowerer,
};

use crate::module_resolver::ModuleResolver;
use simple_parser::Module;
use std::path::Path;

/// Convenience function to lower an AST module to HIR
pub fn lower(module: &Module) -> LowerResult<HirModule> {
    Lowerer::new().lower_module(module)
}

/// Lower an AST module to HIR with module resolution support for loading imported types.
///
/// This enables compile-time type checking for imports by loading type definitions
/// from imported modules. If the current file path is provided, relative imports
/// can be resolved.
///
/// # Arguments
/// * `module` - The AST module to lower
/// * `current_file` - Path to the current file being compiled (for resolving relative imports)
///
/// # Returns
/// The lowered HIR module with all imported types loaded
pub fn lower_with_context(module: &Module, current_file: &Path) -> LowerResult<HirModule> {
    lower_with_context_and_project_hint(module, current_file, None)
}

/// Lower an AST module to HIR with module resolution support, optionally borrowing
/// project context from a separate hint path.
pub fn lower_with_context_and_project_hint(
    module: &Module,
    current_file: &Path,
    project_hint: Option<&Path>,
) -> LowerResult<HirModule> {
    // Create a module resolver for this compilation
    let module_resolver = ModuleResolver::single_file_with_project_hint(current_file, project_hint);

    Lowerer::with_module_resolver(module_resolver, current_file.to_path_buf()).lower_module(module)
}

/// Convenience function to lower an AST module to HIR with lenient mode.
/// Memory safety violations produce warnings instead of errors.
/// Use this for bootstrap compilation and backwards compatibility.
pub fn lower_lenient(module: &Module) -> LowerResult<HirModule> {
    Lowerer::with_lenient_mode().lower_module(module)
}

/// Lower an AST module to HIR with lenient mode and module resolution support.
/// Memory safety violations produce warnings instead of errors.
/// Use this for bootstrap compilation and backwards compatibility.
pub fn lower_with_context_lenient(module: &Module, current_file: &Path) -> LowerResult<HirModule> {
    lower_with_context_lenient_and_project_hint(module, current_file, None)
}

/// Lower an AST module to HIR with lenient mode and module resolution support,
/// optionally borrowing project context from a separate hint path.
pub fn lower_with_context_lenient_and_project_hint(
    module: &Module,
    current_file: &Path,
    project_hint: Option<&Path>,
) -> LowerResult<HirModule> {
    let module_resolver = ModuleResolver::single_file_with_project_hint(current_file, project_hint);
    let mut lowerer = Lowerer::with_module_resolver(module_resolver, current_file.to_path_buf());
    // Switch to lenient mode — both memory safety and type resolution
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    lowerer.lower_module(module)
}

/// Same as `lower_with_context_lenient_and_project_hint`, plus a pre-collected
/// duplicate-struct-definition map. The run/JIT lane flattens imports without
/// the native_project import-collection pass, so without this the lowerer's
/// duplicate-variant consensus fallback has no data and same-named structs
/// from different modules still fail field resolution (whole-module de-JIT).
pub fn lower_with_context_lenient_project_hint_and_duplicate_structs(
    module: &Module,
    current_file: &Path,
    project_hint: Option<&Path>,
    duplicate_struct_defs: std::collections::HashMap<String, Vec<Vec<(String, simple_parser::Type)>>>,
) -> LowerResult<HirModule> {
    let module_resolver = ModuleResolver::single_file_with_project_hint(current_file, project_hint);
    let mut lowerer = Lowerer::with_module_resolver(module_resolver, current_file.to_path_buf());
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    lowerer.set_jit_single_unit(true);
    lowerer.set_duplicate_global_struct_defs(std::sync::Arc::new(duplicate_struct_defs));
    // This is the JIT run lane: product code must fail closed on a private fn
    // of another directory here too. The caller drains the findings with
    // `take_private_ref_violations` whether or not lowering succeeds.
    lowerer::arm_private_ref_gate();
    lowerer.lower_module(module)
}

static DROPPED_UNSUPPORTED_EXPRS: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

/// Record an expression the lenient lowering replaced with `nil` because HIR
/// has no lowering for it (e.g. list comprehensions).
pub(crate) fn record_dropped_unsupported_expr(kind: &str) {
    if let Ok(mut v) = DROPPED_UNSUPPORTED_EXPRS.lock() {
        if !v.iter().any(|k| k == kind) {
            v.push(kind.to_string());
        }
    }
}

/// Drain the kinds of expression the lenient lowering silently replaced with
/// `nil` since the last call. A non-empty result means compiled code would
/// compute the wrong value, so the caller must fall back to the interpreter.
pub fn take_dropped_unsupported_exprs() -> Vec<String> {
    DROPPED_UNSUPPORTED_EXPRS
        .lock()
        .map(|mut v| std::mem::take(&mut *v))
        .unwrap_or_default()
}

/// Cached lookup for the `SIMPLE_TRACE_FIELD_GET` debug-trace gate.
/// Reads the environment variable once per process instead of on every
/// ANY-typed field access / pattern binding (hot path in HIR lowering).
pub(crate) fn trace_field_get_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("SIMPLE_TRACE_FIELD_GET").is_ok())
}

#[cfg(test)]
mod tests;
