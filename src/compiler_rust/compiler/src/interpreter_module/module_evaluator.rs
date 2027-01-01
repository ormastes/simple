//! Module evaluation and export collection for the Simple interpreter.
//!
//! This module handles evaluating module statements to collect definitions,
//! process imports, and build the module's environment and exports.

use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use simple_parser::ast::{ClassDef, EnumDef, FunctionDef, Node};

use crate::error::CompileError;
use crate::value::{Env, ExportTable, Value};

use super::module_cache::{cache_partial_module_exports, normalize_path_key};
use crate::interpreter::MODULE_ENV_BY_OWNER;

pub(crate) mod evaluation_helpers;
use evaluation_helpers::{
    add_builtin_types, create_filtered_env, export_functions, process_bare_exports, process_imports_and_assignments,
    register_definitions,
};

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<simple_parser::ast::FunctionDef>>>;

/// Collected module exports: (env, exports, functions, classes, enums).
/// Functions are `Arc<FunctionDef>` for cheap sharing between cache and `Value::Function`.
type ModuleExports = (
    Env,
    ExportTable,
    HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    HashMap<String, Arc<ClassDef>>,
    Enums,
);

/// Evaluate a module's statements and collect its environment and exports
pub fn evaluate_module_exports(
    items: &[Node],
    module_path: Option<&Path>,
    global_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    global_classes: &mut HashMap<String, Arc<ClassDef>>,
    global_enums: &mut Enums,
) -> Result<ModuleExports, CompileError> {
    evaluate_module_exports_with_preloaded(items, module_path, global_functions, global_classes, global_enums, None)
}

/// Evaluate a module's statements with an optional preloaded environment.
///
/// When `preloaded_env` is provided (e.g., from loading `mod.spl` for an `__init__.spl`),
/// those values are merged into the module's environment before processing bare export
/// statements, so that `export X, Y, Z` can find symbols defined in the preloaded module.
pub fn evaluate_module_exports_with_preloaded(
    items: &[Node],
    module_path: Option<&Path>,
    global_functions: &mut HashMap<String, Arc<FunctionDef>>,
    global_classes: &mut HashMap<String, Arc<ClassDef>>,
    global_enums: &mut Enums,
    preloaded_env: Option<&HashMap<String, Value>>,
) -> Result<ModuleExports, CompileError> {
    // A module whose own evaluation failed during a lazy first-use load is
    // refused with that error (its initialization must not run twice), and a
    // failure now is recorded for the next load. No-op off the lazy path.
    crate::interpreter::interpreter_module::lazy_init_enter_module(module_path)?;
    let result = evaluate_module_exports_body(items, module_path, global_functions, global_classes, global_enums, preloaded_env);
    if let Err(err) = &result {
        crate::interpreter::interpreter_module::lazy_init_record_failure(module_path, err);
    }
    result
}

fn evaluate_module_exports_body(
    items: &[Node],
    module_path: Option<&Path>,
    global_functions: &mut HashMap<String, Arc<FunctionDef>>,
    global_classes: &mut HashMap<String, Arc<ClassDef>>,
    global_enums: &mut Enums,
    preloaded_env: Option<&HashMap<String, Value>>,
) -> Result<ModuleExports, CompileError> {
    let _unit_scope = crate::units::scope::UnitScopeGuard::enter_module(
        module_path.map(|p| super::module_cache::module_owner_key(p)).as_deref(),
    );
    let _module_origin =
        super::ClosureOriginGuard::enter_module_top_level(module_path.map(|p| p.to_string_lossy()).as_deref());
    let mut env: Env = Env::new();
    let mut exports = ExportTable::new();
    let mut local_functions: HashMap<String, Arc<FunctionDef>> = HashMap::new();
    let mut local_classes: HashMap<String, Arc<ClassDef>> = HashMap::new();
    let mut local_enums: Enums = HashMap::new();
    let impl_methods: ImplMethods = HashMap::new();

    // Collect bare export statements (export X, Y) to process after all definitions are available
    let mut bare_exports: Vec<Vec<(String, String)>> = Vec::new();

    // Add builtin types to module environment
    add_builtin_types(&mut env);

    // If we have a preloaded environment (e.g., from mod.spl), merge it into env.
    // This makes symbols from mod.spl available for bare exports in __init__.spl.
    if let Some(preloaded) = preloaded_env {
        for (name, value) in preloaded {
            env.insert(name.clone(), value.clone());
        }
    }

    crate::value::record_declared_field_orders(items);
    if let Some(message) = crate::impl_duplicate_check::find_duplicate_top_level_function(items) {
        return Err(CompileError::semantic(message));
    }
    if let Some(message) = crate::impl_duplicate_check::find_duplicate_top_level_decl(items) {
        return Err(CompileError::semantic(message));
    }
    if let Some(message) = crate::impl_duplicate_check::find_unit_me_method(items) {
        return Err(CompileError::semantic(message));
    }

    // First pass: register functions and types
    register_definitions(
        items,
        module_path,
        &mut local_functions,
        global_functions,
        &mut local_classes,
        global_classes,
        &mut local_enums,
        global_enums,
        &mut exports,
        &mut env,
    );

    // Cache partial exports (type definitions) for circular import resolution
    // This allows other modules that import this one to access types even during circular imports
    if let Some(path) = module_path {
        cache_partial_module_exports(path, Value::Dict(Arc::new(exports.own_snapshot())));
    }

    // Second pass: process imports and assignments to build the environment
    // `register_definitions` keeps an imported `main` out of the global table so
    // it never becomes the program entry. This module's initializers may still
    // call it: lend it for the pass, unless the entry has one (the owner rule
    // then picks this module's).
    let lent_main = match local_functions.get("main") {
        Some(main) if !global_functions.contains_key("main") => {
            global_functions.insert("main".to_string(), Arc::clone(main));
            true
        }
        _ => false,
    };
    let processed = process_imports_and_assignments(
        items,
        module_path,
        &mut env,
        &mut local_functions,
        &mut local_classes,
        &local_enums,
        &impl_methods,
        global_functions,
        global_classes,
        global_enums,
        &mut exports,
        &mut bare_exports,
    );
    if lent_main {
        global_functions.remove("main");
    }
    processed?;

    // Create filtered environment and export functions.
    // export_functions returns the Arc<FunctionDef> map it builds internally,
    // so the same Arc instances flow into both Value::Function (in exports) and the cache.
    // Build the module's visible-name table ONCE and share the Arc: it is
    // retained by MODULE_ENV_BY_OWNER and is the `captured_env` base of
    // every exported `Value::Function`. It holds the module's own entries
    // plus its imported tables as shared layers (`LayeredEnv`), so its size
    // is linear in what the module itself defines. It used to be a flat
    // copy as wide as the module's transitive import closure (a 4 KB file
    // retaining a 16,500-entry map), materialized twice before that.
    // doc/08_tracking/bug/interpreter_use_unpack_reexports_transitive_closure_2026-10-20.md
    let frozen_env = Arc::new(create_filtered_env(&env));
    let filtered_env_len = frozen_env.retained_len();
    if let Some(path) = module_path {
        let owner: Arc<str> = Arc::from(normalize_path_key(path).to_string_lossy().as_ref());
        MODULE_ENV_BY_OWNER.with(|cell| {
            cell.borrow_mut().insert(owner, Arc::clone(&frozen_env));
        });
    }
    let local_functions_arc = export_functions(&local_functions, &frozen_env, &mut exports, &mut env);

    // Process bare export statements
    process_bare_exports(&bare_exports, &env, &mut exports, module_path);

    if let Some(path) = module_path {
        crate::mem_trace::record_env(&path.display().to_string(), filtered_env_len, exports.retained_len());
    }

    // Return env, exports, and the local definitions for caching
    Ok((env, exports, local_functions_arc, local_classes, local_enums))
}
