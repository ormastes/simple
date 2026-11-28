//! Deferred `use lazy` imports for the seed interpreter.
//!
//! A module-scope `use lazy a.b.{f}` registers the import here instead of
//! loading `a.b`. Nothing about the target module is read, parsed or
//! evaluated until the first time one of the names the import binds is
//! resolved and found missing:
//!
//! - a call `f(...)` / constructor `Klass(...)` (`evaluate_identifier_user_call`)
//! - an identifier read `CONST`, `Klass.new()`, `Enum.Variant`, `ns.f()`
//!   (`eval_literal_expr`, `Expr::Identifier`)
//!
//! At that point the module is loaded through the ordinary
//! `load_and_merge_module` path, its definitions are merged into the caller's
//! function/class tables, its enums are published to `GLOBAL_ENUMS`, and the
//! bound names are published to `MODULE_GLOBALS` with the same unpack rules
//! the eager module-scope `use` applies (Group binds the named items, Glob
//! binds every visible export except `main`, Single/Aliased bind the module
//! namespace). Once loaded the module behaves exactly like an eager import.
//!
//! Semantics (documented in doc/07_guide/quick_reference/syntax_quick_reference.md):
//! - The module's top-level initializers run at FIRST USE, not at process
//!   start. Relative to the importer, its init happens just before the
//!   expression that first needs one of its names.
//! - A module that fails to load (missing file, parse error, unprovided
//!   name) reports that error at first use; an unused lazy import never
//!   fails, because the file is never opened.
//! - The registry is per interpreter thread and not scoped to the importing
//!   file: a missing name is resolved against every pending lazy import, the
//!   same flat visibility the flattened seed lane already gives eager imports.
//!   Local and already-loaded definitions always win, because the hook only
//!   runs after every ordinary lookup failed.
//! - Native/JIT/compile lanes still flatten (load) `use lazy` eagerly; only the
//!   interpreter lane defers. See pipeline::module_loader::load_module_with_imports_deferring_lazy.
//!
//! Bug: doc/08_tracking/bug/seed_use_lazy_loads_eagerly_2026-11-29.md

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use simple_parser::ast::{ClassDef, FunctionDef, ImportTarget, UseStmt};

use crate::error::CompileError;
use crate::interpreter::{Enums, GLOBAL_ENUMS, MODULE_GLOBALS};
use crate::value::Value;

struct LazyImport {
    use_stmt: UseStmt,
    importer: Option<PathBuf>,
    /// Local names this import binds (group items / alias / namespace name).
    provides: Vec<String>,
    glob: bool,
    loaded: bool,
}

thread_local! {
    static LAZY_IMPORTS: RefCell<Vec<LazyImport>> = const { RefCell::new(Vec::new()) };
    /// Fast exit for the hot not-found paths: no pending entry, no work.
    static LAZY_PENDING: Cell<usize> = const { Cell::new(0) };
}

fn namespace_binding_name(use_stmt: &UseStmt) -> String {
    match &use_stmt.target {
        ImportTarget::Single(name) => name.clone(),
        ImportTarget::Aliased { alias, .. } => alias.clone(),
        ImportTarget::Glob | ImportTarget::Group(_) => use_stmt
            .path
            .segments
            .last()
            .cloned()
            .unwrap_or_else(|| "module".to_string()),
    }
}

fn provided_names(use_stmt: &UseStmt) -> Vec<String> {
    let mut names = Vec::new();
    if let ImportTarget::Group(items) = &use_stmt.target {
        for item in items {
            match item {
                ImportTarget::Single(name) => names.push(name.clone()),
                ImportTarget::Aliased { alias, .. } => names.push(alias.clone()),
                _ => {}
            }
        }
    }
    names.push(namespace_binding_name(use_stmt));
    names
}

/// Record a `use lazy` import without touching the target module.
pub(crate) fn register_lazy_import(use_stmt: &UseStmt, importer: Option<&Path>) {
    let importer = importer.map(Path::to_path_buf);
    LAZY_IMPORTS.with(|cell| {
        let mut entries = cell.borrow_mut();
        let duplicate = entries.iter().any(|entry| {
            entry.importer == importer
                && entry.use_stmt.path.segments == use_stmt.path.segments
                && entry.use_stmt.target == use_stmt.target
        });
        if duplicate {
            return;
        }
        entries.push(LazyImport {
            use_stmt: use_stmt.clone(),
            importer,
            provides: provided_names(use_stmt),
            glob: matches!(use_stmt.target, ImportTarget::Glob),
            loaded: false,
        });
        LAZY_PENDING.with(|pending| pending.set(pending.get() + 1));
    });
}

/// Number of registered lazy imports whose module has not been loaded yet.
pub(crate) fn pending_lazy_import_count() -> usize {
    LAZY_PENDING.with(Cell::get)
}

/// Forget every registered lazy import (interpreter state reset).
pub(crate) fn clear_lazy_imports() {
    LAZY_IMPORTS.with(|cell| cell.borrow_mut().clear());
    LAZY_PENDING.with(|pending| pending.set(0));
}

/// Take the next pending entry that can bind `name`, marking it loaded first
/// so a circular lazy import (or a recursive first use) cannot re-enter it.
fn claim_pending(name: &str, glob_only: bool) -> Option<(UseStmt, Option<PathBuf>)> {
    LAZY_IMPORTS.with(|cell| {
        let mut entries = cell.borrow_mut();
        let entry = entries.iter_mut().find(|entry| {
            !entry.loaded
                && if glob_only {
                    entry.glob
                } else {
                    entry.provides.iter().any(|provided| provided == name)
                }
        })?;
        entry.loaded = true;
        LAZY_PENDING.with(|pending| pending.set(pending.get().saturating_sub(1)));
        Some((entry.use_stmt.clone(), entry.importer.clone()))
    })
}

fn publish_global(name: &str, value: &Value, functions: &mut HashMap<String, Arc<FunctionDef>>) {
    if let Value::Function { def, .. } = value {
        functions.insert(name.to_string(), Arc::clone(def));
    }
    MODULE_GLOBALS.with(|cell| {
        cell.borrow_mut().insert(name.to_string(), value.clone());
    });
}

/// Load one claimed lazy import and bind its names exactly as an eager
/// module-scope `use` would (interpreter_eval.rs `Node::UseStmt`).
fn load_claimed(
    use_stmt: &UseStmt,
    importer: Option<&Path>,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<(), CompileError> {
    tracing::trace!("Loading lazy import on first use: {:?}", use_stmt.path);
    let mut loaded_enums = Enums::new();
    let value = super::load_and_merge_module(use_stmt, importer, functions, classes, &mut loaded_enums)?;
    GLOBAL_ENUMS.with(|cell| {
        let mut registry = cell.borrow_mut();
        for (enum_name, enum_def) in loaded_enums.iter() {
            registry.entry(enum_name.clone()).or_insert_with(|| Arc::clone(enum_def));
        }
    });
    let binding_name = namespace_binding_name(use_stmt);
    let mut selected_claims_namespace = false;
    if let Value::Dict(exports) = &value {
        match &use_stmt.target {
            ImportTarget::Group(items) => {
                for item in items {
                    let (name, local) = match item {
                        ImportTarget::Single(name) => (name, name),
                        ImportTarget::Aliased { name, alias } => (name, alias),
                        _ => continue,
                    };
                    if let Some(export_value) = crate::interpreter::module_dict_get(exports, name) {
                        publish_global(local, &export_value, functions);
                        selected_claims_namespace |= local == &binding_name;
                    }
                }
            }
            ImportTarget::Glob => {
                let mut visible: Vec<(String, Value)> = Vec::new();
                crate::interpreter::module_dict_for_each_visible(exports, |name, export_value| {
                    visible.push((name.clone(), export_value.clone()));
                });
                for (name, export_value) in &visible {
                    // Same guard as the eager glob unpack: an imported `main`
                    // must never become the program entry.
                    if name == "main" && matches!(export_value, Value::Function { .. }) {
                        continue;
                    }
                    publish_global(name, export_value, functions);
                }
            }
            ImportTarget::Single(_) | ImportTarget::Aliased { .. } => {}
        }
    }
    let namespace_is_reserved_main =
        binding_name == "main" && matches!(use_stmt.target, ImportTarget::Glob | ImportTarget::Group(_));
    if !selected_claims_namespace && !namespace_is_reserved_main {
        MODULE_GLOBALS.with(|cell| {
            cell.borrow_mut().insert(binding_name, value);
        });
    }
    Ok(())
}

fn name_now_resolvable(
    name: &str,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> bool {
    functions.contains_key(name)
        || classes.contains_key(name)
        || GLOBAL_ENUMS.with(|cell| cell.borrow().contains_key(name))
        || MODULE_GLOBALS.with(|cell| cell.borrow().contains_key(name))
}

/// First-use hook: load the pending lazy import(s) that can bind `name`.
///
/// Returns `Ok(true)` when at least one module was loaded, so the caller
/// retries its lookup; `Ok(false)` when no pending lazy import can provide
/// `name` (the caller reports its ordinary not-found error). A load failure
/// is returned as the error of this first use.
pub(crate) fn force_lazy_import_for(
    name: &str,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<bool, CompileError> {
    if pending_lazy_import_count() == 0 {
        return Ok(false);
    }
    let mut forced = false;
    while let Some((use_stmt, importer)) = claim_pending(name, false) {
        load_claimed(&use_stmt, importer.as_deref(), functions, classes)?;
        forced = true;
        if name_now_resolvable(name, functions, classes) {
            return Ok(true);
        }
    }
    // `use lazy m.*` can bind any name: load pending globs until one does.
    while let Some((use_stmt, importer)) = claim_pending(name, true) {
        load_claimed(&use_stmt, importer.as_deref(), functions, classes)?;
        forced = true;
        if name_now_resolvable(name, functions, classes) {
            return Ok(true);
        }
    }
    Ok(forced)
}
