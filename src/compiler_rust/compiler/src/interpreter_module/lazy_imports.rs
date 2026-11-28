//! Deferred `use lazy` imports for the seed interpreter.
//!
//! A module-scope `use lazy a.b.{f}` registers the import here instead of
//! loading `a.b`. Nothing about the target module is read, parsed or
//! evaluated until the first time one of the names the import binds is used:
//!
//! - a call `f(...)` / constructor `Klass(...)` (`evaluate_identifier_user_call`)
//! - an identifier read `CONST`, `Klass.new()`, `Enum.Variant`, `ns.f()`
//!   (`eval_literal_expr`, `Expr::Identifier`)
//! - a method receiver `items.push(x)` (`evaluate_method_call*`,
//!   `handle_method_call_with_self_update`)
//! - an assignment target `counter = 5`, `counter += 1`, `items[0] = 9`
//!   (`node_exec::lazy_assign_target`)
//!
//! Two triggers: binding-first (`force_lazy_import_bound_here`, before the
//! ordinary lookup, when the EXECUTING module has a pending import binding the
//! name) and miss-triggered (`force_lazy_import_for`, after every lookup
//! failed, any pending import binding the name).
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
//! - Each importer binds its own names at its own first use (binding-first),
//!   so `use lazy a.{make}` in X and `use lazy b.{make}` in Y stay distinct.
//!   A name no ordinary lookup resolves falls back to any pending import
//!   (flat, like the flattened seed lane). A frame-local definition wins.
//! - Loading a module another importer already loaded publishes its LIVE
//!   globals, never the export snapshot, so it cannot roll back state.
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
    /// Binding-table owner of the importer (`"<entry>"` for the entry script),
    /// so writes through a lazily imported global reach the owning module.
    importer_owner: Option<Arc<str>>,
    /// Local names this import binds (group items / alias / namespace name).
    provides: Vec<String>,
    glob: bool,
    loaded: bool,
}

thread_local! {
    static LAZY_IMPORTS: RefCell<Vec<LazyImport>> = const { RefCell::new(Vec::new()) };
    /// Fast exit for the hot not-found paths: no pending entry, no work.
    static LAZY_PENDING: Cell<usize> = const { Cell::new(0) };
    /// Pending (non-glob) lazy imports per bound local name.
    static PENDING_NAMES: RefCell<HashMap<String, usize>> = RefCell::new(HashMap::new());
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
pub(crate) fn register_lazy_import(use_stmt: &UseStmt, importer: Option<&Path>, importer_owner: Option<Arc<str>>) {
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
            importer_owner,
            provides: provided_names(use_stmt),
            glob: matches!(use_stmt.target, ImportTarget::Glob),
            loaded: false,
        });
        LAZY_PENDING.with(|pending| pending.set(pending.get() + 1));
        if !matches!(use_stmt.target, ImportTarget::Glob) {
            PENDING_NAMES.with(|names| {
                let mut names = names.borrow_mut();
                for provided in provided_names(use_stmt) {
                    *names.entry(provided).or_insert(0) += 1;
                }
            });
        }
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
    PENDING_NAMES.with(|names| names.borrow_mut().clear());
}

/// Take the next pending entry that can bind `name`, marking it loaded first
/// so a circular lazy import (or a recursive first use) cannot re-enter it.
type Claimed = (UseStmt, Option<PathBuf>, Option<Arc<str>>);

fn claim_pending(name: &str, glob_only: bool) -> Option<Claimed> {
    let claimed = LAZY_IMPORTS.with(|cell| {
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
        Some((entry.use_stmt.clone(), entry.importer.clone(), entry.importer_owner.clone()))
    })?;
    unpend_names(&claimed.0);
    Some(claimed)
}

/// The owning module's CURRENT value of a global. The export table holds the
/// value captured when the module finished loading; a module another importer
/// already loaded (and has since mutated) must not be published as that stale
/// snapshot, or the flat global map is rolled back under its live users.
fn live_value(source_owner: Option<&str>, name: &str, exported: Value) -> Value {
    if matches!(exported, Value::Function { .. }) {
        return exported;
    }
    source_owner
        .and_then(|owner| crate::interpreter::owned_global(owner, name))
        .unwrap_or(exported)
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
    importer_owner: Option<&str>,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<Vec<String>, CompileError> {
    tracing::trace!("Loading lazy import on first use: {:?}", use_stmt.path);
    let mut loaded_enums = Enums::new();
    let value = super::load_and_merge_module(use_stmt, importer, functions, classes, &mut loaded_enums)?;
    GLOBAL_ENUMS.with(|cell| {
        let mut registry = cell.borrow_mut();
        for (enum_name, enum_def) in loaded_enums.iter() {
            registry.entry(enum_name.clone()).or_insert_with(|| Arc::clone(enum_def));
        }
    });
    // The binding records the pipeline would have emitted as flattened import
    // markers for an eager import: without them a write through the imported
    // name (`items.push(x)`) updates only the importer's copy.
    let source_owner = crate::interpreter::module_cache::module_exports_owner(&value);
    let record_binding = |local: &str, source_name: &str| {
        if let (Some(importer_owner), Some(source_owner)) = (importer_owner, source_owner.as_deref()) {
            crate::interpreter::record_resolved_import_binding(importer_owner, local, source_owner, source_name);
        }
    };
    let binding_name = namespace_binding_name(use_stmt);
    let mut selected_claims_namespace = false;
    let mut bound_locals: Vec<String> = Vec::new();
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
                        let export_value = live_value(source_owner.as_deref(), name, export_value);
                        publish_global(local, &export_value, functions);
                        record_binding(local, name);
                        bound_locals.push(local.clone());
                        selected_claims_namespace |= local == &binding_name;
                    }
                }
            }
            ImportTarget::Glob => {
                record_binding("*", "*");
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
                    let export_value = live_value(source_owner.as_deref(), name, export_value.clone());
                    publish_global(name, &export_value, functions);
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
    Ok(bound_locals)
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
    env: &mut crate::value::Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<bool, CompileError> {
    if pending_lazy_import_count() == 0 {
        return Ok(false);
    }
    let mut forced = false;
    while let Some((use_stmt, importer, importer_owner)) = claim_pending(name, false) {
        let bound = load_claimed(&use_stmt, importer.as_deref(), importer_owner.as_deref(), functions, classes)?;
        for local in &bound {
            bind_forced_name(env, local);
        }
        forced = true;
        if name_now_resolvable(name, functions, classes) {
            return Ok(true);
        }
    }
    // `use lazy m.*` can bind any name: load pending globs until one does.
    while let Some((use_stmt, importer, importer_owner)) = claim_pending(name, true) {
        let bound = load_claimed(&use_stmt, importer.as_deref(), importer_owner.as_deref(), functions, classes)?;
        for local in &bound {
            bind_forced_name(env, local);
        }
        forced = true;
        if name_now_resolvable(name, functions, classes) {
            return Ok(true);
        }
    }
    Ok(forced)
}

/// After a first-use load, alias `name` in the CURRENT frame (the frame whose
/// lookup triggered the load) to the owning
/// module's storage. The frame's scope snapshotted its importer's binding
/// table on entry, before the lazy load recorded the binding, so without this
/// a write (`items.push(x)`) in the same frame would land in a frame-local
/// copy instead of the owner's store.
fn bind_forced_name(env: &mut crate::value::Env, name: &str) {
    if env.is_local(name) || env.global_binding(name).is_some() {
        return;
    }
    let Some(owner) = env.scope().map(|scope| Arc::clone(scope.owner())) else {
        return;
    };
    let binding = crate::interpreter::owner_bindings(&owner)
        .and_then(|bindings| bindings.get(name).map(std::borrow::Cow::into_owned));
    if let Some((source_owner, source_name)) = binding {
        // Also hold the live value in the frame, as a binding present at frame
        // creation would: a plain `counter = 5` on a name the frame does not
        // hold falls to `sync_flat_global`, which writes the EXECUTING
        // module's store, not the owner's. A frame-held bound name is written
        // back through the binding on frame exit.
        let live = crate::interpreter::owned_global(&source_owner, &source_name);
        env.bind_global(name.to_string(), source_owner, source_name);
        if let Some(value) = live {
            env.insert(name.to_string(), value);
        }
    }
}

/// Owner key of the code currently executing, in the form lazy entries record
/// as `importer_owner` (`"<entry>"` for the entry script). Mirrors
/// `interpreter_call::lexical_caller_owner`.
fn current_importer_owner() -> Arc<str> {
    let caller = super::private_call_caller();
    let caller_is_entry = crate::interpreter::CURRENT_FILE.with(|c| {
        c.borrow()
            .as_deref()
            .is_some_and(|entry| *crate::interpreter::normalize_path_key(entry).to_string_lossy() == *caller)
    });
    if caller_is_entry {
        Arc::from("<entry>")
    } else {
        caller
    }
}

/// Binding-first trigger: when the CURRENTLY EXECUTING module has a pending
/// `use lazy` that binds `name`, load it before the ordinary lookup runs.
///
/// The miss-triggered hook alone is not enough once a same-named definition
/// is already reachable: another importer's lazy load of the same module (its
/// globals then resolve through the flat map, and a write misses the owner),
/// or a different module's same-named function (`use lazy a.{make}` in X,
/// `use lazy b.{make}` in Y). Loading at the importer's own first use gives it
/// its own bindings, as an eager import would have.
///
/// Off-path cost: one `Cell` read while nothing is pending; otherwise one
/// hash lookup of `name` (only names some pending lazy import binds match).
pub(crate) fn force_lazy_import_bound_here(
    name: &str,
    env: &mut crate::value::Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<(), CompileError> {
    if pending_lazy_import_count() == 0 || env.is_local(name) {
        return Ok(());
    }
    if !PENDING_NAMES.with(|names| names.borrow().get(name).is_some_and(|n| *n > 0)) {
        return Ok(());
    }
    let owner = current_importer_owner();
    while let Some((use_stmt, importer, importer_owner)) = claim_pending_for_owner(name, &owner) {
        let bound = load_claimed(&use_stmt, importer.as_deref(), importer_owner.as_deref(), functions, classes)?;
        for local in &bound {
            bind_forced_name(env, local);
        }
    }
    Ok(())
}

fn claim_pending_for_owner(name: &str, owner: &Arc<str>) -> Option<Claimed> {
    let claimed = LAZY_IMPORTS.with(|cell| {
        let mut entries = cell.borrow_mut();
        let entry = entries.iter_mut().find(|entry| {
            !entry.loaded
                && !entry.glob
                && entry.importer_owner.as_ref() == Some(owner)
                && entry.provides.iter().any(|provided| provided == name)
        })?;
        entry.loaded = true;
        LAZY_PENDING.with(|pending| pending.set(pending.get().saturating_sub(1)));
        Some((entry.use_stmt.clone(), entry.importer.clone(), entry.importer_owner.clone()))
    })?;
    unpend_names(&claimed.0);
    Some(claimed)
}

fn unpend_names(use_stmt: &UseStmt) {
    if matches!(use_stmt.target, ImportTarget::Glob) {
        return;
    }
    PENDING_NAMES.with(|names| {
        let mut names = names.borrow_mut();
        for provided in provided_names(use_stmt) {
            if let Some(count) = names.get_mut(&provided) {
                *count = count.saturating_sub(1);
            }
        }
    });
}
