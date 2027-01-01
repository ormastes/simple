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
//! ordinary lookup, when the executing importer (`current_importer_owner`) has
//! a lazy import binding the name) and miss-triggered (`force_lazy_import_for`,
//! after every lookup failed: that importer's named imports, then its
//! namespace and glob imports, then another module's NAMED import of exactly
//! that name -- the names an eager import would have made visible).
//! Another module's globs and namespaces are never forced by a miss.
//!
//! At that point the module is loaded through the ordinary
//! `load_and_merge_module` path, its definitions are merged into the caller's
//! function/class tables, its enums are published to `GLOBAL_ENUMS`, and the
//! bound names are published to `MODULE_GLOBALS` with the same unpack rules
//! the eager module-scope `use` applies (Group binds the named items, Glob
//! binds every visible export except `main`, Single/Aliased bind the module
//! namespace). The load runs under `LazyInitGuard`, which makes the module
//! evaluator run top-level statements and report initializer errors the way
//! the eager (flattened) lane does. Once loaded the module behaves exactly like
//! an eager import.
//!
//! Semantics (documented in doc/07_guide/quick_reference/syntax_quick_reference.md):
//! - The module's top-level code (initializers and statements such as
//!   `print`) runs at FIRST USE, not at process start. Relative to the
//!   importer, it runs just before the expression that first needs one of its
//!   names.
//! - A module that fails to load (missing file, parse error, unprovided name,
//!   failing top-level initializer) reports that error at first use, and the
//!   SAME error at every later use of any name it binds. A module whose own
//!   evaluation failed (as the lazy target or as an eager dependency of one)
//!   is refused with that error at every later load, so its half-finished
//!   initialization never re-runs. An importer's use-list error (a private or
//!   unprovided name) stays that importer's: the module is cached before the
//!   checks run. An unused lazy import never fails, because the file is never
//!   opened.
//! - Each importer binds its own names at its own first use, so
//!   `use lazy a.{make}` in X and `use lazy b.{make}` in Y stay distinct. A
//!   frame-local definition wins.
//! - Loading a module another importer already loaded publishes its LIVE
//!   globals, never the export snapshot, so it cannot roll back state.
//! - An isolated worker thread gets a copy of the table
//!   (`InterpreterThreadState`), so a first use on the worker loads there.
//!   The worker loads into its own copy of the caches: a module first used on
//!   N isolated workers (and not yet on the spawner) runs its top-level side
//!   effects once per worker.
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

enum LoadState {
    Pending,
    /// Claimed and being loaded; a circular or recursive first use skips it.
    Loading,
    Loaded,
    /// The load failed; every later use reports this error again.
    Failed(CompileError),
}

impl Clone for LoadState {
    fn clone(&self) -> Self {
        match self {
            LoadState::Pending => LoadState::Pending,
            LoadState::Loading => LoadState::Loading,
            LoadState::Loaded => LoadState::Loaded,
            LoadState::Failed(err) => LoadState::Failed(replay_error(err)),
        }
    }
}

#[derive(Clone)]
struct LazyImport {
    use_stmt: UseStmt,
    importer: Option<PathBuf>,
    /// Binding-table owner of the importer (`"<entry>"` for the entry script),
    /// so writes through a lazily imported global reach the owning module.
    importer_owner: Option<Arc<str>>,
    /// Local names this import binds (group items / alias / namespace name).
    provides: Vec<String>,
    glob: bool,
    state: LoadState,
}

impl LazyImport {
    fn claimable(&self) -> bool {
        matches!(self.state, LoadState::Pending | LoadState::Failed(_))
    }

    /// Imports registered without an owner (no module path) match any importer.
    fn owned_by(&self, owner: &Arc<str>) -> bool {
        self.importer_owner.as_ref().map_or(true, |o| o == owner)
    }

    /// Reached by the binding-first hook through `PENDING_NAMES`: named
    /// imports, and a failed glob (its `provides` then lists the names its
    /// failed load registered, so their use reports the load error).
    fn binds_by_name(&self) -> bool {
        !self.glob || matches!(self.state, LoadState::Failed(_))
    }

    /// `use lazy pkg.m` / `use lazy pkg.m as n`: binds only the namespace.
    fn is_namespace(&self) -> bool {
        matches!(self.use_stmt.target, ImportTarget::Single(_) | ImportTarget::Aliased { .. })
    }
}

thread_local! {
    static LAZY_IMPORTS: RefCell<Vec<LazyImport>> = const { RefCell::new(Vec::new()) };
    /// Fast exit for the hot not-found paths: entries not yet `Loaded`
    /// (pending, loading or failed). Zero means no work.
    static LAZY_ACTIVE: Cell<usize> = const { Cell::new(0) };
    /// Non-glob, not-yet-loaded lazy imports per bound local name. A failed
    /// entry stays counted so a later use still reaches it and gets its error.
    static PENDING_NAMES: RefCell<HashMap<String, usize>> = RefCell::new(HashMap::new());
    /// Modules whose own evaluation failed during a lazy first-use load, by
    /// normalized path: any later load of them (another importer, or an eager
    /// dependency of another lazy module) reports the same error instead of
    /// re-running the half-finished initialization.
    static FAILED_MODULES: RefCell<HashMap<PathBuf, CompileError>> = RefCell::new(HashMap::new());
    /// > 0 while a lazy first-use load runs (see `LazyInitGuard`).
    static LAZY_INIT_DEPTH: Cell<u32> = const { Cell::new(0) };
    /// Count of module OWN-evaluation failures under STRICT lazy init (recorded,
    /// or refused as already failed; suspended preloads do not count): lets an importer tell a failed dependency
    /// from a resolution or use-list error, which stays lenient.
    static LAZY_FAILURE_EVENTS: Cell<u64> = const { Cell::new(0) };
}

/// Re-create an error so a failed lazy load can report the same error at
/// every later use (`CompileError` is not `Clone`).
fn replay_error(err: &CompileError) -> CompileError {
    match err {
        CompileError::Io(m) => CompileError::Io(m.clone()),
        CompileError::Parse(m) => CompileError::Parse(m.clone()),
        CompileError::Semantic(m) => CompileError::Semantic(m.clone()),
        CompileError::Codegen(m) => CompileError::Codegen(m.clone()),
        CompileError::Lint(m) => CompileError::Lint(m.clone()),
        CompileError::Runtime(m) => CompileError::Runtime(m.clone()),
        CompileError::GhostError(m) => CompileError::GhostError(m.clone()),
        CompileError::IoWithContext(c) => CompileError::IoWithContext(c.clone()),
        CompileError::ParseWithContext(c) => CompileError::ParseWithContext(c.clone()),
        CompileError::SemanticWithContext(c) => CompileError::SemanticWithContext(c.clone()),
        CompileError::CodegenWithContext(c) => CompileError::CodegenWithContext(c.clone()),
        CompileError::LintWithContext(c) => CompileError::LintWithContext(c.clone()),
        CompileError::RuntimeWithContext(c) => CompileError::RuntimeWithContext(c.clone()),
        CompileError::TimeoutExceeded { timeout_secs } => CompileError::TimeoutExceeded {
            timeout_secs: *timeout_secs,
        },
        other => CompileError::Runtime(other.to_string()),
    }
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

fn count_names(entry: &LazyImport, names: &mut HashMap<String, usize>) {
    if entry.binds_by_name() {
        for provided in &entry.provides {
            *names.entry(provided.clone()).or_insert(0) += 1;
        }
    }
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
        let entry = LazyImport {
            use_stmt: use_stmt.clone(),
            importer,
            importer_owner,
            provides: provided_names(use_stmt),
            glob: matches!(use_stmt.target, ImportTarget::Glob),
            state: LoadState::Pending,
        };
        LAZY_ACTIVE.with(|active| active.set(active.get() + 1));
        PENDING_NAMES.with(|names| count_names(&entry, &mut names.borrow_mut()));
        entries.push(entry);
    });
}

/// Number of registered lazy imports not loaded yet (pending, loading or failed).
pub(crate) fn pending_lazy_import_count() -> usize {
    LAZY_ACTIVE.with(Cell::get)
}

/// Forget every registered lazy import (interpreter state reset).
pub(crate) fn clear_lazy_imports() {
    LAZY_IMPORTS.with(|cell| cell.borrow_mut().clear());
    LAZY_ACTIVE.with(|active| active.set(0));
    PENDING_NAMES.with(|names| names.borrow_mut().clear());
    FAILED_MODULES.with(|failed| failed.borrow_mut().clear());
}

/// Copy of this thread's lazy-import table for an isolated worker thread
/// (`InterpreterThreadState`). The worker gets its own copy of the module
/// caches and globals, so it also needs the pending imports to load on its
/// own first use; without them a lazily imported name is "not found" there.
pub(crate) struct LazyImportsSnapshot {
    entries: Vec<LazyImport>,
    failed: Vec<(PathBuf, CompileError)>,
}

pub(crate) fn capture_lazy_imports() -> LazyImportsSnapshot {
    LazyImportsSnapshot {
        entries: LAZY_IMPORTS.with(|cell| cell.borrow().clone()),
        failed: FAILED_MODULES.with(|failed| {
            failed
                .borrow()
                .iter()
                .map(|(path, err)| (path.clone(), replay_error(err)))
                .collect()
        }),
    }
}

pub(crate) fn install_lazy_imports(snapshot: LazyImportsSnapshot) {
    let mut entries = snapshot.entries;
    let mut active = 0;
    let mut names = HashMap::new();
    for entry in &mut entries {
        // A load in progress on the spawner is not in progress here: the
        // worker starts from the spawner's caches and loads it itself.
        if matches!(entry.state, LoadState::Loading) {
            entry.state = LoadState::Pending;
        }
        if !matches!(entry.state, LoadState::Loaded) {
            active += 1;
            count_names(entry, &mut names);
        }
    }
    LAZY_IMPORTS.with(|cell| *cell.borrow_mut() = entries);
    LAZY_ACTIVE.with(|cell| cell.set(active));
    PENDING_NAMES.with(|cell| *cell.borrow_mut() = names);
    FAILED_MODULES.with(|cell| *cell.borrow_mut() = snapshot.failed.into_iter().collect());
}

type Claimed = (UseStmt, Option<PathBuf>, Option<Arc<str>>);

enum Claim {
    /// Entry index, marked `Loading` so a circular lazy import (or a
    /// recursive first use) cannot re-enter it.
    Load(usize, Claimed),
    /// The entry already failed to load: report that error again.
    Failed(CompileError),
}

fn claim(matches: impl Fn(&LazyImport) -> bool) -> Option<Claim> {
    LAZY_IMPORTS.with(|cell| {
        let mut entries = cell.borrow_mut();
        let (index, entry) = entries
            .iter_mut()
            .enumerate()
            .find(|(_, entry)| entry.claimable() && matches(entry))?;
        if let LoadState::Failed(err) = &entry.state {
            return Some(Claim::Failed(replay_error(err)));
        }
        entry.state = LoadState::Loading;
        Some(Claim::Load(
            index,
            (entry.use_stmt.clone(), entry.importer.clone(), entry.importer_owner.clone()),
        ))
    })
}

/// Settle a claimed entry: `Loaded` releases its fast-path counts; `Failed`
/// keeps them, so a later use still reaches the entry and its error.
fn finish_claim(index: usize, use_stmt: &UseStmt, failure: Option<(&CompileError, Vec<String>)>) {
    LAZY_IMPORTS.with(|cell| {
        let mut entries = cell.borrow_mut();
        // `clear_lazy_imports` during the load would invalidate the index.
        let Some(entry) = entries.get_mut(index).filter(|entry| {
            entry.use_stmt.path.segments == use_stmt.path.segments && entry.use_stmt.target == use_stmt.target
        }) else {
            return;
        };
        match failure {
            Some((err, registered)) => {
                entry.state = LoadState::Failed(replay_error(err));
                if entry.glob {
                    // The module registered these names before its init failed:
                    // they resolve by ordinary lookup now, so the binding-first
                    // hook must see them to report the load error.
                    PENDING_NAMES.with(|names| {
                        let mut names = names.borrow_mut();
                        for name in registered {
                            *names.entry(name.clone()).or_insert(0) += 1;
                            entry.provides.push(name);
                        }
                    });
                }
            }
            None => {
                entry.state = LoadState::Loaded;
                LAZY_ACTIVE.with(|active| active.set(active.get().saturating_sub(1)));
                if !entry.glob {
                    PENDING_NAMES.with(|names| {
                        let mut names = names.borrow_mut();
                        for provided in &entry.provides {
                            if let Some(count) = names.get_mut(provided) {
                                *count = count.saturating_sub(1);
                            }
                        }
                    });
                }
            }
        }
    });
}

/// Marks a lazy first-use load for the module evaluator: while it is live,
/// `lazy_init_strict()` is true, so top-level statements run and initializer
/// and import errors propagate, as they do on the eager (flattened) lane,
/// instead of being skipped / swallowed as on the ordinary per-module path.
struct LazyInitGuard;

impl LazyInitGuard {
    fn enter() -> Self {
        LAZY_INIT_DEPTH.with(|depth| depth.set(depth.get() + 1));
        LazyInitGuard
    }
}

impl Drop for LazyInitGuard {
    fn drop(&mut self) {
        LAZY_INIT_DEPTH.with(|depth| depth.set(depth.get().saturating_sub(1)));
    }
}

/// Suspends lazy-init strictness (e.g. for the `__init__.spl` sibling export
/// preload, an isolated side evaluation whose result is discarded: it must not
/// run top-level code or record failures). Restored on drop.
pub(crate) struct LazyInitSuspend(u32);

impl LazyInitSuspend {
    pub(crate) fn enter() -> Self {
        LazyInitSuspend(LAZY_INIT_DEPTH.with(|depth| depth.replace(0)))
    }
}

impl Drop for LazyInitSuspend {
    fn drop(&mut self) {
        LAZY_INIT_DEPTH.with(|depth| depth.set(self.0));
    }
}

/// True while a lazy first-use load runs (eager top-level init semantics).
pub(crate) fn lazy_init_strict() -> bool {
    LAZY_INIT_DEPTH.with(Cell::get) > 0
}

/// Called by the module evaluator before it evaluates a module: a module whose
/// own evaluation already failed during a lazy load is refused with that
/// error, so its half-finished initialization never runs twice -- whether it
/// is reached as the lazy target or as an eager dependency of another one.
pub(crate) fn lazy_init_enter_module(module_path: Option<&Path>) -> Result<(), CompileError> {
    let Some(path) = module_path else {
        return Ok(());
    };
    if FAILED_MODULES.with(|failed| failed.borrow().is_empty()) {
        return Ok(());
    }
    let key = crate::interpreter::normalize_path_key(path);
    match FAILED_MODULES.with(|failed| failed.borrow().get(&key).map(replay_error)) {
        Some(err) => {
            if lazy_init_strict() {
                bump_failure_events();
            }
            Err(err)
        }
        None => Ok(()),
    }
}

fn bump_failure_events() {
    LAZY_FAILURE_EVENTS.with(|events| events.set(events.get() + 1));
}

/// See `LAZY_FAILURE_EVENTS`.
pub(crate) fn lazy_init_failure_events() -> u64 {
    LAZY_FAILURE_EVENTS.with(Cell::get)
}

/// Called by the module evaluator when evaluating a module (its definitions,
/// imports and top-level code) failed. Recorded only under a lazy first-use
/// load, and only for the module's OWN evaluation: an importer's use-list
/// check (private or unprovided name) runs after evaluation in the loader and
/// is that importer's error, not the module's.
pub(crate) fn lazy_init_record_failure(module_path: Option<&Path>, err: &CompileError) {
    if !lazy_init_strict() {
        return;
    }
    let Some(path) = module_path else {
        return;
    };
    let key = crate::interpreter::normalize_path_key(path);
    FAILED_MODULES.with(|failed| {
        failed.borrow_mut().entry(key).or_insert_with(|| replay_error(err));
    });
    bump_failure_events();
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
        crate::interpreter::insert_global_fn(functions, name.to_string(), Arc::clone(def));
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
    let value = {
        let _strict = LazyInitGuard::enter();
        super::load_and_merge_module(use_stmt, importer, functions, classes, &mut loaded_enums)?
    };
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

/// Load a claimed entry, settle its state, and alias the names it bound in
/// the current frame.
fn run_claim(
    index: usize,
    (use_stmt, importer, importer_owner): Claimed,
    env: &mut crate::value::Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<(), CompileError> {
    let is_glob = matches!(use_stmt.target, ImportTarget::Glob);
    let before: Option<(std::collections::HashSet<String>, std::collections::HashSet<String>)> =
        is_glob.then(|| (functions.keys().cloned().collect(), classes.keys().cloned().collect()));
    match load_claimed(&use_stmt, importer.as_deref(), importer_owner.as_deref(), functions, classes) {
        Ok(bound) => {
            finish_claim(index, &use_stmt, None);
            for local in &bound {
                bind_forced_name(env, local);
            }
            Ok(())
        }
        Err(err) => {
            let registered = before
                .map(|(fns, cls)| {
                    let mut added: Vec<String> = functions.keys().filter(|k| !fns.contains(*k)).cloned().collect();
                    added.extend(classes.keys().filter(|k| !cls.contains(*k)).cloned());
                    added
                })
                .unwrap_or_default();
            finish_claim(index, &use_stmt, Some((&err, registered)));
            Err(err)
        }
    }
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

/// Miss-triggered first-use hook: every ordinary lookup of `name` failed.
/// The fallback matches what an eager import would have made visible (the
/// seed's eager lane merges a loaded module's functions into one flat table),
/// without letting an unknown name initialize unrelated modules:
///
/// 1. the executing importer's named imports that bind `name`;
/// 2. the executing importer's namespace imports (`use lazy pkg.m`) and globs
///    (`use lazy pkg.m.*`): either can make a bare `f()` resolve, as the
///    eager `use` would;
/// 3. ANOTHER module's named import of exactly `name` (`use lazy a.{f}` in
///    X makes `f` visible to the entry on the eager lane too). Other modules'
///    globs and namespaces are never forced, so a typo cannot load them.
///
/// Returns `Ok(true)` when at least one module was loaded, so the caller
/// retries its lookup; `Ok(false)` when no lazy import can provide `name`
/// (the caller reports its ordinary not-found error). A load failure, now or
/// at an earlier use, is returned as the error of this use.
pub(crate) fn force_lazy_import_for(
    name: &str,
    env: &mut crate::value::Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<bool, CompileError> {
    if pending_lazy_import_count() == 0 {
        return Ok(false);
    }
    let owner = current_importer_owner();
    let binds_name = |entry: &LazyImport| entry.binds_by_name() && entry.provides.iter().any(|provided| provided == name);
    let phases: [&dyn Fn(&LazyImport) -> bool; 3] = [
        &|entry| entry.owned_by(&owner) && binds_name(entry),
        &|entry| entry.owned_by(&owner) && (entry.glob || entry.is_namespace()),
        &|entry| !entry.owned_by(&owner) && !entry.is_namespace() && binds_name(entry),
    ];
    let mut forced = false;
    for matches in phases {
        while let Some(claimed) = claim(matches) {
            match claimed {
                Claim::Failed(err) => return Err(err),
                Claim::Load(index, claimed) => run_claim(index, claimed, env, functions, classes)?,
            }
            forced = true;
            if name_now_resolvable(name, functions, classes) {
                return Ok(true);
            }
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

/// Binding-first trigger: when the CURRENTLY EXECUTING module has a lazy
/// import that binds `name` and is not loaded yet, load it before the
/// ordinary lookup runs (or report its earlier load failure).
///
/// The miss-triggered hook alone is not enough once a same-named definition
/// is already reachable: another importer's lazy load of the same module (its
/// globals then resolve through the flat map, and a write misses the owner),
/// a different module's same-named function (`use lazy a.{make}` in X,
/// `use lazy b.{make}` in Y), or this module's own failed load (its functions
/// were registered before its initializer failed). Loading at the importer's
/// own first use gives it its own bindings, as an eager import would have.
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
    while let Some(claimed) = claim(|entry| {
        entry.binds_by_name() && entry.owned_by(&owner) && entry.provides.iter().any(|provided| provided == name)
    }) {
        match claimed {
            Claim::Failed(err) => return Err(err),
            Claim::Load(index, claimed) => run_claim(index, claimed, env, functions, classes)?,
        }
    }
    Ok(())
}

/// Before checking ambiguity or reading/writing a non-local `_`-prefixed
/// private global, force ALL pending `use lazy` imports owned by the executing
/// module that could bind `name` (named imports providing `name` AND wildcard
/// `use lazy m.*`), without early-stopping after the first wildcard. When a
/// single owner binds `name` after forcing, alias `name` into `env` via
/// `bind_global` + `refresh_globals` so writes reach the owning module's store.
pub(crate) fn force_all_lazy_imports_for_private_global(
    name: &str,
    env: &mut crate::value::Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<(), CompileError> {
    if !name.starts_with('_')
        || name.len() <= 1
        || pending_lazy_import_count() == 0
        || (env.is_local(name) && env.has_overlay_entry(name))
    {
        return Ok(());
    }
    let owner = crate::interpreter::lexical_exec_owner(env);
    let mut forced_any = false;
    while let Some(claimed) = claim(|entry| {
        entry.owned_by(&owner)
            && (entry.glob || (entry.binds_by_name() && entry.provides.iter().any(|provided| provided == name)))
    }) {
        match claimed {
            Claim::Failed(err) => return Err(err),
            Claim::Load(index, claimed) => run_claim(index, claimed, env, functions, classes)?,
        }
        forced_any = true;
    }
    if forced_any && !env.is_local(name) && env.global_binding(name).is_none() {
        if let Some((source_owner, source_name)) = crate::interpreter::owner_bindings(&owner)
            .and_then(|bindings| bindings.get(name).map(std::borrow::Cow::into_owned))
        {
            if let Some(live) = crate::interpreter::owned_global(&source_owner, &source_name) {
                env.bind_global(name.to_string(), source_owner, source_name);
                env.refresh_globals([(name.to_string(), live)]);
            }
        }
    }
    Ok(())
}

/// Force all pending `use lazy` imports owned by `lexical_exec_owner(env)` that
/// could provide `name` (either a `use lazy m.*` glob or a named import listing
/// `name`), regardless of whether `name` starts with `_`.
pub(crate) fn force_all_lazy_imports_for_name(
    name: &str,
    env: &mut crate::value::Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<(), CompileError> {
    if pending_lazy_import_count() == 0 {
        return Ok(());
    }
    let owner = crate::interpreter::lexical_exec_owner(env);
    while let Some(claimed) = claim(|entry| {
        entry.owned_by(&owner)
            && (entry.glob || (entry.binds_by_name() && entry.provides.iter().any(|provided| provided == name)))
    }) {
        match claimed {
            Claim::Failed(err) => return Err(err),
            Claim::Load(index, claimed) => run_claim(index, claimed, env, functions, classes)?,
        }
    }
    Ok(())
}
