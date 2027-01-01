// Interpreter state management
//
// This module handles:
// - Thread-local state for interpreter execution
// - Execution mode state machine
// - Signal handling (Ctrl-C interrupt)
// - Configuration (DI, AOP)
// - Move tracking for unique pointers

use std::cell::RefCell;
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64};
use std::sync::{mpsc, Arc, Mutex, OnceLock};

use simple_common::actor::{Message, ThreadSpawner};
use simple_parser::ast::{Attribute, BitfieldDef, Block, EnumDef, FunctionDef, MacroDef, NewtypeDef, Node, Type};

use crate::aop_config::AopConfig;
use crate::concurrent_providers::registry::ConcurrentProviderRegistry;
use crate::di::DiConfig;
use crate::interpreter_unit::*;
use crate::value::{ModuleBindings, OwnedGlobals, Value};

// ---------------------------------------------------------------------------
// Live module-global stores
// ---------------------------------------------------------------------------
//
// A call frame never COPIES module globals: `captured_env_with_live_globals`
// (interpreter_call/core/function_exec.rs) attaches a `GlobalScope` holding
// `Arc` handles to the stores below, and the env resolves globals through
// that parent pointer. Writes go through `set_owned_global`, which
// `Arc::make_mut`s only the owner map it touches (a frame holding an older
// snapshot keeps reading its own, exactly the copy-in/copy-out semantics the
// per-call materialized env had). No template, no generation counter, no
// invalidation. doc/08_tracking/bug/seed_interpreter_env_rebuild_per_call_o_globals_2026-08-21.md

/// O(1) snapshot of every owner's live globals, for a frame's `GlobalScope`.
pub(crate) fn owned_globals_snapshot() -> OwnedGlobals {
    MODULE_GLOBALS_BY_OWNER.with(|cell| Arc::clone(&cell.borrow()))
}

pub(crate) fn owned_global(owner: &str, name: &str) -> Option<Value> {
    MODULE_GLOBALS_BY_OWNER.with(|cell| cell.borrow().get(owner).and_then(|globals| globals.get(name)).cloned())
}

pub(crate) fn owned_global_present(owner: &str, name: &str) -> bool {
    MODULE_GLOBALS_BY_OWNER.with(|cell| {
        cell.borrow()
            .get(owner)
            .is_some_and(|globals| globals.contains_key(name))
    })
}

pub(crate) fn owner_has_globals(owner: &str) -> bool {
    MODULE_GLOBALS_BY_OWNER.with(|cell| cell.borrow().contains_key(owner))
}

/// Write `name` into `owner`'s live store. With `create == false` the write
/// only lands when the name is already a global of that owner. Returns
/// whether it landed.
pub(crate) fn set_owned_global(owner: &Arc<str>, name: &str, value: Value, create: bool) -> bool {
    MODULE_GLOBALS_BY_OWNER.with(|cell| {
        let mut all = cell.borrow_mut();
        if !create && !all.get(owner).is_some_and(|globals| globals.contains_key(name)) {
            return false;
        }
        let all = Arc::make_mut(&mut *all);
        let globals = all.entry(Arc::clone(owner)).or_default();
        Arc::make_mut(globals).insert(name.to_owned(), value);
        true
    })
}

/// First use of an owner's functions: seed its live store from the initial
/// (module-load) values when no live map exists yet.
pub(crate) fn seed_owner_globals(owner: &Arc<str>) {
    if owner_has_globals(owner) {
        return;
    }
    let initial = MODULE_GLOBALS_INITIAL_BY_OWNER.with(|cell| cell.borrow().get(owner).cloned().unwrap_or_default());
    MODULE_GLOBALS_BY_OWNER.with(|cell| {
        let mut all = cell.borrow_mut();
        Arc::make_mut(&mut *all)
            .entry(Arc::clone(owner))
            .or_insert_with(|| Arc::new(initial));
    });
}

/// See `FLATTENED_OWNERS`.
pub(crate) fn is_flattened_owner(owner: &str) -> bool {
    FLATTENED_OWNERS.with(|cell| cell.borrow().contains(owner))
}

/// Reset every live store to its module-load value (module cache reuse).
pub(crate) fn reset_owned_globals_from_initial() {
    let initial = MODULE_GLOBALS_INITIAL_BY_OWNER.with(|cell| {
        cell.borrow()
            .iter()
            .map(|(owner, globals)| (Arc::clone(owner), Arc::new(globals.clone())))
            .collect::<HashMap<_, _>>()
    });
    MODULE_GLOBALS_BY_OWNER.with(|cell| *cell.borrow_mut() = Arc::new(initial));
    FLATTENED_OWNERS.with(|cell| cell.borrow_mut().clear());
}

pub(crate) fn owner_bindings(owner: &str) -> Option<Arc<ModuleBindings>> {
    MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|cell| cell.borrow().get(owner).cloned())
}

pub(crate) fn owner_glob_sources(owner: &str) -> Vec<Arc<str>> {
    EXTERN_LINK_NAMES.with(|cell| {
        cell.borrow()
            .glob_sources
            .get(owner)
            .cloned()
            .unwrap_or_default()
    })
}

pub(crate) fn reset_eval_unit_functions() {
    let stale: std::collections::HashSet<usize> = LAST_EVAL_UNIT_FUNCTIONS.with(|cell| {
        cell.borrow_mut().drain(..).collect()
    });
    if !stale.is_empty() {
        FUNCTION_OVERLOADS.with(|cell| {
            let mut map = cell.borrow_mut();
            for vec in map.values_mut() {
                vec.retain(|f| !stale.contains(&(Arc::as_ptr(f) as usize)));
            }
            map.retain(|_, vec| !vec.is_empty());
        });
        FUNCTION_MODULE_OWNER.with(|cell| {
            let mut owners = cell.borrow_mut();
            for ptr in &stale {
                owners.remove(ptr);
            }
        });
    }
    ACTIVE_EVAL_OWNERS.with(|cell| {
        let mut set = cell.borrow_mut();
        set.clear();
        set.insert(Arc::from("<entry>"));
    });
}

pub(crate) fn note_eval_unit_function(ptr: usize, owner: &Arc<str>) {
    LAST_EVAL_UNIT_FUNCTIONS.with(|cell| cell.borrow_mut().push(ptr));
    ACTIVE_EVAL_OWNERS.with(|cell| {
        cell.borrow_mut().insert(Arc::clone(owner));
    });
}

pub(crate) fn note_active_eval_owner(owner: &Arc<str>) {
    ACTIVE_EVAL_OWNERS.with(|cell| {
        cell.borrow_mut().insert(Arc::clone(owner));
    });
}

pub(crate) fn is_active_eval_owner(owner: &str) -> bool {
    ACTIVE_EVAL_OWNERS.with(|cell| {
        let set = cell.borrow();
        set.is_empty() || set.contains(owner)
    })
}

/// Cached `SIMPLE_DEBUG_DUPDISPATCH` flag for the binding-write traces below:
/// read once, like `interpreter_call`'s `debug_dupdispatch`.
fn bind_trace_enabled() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("SIMPLE_DEBUG_DUPDISPATCH").is_some())
}

pub(crate) fn record_owner_binding(importer: Arc<str>, local_name: String, binding: (Arc<str>, String)) {
    crate::interpreter::bump_registry_generation();
    note_active_eval_owner(&importer);
    note_active_eval_owner(&binding.0);
    if bind_trace_enabled() {
        eprintln!("[bind] importer={importer} local={local_name} -> ({}, {})", binding.0, binding.1);
    }
    MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|cell| {
        let mut by_owner = cell.borrow_mut();
        let bindings = by_owner.entry(importer).or_default();
        Arc::make_mut(bindings).insert(local_name, binding);
    });
}

/// Tag emitted on unlisted selective-import variable diagnostics so the JIT
/// driver propagates the error instead of silently falling back.
pub const UNLISTED_SELECTIVE_IMPORT_TAG: &str = "[E-IMPORT-UNLISTED]";

/// Substring emitted on ambiguous wildcard private-global diagnostics (matches
/// HIR lowering and native codegen from PR #22780) so the JIT driver and module
/// loader propagate the error instead of silently falling back.
pub const AMBIGUOUS_PRIVATE_GLOBAL_MARKER: &str = "ambiguous private global `";

pub(crate) fn ambiguous_private_global_message(name: &str) -> String {
    format!("ambiguous private global `{name}` must be imported explicitly")
}

pub(crate) fn is_ambiguous_private_global_error(e: &crate::error::CompileError) -> bool {
    e.to_string().contains(AMBIGUOUS_PRIVATE_GLOBAL_MARKER)
}

pub(crate) fn record_selective_import_source(importer: Arc<str>, source_owner: Arc<str>) {
    if importer == source_owner {
        return;
    }
    note_active_eval_owner(&importer);
    note_active_eval_owner(&source_owner);
    MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|cell| {
        let mut by_owner = cell.borrow_mut();
        let bindings = by_owner.entry(importer).or_default();
        Arc::make_mut(bindings).record_selective_source(source_owner);
    });
}

/// Lexical module owner for `env` (or `"<entry>"` for entry-file code).
pub(crate) fn lexical_exec_owner(env: &crate::value::Env) -> Arc<str> {
    env.scope()
        .map(|s| crate::interpreter::interpreter_module::exec_owner_of(s.owner()))
        .or_else(|| {
            env.closure_caller()
                .map(crate::interpreter::interpreter_module::exec_owner_of)
        })
        .or_else(|| CURRENT_EXEC_MODULE.with(|cell| cell.borrow().clone()))
        .unwrap_or_else(|| Arc::from("<entry>"))
}

/// True when `name` resolves via an explicit or glob import binding of the
/// executing module to a module global in another owner.
pub(crate) fn is_bound_imported_global(name: &str, env: &crate::value::Env) -> bool {
    if env.is_local(name) {
        return false;
    }
    let owner = lexical_exec_owner(env);
    let Some(binding) = owner_bindings(&owner).and_then(|b| b.get(name).map(std::borrow::Cow::into_owned)) else {
        return false;
    };
    owned_global(&binding.0, &binding.1).is_some()
}

/// Reject bare reads or writes of a module variable declared in a module that
/// the executing module selectively imported without listing `name`.
/// Matches `Lowerer::check_unlisted_selective_global` on the HIR/JIT lane.
/// Bug: seed_unlisted_import_name_write_stays_local_2026-12-26.
pub(crate) fn check_unlisted_selective_global(
    name: &str,
    env: &crate::value::Env,
) -> Result<(), crate::error::CompileError> {
    if env.is_local(name) || env.local_use_explicit(name).is_some() {
        return Ok(());
    }
    let owner = lexical_exec_owner(env);
    let Some(bindings) = owner_bindings(&owner) else {
        return Ok(());
    };
    let selective_sources = bindings.selective_sources();
    if selective_sources.is_empty() {
        return Ok(());
    }
    if owned_global(&owner, name).is_some() || bindings.get(name).is_some() {
        return Ok(());
    }
    if let Some(val) = env.get(name) {
        match val {
            Value::Function { def, .. }
                if crate::interpreter::interpreter_call::function_module_owner(def).as_deref()
                    == Some(owner.as_ref()) =>
            {
                return Ok(());
            }
            Value::Dict(_) if crate::interpreter::module_cache::module_exports_owner(val).is_some() => {
                return Ok(());
            }
            _ => {}
        }
    }
    let mut declaring_owner: Option<Arc<str>> = None;
    let mut stack: Vec<Arc<str>> = selective_sources.to_vec();
    let mut visited: std::collections::HashSet<Arc<str>> = std::collections::HashSet::new();
    while let Some(source) = stack.pop() {
        if !visited.insert(Arc::clone(&source)) {
            continue;
        }
        if owned_global(&source, name).is_some() {
            declaring_owner = Some(source);
            break;
        }
        EXTERN_LINK_NAMES.with(|cell| {
            for edge in cell.borrow().reexports.forwards(&source, name) {
                stack.push(Arc::from(edge.owner.as_str()));
            }
        });
    }
    let Some(declaring_owner) = declaring_owner else {
        return Ok(());
    };
    let mut glob_stack = owner_glob_sources(&owner);
    glob_stack.extend(env.local_use_globs().iter().cloned());
    let mut glob_visited: std::collections::HashSet<Arc<str>> = std::collections::HashSet::new();
    while let Some(glob_src) = glob_stack.pop() {
        if !glob_visited.insert(Arc::clone(&glob_src)) {
            continue;
        }
        if glob_src == declaring_owner || owned_global(&glob_src, name).is_some() {
            return Ok(());
        }
        glob_stack.extend(owner_glob_sources(&glob_src));
        if let Some(src_bindings) = owner_bindings(&glob_src) {
            if let Some(binding) = src_bindings.get(name) {
                glob_stack.push(Arc::clone(&binding.0));
            }
        }
    }
    Err(crate::error::CompileError::semantic(format!(
        "{UNLISTED_SELECTIVE_IMPORT_TAG} `{name}` is declared in `{declaring_owner}` which is imported selectively without listing `{name}`"
    )))
}

pub(crate) fn record_owner_explicit_source(importer: Arc<str>, local_name: String, source: (Arc<str>, String)) {
    MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|cell| {
        let mut by_owner = cell.borrow_mut();
        let bindings = by_owner.entry(importer).or_default();
        Arc::make_mut(bindings).record_explicit_source(local_name, source);
    });
}

/// Walk `seeds` through `MODULE_GLOBALS_BY_OWNER` and transitive `export use`
/// re-exports (`EXTERN_LINK_NAMES.reexports`) to find all distinct canonical
/// `(declaring_owner, declaring_name)` module globals reachable from `seeds`.
pub(crate) fn global_declarers_from(
    seeds: impl IntoIterator<Item = (Arc<str>, String)>,
) -> Vec<(Arc<str>, String)> {
    let mut stack: Vec<(Arc<str>, String)> = seeds.into_iter().collect();
    let mut visited: std::collections::HashSet<(Arc<str>, String)> = std::collections::HashSet::new();
    let mut declarers: Vec<(Arc<str>, String)> = Vec::new();
    while let Some((src, cur_name)) = stack.pop() {
        if !visited.insert((Arc::clone(&src), cur_name.clone())) {
            continue;
        }
        if owned_global(&src, &cur_name).is_some() {
            let declarer = (src, cur_name);
            if !declarers.contains(&declarer) {
                declarers.push(declarer);
            }
            continue;
        }
        let forwarded: Vec<(Arc<str>, String)> = EXTERN_LINK_NAMES.with(|cell| {
            cell.borrow()
                .reexports
                .forwards(&src, &cur_name)
                .map(|edge| {
                    let next_name = if edge.source == "*" {
                        cur_name.clone()
                    } else {
                        edge.source.clone()
                    };
                    (Arc::from(edge.owner.as_str()), next_name)
                })
                .collect()
        });
        stack.extend(forwarded);
    }
    declarers
}

/// Reject bare reads or writes of a `_`-prefixed private module global
/// provided by two or more distinct declaring modules through wildcard
/// imports (`use left.*` and `use right.*`) or a multi-owner re-export facade
/// (`use fac_both.{_tmp}`). Mirrors HIR lowering
/// (`Lowerer::check_ambiguous_private_global` and `promote_glob_private_global`).
/// Bug: interp_two_wildcard_owners_private_global_silent_2026-12-31.
pub(crate) fn check_ambiguous_private_global(
    name: &str,
    env: &crate::value::Env,
) -> Result<(), crate::error::CompileError> {
    // Only skip when `name` is an INITIALIZED user local (present in the frame
    // overlay and not a refreshed/bound local-`use` global or callable), not
    // merely hoisted by `mark_block_locals` before execution reaches its
    // declaration (`var _tmp = _tmp`, `_tmp = 1; var _tmp = 2`, or
    // `use left.*; use right.*; val x = _tmp; val _tmp = 42`).
    if !name.starts_with('_') || name.len() <= 1 || env.is_active_user_local(name) {
        return Ok(());
    }
    // 1. Function-body local explicit `use m.{_tmp}` overrides module globs;
    //    still refuse if `m` itself transitively re-exports two owners.
    if let Some((src_owner, src_name)) = env.local_use_explicit(name) {
        if global_declarers_from([(Arc::clone(src_owner), src_name.clone())]).len() > 1 {
            return Err(crate::error::CompileError::semantic(
                ambiguous_private_global_message(name),
            ));
        }
        return Ok(());
    }
    let owner = lexical_exec_owner(env);
    // 2. Own module's own global declaration shadows wildcard imports.
    if owned_global(&owner, name).is_some() {
        return Ok(());
    }
    // 3. Module-level explicit import (`use m.{_tmp}`): chase transitive
    //    re-exports from the pre-collapse source so `use fac_both.{_tmp}`
    //    refuses while `use facade_l.{_tmp}; use right.*` disambiguates.
    if let Some(bindings) = owner_bindings(&owner) {
        if let Some((src_owner, src_name)) = bindings.explicit_source(name) {
            if global_declarers_from([(Arc::clone(src_owner), src_name.clone())]).len() > 1 {
                return Err(crate::error::CompileError::semantic(
                    ambiguous_private_global_message(name),
                ));
            }
            return Ok(());
        }
    }
    let local_globs = env.local_use_globs();
    let direct_globs = owner_glob_sources(&owner);
    if local_globs.is_empty() && direct_globs.is_empty() {
        return Ok(());
    }
    if let Some(val) = env.get(name) {
        match val {
            Value::Function { def, .. }
                if crate::interpreter::interpreter_call::function_module_owner(def).as_deref()
                    == Some(owner.as_ref()) =>
            {
                return Ok(());
            }
            Value::Dict(_) if crate::interpreter::module_cache::module_exports_owner(val).is_some() => {
                return Ok(());
            }
            _ => {}
        }
    }
    let seeds = local_globs
        .iter()
        .cloned()
        .chain(direct_globs)
        .map(|src| (src, name.to_owned()));
    if global_declarers_from(seeds).len() > 1 {
        return Err(crate::error::CompileError::semantic(
            ambiguous_private_global_message(name),
        ));
    }
    Ok(())
}

/// Glob counterpart of [`record_owner_binding`]: one name of a `use m.*`
/// expanded name by name. It never replaces an explicit binding
/// (`ModuleBindings::insert_from_glob`).
pub(crate) fn record_owner_glob_binding(importer: Arc<str>, local_name: String, binding: (Arc<str>, String)) {
    crate::interpreter::bump_registry_generation();
    note_active_eval_owner(&importer);
    note_active_eval_owner(&binding.0);
    if local_name == "*" {
        EXTERN_LINK_NAMES.with(|cell| {
            let mut links = cell.borrow_mut();
            let sources = links.glob_sources.entry(Arc::clone(&importer)).or_default();
            if !sources.contains(&binding.0) {
                sources.push(Arc::clone(&binding.0));
            }
        });
    }
    if bind_trace_enabled() {
        eprintln!("[bind-glob] importer={importer} local={local_name} -> ({}, {})", binding.0, binding.1);
    }
    MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|cell| {
        let mut by_owner = cell.borrow_mut();
        let bindings = by_owner.entry(importer).or_default();
        Arc::make_mut(bindings).insert_from_glob(local_name, binding);
    });
}

/// Bind every key of `names` in `importer` the way `source_owner` binds it,
/// by reference (`ModuleBindings::push_layer`) -- the whole-surface import
/// that used to be one `record_owner_binding` per exported name. The source's
/// table is snapshotted NOW, so later lazy lookups answer exactly what the
/// per-name copy would have recorded at this point.
pub(crate) fn record_owner_binding_layer(importer: Arc<str>, source_owner: Arc<str>, names: Arc<crate::value::ModuleTable>) {
    crate::interpreter::bump_registry_generation();
    note_active_eval_owner(&importer);
    note_active_eval_owner(&source_owner);
    EXTERN_LINK_NAMES.with(|cell| {
        let mut links = cell.borrow_mut();
        let sources = links.glob_sources.entry(Arc::clone(&importer)).or_default();
        if !sources.contains(&source_owner) {
            sources.push(Arc::clone(&source_owner));
        }
    });
    if bind_trace_enabled() {
        eprintln!("[bind-layer] importer={importer} source={source_owner}");
    }
    let source = owner_bindings(&source_owner);
    MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|cell| {
        let mut by_owner = cell.borrow_mut();
        let bindings = by_owner.entry(importer).or_default();
        Arc::make_mut(bindings).push_layer(source_owner, names, source);
    });
}

/// Debug census of the module-global stores, printed by the mem-trace report
/// (`mem_trace.rs`). Restored after a concurrent-session reconcile clobbered
/// the original definition while its call site survived on main.
pub(crate) fn report_globals_census() {
    let flat = MODULE_GLOBALS.with(|c| c.borrow().len());
    let (owners, owned_entries) = MODULE_GLOBALS_BY_OWNER.with(|c| {
        let m = c.borrow();
        (m.len(), m.values().map(|g| g.len()).sum::<usize>())
    });
    let envs = MODULE_ENV_BY_OWNER.with(|c| c.borrow().len());
    let bindings = MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|c| c.borrow().values().map(|b| b.len()).sum::<usize>());
    eprintln!(
        "[mem] globals census: flat={flat} owners={owners} owned_entries={owned_entries} module_envs={envs} import_bindings={bindings}"
    );
}

/// Information about a literal function for custom string suffix handling.
///
/// Literal functions allow explicit override of suffix → type mapping:
/// ```simple
/// literal fn _re(s: text) -> Regex:
///     Regex.compile(s)
/// ```
#[derive(Debug, Clone)]
pub struct LiteralFunctionInfo {
    /// The suffix without leading underscore (e.g., "re" for _re)
    pub suffix: String,
    /// The return type of the literal function
    pub return_type: Option<Type>,
    /// The parameter name for the string value
    pub param_name: String,
    /// The function body
    pub body: Block,
}

/// Synthetic attribute-name prefix used to carry a flattened function's true
/// owning-module path *inside the AST node itself*, from import-flatten time
/// (`pipeline::module_loader::strip_flattened_import_nodes`) to interpreter
/// registration (`interpreter_eval.rs`).
///
/// Why an attribute and not a span/side-table: the `bin/simple run`/`-c` path
/// splices every imported module's top-level items into one combined
/// `Vec<Node>` *before* the interpreter runs, so registration sees a fresh
/// `FunctionDef` value with no idea which file it came from. A side-table keyed
/// by `(name, span.line, span.column)` collides whenever two files define a
/// same-named function at the same line/column (identical file layout), which
/// would silently mis-resolve. `FunctionDef.attributes` is a `Vec<Attribute>`
/// that travels *with* the node value and survives the `f.clone()` registration
/// does, so encoding `"<prefix><module-path>"` as a synthetic attribute name is
/// collision-proof (each node carries its own owner) and needs no new AST field
/// (52 construction sites) or parser change. The prefix is deliberately
/// non-source-legal so it can never clash with a user attribute; it is only
/// ever present in the in-memory flattened AST during a run, never in source,
/// so the lint "unknown attribute" check never sees it.
pub(crate) const FLATTEN_MODULE_OWNER_ATTR_PREFIX: &str = "__simple_flatten_module_owner__=";
pub(crate) const FLATTEN_GLOBAL_OWNER_MARKER_PREFIX: &str = "__simple_flatten_global_owner__=";
pub(crate) const FLATTEN_IMPORT_BINDING_MARKER_PREFIX: &str = "__simple_flatten_import_binding__=";
/// Owner of the imported top-level STATEMENT that follows (expression,
/// assignment, control flow), emitted by the flattener because imported
/// statements land in the entry's item list next to entry-owned ones. Read
/// only by the interpreter's flattened global views (`interpreter_eval.rs`),
/// so the entry's import view is never applied to another module's code.
pub(crate) const FLATTEN_STATEMENT_OWNER_MARKER_PREFIX: &str = "__simple_flatten_statement_owner__=";
/// Whole-module import (`use a.b` / `use a.b as m`): importer, local namespace
/// name, source owner. Kept apart from the import-binding prefix because a
/// whole-module import binds no symbol and that prefix has several consumers.
/// Read only by HIR lowering (`Lowerer::collect_flattened_import_aliases`).
pub(crate) const FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX: &str = "__simple_flatten_module_namespace__=";

/// Decode a `__simple_flatten_module_namespace__=` marker into
/// `(importer, local_name, source_owner)`.
pub(crate) fn decode_module_namespace_marker(marker: &str) -> Option<(&str, &str, &str)> {
    let mut raw = marker.strip_prefix(FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX)?;
    let importer = decode_marker_field(&mut raw)?;
    let local_name = decode_marker_field(&mut raw)?;
    let source_owner = decode_marker_field(&mut raw)?;
    raw.is_empty().then_some((importer, local_name, source_owner))
}

/// Decode one `<len>:<value>` field of a flatten marker name.
///
/// Encoder: `pipeline::module_loader::import_binding_marker_name`.
pub(crate) fn decode_marker_field<'a>(raw: &mut &'a str) -> Option<&'a str> {
    let colon = raw.find(':')?;
    let len = raw[..colon].parse::<usize>().ok()?;
    let value_and_tail = &raw[colon + 1..];
    if len > value_and_tail.len() || !value_and_tail.is_char_boundary(len) {
        return None;
    }
    let (value, tail) = value_and_tail.split_at(len);
    *raw = tail;
    Some(value)
}

/// Decode a `__simple_flatten_import_binding__=` marker into
/// `(importer, local_name, source_owner, source_name)`.
///
/// Shared by the interpreter (which builds its module-global binding tables from
/// it) and by HIR lowering (which needs the same alias->source map so the
/// CODEGEN lane can resolve `use m.{f as g}`; see
/// `doc/08_tracking/bug/aliased_use_import_does_not_bind_in_transitive_module_2026-08-10.md`).
/// Keeping one decoder means the two lanes cannot drift apart.
pub(crate) fn decode_import_binding_marker(marker: &str) -> Option<(&str, &str, &str, &str)> {
    let mut raw = marker.strip_prefix(FLATTEN_IMPORT_BINDING_MARKER_PREFIX)?;
    let importer = decode_marker_field(&mut raw)?;
    let local_name = decode_marker_field(&mut raw)?;
    let source_owner = decode_marker_field(&mut raw)?;
    let source_name = decode_marker_field(&mut raw)?;
    if !raw.is_empty() {
        return None;
    }
    Some((importer, local_name, source_owner, source_name))
}

/// Owner-unique symbol name for a free function that cannot keep its bare name
/// once its module is flattened into the single compilation unit.
///
/// This mirrors the native-project lane, which has always disambiguated
/// same-named free functions from different owning modules by prefixing the
/// declaring module (`pipeline/native_project/imports.rs`: `raw_to_mangled`
/// stores `format!("{module_prefix}__{name}")`, sanitized). The flattened lane
/// had no equivalent, so an imported `main` was simply DROPPED
/// (`pipeline::module_loader::strip_flattened_import_nodes`) and an alias to it
/// bound the ENTRY module's `main` instead -- measured as unbounded recursion.
/// See `doc/08_tracking/bug/flattened_lane_does_not_mangle_duplicate_function_names_2026-08-10.md`.
///
/// `owner` is a `normalize_path_key` string, which is exactly what the import
/// binding marker records as its `source_owner` field, so the producer
/// (flattening) and the consumer (HIR lowering) derive the identical symbol
/// without having to share a side table. The name only has to be stable and
/// unique *within one compilation*, so embedding the normalized path is enough;
/// it is hashed to keep the symbol bounded and host-linker legal.
/// Prefix of every [`flatten_owner_mangled_name`] symbol. Such a symbol is an
/// owner IDENTITY, not a `module__name` qualifier: codegen must never bind a
/// bare name to it by suffix (the bare name denotes the default owner).
pub(crate) const FLATTEN_OWNER_SYMBOL_PREFIX: &str = "__spl_flat_";

pub(crate) fn flatten_owner_mangled_name(owner: &str, name: &str) -> String {
    // FNV-1a over the owner path: deterministic, no external dependency, and
    // stable across the two call sites within a single run.
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in owner.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    // A readable stem keeps the symbol diagnosable in a symbol table dump.
    // Built in one allocation: the interpreter's import-bound call path
    // mangles on every call.
    let stem = owner.rsplit(['/', '\\']).next().unwrap_or(owner);
    let mut mangled = String::with_capacity(FLATTEN_OWNER_SYMBOL_PREFIX.len() + stem.len() + 19 + name.len());
    mangled.push_str(FLATTEN_OWNER_SYMBOL_PREFIX);
    mangled.extend(stem.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }));
    {
        use std::fmt::Write as _;
        let _ = write!(mangled, "_{hash:016x}__{name}");
    }
    mangled
}

/// Source-level name behind a [`flatten_owner_mangled_name`] symbol
/// (`__spl_flat_<stem>_<16 hex>__<name>` -> `<name>`), or `name` itself when
/// it is not such a symbol. Owner-keyed registries index a renamed class
/// under the name its own module writes.
pub(crate) fn flatten_owner_source_name(name: &str) -> &str {
    let Some(rest) = name.strip_prefix(FLATTEN_OWNER_SYMBOL_PREFIX) else {
        return name;
    };
    let bytes = rest.as_bytes();
    // The hash is exactly 16 lowercase hex digits between `_` and `__`.
    for start in 0..bytes.len() {
        let end = start + 1 + 16;
        if bytes[start] == b'_'
            && bytes.len() > end + 2
            && bytes[start + 1..end].iter().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            && &bytes[end..end + 2] == b"__"
        {
            return &rest[end + 2..];
        }
    }
    name
}

pub(crate) fn tag_function_module_owner(function: &mut FunctionDef, owner: &str) {
    if function
        .attributes
        .iter()
        .any(|attribute| attribute.name.starts_with(FLATTEN_MODULE_OWNER_ATTR_PREFIX))
    {
        return;
    }
    function.attributes.push(Attribute {
        span: function.span,
        name: format!("{FLATTEN_MODULE_OWNER_ATTR_PREFIX}{owner}"),
        value: None,
        args: None,
        named_args: None,
    });
}

/// Owner named by a flattened statement-owner marker
/// ([`FLATTEN_STATEMENT_OWNER_MARKER_PREFIX`]), else `None`.
pub fn flatten_statement_owner_marker(node: &Node) -> Option<&str> {
    match node {
        Node::Const(marker) => marker.name.strip_prefix(FLATTEN_STATEMENT_OWNER_MARKER_PREFIX),
        _ => None,
    }
}

/// Make `function` the carrier of imported top-level statements of `owner`:
/// an owner-unique symbol plus the owner attribute, so HIR lowers its body as
/// code of `owner` (`Lowerer::flatten_owner_of`), exactly like a function the
/// module declared itself. `index` keeps several carriers of one owner apart,
/// and the `$` suffix prevents any collision with user-declarable identifiers.
pub fn tag_flattened_statement_carrier(function: &mut FunctionDef, owner: &str, index: usize) {
    function.name = flatten_owner_mangled_name(owner, &format!("toplevel_statements_{index}$"));
    function.visibility = simple_parser::ast::Visibility::Public;
    tag_function_module_owner(function, owner);
}

//==============================================================================
// Thread-local state declarations
//==============================================================================

thread_local! {
    pub(crate) static DI_CONFIG: RefCell<Option<Arc<DiConfig>>> = const { RefCell::new(None) };
    pub(crate) static DI_SINGLETONS: RefCell<HashMap<String, Value>> = RefCell::new(HashMap::new());
    pub(crate) static AOP_CONFIG: RefCell<Option<Arc<AopConfig>>> = const { RefCell::new(None) };
    /// Concurrent provider registry for DI-based backend switching.
    pub(crate) static CONCURRENT_REGISTRY: RefCell<Arc<ConcurrentProviderRegistry>> =
        RefCell::new(Arc::new(ConcurrentProviderRegistry::default()));
    /// Command line arguments passed to the Simple interpreter
    pub(crate) static INTERPRETER_ARGS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    pub(crate) static DEBUG_CALL_STACK: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    /// Current file being evaluated (for module resolution)
    pub(crate) static CURRENT_FILE: RefCell<Option<PathBuf>> = const { RefCell::new(None) };
    /// Span of the module-level node currently being evaluated by the
    /// interpreter. Set at each statement-execution loop head so semantic
    /// errors raised deep in expression evaluation can still be reported with
    /// the enclosing statement's file:line:col (bug row:
    /// seed_semantic_error_missing_position_2026-11-09). `Expr` itself
    /// carries no span, so statement granularity is the finest available.
    pub(crate) static CURRENT_NODE_SPAN: RefCell<Option<simple_parser::Span>> = const { RefCell::new(None) };
    /// Interface bindings for static polymorphism (trait_name -> impl_type_name)
    /// When a binding exists, method calls on trait objects use static dispatch
    /// to the bound implementation type.
    pub(crate) static INTERFACE_BINDINGS: RefCell<HashMap<String, String>> = RefCell::new(HashMap::new());
}

/// Global interrupt flag for Ctrl-C handling.
///
/// This flag is set to true when the user presses Ctrl-C, signaling that
/// execution should stop gracefully. The interpreter checks this flag
/// at loop iterations and other long-running operations.
///
/// Thread-safe via atomic operations with SeqCst ordering for signal handlers.
pub(crate) static INTERRUPT_REQUESTED: AtomicBool = AtomicBool::new(false);

/// Global debug mode flag.
///
/// When set to true, debug print statements (dprint) will output.
/// When false, dprint calls are silently ignored.
/// Thread-safe via atomic operations.
/// Default: true in debug builds, false in release builds.
#[cfg(debug_assertions)]
pub(crate) static DEBUG_MODE: AtomicBool = AtomicBool::new(true);

#[cfg(not(debug_assertions))]
pub(crate) static DEBUG_MODE: AtomicBool = AtomicBool::new(false);

/// Execution limit to prevent infinite loops (default: 10 million operations)
pub(crate) static EXECUTION_LIMIT: AtomicU64 = AtomicU64::new(10_000_000);

/// Current instruction count (reset per execution)
pub(crate) static INSTRUCTION_COUNT: AtomicU64 = AtomicU64::new(0);

/// Whether execution limit checking is enabled (default: true in debug builds)
#[cfg(debug_assertions)]
pub(crate) static EXECUTION_LIMIT_ENABLED: AtomicBool = AtomicBool::new(true);

#[cfg(not(debug_assertions))]
pub(crate) static EXECUTION_LIMIT_ENABLED: AtomicBool = AtomicBool::new(false);

// Stack overflow and timeout atomics are in simple-common for cross-crate access.
pub(crate) use simple_common::fault_detection::RECURSION_DEPTH;
pub(crate) use simple_common::fault_detection::MAX_RECURSION_DEPTH;
pub(crate) use simple_common::fault_detection::STACK_OVERFLOW_DETECTION_ENABLED;
pub(crate) use simple_common::fault_detection::TIMEOUT_EXCEEDED;

/// Debug aid (env-gated, off by default): trace CONST_NAMES lifecycle for one
/// name. Enable with SIMPLE_CONST_TRACE=<name> (or "*" for all names); prints
/// site + name to stderr at every insert/remove/frame-boundary touchpoint.
/// Used to root-cause the unframed-static-method const-poisoning bug
/// (doc/08_tracking/bug/interp_var_reassign_const_after_me_method_in_spec_2026-07-21.md);
/// keep for the next CONST_NAMES scoping regression — this is a recurring class.
pub(crate) fn const_trace_target() -> Option<&'static str> {
    static TARGET: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    TARGET
        .get_or_init(|| std::env::var("SIMPLE_CONST_TRACE").ok())
        .as_deref()
}

pub(crate) fn const_trace(site: &str, name: &str) {
    if let Some(traced) = const_trace_target() {
        if traced == name || traced == "*" {
            eprintln!("[const-trace] {} name={}", site, name);
        }
    }
}

#[derive(Debug, Clone, Default)]
pub(crate) struct PendingCallGenerics {
    pub fn_args: Option<Vec<Type>>,
    pub class_args: Option<Vec<Type>>,
    pub class_name: Option<String>,
}

pub(crate) struct PendingCallGenericsGuard {
    saved_len: usize,
}

impl PendingCallGenericsGuard {
    pub(crate) fn push(generics: Option<PendingCallGenerics>) -> Self {
        let resolved = generics.map(|g| PendingCallGenerics {
            fn_args: g
                .fn_args
                .map(|args| args.iter().map(resolve_generic_type_in_scope).collect()),
            class_args: g
                .class_args
                .map(|args| args.iter().map(resolve_generic_type_in_scope).collect()),
            class_name: g.class_name,
        });
        let saved_len = PENDING_CALL_GENERICS.with(|cell| {
            let mut stack = cell.borrow_mut();
            let len = stack.len();
            stack.push(resolved);
            len
        });
        Self { saved_len }
    }
}

impl Drop for PendingCallGenericsGuard {
    fn drop(&mut self) {
        PENDING_CALL_GENERICS.with(|cell| {
            cell.borrow_mut().truncate(self.saved_len);
        });
    }
}

pub(crate) fn take_pending_call_generics() -> Option<PendingCallGenerics> {
    PENDING_CALL_GENERICS.with(|cell| cell.borrow_mut().last_mut().and_then(|slot| slot.take()))
}

fn expected_target_from_generic(
    receiver: &simple_parser::ast::Expr,
    method: &str,
    generic_args: &[Type],
) -> (Option<Vec<Type>>, Option<String>, Option<Vec<Type>>) {
    let (mut class_args, mut class_name) = match receiver {
        simple_parser::ast::Expr::GenericInst { expr, type_args } if !type_args.is_empty() => (
            Some(type_args.clone()),
            match expr.as_ref() {
                simple_parser::ast::Expr::Identifier(n) => Some(n.clone()),
                _ => None,
            },
        ),
        simple_parser::ast::Expr::Identifier(ident) => {
            let bound = GENERIC_TYPE_BINDINGS.with(|cell| cell.borrow().get(ident).cloned());
            match bound.map(|t| resolve_generic_type_in_scope(&t)) {
                Some(Type::Generic { name, args }) if !args.is_empty() => (Some(args), Some(name)),
                Some(Type::Array { size: None, .. }) => (None, Some("array".to_string())),
                Some(Type::Simple(name)) => (None, Some(name)),
                _ => (None, None),
            }
        }
        _ => (None, None),
    };
    if class_args.is_none() {
        if let simple_parser::ast::Expr::Identifier(cls) = receiver {
            if let Some(Type::Generic { name, args }) = current_expected_target_type() {
                if &name == cls && !args.is_empty() {
                    class_name = Some(name);
                    class_args = Some(args);
                }
            }
        }
    }
    let fn_args = if !generic_args.is_empty() {
        Some(generic_args.to_vec())
    } else if method == "collect" {
        Some(vec![current_expected_target_type().unwrap_or_else(|| Type::Array {
            element: Box::new(Type::Simple("Any".to_string())),
            size: None,
        })])
    } else {
        None
    };
    (class_args, class_name, fn_args)
}

pub(crate) fn push_method_call_generics(
    receiver: &simple_parser::ast::Expr,
    generic_args: &[Type],
) -> PendingCallGenericsGuard {
    push_method_call_generics_with_method(receiver, "", generic_args)
}

pub(crate) fn push_method_call_generics_with_method(
    receiver: &simple_parser::ast::Expr,
    method: &str,
    generic_args: &[Type],
) -> PendingCallGenericsGuard {
    let (class_args, class_name, fn_args) = expected_target_from_generic(receiver, method, generic_args);
    let pending = if fn_args.is_some() || class_args.is_some() || class_name.is_some() {
        Some(PendingCallGenerics {
            fn_args,
            class_args,
            class_name,
        })
    } else {
        None
    };
    PendingCallGenericsGuard::push(pending)
}

pub(crate) struct ExpectedTargetTypeGuard {
    prev_len: Option<usize>,
}

pub(crate) fn push_expected_target_type(ty: Option<Type>) -> ExpectedTargetTypeGuard {
    let prev_len = EXPECTED_TARGET_TYPE.with(|cell| {
        let mut stack = cell.borrow_mut();
        // An untyped initializer or array element often sits inside another
        // untyped expression. Its observable context is already empty.
        if ty.is_none() && stack.last().and_then(Option::as_ref).is_none() {
            return None;
        }
        let len = stack.len();
        stack.push(ty);
        Some(len)
    });
    ExpectedTargetTypeGuard { prev_len }
}

impl Drop for ExpectedTargetTypeGuard {
    fn drop(&mut self) {
        if let Some(len) = self.prev_len {
            EXPECTED_TARGET_TYPE.with(|cell| cell.borrow_mut().truncate(len));
        }
    }
}

pub(crate) fn current_expected_target_type() -> Option<Type> {
    EXPECTED_TARGET_TYPE.with(|cell| cell.borrow().last().cloned().flatten())
}

pub(crate) struct CurrentFnReturnTypeGuard {
    prev_len: usize,
}

pub(crate) fn push_current_fn_return_type(ty: Option<Type>) -> CurrentFnReturnTypeGuard {
    let prev_len = CURRENT_FN_RETURN_TYPE.with(|cell| {
        let mut stack = cell.borrow_mut();
        let len = stack.len();
        stack.push(ty);
        len
    });
    CurrentFnReturnTypeGuard { prev_len }
}

impl Drop for CurrentFnReturnTypeGuard {
    fn drop(&mut self) {
        CURRENT_FN_RETURN_TYPE.with(|cell| {
            cell.borrow_mut().truncate(self.prev_len);
        });
    }
}

pub(crate) fn current_fn_return_type() -> Option<Type> {
    CURRENT_FN_RETURN_TYPE.with(|cell| cell.borrow().last().cloned().flatten())
}

pub(crate) fn record_global_declared_slot_type(owner: Option<&str>, name: &str, ty: Option<&Type>) {
    let key = (owner.map(str::to_owned), name.to_owned());
    let resolved = ty.map(resolve_declared_type_alias);
    GLOBAL_DECLARED_SLOT_TYPES.with(|cell| {
        let mut map = cell.borrow_mut();
        match resolved.as_ref().filter(|t| crate::interpreter::should_record_declared_slot_type(t)) {
            Some(narrow) => {
                map.insert(key, narrow.clone());
            }
            None => {
                map.remove(&key);
            }
        }
    });
}

pub(crate) fn record_declared_type_alias(name: &str, ty: &Type) {
    DECLARED_TYPE_ALIASES.with(|cell| {
        cell.borrow_mut().insert(name.to_owned(), ty.clone());
    });
}

thread_local! {
    static BUILTIN_FN_ALIASES: RefCell<HashMap<String, String>> = RefCell::new(HashMap::new());
}

pub(crate) fn record_builtin_function_alias(alias: &str, target: &str) {
    BUILTIN_FN_ALIASES.with(|cell| {
        cell.borrow_mut().insert(alias.to_owned(), target.to_owned());
    });
}

pub(crate) fn resolve_builtin_function_alias(name: &str) -> Option<String> {
    BUILTIN_FN_ALIASES.with(|cell| {
        let map = cell.borrow();
        let mut cur = map.get(name)?.as_str();
        for _ in 0..=map.len() {
            match map.get(cur) {
                Some(next) if next != cur => cur = next.as_str(),
                Some(_) => return None,
                None => return Some(cur.to_owned()),
            }
        }
        None
    })
}

pub(crate) fn resolve_declared_type_alias(ty: &Type) -> Type {
    fn resolve_inner(ty: &Type, aliases: &HashMap<String, Type>, depth: u8) -> Type {
        if depth == 0 {
            return ty.clone();
        }
        match ty {
            Type::Simple(name) => match aliases.get(name) {
                Some(target) => resolve_inner(target, aliases, depth - 1),
                None => ty.clone(),
            },
            Type::Array { element, size } => Type::Array {
                element: Box::new(resolve_inner(element, aliases, depth - 1)),
                size: size.clone(),
            },
            Type::Optional(inner) => Type::Optional(Box::new(resolve_inner(inner, aliases, depth - 1))),
            Type::Capability { capability, inner } => Type::Capability {
                capability: *capability,
                inner: Box::new(resolve_inner(inner, aliases, depth - 1)),
            },
            Type::Generic { name, args } => Type::Generic {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|arg| resolve_inner(arg, aliases, depth - 1))
                    .collect(),
            },
            _ => ty.clone(),
        }
    }
    DECLARED_TYPE_ALIASES.with(|cell| {
        let aliases = cell.borrow();
        if aliases.is_empty() {
            return ty.clone();
        }
        resolve_inner(ty, &aliases, 8)
    })
}

pub(crate) fn global_declared_slot_type(env: &crate::value::Env, name: &str) -> Option<Type> {
    if env.is_local(name) {
        return None;
    }
    GLOBAL_DECLARED_SLOT_TYPES.with(|cell| {
        let map = cell.borrow();
        if let Some((owner, source_name)) = env.global_binding(name) {
            if let Some(ty) = map.get(&(Some(owner.to_string()), source_name)) {
                return Some(ty.clone());
            }
        }
        if let Some(ty) = map.get(&(None, name.to_string())) {
            return Some(ty.clone());
        }
        CURRENT_EXEC_MODULE.with(|mod_cell| {
            mod_cell
                .borrow()
                .as_ref()
                .and_then(|owner| map.get(&(Some(owner.to_string()), name.to_string())).cloned())
        })
    })
}

pub(crate) struct GenericTypeBindingsGuard {
    prev: Option<HashMap<String, Type>>,
}

impl GenericTypeBindingsGuard {
    pub(crate) fn enter(updates: HashMap<String, Type>) -> Self {
        if updates.is_empty() {
            return Self { prev: None };
        }
        let prev = GENERIC_TYPE_BINDINGS.with(|cell| {
            let mut map = cell.borrow_mut();
            let saved = map.clone();
            for (k, v) in updates {
                map.insert(k, v);
            }
            saved
        });
        Self { prev: Some(prev) }
    }
}

impl Drop for GenericTypeBindingsGuard {
    fn drop(&mut self) {
        if let Some(prev) = self.prev.take() {
            GENERIC_TYPE_BINDINGS.with(|cell| {
                *cell.borrow_mut() = prev;
            });
        }
    }
}

pub(crate) fn resolve_generic_type_in_scope(ty: &Type) -> Type {
    GENERIC_TYPE_BINDINGS.with(|cell| {
        let bindings = cell.borrow();
        if bindings.is_empty() {
            return ty.clone();
        }
        substitute_type_with_bindings(ty, &bindings, 0)
    })
}

fn substitute_type_with_bindings(ty: &Type, bindings: &HashMap<String, Type>, depth: usize) -> Type {
    if depth >= 8 {
        return ty.clone();
    }
    match ty {
        Type::Simple(name) => {
            if let Some(bound) = bindings.get(name) {
                if !matches!(bound, Type::Simple(n) if n == name) {
                    return substitute_type_with_bindings(bound, bindings, depth + 1);
                }
            }
            ty.clone()
        }
        Type::Generic { name, args } => {
            if args.is_empty() {
                if let Some(bound) = bindings.get(name) {
                    if !matches!(bound, Type::Generic { name: n, args: a } if a.is_empty() && n == name) {
                        return substitute_type_with_bindings(bound, bindings, depth + 1);
                    }
                }
            }
            Type::Generic {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| substitute_type_with_bindings(a, bindings, depth + 1))
                    .collect(),
            }
        }
        Type::Optional(inner) => Type::Optional(Box::new(substitute_type_with_bindings(inner, bindings, depth + 1))),
        Type::Array { element, size } => Type::Array {
            element: Box::new(substitute_type_with_bindings(element, bindings, depth + 1)),
            size: size.clone(),
        },
        Type::Tuple(items) => Type::Tuple(
            items
                .iter()
                .map(|t| substitute_type_with_bindings(t, bindings, depth + 1))
                .collect(),
        ),
        Type::Pointer { kind, inner } => Type::Pointer {
            kind: *kind,
            inner: Box::new(substitute_type_with_bindings(inner, bindings, depth + 1)),
        },
        Type::Capability { capability, inner } => Type::Capability {
            capability: *capability,
            inner: Box::new(substitute_type_with_bindings(inner, bindings, depth + 1)),
        },
        Type::Function { params, ret } => Type::Function {
            params: params
                .iter()
                .map(|t| substitute_type_with_bindings(t, bindings, depth + 1))
                .collect(),
            ret: ret
                .as_ref()
                .map(|r| Box::new(substitute_type_with_bindings(r, bindings, depth + 1))),
        },
        Type::Union(items) => Type::Union(
            items
                .iter()
                .map(|t| substitute_type_with_bindings(t, bindings, depth + 1))
                .collect(),
        ),
        Type::Simd { lanes, element } => Type::Simd {
            lanes: *lanes,
            element: Box::new(substitute_type_with_bindings(element, bindings, depth + 1)),
        },
        _ => ty.clone(),
    }
}

fn value_to_ast_type(val: &Value) -> Option<Type> {
    match val {
        Value::Int(_) => Some(Type::Simple("i64".to_string())),
        Value::UInt { width, .. } => Some(Type::Simple(match width {
            8 => "u8".to_string(),
            16 => "u16".to_string(),
            32 => "u32".to_string(),
            _ => "u64".to_string(),
        })),
        Value::Float(_) => Some(Type::Simple("f64".to_string())),
        Value::Float32(_) => Some(Type::Simple("f32".to_string())),
        Value::Bool(_) => Some(Type::Simple("bool".to_string())),
        Value::Str(_) | Value::StrBytes(_) => Some(Type::Simple("text".to_string())),
        Value::Symbol(_) => Some(Type::Simple("Symbol".to_string())),
        Value::Object { class, .. } => Some(Type::Simple(class.clone())),
        Value::ClassInstance(inst) => Some(Type::Simple(inst.class().to_string())),
        Value::Enum { enum_name, .. } => Some(Type::Simple(enum_name.clone())),
        Value::Unique(u) => value_to_ast_type(u.inner()),
        Value::Shared(s) => value_to_ast_type(s.inner()),
        Value::Borrow(b) => value_to_ast_type(&*b.inner()),
        Value::BorrowMut(b) => value_to_ast_type(&*b.inner()),
        Value::Array(items) => {
            let elem = items.iter().find(|v| !matches!(v, Value::Nil)).and_then(value_to_ast_type)?;
            Some(Type::Array {
                element: Box::new(elem),
                size: None,
            })
        }
        Value::Tuple(items) => {
            let mut elem_tys = Vec::with_capacity(items.len());
            for item in items {
                elem_tys.push(value_to_ast_type(item)?);
            }
            Some(Type::Tuple(elem_tys))
        }
        _ => None,
    }
}

pub(crate) fn unify_generic_type_value(
    expected: &Type,
    actual: &Value,
    type_params: &std::collections::HashSet<String>,
    bindings: &mut HashMap<String, Type>,
) {
    if type_params.is_empty() {
        return;
    }
    match expected {
        Type::Simple(name) if type_params.contains(name) => {
            if !bindings.contains_key(name) {
                if let Some(inferred) = value_to_ast_type(actual) {
                    bindings.insert(name.clone(), inferred);
                }
            }
        }
        Type::Array { element, size } => {
            if let Value::Array(items) = actual {
                if let Some(size_expr) = size {
                    if let simple_parser::ast::Expr::Identifier(n) = size_expr.as_ref() {
                        if type_params.contains(n) && !bindings.contains_key(n) {
                            bindings.insert(n.clone(), Type::Simple(items.len().to_string()));
                        }
                    }
                }
                for item in items.iter() {
                    if !matches!(item, Value::Nil) {
                        unify_generic_type_value(element, item, type_params, bindings);
                        break;
                    }
                }
            }
        }
        Type::Tuple(elem_tys) => {
            if let Value::Tuple(vals) = actual {
                for (et, av) in elem_tys.iter().zip(vals.iter()) {
                    unify_generic_type_value(et, av, type_params, bindings);
                }
            }
        }
        Type::Optional(inner) => match actual {
            Value::Enum {
                enum_name,
                variant,
                payload,
            } if enum_name == "Option" && variant == "Some" => {
                if let Some(first) = payload.as_deref() {
                    unify_generic_type_value(inner, first, type_params, bindings);
                }
            }
            Value::Nil => {}
            Value::Enum { enum_name, variant, .. } if enum_name == "Option" && variant == "None" => {}
            other => unify_generic_type_value(inner, other, type_params, bindings),
        },
        Type::Generic { name, args } if args.is_empty() && type_params.contains(name) => {
            if !bindings.contains_key(name) {
                if let Some(inferred) = value_to_ast_type(actual) {
                    bindings.insert(name.clone(), inferred);
                }
            }
        }
        Type::Generic { name, args } if name == "Option" && args.len() == 1 => {
            if let Value::Enum {
                enum_name,
                variant,
                payload,
            } = actual
            {
                if enum_name == "Option" && variant == "Some" {
                    if let Some(first) = payload.as_deref() {
                        unify_generic_type_value(&args[0], first, type_params, bindings);
                    }
                }
            }
        }
        Type::Generic { name, args }
            if matches!(name.as_str(), "Dict" | "Map" | "HashMap") && args.len() == 2 =>
        {
            if let Value::Dict(map) = actual {
                if let Type::Simple(k) = &args[0] {
                    if type_params.contains(k) && !bindings.contains_key(k) {
                        bindings.insert(k.clone(), Type::Simple("text".to_string()));
                    }
                }
                if let Some((_, first_v)) = map.iter().next() {
                    unify_generic_type_value(&args[1], first_v, type_params, bindings);
                }
            }
        }
        Type::Capability { inner, .. } | Type::Pointer { inner, .. } => match actual {
            Value::Unique(u) => unify_generic_type_value(inner, u.inner(), type_params, bindings),
            Value::Shared(s) => unify_generic_type_value(inner, s.inner(), type_params, bindings),
            Value::Borrow(b) => unify_generic_type_value(inner, &*b.inner(), type_params, bindings),
            Value::BorrowMut(b) => unify_generic_type_value(inner, &*b.inner(), type_params, bindings),
            other => unify_generic_type_value(inner, other, type_params, bindings),
        },
        _ => {}
    }
}

thread_local! {
    pub(crate) static ACTOR_SPAWNER: ThreadSpawner = ThreadSpawner::new();
    pub(crate) static ACTOR_INBOX: RefCell<Option<Arc<Mutex<mpsc::Receiver<Message>>>>> = const { RefCell::new(None) };
    pub(crate) static ACTOR_OUTBOX: RefCell<Option<mpsc::SyncSender<Message>>> = const { RefCell::new(None) };
    pub(crate) static CONST_NAMES: RefCell<std::collections::HashSet<String>> = RefCell::new(std::collections::HashSet::new());
    /// Immutable module-level bindings (`const`, `val`, immutable `static`) keyed
    /// by `(owner, name)`. Used by `match` arms to distinguish module constants
    /// from mutable module `var`s and function-local bindings.
    pub(crate) static IMMUTABLE_MODULE_GLOBALS: RefCell<std::collections::HashSet<(Arc<str>, String)>> =
        RefCell::new(std::collections::HashSet::new());
    /// Immutable variables tracked by naming pattern (lowercase without underscore suffix)
    /// These cannot be reassigned but support functional update with ->
    pub(crate) static IMMUTABLE_VARS: RefCell<std::collections::HashSet<String>> = RefCell::new(std::collections::HashSet::new());
    pub(crate) static EXTERN_FUNCTIONS: RefCell<std::collections::HashSet<String>> = RefCell::new(std::collections::HashSet::new());
    /// Every extern declaration's (declaring module, link symbol), for
    /// body-less `@extern("runtime", "rt_x") fn alias(...)` binding (todo 1138).
    pub(crate) static EXTERN_LINK_NAMES: RefCell<ExternLinks> = RefCell::new(ExternLinks::default());
    /// Current context object for context blocks (DSL support)
    pub(crate) static CONTEXT_OBJECT: RefCell<Option<Value>> = const { RefCell::new(None) };
    /// Name of the variable holding the context object (for mutation persistence)
    pub(crate) static CONTEXT_VAR_NAME: RefCell<Option<String>> = const { RefCell::new(None) };
    /// Accumulated yield values during generator execution
    pub(crate) static GENERATOR_YIELDS: RefCell<Option<Vec<Value>>> = const { RefCell::new(None) };
    /// User-defined macros
    pub(crate) static USER_MACROS: RefCell<HashMap<String, MacroDef>> = RefCell::new(HashMap::new());
    /// Order in which macros are defined (for validating defined-before-use)
    pub(crate) static MACRO_DEFINITION_ORDER: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    /// Block-scoped enums (for enums defined inside closures like `it` blocks)
    pub(crate) static BLOCK_SCOPED_ENUMS: RefCell<HashMap<String, Arc<EnumDef>>> = RefCell::new(HashMap::new());
    /// Nesting depth of local function/block/match-arm scopes for enum scoping.
    static BLOCK_ENUM_SCOPE_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Cached length of `BLOCK_ENUM_UNDO` so blocks that declare no enum pay one Cell read.
    static BLOCK_ENUM_UNDO_LEN: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Undo log of block-local enum registrations (`BLOCK_SCOPED_ENUMS` / `GLOBAL_ENUMS`).
    static BLOCK_ENUM_UNDO: RefCell<Vec<(usize, EnumScopeTable, String, Option<Arc<EnumDef>>)>> =
        const { RefCell::new(Vec::new()) };
    /// Bitfield definitions visible to the interpreter.
    pub(crate) static BITFIELDS: RefCell<HashMap<String, Arc<BitfieldDef>>> = RefCell::new(HashMap::new());
    /// Newtype definitions visible to the interpreter.
    pub(crate) static NEWTYPES: RefCell<HashMap<String, Arc<NewtypeDef>>> = RefCell::new(HashMap::new());
    /// Type-safe execution mode (new, replaces Option fields above)
    pub(crate) static EXECUTION_MODE: RefCell<ExecutionMode> = const { RefCell::new(ExecutionMode::Normal) };
    /// Maps unit suffix -> family name (for looking up which family a unit belongs to)
    pub(crate) static UNIT_SUFFIX_TO_FAMILY: RefCell<HashMap<String, String>> = RefCell::new(HashMap::new());
    /// Maps family_name -> (suffix -> conversion_factor) for unit conversions
    pub(crate) static UNIT_FAMILY_CONVERSIONS: RefCell<HashMap<String, HashMap<String, f64>>> = RefCell::new(HashMap::new());
    /// Maps family_name -> UnitArithmeticRules for type-safe arithmetic checking
    pub(crate) static UNIT_FAMILY_ARITHMETIC: RefCell<HashMap<String, UnitArithmeticRules>> = RefCell::new(HashMap::new());
    /// Maps compound_unit_name -> Dimension (for dimensional analysis)
    pub(crate) static COMPOUND_UNIT_DIMENSIONS: RefCell<HashMap<String, Dimension>> = RefCell::new(HashMap::new());
    /// Active generic type parameter bindings (`T -> ConcreteType`) in the current interpreter frame.
    pub(crate) static GENERIC_TYPE_BINDINGS: RefCell<HashMap<String, Type>> = RefCell::new(HashMap::new());
    /// Stack of explicit call-site generic arguments pushed across call boundaries.
    pub(crate) static PENDING_CALL_GENERICS: RefCell<Vec<Option<PendingCallGenerics>>> = const { RefCell::new(Vec::new()) };
    /// Stack of expected target Type annotations from enclosing let/return statements.
    pub(crate) static EXPECTED_TARGET_TYPE: RefCell<Vec<Option<Type>>> = const { RefCell::new(Vec::new()) };
    /// Stack of active function return type annotations.
    pub(crate) static CURRENT_FN_RETURN_TYPE: RefCell<Vec<Option<Type>>> = const { RefCell::new(Vec::new()) };
    /// Maps base_family_name -> Dimension (for base unit families like length, time)
    pub(crate) static BASE_UNIT_DIMENSIONS: RefCell<HashMap<String, Dimension>> = RefCell::new(HashMap::new());
    /// Maps base unit suffix -> family name for SI prefix detection (e.g., "m" -> "length")
    pub(crate) static SI_BASE_UNITS: RefCell<HashMap<String, String>> = RefCell::new(HashMap::new());
    /// Subset of `UNIT_SUFFIX_TO_FAMILY` declared by the PROGRAM under execution
    /// (`unit ...` nodes), as opposed to the units preloaded from the on-disk
    /// unit tree. A program-declared suffix is an exact match and must win over
    /// SI-prefix decomposition; a preloaded one must not.
    pub(crate) static USER_UNIT_SUFFIX_TO_FAMILY: RefCell<HashMap<String, String>> = RefCell::new(HashMap::new());
    /// Subset of `SI_BASE_UNITS` declared by the program under execution.
    pub(crate) static USER_SI_BASE_UNITS: RefCell<HashMap<String, String>> = RefCell::new(HashMap::new());
    /// Tracks variables that have been moved (for unique pointer move semantics)
    /// When a unique pointer is used (moved out), its name is added here.
    /// Any subsequent access to a moved variable results in a compile error.
    pub(crate) static MOVED_VARS: RefCell<std::collections::HashSet<String>> = RefCell::new(std::collections::HashSet::new());
    /// Module-level mutable variables accessible from functions.
    /// When a module declares `let mut x = ...` at top level, x is added here.
    /// Functions can read and write these variables.
    pub(crate) static MODULE_GLOBALS: RefCell<HashMap<String, Value>> = RefCell::new(HashMap::new());
    /// Declared AST slot types for module-level bindings annotated with narrow
    /// integer payloads (`i8`/`i16`/`i32`/`u8`/`u16`/`u32`, or `T?`/`[T]`/`fn -> T`).
    /// Keyed by `(owner_module, source_name)` (`None` for flat/entry globals).
    pub(crate) static GLOBAL_DECLARED_SLOT_TYPES: RefCell<HashMap<(Option<String>, String), Type>> = RefCell::new(HashMap::new());
    /// Non-generic type aliases (`type Bytes = [u8]`) recorded during module
    /// evaluation so runtime coercion and element-width tracking see the
    /// underlying type behind an alias.
    pub(crate) static DECLARED_TYPE_ALIASES: RefCell<HashMap<String, Type>> = RefCell::new(HashMap::new());
    /// Live globals keyed by their defining module.
    pub(crate) static MODULE_GLOBALS_BY_OWNER: RefCell<OwnedGlobals> = RefCell::new(Arc::new(HashMap::new()));
    /// Every imported module whose globals or top-level statements the loader
    /// put into the running entry unit: that unit runs them, once.
    pub(crate) static FLATTENED_OWNERS: RefCell<std::collections::HashSet<Arc<str>>> = RefCell::new(std::collections::HashSet::new());
    /// Initial owner-qualified globals retained with the module cache.
    pub(crate) static MODULE_GLOBALS_INITIAL_BY_OWNER: RefCell<HashMap<Arc<str>, HashMap<String, Value>>> = RefCell::new(HashMap::new());
    /// Immutable filtered module environments keyed by owner.
    pub(crate) static MODULE_ENV_BY_OWNER: RefCell<HashMap<Arc<str>, Arc<crate::value::LayeredEnv>>> = RefCell::new(HashMap::new());
    /// Imported global bindings keyed by importer, then local name.
    /// Values retain the defining owner and defining name for collision-free refresh.
    pub(crate) static MODULE_GLOBAL_BINDINGS_BY_OWNER: RefCell<HashMap<Arc<str>, Arc<ModuleBindings>>> = RefCell::new(HashMap::new());
    /// BDD Test Registry - shared across all modules that import spec.registry
    /// This ensures that describe/context/it blocks register to the same location
    /// regardless of how the registry module is imported.
    pub(crate) static BDD_REGISTRY_GROUPS: RefCell<Vec<Value>> = const { RefCell::new(Vec::new()) };
    /// BDD Context definitions registry (for context_def blocks)
    pub(crate) static BDD_REGISTRY_CONTEXTS: RefCell<HashMap<String, Value>> = RefCell::new(HashMap::new());
    /// BDD Shared examples registry (for shared_examples blocks)
    pub(crate) static BDD_REGISTRY_SHARED: RefCell<HashMap<String, Value>> = RefCell::new(HashMap::new());
    /// Literal function registry for custom string suffix → type mapping.
    /// Maps suffix (without leading underscore) to LiteralFunctionInfo.
    /// Example: "re" → LiteralFunctionInfo for `literal fn _re(s: text) -> Regex: ...`
    pub(crate) static LITERAL_FUNCTIONS: RefCell<HashMap<String, LiteralFunctionInfo>> = RefCell::new(HashMap::new());
    /// Tracks whether we're currently executing inside an immutable fn method.
    /// When true, self.field = value assignments should error.
    /// This is set when entering a fn method (not me method) and cleared when leaving.
    pub(crate) static IN_IMMUTABLE_FN_METHOD: RefCell<bool> = const { RefCell::new(false) };
    /// Blanket impl methods registry.
    /// When an impl block has #[default] attribute and generic params (e.g., impl<T> Display for T:),
    /// its methods are stored here. Key is the trait name, value is the list of methods.
    /// These methods apply to any type that doesn't have a concrete impl for the trait.
    pub(crate) static BLANKET_IMPL_METHODS: RefCell<HashMap<String, Vec<Arc<simple_parser::ast::FunctionDef>>>> = RefCell::new(HashMap::new());

    /// Trait implementations registry.
    /// Key is (trait_name, type_name), value is the list of methods implementing the trait.
    /// This enables trait method dispatch for types implementing traits.
    #[allow(clippy::type_complexity)] // reason: (trait, type) → Vec<FunctionDef> is the trait dispatch index; a type alias would obscure the structure
    pub(crate) static TRAIT_IMPLS: RefCell<HashMap<(String, String), Vec<Arc<simple_parser::ast::FunctionDef>>>> = RefCell::new(HashMap::new());

    /// Trait definitions registry.
    /// Key is trait name, value is the trait definition.
    /// This stores trait definitions for block-scoped trait dispatch.
    pub(crate) static TRAITS: RefCell<HashMap<String, simple_parser::ast::TraitDef>> = RefCell::new(HashMap::new());

    /// Mixin definitions registry.
    /// Key is mixin name, value is the mixin definition.
    /// Mixins are stateful traits (traits with fields) that can be composed into classes.
    pub(crate) static MIXINS: RefCell<HashMap<String, simple_parser::ast::MixinDef>> = RefCell::new(HashMap::new());

    /// Global enum definitions registry (mirrors MODULE_GLOBALS but for enums).
    /// Populated during module evaluation first pass; provides fallback enum lookups
    /// for imported enums that are not in the local `enums` parameter.
    pub(crate) static GLOBAL_ENUMS: RefCell<HashMap<String, Arc<simple_parser::ast::EnumDef>>> = RefCell::new(HashMap::new());

    /// Global impl methods registry (mirrors GLOBAL_ENUMS but for impl block methods).
    /// Populated during module evaluation first pass and top-level impl block processing;
    /// provides fallback impl method lookups for imported types whose impl methods
    /// are not in the local `impl_methods` parameter.
    /// Key is type name, value is list of methods from impl blocks for that type.
    pub(crate) static GLOBAL_IMPL_METHODS: RefCell<HashMap<String, Vec<Arc<simple_parser::ast::FunctionDef>>>> = RefCell::new(HashMap::new());

    /// Interpreted function overload registry keyed by source-level function name.
    /// This keeps all duplicate definitions so runtime dispatch can choose the
    /// correct overload instead of relying on the flat function map.
    pub(crate) static FUNCTION_OVERLOADS: RefCell<HashMap<String, Vec<Arc<simple_parser::ast::FunctionDef>>>> = RefCell::new(HashMap::new());
    pub(crate) static LAST_EVAL_UNIT_FUNCTIONS: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
    pub(crate) static ACTIVE_EVAL_OWNERS: RefCell<std::collections::HashSet<Arc<str>>> = RefCell::new(std::collections::HashSet::new());

    /// `ModuleTable::id`s whose `own_functions` have already been pushed into
    /// `FUNCTION_OVERLOADS`. Cleared whenever `FUNCTION_OVERLOADS` is cleared.
    pub(crate) static REGISTERED_OVERLOAD_TABLES: RefCell<crate::value::FrameSet<u32>> =
        RefCell::new(crate::value::FrameSet::default());

    /// Two-bit Bloom filter of every function name that has `> 1` overload in
    /// `FUNCTION_OVERLOADS` or collided in `global_functions`. Cleared whenever
    /// `FUNCTION_OVERLOADS` is cleared.
    pub(crate) static COLLIDING_FN_BLOOM: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };

    /// Per-`MergedFnTablesGuard` state tracking which `ModuleTable::id`s were
    /// completely merged into the active root `global_functions` map and at
    /// which global-function overwrite generation.
    static MERGED_FN_TABLES_STACK: RefCell<Vec<MergedFnState>> = const { RefCell::new(Vec::new()) };

    /// Maps a registered `FunctionDef`'s identity (its `Arc` allocation address,
    /// stable across `Arc::clone`) to the module it was registered from (a
    /// source-file path string for imported modules, or a fixed sentinel for
    /// the entry/root module). `FunctionDef` carries no module field of its own
    /// (only a `Span` with line/col) — see the same-name zero-arg overload
    /// collision writeup — so this is a companion side-table populated
    /// alongside `FUNCTION_OVERLOADS` at each registration site instead of
    /// threading a new AST field through parsing/serialization. Consulted only
    /// to break ties in `select_overload` when multiple same-name candidates
    /// score equally; absent entries fall back to the pre-existing
    /// first-registered tie-break unchanged.
    pub(crate) static FUNCTION_MODULE_OWNER: RefCell<HashMap<usize, Arc<str>>> = RefCell::new(HashMap::new());

    /// Module of the function whose body is *currently executing* (innermost
    /// call frame), set/restored around `execute_function_body`. Used with
    /// `FUNCTION_MODULE_OWNER` so an unqualified call that ties can prefer the
    /// candidate defined in the calling function's own module. `None` when no
    /// owner is known for the running function (e.g. lambdas), in which case
    /// the previous frame's value is left untouched rather than cleared.
    pub(crate) static CURRENT_EXEC_MODULE: RefCell<Option<Arc<str>>> = const { RefCell::new(None) };

    /// Interpreted struct/class overload registry keyed by source-level type name.
    /// The flat `classes` map is keyed by bare name (last-write-wins), so two
    /// modules that both define e.g. `struct CompileOptions` shadow each other.
    /// This keeps all duplicate definitions so class construction can pick the one
    /// whose fields match the literal instead of failing on the shadowing def.
    /// (Mirror of FUNCTION_OVERLOADS for free functions.)
    pub(crate) static CLASS_OVERLOADS: RefCell<HashMap<String, Vec<Arc<simple_parser::ast::ClassDef>>>> = RefCell::new(HashMap::new());
}

pub(crate) fn clear_overload_table_tracking() {
    REGISTERED_OVERLOAD_TABLES.with(|cell| cell.borrow_mut().clear());
    COLLIDING_FN_BLOOM.with(|cell| cell.set(0));
}

pub(crate) struct MergedFnState {
    merged_gen: HashMap<u32, u64>,
    current_gen: u64,
    last_gen_for_bit: [u64; 64],
}

impl Default for MergedFnState {
    fn default() -> Self {
        Self {
            merged_gen: HashMap::new(),
            current_gen: 0,
            last_gen_for_bit: [0; 64],
        }
    }
}

impl MergedFnState {
    #[inline]
    pub(crate) fn note_dirty_bits(&mut self, mut mask: u64) {
        if mask == 0 {
            return;
        }
        self.current_gen += 1;
        let gen = self.current_gen;
        while mask != 0 {
            let bit_idx = mask.trailing_zeros() as usize;
            self.last_gen_for_bit[bit_idx] = gen;
            mask &= mask - 1;
        }
    }

    #[inline]
    pub(crate) fn dirty_bits_since(&self, prev_gen: u64, mut candidate_mask: u64) -> u64 {
        if prev_gen >= self.current_gen || candidate_mask == 0 {
            return 0;
        }
        let mut dirty = 0u64;
        while candidate_mask != 0 {
            let bit_idx = candidate_mask.trailing_zeros() as usize;
            if self.last_gen_for_bit[bit_idx] > prev_gen {
                dirty |= 1u64 << bit_idx;
            }
            candidate_mask &= candidate_mask - 1;
        }
        dirty
    }
}

#[inline(always)]
pub(crate) fn note_colliding_fn_bloom_bit(bit: u64) {
    COLLIDING_FN_BLOOM.with(|cell| cell.set(cell.get() | bit));
}

#[inline(always)]
pub(crate) fn note_colliding_fn_name(name: &str) {
    note_colliding_fn_bloom_bit(crate::value::fn_name_bloom_bit(name));
}

#[inline(always)]
pub(crate) fn colliding_fn_bloom() -> u64 {
    COLLIDING_FN_BLOOM.with(|cell| cell.get())
}

#[inline]
pub(crate) fn note_merged_fn_dirty_bit(bit: u64) {
    if bit == 0 {
        return;
    }
    MERGED_FN_TABLES_STACK.with(|stack| {
        if let Some(state) = stack.borrow_mut().last_mut() {
            state.note_dirty_bits(bit);
        }
    });
}

#[inline]
pub(crate) fn insert_global_fn(
    functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    name: String,
    def: Arc<simple_parser::ast::FunctionDef>,
) {
    let bit = crate::value::fn_name_bloom_bit(&name);
    let mut dirty = false;
    match functions.get_mut(name.as_str()) {
        Some(existing) if Arc::ptr_eq(existing, &def) => {}
        Some(existing) => {
            *existing = def;
            note_colliding_fn_bloom_bit(bit);
            dirty = true;
        }
        None => {
            functions.insert(name, def);
            if (bit & colliding_fn_bloom()) != 0 {
                dirty = true;
            }
        }
    }
    if dirty {
        note_merged_fn_dirty_bit(bit);
    }
}

#[inline]
pub(crate) fn record_overload_in_map(
    overloads: &mut HashMap<String, Vec<Arc<simple_parser::ast::FunctionDef>>>,
    name: &str,
    def: &Arc<simple_parser::ast::FunctionDef>,
) {
    let entry = overloads.entry(name.to_string()).or_default();
    if !entry.iter().any(|existing| Arc::ptr_eq(existing, def)) {
        entry.push(Arc::clone(def));
        if entry.len() > 1 {
            note_colliding_fn_name(name);
        }
    }
}

pub(crate) fn mark_overload_table_registered(table_id: u32) -> bool {
    REGISTERED_OVERLOAD_TABLES.with(|cell| cell.borrow_mut().insert(table_id))
}

pub(crate) struct MergedFnTablesGuard;

impl MergedFnTablesGuard {
    pub(crate) fn enter() -> Self {
        MERGED_FN_TABLES_STACK.with(|stack| stack.borrow_mut().push(MergedFnState::default()));
        Self
    }
}

impl Drop for MergedFnTablesGuard {
    fn drop(&mut self) {
        MERGED_FN_TABLES_STACK.with(|stack| {
            let _ = stack.borrow_mut().pop();
        });
    }
}

#[inline]
pub(crate) fn with_current_merged_fn_state<R>(f: impl FnOnce(Option<&mut MergedFnState>) -> R) -> R {
    MERGED_FN_TABLES_STACK.with(|stack| {
        let mut guard = stack.borrow_mut();
        f(guard.last_mut())
    })
}

#[inline]
pub(crate) fn merged_fn_table_is_clean(state: &mut MergedFnState, table_id: u32, candidate_mask: u64) -> Option<u64> {
    let prev_gen = state.merged_gen.get(&table_id).copied()?;
    if prev_gen >= state.current_gen {
        return Some(0);
    }
    let dirty = state.dirty_bits_since(prev_gen, candidate_mask);
    if dirty == 0 {
        state.merged_gen.insert(table_id, state.current_gen);
    }
    Some(dirty)
}

#[inline]
pub(crate) fn set_merged_fn_table_clean(state: &mut MergedFnState, table_id: u32, clean: bool) {
    if clean {
        state.merged_gen.insert(table_id, state.current_gen);
    } else {
        state.merged_gen.remove(&table_id);
    }
}

//==============================================================================
// Execution Mode State Machine
//==============================================================================

/// Execution mode for the interpreter
///
/// Models the current execution context as a state machine.
/// Invalid state combinations are unrepresentable.
#[derive(Debug, Clone)]
pub enum ExecutionMode {
    /// Normal function execution (no special context)
    Normal,
    /// Actor execution with message channels
    Actor {
        inbox: Arc<Mutex<mpsc::Receiver<Message>>>,
        outbox: mpsc::SyncSender<Message>,
    },
    /// Generator execution accumulating yield values
    Generator { yields: Vec<Value> },
    /// Context block with DSL object
    Context { object: Value },
}

impl ExecutionMode {
    /// Check if running in actor mode
    pub fn is_actor(&self) -> bool {
        matches!(self, ExecutionMode::Actor { .. })
    }

    /// Check if running in generator mode
    pub fn is_generator(&self) -> bool {
        matches!(self, ExecutionMode::Generator { .. })
    }

    /// Check if running in context mode
    pub fn is_context(&self) -> bool {
        matches!(self, ExecutionMode::Context { .. })
    }

    /// Get actor inbox if in actor mode
    pub fn actor_inbox(&self) -> Option<&Arc<Mutex<mpsc::Receiver<Message>>>> {
        match self {
            ExecutionMode::Actor { inbox, .. } => Some(inbox),
            _ => None,
        }
    }

    /// Get actor outbox if in actor mode
    pub fn actor_outbox(&self) -> Option<&mpsc::SyncSender<Message>> {
        match self {
            ExecutionMode::Actor { outbox, .. } => Some(outbox),
            _ => None,
        }
    }

    /// Get mutable yields if in generator mode
    pub fn generator_yields_mut(&mut self) -> Option<&mut Vec<Value>> {
        match self {
            ExecutionMode::Generator { yields } => Some(yields),
            _ => None,
        }
    }

    /// Take yields from generator mode, returning empty vec if not generator
    pub fn take_generator_yields(&mut self) -> Vec<Value> {
        match self {
            ExecutionMode::Generator { yields } => std::mem::take(yields),
            _ => Vec::new(),
        }
    }

    /// Get context object if in context mode
    pub fn context_object(&self) -> Option<&Value> {
        match self {
            ExecutionMode::Context { object } => Some(object),
            _ => None,
        }
    }
}

//==============================================================================
// Signal Handling
//==============================================================================

/// Initialize signal handlers for Ctrl-C.
///
/// This function should be called once at program startup to install
/// a handler that sets the INTERRUPT_REQUESTED flag when Ctrl-C is pressed.
pub fn init_signal_handlers() {
    use std::sync::atomic::Ordering;

    let result = ctrlc::set_handler(move || {
        eprintln!("\n^C Interrupt received - stopping execution...");
        INTERRUPT_REQUESTED.store(true, Ordering::SeqCst);
    });

    if let Err(e) = result {
        tracing::warn!(error = %e, "Failed to install Ctrl-C handler");
    }
}

/// Check if user requested interrupt (Ctrl-C).
///
/// Returns true if the INTERRUPT_REQUESTED flag is set.
/// Uses Relaxed ordering for performance - this is safe because
/// we only need eventual visibility, not strict ordering.
#[inline]
pub fn is_interrupted() -> bool {
    INTERRUPT_REQUESTED.load(std::sync::atomic::Ordering::Relaxed)
}

/// Reset interrupt flag (for REPL mode).
///
/// Clears the INTERRUPT_REQUESTED flag to allow new commands to run
/// after a previous command was interrupted.
pub fn reset_interrupt() {
    INTERRUPT_REQUESTED.store(false, std::sync::atomic::Ordering::SeqCst);
}

//==============================================================================
// Debug Mode Management
//==============================================================================

/// Enable or disable debug mode.
///
/// When debug mode is enabled, dprint() statements will output.
/// When disabled, dprint() calls are silently ignored.
pub fn set_debug_mode(enabled: bool) {
    DEBUG_MODE.store(enabled, std::sync::atomic::Ordering::SeqCst);
}

/// Check if debug mode is enabled.
///
/// Returns true if debug printing is enabled.
#[inline]
pub fn is_debug_mode() -> bool {
    DEBUG_MODE.load(std::sync::atomic::Ordering::Relaxed)
}

//==============================================================================
// Execution Limit Management
//==============================================================================

/// Check execution limit and increment counter.
/// Returns error if limit exceeded.
#[inline]
pub fn check_execution_limit() -> Result<(), crate::error::CompileError> {
    if !is_execution_limit_enabled() {
        return Ok(());
    }
    let count = INSTRUCTION_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let limit = EXECUTION_LIMIT.load(std::sync::atomic::Ordering::Relaxed);
    if limit > 0 && count >= limit {
        return Err(crate::error::CompileError::ExecutionLimitExceeded {
            limit,
            message: format!("Execution limit of {} operations exceeded", limit),
        });
    }
    Ok(())
}

/// Reset execution count (call at start of each file/test)
pub fn reset_execution_count() {
    INSTRUCTION_COUNT.store(0, std::sync::atomic::Ordering::SeqCst);
}

/// Set execution limit (0 = no limit)
pub fn set_execution_limit(limit: u64) {
    EXECUTION_LIMIT.store(limit, std::sync::atomic::Ordering::SeqCst);
}

/// Get current execution count
pub fn get_execution_count() -> u64 {
    INSTRUCTION_COUNT.load(std::sync::atomic::Ordering::Relaxed)
}

/// Enable or disable execution limit checking
pub fn set_execution_limit_enabled(enabled: bool) {
    EXECUTION_LIMIT_ENABLED.store(enabled, std::sync::atomic::Ordering::SeqCst);
}

/// Check if execution limit is enabled
#[inline]
pub fn is_execution_limit_enabled() -> bool {
    EXECUTION_LIMIT_ENABLED.load(std::sync::atomic::Ordering::Relaxed)
}

//==============================================================================
// Stack Overflow Detection
//==============================================================================

/// RAII guard that decrements recursion depth on drop.
/// RAII guard that decrements recursion depth on drop (only if it incremented).
pub struct RecursionGuard {
    active: bool,
    stack_active: bool,
}

impl Drop for RecursionGuard {
    #[inline]
    fn drop(&mut self) {
        if self.active {
            // Saturating decrement: RECURSION_DEPTH is process-global, and a
            // concurrent `reset_recursion_depth()` (test isolation reset on
            // another thread) can zero it while this guard is live. A plain
            // fetch_sub would then wrap to usize::MAX and every subsequent
            // push_call_depth would fail as a phantom StackOverflow.
            let _ = simple_common::atomic_update::update_usize(&RECURSION_DEPTH,
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
                |d| d.checked_sub(1),
            );
        }
        if self.stack_active {
            DEBUG_CALL_STACK.with(|cell| {
                cell.borrow_mut().pop();
            });
        }
    }
}

pub(crate) fn debug_call_stack_snapshot() -> Vec<String> {
    DEBUG_CALL_STACK.with(|cell| cell.borrow().clone())
}

/// `note_enum_payload_function` for the `Option<Box<Value>>` payload slot as
/// the generic variant-construction paths carry it.
/// Gate for the enum-payload provenance diagnostic. Default OFF: this sits on
/// the interpreter's hot payload paths, so an unset env var must cost one
/// `OnceLock` read.
///
/// Motivation: two unrelated enums (`Option<LocalId>` and `MirOperandKind`)
/// were observed handing back the SAME foreign value -- a `Value::Function`
/// -- from their payload slots while self-hosting, surfacing much later as
/// `undefined field 'id': cannot access field on value of type 'function'`
/// against an innocent field access. A payload slot holding a function is
/// never legitimate in those enums, so reporting it at the READ and at the
/// WRITE pins which side corrupts it. See
/// doc/08_tracking/bug/single_module_native_build_dies_in_any_escape_and_mir_for_2026-08-22.md
pub(crate) fn enum_payload_debug_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("SIMPLE_DEBUG_ENUM_PAYLOAD").is_some())
}

/// Report an enum payload slot that holds a `Value::Function`.
///
/// `site` names the read/write path so a report can be attributed without a
/// debugger. The `def` pointer is printed because the same `<fn:NAME>`
/// rendering can come from distinct co-compiled definitions.
pub(crate) fn note_enum_payload_function(
    site: &str,
    enum_name: &str,
    variant: &str,
    slot: usize,
    payload: &crate::value::Value,
) {
    if !enum_payload_debug_enabled() {
        return;
    }
    if let crate::value::Value::Function { name, def, .. } = payload {
        let stack = debug_call_stack_snapshot();
        let tail = stack
            .iter()
            .rev()
            .take(10)
            .rev()
            .cloned()
            .collect::<Vec<_>>()
            .join(" -> ");
        eprintln!(
            "[enum-payload-function] site={site} enum={enum_name} variant={variant} slot={slot} fn={name} def_ptr={:p} stack={tail}",
            std::sync::Arc::as_ptr(def)
        );
    }
}

pub(crate) fn note_enum_payload_function_opt(
    site: &str,
    enum_name: &str,
    variant: &str,
    payload: &Option<Box<crate::value::Value>>,
) {
    if !enum_payload_debug_enabled() {
        return;
    }
    if let Some(inner) = payload {
        note_enum_payload_function(site, enum_name, variant, 0, inner);
    }
}

pub(crate) fn field_access_debug_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var_os("SIMPLE_DEBUG_FIELD_ACCESS").is_some() || std::env::var_os("SIMPLE_BOOTSTRAP_DIAG").is_some()
    })
}

/// Push call depth and check for stack overflow.
/// Returns a guard that auto-decrements on drop.
#[inline]
pub fn push_call_depth(function_name: &str) -> Result<RecursionGuard, crate::error::CompileError> {
    let stack_active = field_access_debug_enabled();
    if stack_active {
        DEBUG_CALL_STACK.with(|cell| {
            cell.borrow_mut().push(function_name.to_string());
        });
    }
    if !is_stack_overflow_detection_enabled() {
        return Ok(RecursionGuard {
            active: false,
            stack_active,
        });
    }
    let depth = RECURSION_DEPTH.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let limit = MAX_RECURSION_DEPTH.load(std::sync::atomic::Ordering::Relaxed) as usize;
    if depth >= limit {
        // Undo the increment since we're about to error (saturating: see
        // RecursionGuard::drop for why a wrapping decrement is dangerous).
        let _ = simple_common::atomic_update::update_usize(&RECURSION_DEPTH,
            std::sync::atomic::Ordering::Relaxed,
            std::sync::atomic::Ordering::Relaxed,
            |d| d.checked_sub(1),
        );
        if stack_active {
            DEBUG_CALL_STACK.with(|cell| {
                cell.borrow_mut().pop();
            });
        }
        return Err(crate::error::CompileError::StackOverflow {
            depth: depth as u64,
            limit: limit as u64,
            function_name: function_name.to_string(),
        });
    }
    Ok(RecursionGuard {
        active: true,
        stack_active,
    })
}

/// Snapshot current recursion depth and limit when stack overflow detection is active.
pub fn recursion_depth_budget() -> Option<(usize, usize)> {
    if !is_stack_overflow_detection_enabled() || field_access_debug_enabled() {
        return None;
    }
    let depth = RECURSION_DEPTH.load(std::sync::atomic::Ordering::Relaxed);
    let limit = MAX_RECURSION_DEPTH.load(std::sync::atomic::Ordering::Relaxed) as usize;
    Some((depth, limit))
}

// Delegate to simple_common::fault_detection for cross-crate compatibility.
pub use simple_common::fault_detection::set_stack_overflow_detection_enabled;
pub use simple_common::fault_detection::is_stack_overflow_detection_enabled;
pub use simple_common::fault_detection::set_max_recursion_depth;
pub use simple_common::fault_detection::reset_recursion_depth;
pub use simple_common::fault_detection::is_timeout_exceeded;
pub use simple_common::fault_detection::reset_timeout;
pub use simple_common::fault_detection::timeout_limit_secs;

//==============================================================================
// Configuration Management
//==============================================================================

pub(crate) fn set_di_config(di: Option<DiConfig>) {
    DI_CONFIG.with(|cell| {
        *cell.borrow_mut() = di.map(Arc::new);
    });
    DI_SINGLETONS.with(|cell| cell.borrow_mut().clear());
}

pub(crate) fn get_di_config() -> Option<Arc<DiConfig>> {
    DI_CONFIG.with(|cell| cell.borrow().clone())
}

pub(crate) fn set_aop_config(config: Option<AopConfig>) {
    AOP_CONFIG.with(|cell| {
        *cell.borrow_mut() = config.map(Arc::new);
    });
}

pub(crate) fn get_aop_config() -> Option<Arc<AopConfig>> {
    AOP_CONFIG.with(|cell| cell.borrow().clone())
}

/// Set the concurrent provider registry (called at interpreter startup).
pub(crate) fn set_concurrent_registry(registry: ConcurrentProviderRegistry) {
    CONCURRENT_REGISTRY.with(|cell| {
        *cell.borrow_mut() = Arc::new(registry);
    });
}

/// Get the concurrent provider registry.
pub(crate) fn get_concurrent_registry() -> Arc<ConcurrentProviderRegistry> {
    CONCURRENT_REGISTRY.with(|cell| cell.borrow().clone())
}

/// Set the command line arguments for the interpreter
pub fn set_interpreter_args(args: Vec<String>) {
    // Set thread-local storage (for backward compatibility)
    INTERPRETER_ARGS.with(|cell| {
        *cell.borrow_mut() = args.clone();
    });

    // ALSO set global runtime storage (unified approach)
    simple_runtime::value::rt_set_args_vec(&args);
}

/// Get the command line arguments passed to the interpreter
pub fn get_interpreter_args() -> Vec<String> {
    INTERPRETER_ARGS.with(|cell| cell.borrow().clone())
}

/// Set the current file being evaluated (for module resolution)
pub fn set_current_file(path: Option<PathBuf>) {
    CURRENT_FILE.with(|cell| {
        *cell.borrow_mut() = path;
    });
}

/// Get the current file being evaluated
pub fn get_current_file() -> Option<PathBuf> {
    CURRENT_FILE.with(|cell| cell.borrow().clone())
}

/// Set the span of the node currently being evaluated (statement granularity).
pub fn set_current_node_span(span: Option<simple_parser::Span>) {
    CURRENT_NODE_SPAN.with(|cell| {
        *cell.borrow_mut() = span;
    });
}

/// Span of the node currently being evaluated, if the executing lane set one.
pub fn get_current_node_span() -> Option<simple_parser::Span> {
    CURRENT_NODE_SPAN.with(|cell| cell.borrow().clone())
}

//==============================================================================
// Move Tracking (for unique pointer semantics)
//==============================================================================

/// Mark a variable as moved (for unique pointer move semantics).
/// Called when a unique pointer is assigned to another variable.
pub(crate) fn mark_as_moved(name: &str) {
    MOVED_VARS.with(|cell| {
        cell.borrow_mut().insert(name.to_string());
    });
}

/// Clear moved variables tracking (for new scopes/functions).
pub(crate) fn clear_moved_vars() {
    MOVED_VARS.with(|cell| {
        cell.borrow_mut().clear();
    });
}

//==============================================================================
// Full State Reset (for test isolation)
//==============================================================================

/// Clear all thread-local interpreter state.
///
/// This function should be called before each test file to prevent memory leaks
/// and state pollution between tests. It clears:
/// - BDD registries (test groups, contexts, shared examples)
/// - Module globals
/// - DI singletons
/// - Moved variables tracking
/// - Const names
/// - Immutable variables
/// - Extern functions
/// - User macros
/// - Unit system registries
/// - Literal functions
/// - Interface bindings
///
/// Note: Module cache is cleared separately via `clear_module_cache()`.
pub fn clear_interpreter_state() {
    crate::interpreter::clear_owner_qualified_classes();
    // Clear BDD registries (accumulate test definitions)
    BDD_REGISTRY_GROUPS.with(|cell| cell.borrow_mut().clear());
    BDD_REGISTRY_CONTEXTS.with(|cell| cell.borrow_mut().clear());
    BDD_REGISTRY_SHARED.with(|cell| cell.borrow_mut().clear());

    // Clear module globals (mutable module-level variables) and ALL owner
    // maps. Leaving any owner map behind lets one test's module identities
    // (`state`, `bridge`, ...) leak into the next test that reuses the same
    // module names on the same thread (bug: reentrant test order-dependence).
    MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
    GLOBAL_DECLARED_SLOT_TYPES.with(|cell| cell.borrow_mut().clear());
    DECLARED_TYPE_ALIASES.with(|cell| cell.borrow_mut().clear());
    BUILTIN_FN_ALIASES.with(|cell| cell.borrow_mut().clear());
    crate::interpreter::interpreter_module::clear_lazy_imports();
    MODULE_GLOBALS_BY_OWNER.with(|cell| *cell.borrow_mut() = Arc::new(HashMap::new()));
    FLATTENED_OWNERS.with(|cell| cell.borrow_mut().clear());
    MODULE_GLOBALS_INITIAL_BY_OWNER.with(|cell| cell.borrow_mut().clear());
    MODULE_ENV_BY_OWNER.with(|cell| cell.borrow_mut().clear());
    MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|cell| cell.borrow_mut().clear());
    FUNCTION_MODULE_OWNER.with(|cell| cell.borrow_mut().clear());
    crate::interpreter::interpreter_call::clear_plain_method_self_writes();
    CURRENT_EXEC_MODULE.with(|cell| *cell.borrow_mut() = None);

    // Clear AOP advice rules
    crate::interpreter::interpreter_call::aop_runtime::clear_advice();

    // Clear DI singletons
    DI_SINGLETONS.with(|cell| cell.borrow_mut().clear());

    // Clear variable tracking
    MOVED_VARS.with(|cell| cell.borrow_mut().clear());
    CONST_NAMES.with(|cell| cell.borrow_mut().clear());
    IMMUTABLE_MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
    IMMUTABLE_VARS.with(|cell| cell.borrow_mut().clear());
    EXTERN_FUNCTIONS.with(|cell| cell.borrow_mut().clear());
    EXTERN_LINK_NAMES.with(|cell| *cell.borrow_mut() = ExternLinks::default());

    // Clear user macros
    USER_MACROS.with(|cell| cell.borrow_mut().clear());
    MACRO_DEFINITION_ORDER.with(|cell| cell.borrow_mut().clear());

    // Clear block-scoped enums
    BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow_mut().clear());
    BLOCK_ENUM_SCOPE_DEPTH.with(|cell| cell.set(0));
    BLOCK_ENUM_UNDO_LEN.with(|cell| cell.set(0));
    BLOCK_ENUM_UNDO.with(|cell| cell.borrow_mut().clear());

    // Clear global enum definitions
    GLOBAL_ENUMS.with(|cell| cell.borrow_mut().clear());

    // Clear global impl methods
    GLOBAL_IMPL_METHODS.with(|cell| cell.borrow_mut().clear());

    // Clear interpreted function overloads
    FUNCTION_OVERLOADS.with(|cell| cell.borrow_mut().clear());
    clear_overload_table_tracking();
    LAST_EVAL_UNIT_FUNCTIONS.with(|cell| cell.borrow_mut().clear());
    ACTIVE_EVAL_OWNERS.with(|cell| cell.borrow_mut().clear());

    // Clear unit system registries
    UNIT_SUFFIX_TO_FAMILY.with(|cell| cell.borrow_mut().clear());
    UNIT_FAMILY_CONVERSIONS.with(|cell| cell.borrow_mut().clear());
    UNIT_FAMILY_ARITHMETIC.with(|cell| cell.borrow_mut().clear());
    COMPOUND_UNIT_DIMENSIONS.with(|cell| cell.borrow_mut().clear());
    BASE_UNIT_DIMENSIONS.with(|cell| cell.borrow_mut().clear());
    SI_BASE_UNITS.with(|cell| cell.borrow_mut().clear());
    USER_UNIT_SUFFIX_TO_FAMILY.with(|cell| cell.borrow_mut().clear());
    USER_SI_BASE_UNITS.with(|cell| cell.borrow_mut().clear());
    crate::units::scope::unit_scope_reset();

    // Clear literal functions
    LITERAL_FUNCTIONS.with(|cell| cell.borrow_mut().clear());

    // Clear interface bindings
    INTERFACE_BINDINGS.with(|cell| cell.borrow_mut().clear());
    GENERIC_TYPE_BINDINGS.with(|cell| cell.borrow_mut().clear());
    PENDING_CALL_GENERICS.with(|cell| cell.borrow_mut().clear());
    EXPECTED_TARGET_TYPE.with(|cell| cell.borrow_mut().clear());
    CURRENT_FN_RETURN_TYPE.with(|cell| cell.borrow_mut().clear());

    // Reset execution mode to Normal
    EXECUTION_MODE.with(|cell| *cell.borrow_mut() = ExecutionMode::Normal);

    // Clear context-related state
    CONTEXT_OBJECT.with(|cell| *cell.borrow_mut() = None);
    CONTEXT_VAR_NAME.with(|cell| *cell.borrow_mut() = None);
    GENERATOR_YIELDS.with(|cell| *cell.borrow_mut() = None);

    // Reset immutable fn method tracking
    IN_IMMUTABLE_FN_METHOD.with(|cell| *cell.borrow_mut() = false);

    // Clear blanket impl methods
    BLANKET_IMPL_METHODS.with(|cell| cell.borrow_mut().clear());

    // Clear trait implementations
    TRAIT_IMPLS.with(|cell| cell.borrow_mut().clear());

    // Clear trait definitions
    TRAITS.with(|cell| cell.borrow_mut().clear());

    // Clear mixin definitions
    MIXINS.with(|cell| cell.borrow_mut().clear());

    // Reset fault detection counters
    reset_recursion_depth();
    reset_timeout();
    // INSTRUCTION_COUNT is process-global; without this reset every test in a
    // suite shares one 10M-op budget and late tests fail with
    // ExecutionLimitExceeded regardless of their own cost.
    reset_execution_count();

    // Clear resource handles to prevent unbounded growth
    super::interpreter_method::clear_pinned_strings();
    super::interpreter_native_net::clear_socket_handles();
    super::interpreter_native_io::clear_file_handles();
    crate::interpreter_sffi::clear_expr_registry();
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::Ordering;

    fn setup() {
        reset_recursion_depth();
        reset_timeout();
        set_stack_overflow_detection_enabled(true);
        set_max_recursion_depth(1000);
    }

    #[test]
    fn test_recursion_guard_increments_and_decrements() {
        setup();
        assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 0);
        {
            let _guard = push_call_depth("test_fn").unwrap();
            assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 1);
        }
        // Guard dropped, depth back to 0
        assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn test_recursion_guard_nested() {
        setup();
        {
            let _g1 = push_call_depth("outer").unwrap();
            assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 1);
            {
                let _g2 = push_call_depth("inner").unwrap();
                assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 2);
            }
            assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 1);
        }
        assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn test_recursion_guard_disabled_no_underflow() {
        setup();
        set_stack_overflow_detection_enabled(false);
        assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 0);
        {
            let _guard = push_call_depth("test_fn").unwrap();
            // When disabled, depth should NOT be incremented
            assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 0);
        }
        // Guard dropped with active=false, no decrement, still 0
        assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn test_recursion_guard_overflow_detected() {
        setup();
        set_max_recursion_depth(2);
        let _g1 = push_call_depth("f1").unwrap();
        let _g2 = push_call_depth("f2").unwrap();
        // Third call should fail
        let result = push_call_depth("f3");
        assert!(result.is_err());
        // Depth should be 2 (the two successful guards)
        assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn test_recursion_guard_overflow_does_not_corrupt_counter() {
        setup();
        set_max_recursion_depth(1);
        {
            let _g1 = push_call_depth("f1").unwrap();
            // This should fail
            let result = push_call_depth("f2");
            assert!(result.is_err());
            // Depth should be 1 (only the successful guard)
            assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 1);
        }
        // After g1 drops, back to 0
        assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn test_toggle_detection_preserves_counter() {
        setup();
        {
            let _g1 = push_call_depth("f1").unwrap();
            assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 1);
            // Disable while guard is alive
            set_stack_overflow_detection_enabled(false);
            {
                let _g2 = push_call_depth("f2").unwrap();
                // Disabled, so no increment
                assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 1);
            }
            // g2 dropped (active=false), no decrement
            assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 1);
            // Re-enable
            set_stack_overflow_detection_enabled(true);
        }
        // g1 dropped (active=true), decrements
        assert_eq!(RECURSION_DEPTH.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn test_timeout_flag() {
        setup();
        assert!(!is_timeout_exceeded());
        TIMEOUT_EXCEEDED.store(true, Ordering::Release);
        assert!(is_timeout_exceeded());
        reset_timeout();
        assert!(!is_timeout_exceeded());
    }
}

#[cfg(test)]
mod enum_payload_diag_tests {
    use super::*;

    /// The gate must be default-OFF: it sits on the interpreter's hot payload
    /// paths, so an unset env var may not turn the diagnostic on.
    ///
    /// `enum_payload_debug_enabled` memoizes in a `OnceLock`, so this asserts
    /// the predicate over the environment rather than forcing the cell for
    /// every other test in the process.
    #[test]
    fn enum_payload_diag_is_off_unless_env_var_is_set() {
        if std::env::var_os("SIMPLE_DEBUG_ENUM_PAYLOAD").is_none() {
            assert!(
                !enum_payload_debug_enabled(),
                "SIMPLE_DEBUG_ENUM_PAYLOAD is unset, so the enum-payload diagnostic must stay off"
            );
        }
    }

    /// A non-function payload is never reported, whatever the gate says. This
    /// is what keeps the diagnostic silent on the overwhelming majority of
    /// payload reads and writes.
    #[test]
    fn non_function_payloads_are_never_reported() {
        note_enum_payload_function("test", "Option", "Some", 0, &crate::value::Value::Int(7));
        note_enum_payload_function("test", "Option", "Some", 0, &crate::value::Value::Nil);
        note_enum_payload_function(
            "test",
            "MirOperandKind",
            "Copy",
            0,
            &crate::value::Value::text("not a function".to_string()),
        );
        note_enum_payload_function_opt("test", "MirOperandKind", "Copy", &None);
        note_enum_payload_function_opt(
            "test",
            "MirOperandKind",
            "Copy",
            &Some(Box::new(crate::value::Value::Int(3))),
        );
    }
}

/// Hand a global's collection to the frame that is about to mutate it, so the
/// frame's overlay holds the ONLY reference and `Arc::make_mut` mutates in
/// place instead of deep-copying the whole collection.
///
/// Before 2026-08-22 `Env::get_mut` promoted a global into the overlay by
/// cloning its `Arc`, while the store's owner map (shared with the frame's own
/// scope snapshot) and the flat `MODULE_GLOBALS` mirror kept theirs, so every
/// `global_array.push(x)` inside a function copied the array once per frame:
/// O(len) per push, O(n^2) per parse (the parser's ~70 flat-AST pools are all
/// pushed per node). See
/// doc/08_tracking/bug/seed_global_array_push_cow_per_frame_2026-08-22.md.
///
/// Only succeeds when the store is uniquely owned (the caller released its
/// scope snapshot first and every caller frame released its own at call time,
/// which `exec_function_*` already does), so it never clones a map. The store
/// keeps a `Value::Nil` placeholder until the frame publishes (every call
/// boundary and frame exit publishes first), so no other frame can observe the
/// hole. Returns whether the value was taken.
pub(crate) fn steal_owned_global(owner: &str, name: &str, promoted: &Value) -> bool {
    let same = |stored: &Value| match (stored, promoted) {
        (Value::Array(a), Value::Array(b)) => Arc::ptr_eq(a, b),
        (Value::Dict(a), Value::Dict(b)) => Arc::ptr_eq(a, b),
        (Value::Object { fields: a, .. }, Value::Object { fields: b, .. }) => Arc::ptr_eq(a, b),
        _ => false,
    };
    let taken = MODULE_GLOBALS_BY_OWNER.with(|cell| {
        let mut all = cell.borrow_mut();
        if Arc::strong_count(&all) != 1 {
            crate::perf_counters::bump(&crate::perf_counters::STEAL_OUTER_SHARED, 1);
            return false;
        }
        let Some(globals) = Arc::get_mut(&mut *all).and_then(|all| all.get_mut(owner)) else {
            crate::perf_counters::bump(&crate::perf_counters::STEAL_MISSING, 1);
            return false;
        };
        if Arc::strong_count(globals) != 1 {
            crate::perf_counters::bump(&crate::perf_counters::STEAL_INNER_SHARED, 1);
            return false;
        }
        let Some(slot) = Arc::get_mut(globals).and_then(|globals| globals.get_mut(name)) else {
            crate::perf_counters::bump(&crate::perf_counters::STEAL_MISSING, 1);
            return false;
        };
        if !same(slot) {
            crate::perf_counters::bump(&crate::perf_counters::STEAL_MISMATCH, 1);
            return false;
        }
        *slot = Value::Nil;
        crate::perf_counters::bump(&crate::perf_counters::STEAL_OK, 1);
        true
    });
    if taken {
        MODULE_GLOBALS.with(|cell| {
            if let Some(slot) = cell.borrow_mut().get_mut(name) {
                if same(slot) {
                    *slot = Value::Nil;
                }
            }
        });
    }
    taken
}

// ---------------------------------------------------------------------------
// Cross-thread interpreter state hand-off
// ---------------------------------------------------------------------------

macro_rules! interpreter_thread_state {
    ($( $field:ident : $ty:ty = $path:path ),* $(,)?) => {
        /// Thread-local interpreter state a closure needs to keep resolving
        /// module globals, imported impl methods, traits and loaded modules
        /// when it runs on another OS thread (`rt_thread_spawn_isolated*`).
        /// Captured on the spawning thread and installed on the worker before
        /// it evaluates anything. Values are cloned; runtime handles inside
        /// them (atomics, mutexes, raw addresses) are process-global, so the
        /// worker and the spawner share them. Interpreter-level state is a
        /// snapshot, not shared: a worker's writes to module-level `var`s
        /// stay on the worker (isolated-thread semantics) and are not merged
        /// back on join. The snapshot is intentionally partial: unit tables,
        /// DI singletons, move tracking and BDD registries start empty.
        pub(crate) struct InterpreterThreadState {
            $( $field: $ty, )*
            /// Pending `use lazy` imports, so a first use on the worker loads
            /// the module there (interpreter_module/lazy_imports.rs).
            lazy_imports: crate::interpreter::interpreter_module::LazyImportsSnapshot,
        }

        impl InterpreterThreadState {
            pub(crate) fn capture() -> Self {
                Self { $( $field: $path.with(|cell| cell.borrow().clone()), )*
                    lazy_imports: crate::interpreter::interpreter_module::capture_lazy_imports(),
                }
            }

            pub(crate) fn install(self) {
                $( $path.with(|cell| *cell.borrow_mut() = self.$field); )*
                crate::interpreter::interpreter_module::install_lazy_imports(self.lazy_imports);
            }
        }
    };
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EnumScopeTable {
    Scoped,
    Global,
}

/// True when executing inside a function, block, match arm, or closure scope
/// (rather than module top-level evaluation).
pub(crate) fn in_local_block_scope() -> bool {
    BLOCK_ENUM_SCOPE_DEPTH.with(|cell| cell.get() > 0)
}

/// RAII scope guard that restores `BLOCK_SCOPED_ENUMS` (and block-local entries
/// in `GLOBAL_ENUMS`) on every exit, including early returns and errors.
pub(crate) struct BlockEnumScopeGuard {
    previous_depth: usize,
}

impl Drop for BlockEnumScopeGuard {
    fn drop(&mut self) {
        let previous_depth = self.previous_depth;
        BLOCK_ENUM_SCOPE_DEPTH.with(|cell| cell.set(previous_depth));
        if BLOCK_ENUM_UNDO_LEN.with(|cell| cell.get()) == 0 {
            return;
        }
        BLOCK_ENUM_UNDO.with(|cell| {
            let mut undo = cell.borrow_mut();
            while let Some(&(depth, _, _, _)) = undo.last() {
                if depth <= previous_depth {
                    break;
                }
                let (_, table, name, prior) = undo.pop().expect("checked last");
                match table {
                    EnumScopeTable::Scoped => BLOCK_SCOPED_ENUMS.with(|map| {
                        let mut map = map.borrow_mut();
                        match prior {
                            Some(def) => {
                                map.insert(name, def);
                            }
                            None => {
                                map.remove(&name);
                            }
                        }
                    }),
                    EnumScopeTable::Global => GLOBAL_ENUMS.with(|map| {
                        let mut map = map.borrow_mut();
                        match prior {
                            Some(def) => {
                                map.insert(name, def);
                            }
                            None => {
                                map.remove(&name);
                            }
                        }
                    }),
                }
            }
            BLOCK_ENUM_UNDO_LEN.with(|len_cell| len_cell.set(undo.len()));
        });
    }
}

pub(crate) fn enter_block_enum_scope() -> BlockEnumScopeGuard {
    let previous_depth = BLOCK_ENUM_SCOPE_DEPTH.with(|cell| {
        let prev = cell.get();
        cell.set(prev + 1);
        prev
    });
    BlockEnumScopeGuard { previous_depth }
}

fn record_block_enum_undo(depth: usize, table: EnumScopeTable, name: String, prior: Option<Arc<EnumDef>>) {
    BLOCK_ENUM_UNDO.with(|cell| {
        let mut undo = cell.borrow_mut();
        let already_recorded = undo
            .iter()
            .rev()
            .take_while(|(d, _, _, _)| *d == depth)
            .any(|(_, t, n, _)| *t == table && *n == name);
        if !already_recorded {
            undo.push((depth, table, name, prior));
            BLOCK_ENUM_UNDO_LEN.with(|len_cell| len_cell.set(undo.len()));
        }
    });
}

/// Insert an enum into `BLOCK_SCOPED_ENUMS` and record an undo entry if inside a
/// local block/function/match-arm scope.
pub(crate) fn insert_block_scoped_enum(name: String, def: Arc<EnumDef>) {
    let prior = BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow_mut().insert(name.clone(), def));
    let depth = BLOCK_ENUM_SCOPE_DEPTH.with(|cell| cell.get());
    if depth > 0 {
        record_block_enum_undo(depth, EnumScopeTable::Scoped, name, prior);
    }
}

/// Every interpreted extern declaration of a name: (declaring module, link
/// symbol, is pub), the symbol being the name itself unless a body-less
/// `@extern("runtime", "rt_x")` aliases it. `any_alias` keeps the common
/// no-alias program on a one-flag fast path.
#[derive(Clone, Debug, Default)]
pub(crate) struct ExternLinks {
    any_alias: bool,
    decls: HashMap<String, Vec<(Arc<str>, String, bool)>>,
    /// Importer -> every module it glob-imports (`use m.*`), in order. The
    /// binding table keeps only the latest `*` entry.
    glob_sources: HashMap<Arc<str>, Vec<Arc<str>>>,
    reexports: crate::value::ExternReexports,
}

pub(crate) fn record_extern_reexport(importer: &str, local: &str, owner: &str, source: &str) {
    EXTERN_LINK_NAMES.with(|cell| cell.borrow_mut().reexports.record(importer, local, owner, source));
}

/// Register an `extern fn` declaration for interpreter dispatch, recording
/// its declaring module and link symbol (same `extern_attribute_link_target`
/// rule as the seed native-build, todo 1138) so a call to an alias dispatches
/// the target the CALLER's module binds (`extern_link_target`). The owner is
/// the flatten owner attribute, else `module_owner` (a separately evaluated
/// module, or the running module for a block-local extern), else `<entry>`.
pub(crate) fn register_extern_decl(ext: &simple_parser::ast::ExternDef, module_owner: Option<&str>) {
    EXTERN_FUNCTIONS.with(|cell| cell.borrow_mut().insert(ext.name.clone()));
    let target = crate::hir::lower::module_lowering::extern_attribute_link_target(&ext.attributes)
        .unwrap_or_else(|| ext.name.clone());
    let owner: Arc<str> = ext
        .attributes
        .iter()
        .find_map(|a| a.name.strip_prefix(FLATTEN_MODULE_OWNER_ATTR_PREFIX))
        .map(|raw| Arc::from(crate::interpreter::normalize_path_key(std::path::Path::new(raw)).to_string_lossy().as_ref()))
        .or_else(|| module_owner.map(Arc::from))
        .unwrap_or_else(|| Arc::from("<entry>"));
    EXTERN_LINK_NAMES.with(|cell| {
        let mut links = cell.borrow_mut();
        links.any_alias |= target != ext.name;
        let decls = links.decls.entry(ext.name.clone()).or_default();
        let is_pub = ext.visibility.is_public();
        if !decls.iter().any(|(o, t, p)| *o == owner && *t == target && *p == is_pub) {
            decls.push((owner, target, is_pub));
        }
    });
}

/// The runtime symbol for an alias visible where the reference was written.
pub(crate) fn extern_link_target(name: &str) -> Option<String> {
    EXTERN_LINK_NAMES.with(|cell| {
        let links = cell.borrow();
        if !links.any_alias {
            return None;
        }
        // The origin of a closure, or the entry key for declarations registered
        // before the program starts.
        let caller = crate::interpreter::interpreter_module::private_call_caller();
        let entry_key = CURRENT_FILE.with(|cell| {
            cell.borrow().as_deref().map(crate::interpreter::module_cache::module_owner_key)
        });
        let current: Arc<str> = if entry_key.as_ref() == Some(&caller) { Arc::from("<entry>") } else { caller };
        let own_bodied = FUNCTION_OVERLOADS.with(|overloads| {
            overloads.borrow().get(name).is_some_and(|defs| {
                defs.iter()
                    .any(|f| crate::interpreter::interpreter_call::function_module_owner(f).is_some_and(|o| *o == *current))
            })
        });
        if own_bodied {
            return None;
        }
        if let Some(target) = links.link(&current, name) {
            return (target != name).then_some(target);
        }

        let visible_globs = |owner: &str, source: &str| {
            let mut pending = Vec::new();
            if let Some(globs) = links.glob_sources.get(owner) {
                pending.extend(globs.iter().map(|glob| (Arc::clone(glob), source.to_string(), true)));
            }
            if let Some(bindings) = owner_bindings(owner) {
                for glob in bindings.layer_owners() {
                    pending.push((Arc::clone(glob), source.to_string(), true));
                }
            }
            pending
        };
        let binding = owner_bindings(&current).and_then(|bindings| bindings.explicit(name).cloned());
        let mut pending = if let Some((owner, source)) = binding {
            vec![(owner, source, false)]
        } else {
            visible_globs(&current, name)
        };
        let mut resolved = None;
        let mut seen = std::collections::HashSet::new();
        while let Some((owner, source, public_only)) = pending.pop() {
            if owner == current || !seen.insert((Arc::clone(&owner), source.clone(), public_only)) {
                continue;
            }
            if seen.len() > 64 {
                return None;
            }
            if let Some(declared) = links.decls.get(&source) {
                let mut candidates = declared.iter().filter(|(owner_of_decl, _, _)| owner_of_decl == &owner).peekable();
                if candidates.peek().is_some() {
                    for (_, target, _) in candidates.filter(|(_, _, public)| !public_only || *public) {
                        if resolved.is_some_and(|previous| previous != target) {
                            return None;
                        }
                        resolved = Some(target);
                    }
                    continue;
                }
            }
            for reexport in links.reexports.forwards(&owner, &source) {
                if reexport.local == "*" {
                    pending.push((Arc::from(reexport.owner.as_str()), source.clone(), true));
                } else {
                    pending.push((Arc::from(reexport.owner.as_str()), reexport.source.clone(), public_only));
                }
            }
        }
        resolved.filter(|target| target.as_str() != name).cloned()
    })
}

/// A registered alias requires an in-scope declaration even as a bare value.
pub(crate) fn is_extern_alias(name: &str) -> bool {
    EXTERN_LINK_NAMES.with(|cell| {
        let links = cell.borrow();
        links.any_alias && links.decls.get(name).is_some_and(|decls| decls.iter().any(|(_, symbol, _)| symbol != name))
    })
}

/// The link symbol of extern `name` as DECLARED by module `owner`, when it is
/// an alias (an import binding resolved to its declaring module).
pub(crate) fn extern_link_target_of(owner: &str, name: &str) -> Option<String> {
    EXTERN_LINK_NAMES.with(|cell| {
        let links = cell.borrow();
        if !links.any_alias {
            return None;
        }
        links.link(owner, name).filter(|target| target != name)
    })
}

impl ExternLinks {
    /// `owner`'s link symbol for `ext`; `ext` itself when `owner`'s own
    /// declarations disagree (binds nothing, so the call fails loudly).
    fn link(&self, owner: &str, ext: &str) -> Option<String> {
        self.decls
            .get(ext)?
            .iter()
            .filter(|(o, _, _)| &**o == owner)
            .map(|(_, target, _)| target.as_str())
            .reduce(|a, b| if a == b { a } else { ext })
            .map(str::to_string)
    }


}

/// Insert an enum into `GLOBAL_ENUMS` and record an undo entry if inside a
/// local block/function/match-arm scope.
pub(crate) fn insert_block_global_enum(name: String, def: Arc<EnumDef>) {
    let prior = GLOBAL_ENUMS.with(|cell| cell.borrow_mut().insert(name.clone(), def));
    let depth = BLOCK_ENUM_SCOPE_DEPTH.with(|cell| cell.get());
    if depth > 0 {
        record_block_enum_undo(depth, EnumScopeTable::Global, name, prior);
    }
}

interpreter_thread_state! {
    concurrent_registry: Arc<ConcurrentProviderRegistry> = CONCURRENT_REGISTRY,
    interpreter_args: Vec<String> = INTERPRETER_ARGS,
    current_file: Option<PathBuf> = CURRENT_FILE,
    interface_bindings: HashMap<String, String> = INTERFACE_BINDINGS,
    generic_type_bindings: HashMap<String, Type> = GENERIC_TYPE_BINDINGS,
    const_names: std::collections::HashSet<String> = CONST_NAMES,
    immutable_module_globals: std::collections::HashSet<(Arc<str>, String)> = IMMUTABLE_MODULE_GLOBALS,
    immutable_vars: std::collections::HashSet<String> = IMMUTABLE_VARS,
    extern_functions: std::collections::HashSet<String> = EXTERN_FUNCTIONS,
    extern_link_names: ExternLinks = EXTERN_LINK_NAMES,
    block_scoped_enums: HashMap<String, Arc<EnumDef>> = BLOCK_SCOPED_ENUMS,
    bitfields: HashMap<String, Arc<BitfieldDef>> = BITFIELDS,
    newtypes: HashMap<String, Arc<NewtypeDef>> = NEWTYPES,
    module_globals: HashMap<String, Value> = MODULE_GLOBALS,
    module_globals_by_owner: OwnedGlobals = MODULE_GLOBALS_BY_OWNER,
    module_globals_initial_by_owner: HashMap<Arc<str>, HashMap<String, Value>> = MODULE_GLOBALS_INITIAL_BY_OWNER,
    user_macros: HashMap<String, MacroDef> = USER_MACROS,
    macro_definition_order: Vec<String> = MACRO_DEFINITION_ORDER,
    di_config: Option<Arc<DiConfig>> = DI_CONFIG,
    aop_config: Option<Arc<AopConfig>> = AOP_CONFIG,
    execution_mode: ExecutionMode = EXECUTION_MODE,
    module_export_owners: HashMap<usize, Arc<str>> = crate::interpreter::module_cache::MODULE_EXPORT_OWNERS,
    module_env_by_owner: HashMap<Arc<str>, Arc<crate::value::LayeredEnv>> = MODULE_ENV_BY_OWNER,
    module_global_bindings_by_owner: HashMap<Arc<str>, Arc<ModuleBindings>> = MODULE_GLOBAL_BINDINGS_BY_OWNER,
    literal_functions: HashMap<String, LiteralFunctionInfo> = LITERAL_FUNCTIONS,
    blanket_impl_methods: HashMap<String, Vec<Arc<FunctionDef>>> = BLANKET_IMPL_METHODS,
    trait_impls: HashMap<(String, String), Vec<Arc<FunctionDef>>> = TRAIT_IMPLS,
    traits: HashMap<String, simple_parser::ast::TraitDef> = TRAITS,
    mixins: HashMap<String, simple_parser::ast::MixinDef> = MIXINS,
    global_enums: HashMap<String, Arc<EnumDef>> = GLOBAL_ENUMS,
    global_impl_methods: HashMap<String, Vec<Arc<FunctionDef>>> = GLOBAL_IMPL_METHODS,
    function_overloads: HashMap<String, Vec<Arc<FunctionDef>>> = FUNCTION_OVERLOADS,
    last_eval_unit_functions: Vec<usize> = LAST_EVAL_UNIT_FUNCTIONS,
    flattened_owners: std::collections::HashSet<Arc<str>> = FLATTENED_OWNERS,
    active_eval_owners: std::collections::HashSet<Arc<str>> = ACTIVE_EVAL_OWNERS,
    function_module_owner: HashMap<usize, Arc<str>> = FUNCTION_MODULE_OWNER,
    current_exec_module: Option<Arc<str>> = CURRENT_EXEC_MODULE,
    class_overloads: HashMap<String, Vec<Arc<simple_parser::ast::ClassDef>>> = CLASS_OVERLOADS,
    module_exports_cache: HashMap<PathBuf, Value> = crate::interpreter::module_cache::MODULE_EXPORTS_CACHE,
    module_classes_cache: HashMap<PathBuf, HashMap<String, Arc<simple_parser::ast::ClassDef>>> =
        crate::interpreter::module_cache::MODULE_CLASSES_CACHE,
    module_functions_cache: HashMap<PathBuf, HashMap<String, Arc<FunctionDef>>> =
        crate::interpreter::module_cache::MODULE_FUNCTIONS_CACHE,
    module_enums_cache: HashMap<PathBuf, HashMap<String, Arc<EnumDef>>> =
        crate::interpreter::module_cache::MODULE_ENUMS_CACHE,
}
