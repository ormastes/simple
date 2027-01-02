//! Core module evaluation logic for the Simple interpreter.
//!
//! This module handles:
//! - Decorator application
//! - Top-level item registration (functions, classes, enums, traits, etc.)
//! - Module initialization and execution
//! - Main function discovery and execution

use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use simple_native_loader::RUNTIME_SYMBOL_NAMES;
use simple_parser::ast::{Attribute, ClassDef, EnumDef, Expr, FunctionDef, ImportTarget, Node, Type, UnitDef};

use crate::aop_config::AopConfig;
use crate::di::DiConfig;
use crate::error::{codes, CompileError, ErrorContext};
use crate::plugin_manifest;
use crate::value::{Env, Value};

use super::{
    await_value, bind_pattern_value, check_enum_exhaustiveness, control_to_value, create_range_object,
    dispatch_context_method, enter_class_scope, evaluate_expr, evaluate_macro_invocation,
    evaluate_method_call_with_self_update, exec_block, exec_context, exec_for, exec_function, exec_if, exec_loop,
    exec_match, exec_node, exec_while, exec_with, exit_class_scope, find_and_exec_method, get_di_config,
    get_import_alias, get_pattern_name, get_type_name, handle_functional_update, handle_method_call_with_self_update,
    is_unit_type, iter_to_vec, load_and_merge_module, message_to_value, normalize_index, normalize_path_key,
    pattern_matches, preprocess_macro_contract_at_definition, register_trait_impl, slice_collection,
    spawn_actor_with_expr, spawn_future_with_callable, spawn_future_with_callable_and_env, spawn_future_with_expr,
    take_macro_introduced_symbols, try_method_missing, type_to_family_name, validate_unit_constraints,
    validate_unit_type, with_effect_context, Dimension, ExternFunctions, ImplMethods, Macros, TraitImplRegistry,
    TraitImpls, Traits, UnitArithmeticRules, UnitFamilies, UnitFamilyInfo, Units, BASE_UNIT_DIMENSIONS, BDD_AFTER_EACH,
    BDD_BEFORE_EACH, BDD_CONTEXT_DEFS, BDD_COUNTS, BDD_INDENT, BDD_LAZY_VALUES, BDD_SHARED_EXAMPLES,
    BLANKET_IMPL_METHODS, CLASS_OVERLOADS, COMPOUND_UNIT_DIMENSIONS, CONST_NAMES, IMMUTABLE_VARS, EXTERN_FUNCTIONS, FUNCTION_OVERLOADS,
    FLATTENED_OWNERS, is_flattened_owner,
    FUNCTION_MODULE_OWNER, tag_function_module_owner, FLATTEN_GLOBAL_OWNER_MARKER_PREFIX,
    FLATTEN_IMPORT_BINDING_MARKER_PREFIX, FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX, FLATTEN_MODULE_OWNER_ATTR_PREFIX, FLATTEN_STATEMENT_OWNER_MARKER_PREFIX, GLOBAL_ENUMS, GLOBAL_IMPL_METHODS,
    MACRO_DEFINITION_ORDER, MIXINS, TRAIT_IMPLS, MODULE_GLOBALS, MODULE_GLOBAL_BINDINGS_BY_OWNER,
    MODULE_GLOBALS_BY_OWNER, MODULE_GLOBALS_INITIAL_BY_OWNER, SI_BASE_UNITS, UNIT_FAMILY_ARITHMETIC,
    UNIT_FAMILY_CONVERSIONS, UNIT_SUFFIX_TO_FAMILY, USER_MACROS, USER_SI_BASE_UNITS, USER_UNIT_SUFFIX_TO_FAMILY,
};

type Enums = HashMap<String, Arc<EnumDef>>;

fn should_bind_module_namespace(
    binding_name: &str,
    target: &ImportTarget,
    selected_binding_claims_module_name: bool,
) -> bool {
    let path_derived_name = matches!(target, ImportTarget::Glob | ImportTarget::Group(_));
    if binding_name == "main" && path_derived_name {
        return false;
    }

    !selected_binding_claims_module_name
}

fn bind_module_namespace_after_import(
    env: &mut Env,
    binding_name: &str,
    target: &ImportTarget,
    module_value: &Value,
    selected_binding_claims_module_name: bool,
) -> bool {
    if !should_bind_module_namespace(binding_name, target, selected_binding_claims_module_name) {
        return false;
    }

    env.insert(binding_name.to_string(), module_value.clone());
    true
}

/// Origin of a flattened global initializer: it runs at the entry's top level but
/// is written in `owner`, so closures belong there (test_private_access_closure_attribution)
/// and names resolve through the imports of `owner`, not those of the entry.
fn flattened_initializer_origin(
    owner: Option<&Arc<str>>,
) -> Option<(
    crate::interpreter::interpreter_module::ClosureOriginGuard,
    Option<ExecModuleGuard>,
)> {
    owner.map(|owner| {
        (
            crate::interpreter::interpreter_module::ClosureOriginGuard::enter_module_top_level(Some(owner)),
            ExecModuleGuard::enter(Some(owner)),
        )
    })
}

struct ExecModuleGuard(Option<Arc<str>>);

impl ExecModuleGuard {
    fn enter(owner: Option<&Arc<str>>) -> Option<Self> {
        let owner = owner?;
        let prev = crate::interpreter::CURRENT_EXEC_MODULE.with(|cell| cell.borrow_mut().replace(Arc::clone(owner)));
        Some(Self(prev))
    }
}

impl Drop for ExecModuleGuard {
    fn drop(&mut self) {
        let prev = self.0.take();
        crate::interpreter::CURRENT_EXEC_MODULE.with(|cell| *cell.borrow_mut() = prev);
    }
}

fn live_flattened_export(
    source_owner: Option<&Arc<str>>,
    source_name: &str,
    export_value: Value,
) -> Value {
    if matches!(export_value, Value::Function { .. }) {
        return export_value;
    }
    let Some(owner) = source_owner else {
        return export_value;
    };
    if !is_flattened_owner(owner) {
        return export_value;
    }
    crate::interpreter::owned_global(owner, source_name).unwrap_or(export_value)
}

/// Entry-view / owner-view bookkeeping for flattened globals.
///
/// The flattened unit runs every imported module's global initializer in the
/// entry's top-level `env` (and the flat `MODULE_GLOBALS`), so two modules
/// declaring the same `val X` left whichever ran LAST there, whatever the
/// entry imported -- entry functions resolve `X` through `<entry>`'s owner
/// bindings and were right, while top-level statements and closures created
/// there (a spec's `it` bodies) read the flat copy.
///
/// * `foreign_written`: globals a foreign (imported-module) initializer wrote
///   since the entry view was last applied.
/// * `entry_rebound`: names whose `env` slot currently holds the ENTRY's view.
///
/// The entry view is applied when the entry's own import binding is recorded
/// and before each entry-owned top-level statement. Imported modules'
/// top-level statements are flattened into the same item list, each preceded
/// by a statement-owner marker (`FLATTEN_STATEMENT_OWNER_MARKER_PREFIX`);
/// before such a foreign statement of owner `O`, and before every foreign
/// initializer of `O`, each entry-rebound name is put back to `O`'s own
/// view. Each module's top-level code reads its own module's value and entry
/// code reads the entry's.
/// See doc/08_tracking/bug/db/imported_module_val_binds_other_tier_copy_2026-12-15.sdn
/// and interpreter_entry_view_rebind_leaks_into_imported_toplevel_statement_2026-12-15.sdn.
#[derive(Default)]
struct FlattenedGlobalViews {
    foreign_written: Vec<String>,
    entry_rebound: std::collections::HashSet<String>,
}

fn set_flat_global(env: &mut Env, name: &str, value: Value) {
    MODULE_GLOBALS.with(|cell| {
        cell.borrow_mut().insert(name.to_owned(), value.clone());
    });
    env.insert(name.to_owned(), value);
}

/// The value `name` has for code owned by `owner`: its own global, else what
/// its import binding (explicit or glob) resolves to.
fn owner_view_of_global(owner: &str, name: &str) -> Option<Value> {
    if let Some(value) = crate::interpreter::owned_global(owner, name) {
        return Some(value);
    }
    let (source_owner, source) = crate::interpreter::owner_bindings(owner)?.get(name)?.into_owned();
    crate::interpreter::owned_global(&source_owner, &source)
}

/// The value the entry script's own global or explicit import of `name` resolves to.
fn entry_view_of_global(name: &str) -> Option<Value> {
    if let Some(value) = crate::interpreter::owned_global("<entry>", name) {
        return Some(value);
    }
    let (owner, source) = crate::interpreter::owner_bindings("<entry>")?.explicit(name).cloned()?;
    crate::interpreter::owned_global(&owner, &source)
}

/// True when any glob source registered on `<entry>` (transitively, cycle-safe)
/// exports or binds `name`. Covers flattened glob imports (`CommonUseStmt`,
/// `ExportUseStmt`, `MultiUse`) that leave no retained `Node::UseStmt`.
fn entry_glob_exports_name(name: &str) -> bool {
    let mut visited: std::collections::HashSet<Arc<str>> = std::collections::HashSet::new();
    let mut stack: Vec<Arc<str>> = crate::interpreter::owner_glob_sources("<entry>");
    while let Some(src) = stack.pop() {
        if !visited.insert(Arc::clone(&src)) {
            continue;
        }
        if crate::interpreter::owned_global(&src, name).is_some()
            || crate::interpreter::owner_bindings(&src).is_some_and(|b| b.get(name).is_some())
        {
            return true;
        }
        stack.extend(crate::interpreter::owner_glob_sources(&src));
    }
    false
}

/// True when `<entry>` owns `name` itself or explicitly imported `name`
/// (e.g. `use a.{X, a_x}`). A later glob / bare whole-module import (`use c`
/// or `use c.*`) binds its namespace `c` and any unshadowed exports, but must
/// never overwrite an entry-owned or explicitly imported binding.
fn entry_explicitly_binds(name: &str, functions: &HashMap<String, Arc<FunctionDef>>) -> bool {
    if crate::interpreter::owned_global("<entry>", name).is_some() {
        return true;
    }
    if crate::interpreter::owner_bindings("<entry>").is_some_and(|b| b.explicit(name).is_some()) {
        return true;
    }
    functions.get(name).is_some_and(|def| {
        FUNCTION_MODULE_OWNER.with(|cell| {
            cell.borrow()
                .get(&(Arc::as_ptr(def) as usize))
                .is_some_and(|owner| owner.as_ref() == "<entry>")
        })
    })
}

impl FlattenedGlobalViews {
    fn apply_entry_view(&mut self, env: &mut Env) {
        for name in std::mem::take(&mut self.foreign_written) {
            if let Some(value) = entry_view_of_global(&name) {
                set_flat_global(env, &name, value);
                self.entry_rebound.insert(name);
            }
        }
    }

    fn apply_entry_binding(&mut self, env: &mut Env, local: &str) {
        if env.get(local).is_none() {
            return;
        }
        if let Some(value) = entry_view_of_global(local) {
            set_flat_global(env, local, value);
            self.entry_rebound.insert(local.to_owned());
        }
    }

    fn apply_owner_view(&mut self, env: &mut Env, owner: &str) {
        if self.entry_rebound.is_empty() {
            return;
        }
        let mut restored = Vec::new();
        for name in &self.entry_rebound {
            if let Some(value) = owner_view_of_global(owner, name) {
                set_flat_global(env, name, value);
                restored.push(name.clone());
            }
        }
        for name in restored {
            self.entry_rebound.remove(&name);
            self.foreign_written.push(name);
        }
    }

    fn sync_owner_globals(&mut self, env: &mut Env, owner: &str) {
        let owned = MODULE_GLOBALS_BY_OWNER.with(|cell| cell.borrow().get(owner).cloned());
        let Some(owned) = owned else { return };
        for (name, value) in owned.iter() {
            set_flat_global(env, name, value.clone());
            self.entry_rebound.remove(name);
            if !self.foreign_written.iter().any(|n| n == name) {
                self.foreign_written.push(name.clone());
            }
        }
    }
}

fn is_flatten_marker_name(name: &str) -> bool {
    name.starts_with(FLATTEN_GLOBAL_OWNER_MARKER_PREFIX)
        || name.starts_with(FLATTEN_IMPORT_BINDING_MARKER_PREFIX)
        || name.starts_with(FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX)
        || name.starts_with(FLATTEN_STATEMENT_OWNER_MARKER_PREFIX)
}

/// Top-level statements (not declarations) that the flattener tags with a
/// statement-owner marker when they come from an imported module.
fn is_top_level_statement(item: &Node) -> bool {
    matches!(
        item,
        Node::Assignment(_)
            | Node::AopAdvice(_)
            | Node::If(_)
            | Node::For(_)
            | Node::While(_)
            | Node::Loop(_)
            | Node::Match(_)
            | Node::Context(_)
            | Node::With(_)
            | Node::Return(_)
            | Node::Expression(_)
    )
}

fn record_immutable_module_global(owner: Option<&Arc<str>>, name: &str) {
    let owner = owner.cloned().unwrap_or_else(|| Arc::from("<entry>"));
    crate::interpreter::IMMUTABLE_MODULE_GLOBALS.with(|cell| {
        cell.borrow_mut().insert((owner, name.to_string()));
    });
}

fn record_flattened_global(owner: Option<&Arc<str>>, name: String, value: Value) {
    MODULE_GLOBALS.with(|cell| {
        cell.borrow_mut().insert(name.clone(), value.clone());
    });
    // Entry-script functions are tagged with the `<entry>` owner below. Their
    // unmarked globals must use the same owner; keeping them only in the flat
    // compatibility map leaves method mutations with no owned-global target,
    // so a cloned control-flow frame drops the updated aggregate on exit.
    let owner = owner.cloned().unwrap_or_else(|| Arc::from("<entry>"));
    crate::interpreter::set_owned_global(&owner, &name, value.clone(), true);
    MODULE_GLOBALS_INITIAL_BY_OWNER.with(|cell| {
        cell.borrow_mut().entry(owner).or_default().insert(name, value);
    });
}

/// Declaring module the flattening loader stamped on a declaration, or
/// `<entry>` for the entry script's own (the `FUNCTION_MODULE_OWNER` sentinel).
fn flattened_decl_owner(attributes: &[Attribute]) -> Arc<str> {
    attributes
        .iter()
        .find_map(|a| {
            a.name
                .strip_prefix(FLATTEN_MODULE_OWNER_ATTR_PREFIX)
                .map(|raw| Arc::from(normalize_path_key(Path::new(raw)).to_string_lossy().as_ref()))
        })
        .unwrap_or_else(|| Arc::from("<entry>"))
}

/// `<static_key>__<method>`; a key other than the bare `name` records the bare
/// `<name>__<method>` as shared, so a call resolves through the `name` the
/// caller sees.
fn flattened_static_name(static_key: &str, name: &str, method: &str) -> String {
    if static_key != name {
        crate::interpreter::note_shared_enum_static(format!("{name}__{method}"));
    }
    format!("{static_key}__{method}")
}

/// A class renamed to its owner-exact symbol (same-named classes of several
/// flattened modules) is ALSO registered under its source name, exactly as
/// before the rename (last registration wins), so a lookup that bypasses the
/// owner-scope resolver keeps its historical meaning. The scope resolver
/// (`resolve_class_in_scope`) still answers owner-exactly.
fn register_bare_source_class(
    name: &str,
    class_def: &Arc<ClassDef>,
    env: &mut Env,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) {
    let source = crate::interpreter::flatten_owner_source_name(name);
    // Never replace a class that really is named `source` (the entry
    // module's own declaration keeps the bare name).
    if source == name || classes.get(source).is_some_and(|existing| existing.name == source) {
        return;
    }
    env.insert(source.to_string(), Value::Constructor { class_name: source.to_string() });
    classes.insert(source.to_string(), Arc::clone(class_def));
}

fn record_flattened_import_binding(marker: &str, reexported: bool) {
    // Decoder shared with HIR lowering -- see
    // `interpreter_state::decode_import_binding_marker`.
    let Some((importer, local_name, source_owner, source_name)) =
        crate::interpreter::decode_import_binding_marker(marker)
    else {
        return;
    };
    if reexported {
        crate::interpreter::record_extern_reexport(importer, local_name, source_owner, source_name);
    }
    record_resolved_import_binding(importer, local_name, source_owner, source_name);
}

/// Keep explicit imports per evaluating scope. The global function map also
/// contains transitive definitions and therefore cannot identify collisions.
#[derive(Default)]
pub(super) struct SelectiveFunctions(HashMap<String, Vec<(Arc<str>, Arc<FunctionDef>)>>);

impl SelectiveFunctions {
    pub(super) fn bind(&mut self, local: &str, owner: &Arc<str>, value: &Value) -> Result<(), CompileError> {
        let Value::Function { def, .. } = value else { return Ok(()) };
        if def.return_type.is_none() || !def.generic_params.is_empty() || def.params.iter().any(|p| p.ty.is_none()) {
            return Ok(());
        }
        let providers = self.0.entry(local.to_owned()).or_default();
        for (previous, other) in providers.iter() {
            if previous == owner && other.name == def.name {
                return Ok(());
            }
            if other.return_type != def.return_type
                && other.params.iter().map(|p| &p.ty).eq(def.params.iter().map(|p| &p.ty))
            {
                return Err(CompileError::semantic(format!(
                    "ambiguous import of `{local}`: {previous} and {owner} differ only in return type; use distinct aliases"
                )));
            }
        }
        providers.push((Arc::clone(owner), Arc::clone(def)));
        Ok(())
    }
}

/// Record `importer`'s binding of `local_name` to `source_owner`'s
/// `source_name` (`"*"`/`"*"` for a glob), exactly as a flattened import
/// binding marker does. Also used by a `use lazy` import at first use, which
/// has no marker because its module was not flattened
/// (interpreter_module/lazy_imports.rs).
pub(crate) fn record_resolved_import_binding(importer: &str, local_name: &str, source_owner: &str, source_name: &str) {
    let source_owner: Arc<str> = Arc::from(source_owner);
    let mut entries = HashMap::new();
    if local_name == "*" {
        MODULE_GLOBALS_BY_OWNER.with(|globals| {
            if let Some(source_globals) = globals.borrow().get(&source_owner) {
                for name in source_globals.keys() {
                    entries.insert(name.clone(), (Arc::clone(&source_owner), name.clone()));
                }
            }
        });
        if let Some(source_bindings) = crate::interpreter::owner_bindings(&source_owner) {
            source_bindings.for_each_resolved(|name, binding| {
                entries.insert(name.clone(), binding);
            });
        }
        // ALSO record the glob edge itself under the "*" key. The expansion
        // above only sees the source module's GLOBALS and already-recorded
        // bindings -- its plain functions are in neither table, so a facade
        // like `src/lib/platform.spl` (`export use nogc_sync_mut.platform.*`)
        // used to record NO binding for `host_os` at all, and an importer's
        // `use std.platform.{host_os}` binding dead-ended at the facade.
        // `import_bound_candidate` (interpreter_call/mod.rs) follows this "*"
        // edge to the declaring module when the per-name lookup misses.
        entries.insert("*".to_owned(), (Arc::clone(&source_owner), "*".to_owned()));
    } else {
        let binding = crate::interpreter::owner_bindings(&source_owner)
            .and_then(|source_bindings| source_bindings.get(source_name).map(std::borrow::Cow::into_owned))
            .unwrap_or_else(|| (Arc::clone(&source_owner), source_name.to_owned()));
        entries.insert(local_name.to_owned(), binding);
    }
    let importer: Arc<str> = Arc::from(importer);
    let glob = local_name == "*";
    if !glob {
        crate::interpreter::record_selective_import_source(Arc::clone(&importer), Arc::clone(&source_owner));
        crate::interpreter::record_owner_explicit_source(
            Arc::clone(&importer),
            local_name.to_owned(),
            (Arc::clone(&source_owner), source_name.to_owned()),
        );
    }
    for (local_name, binding) in entries {
        if glob {
            crate::interpreter::record_owner_glob_binding(Arc::clone(&importer), local_name, binding);
        } else {
            crate::interpreter::record_owner_binding(Arc::clone(&importer), local_name, binding);
        }
    }
}

fn has_driver_manifest_attr(attrs: &[Attribute]) -> bool {
    attrs
        .iter()
        .any(|attr| attr.name == "driver" || attr.name == "native_lib")
}

/// Number of parameters a *caller* must supply for `f`, i.e. its arity with the
/// receiver removed.
///
/// The receiver is not spelled consistently between the two sides of a trait
/// conformance, so it must be normalised on BOTH sides before arities are
/// compared:
///
/// * Impl side — `parse_indented_impl_body` auto-injects a parameter literally
///   named `self` at index 0 for every non-static method
///   (`types_def/trait_impl_parsing.rs`), whether the source wrote `fn f(self)`,
///   `me fn f()`, or `var fn f()`.
/// * Trait side — `parse_trait_method_after_fn` performs NO injection, so a
///   trait method's params are exactly as written: `fn f(self, a)` keeps the
///   receiver, `fn f(a)` never had one.
/// * A receiver written explicitly as `me` survives as a parameter named `me`
///   (`types_def/mod.rs` tests `params[0].name == "self" || == "me"`).
///
/// Filtering by name rather than stripping a fixed prefix therefore makes the
/// two sides comparable in every combination, and is what stops the check from
/// red-flagging every `me fn` implementer. This mirrors `is_receiver`/`pcount`
/// in `scripts/check/check-trait-arity.spl`, which is the reference
/// implementation and the regression oracle for this check.
fn trait_conformance_arity(f: &FunctionDef) -> usize {
    f.params.iter().filter(|p| p.name != "self" && p.name != "me").count()
}

fn method_with_impl_driver_attrs(method: &FunctionDef, impl_attrs: &[Attribute]) -> FunctionDef {
    if !has_driver_manifest_attr(impl_attrs) || has_driver_manifest_attr(&method.attributes) {
        return method.clone();
    }
    let mut method = method.clone();
    let mut attrs = impl_attrs.to_vec();
    attrs.extend(method.attributes);
    method.attributes = attrs;
    method
}

/// Call a value (function or lambda) with evaluated arguments.
/// Used for decorator application where we have Value arguments, not AST Arguments.
pub(crate) fn call_value_with_args(
    callee: &Value,
    args: Vec<Value>,
    _env: &Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    use crate::interpreter::interpreter_module::{owner_written_in_test, ClosureOriginGuard};
    // Both arms run the body here rather than through exec_lambda /
    // execute_function_body, so they enter the body's lexical origin for the
    // private-fn call rule themselves: a decorator body is judged where it was
    // written, not by the frame applying it
    // (test_private_access_closure_attribution_2026-11-14).
    match callee {
        Value::Lambda {
            params,
            body,
            env: captured,
        } => {
            let _closure_origin = ClosureOriginGuard::enter_closure(&captured);
            // Execute lambda with given args
            let mut local_env = super::interpreter_helpers::bind_lambda_params(
                captured,
                params,
                &args,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            super::interpreter_helpers::eval_lambda_body(body, params.return_type(), &mut local_env, functions, classes, enums, impl_methods)
        }
        Value::Function { def, captured_env, .. } => {
            // An owned fn is written in its owner module; an owner-less one
            // (a nested `fn` value) where its captured env was stamped.
            let _closure_origin = match super::interpreter_call::function_module_owner(def) {
                Some(owner) => ClosureOriginGuard::enter_owned(&owner),
                None => ClosureOriginGuard::enter_closure(captured_env),
            };
            let mut local_env = Env::clone(captured_env);
            let mut bound_args = HashMap::new();
            for (i, param) in def.params.iter().enumerate() {
                if let Some(arg) = args.get(i) {
                    bound_args.insert(param.name.clone(), arg.clone());
                } else if let Some(default_expr) = &param.default {
                    crate::impl_duplicate_check::check_declared_integer_literal(param.ty.as_ref(), default_expr)
                        .map_err(CompileError::semantic)?;
                    let val = super::interpreter_call::evaluate_default(
                        default_expr,
                        super::interpreter_call::function_module_owner(def).as_ref(),
                        Some(captured_env),
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    bound_args.insert(param.name.clone(), val);
                }
            }
            super::interpreter_call::execute_function_body(
                def,
                bound_args,
                &mut local_env,
                functions,
                classes,
                enums,
                impl_methods,
                false,
            )
        }
        Value::Object { ref class, ref fields } => {
            // Support __call__ protocol
            let mut env_clone = _env.clone();
            if let Some(result) = super::interpreter_control::call_method_if_exists(
                callee,
                "__call__",
                &args,
                &mut env_clone,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                Ok(result)
            } else {
                Err(crate::error::factory::not_callable(callee.type_name()))
            }
        }
        _ => Err(crate::error::factory::not_callable(callee.type_name())),
    }
}

/// Built-in extern functions that are always available without explicit declaration.
/// These are the "prelude" functions - print, math, and conversion utilities.
pub const PRELUDE_EXTERN_FUNCTIONS: &[&str] = &[
    // Bootstrap driver bridge
    "compiler__driver__driver__compiler_driver_create",
    "compiler__driver__driver__CompilerDriver_dot_compile",
    "rt_enum_discriminant",
    // Host/GPU lane marker runtime bridge
    "rt_host_gpu_lane_event",
    "rt_host_gpu_lane_reset",
    "rt_host_gpu_lane_event_count",
    "rt_host_gpu_lane_begin_count",
    "rt_host_gpu_lane_end_count",
    "rt_host_gpu_lane_last_lane",
    "rt_host_gpu_lane_last_phase",
    "rt_host_gpu_queue_reset",
    "rt_host_gpu_queue_emit",
    "rt_host_gpu_queue_emit_payload",
    "rt_host_gpu_queue_emit_payload_text",
    "rt_host_gpu_queue_drain",
    "rt_host_gpu_queue_submit",
    "rt_host_gpu_queue_complete",
    "rt_host_gpu_queue_packet_count",
    "rt_host_gpu_queue_submitted_count",
    "rt_host_gpu_queue_completed_count",
    "rt_host_gpu_queue_in_flight_count",
    "rt_host_gpu_queue_last_status",
    "rt_host_gpu_queue_last_backend_handle",
    // I/O functions (print now adds newline by default, like Python)
    "print",      // prints with newline (new behavior)
    "print_raw",  // prints without newline (for old print behavior)
    "eprint",     // stderr with newline (new behavior)
    "eprint_raw", // stderr without newline (for old eprint behavior)
    "dprint",     // debug print (only outputs when --debug flag is set)
    "input",
    // Deprecated (show error messages)
    "println",  // deprecated: use print instead
    "eprintln", // deprecated: use eprint instead
    // Math functions
    "abs",
    "min",
    "max",
    "sqrt",
    "floor",
    "ceil",
    "pow",
    // Conversion functions
    "to_string",
    "to_int",
    // Process control
    "exit",
    "panic",
    // Memory functions
    "memory_usage",
    "memory_limit",
    "memory_usage_percent",
    "is_memory_limited",
    "default_memory_limit",
    "format_bytes",
    "parse_memory_size",
    // Allocator functions
    "sys_malloc",
    "sys_free",
    "sys_realloc",
    // RC box operations (non-atomic)
    "rc_box_size",
    "rc_box_init",
    "rc_box_get_value",
    "rc_box_drop_value",
    "rc_box_strong_count",
    "rc_box_weak_count",
    "rc_box_inc_strong",
    "rc_box_dec_strong",
    "rc_box_inc_weak",
    "rc_box_dec_weak",
    // Type introspection
    "sizeof",
    "size_of",
    // Arc box operations (atomic)
    "arc_box_size",
    "arc_box_init",
    "arc_box_get_value",
    "arc_box_drop_value",
    "arc_box_strong_count",
    "arc_box_weak_count",
    "arc_box_inc_strong",
    "arc_box_dec_strong",
    "arc_box_inc_weak",
    "arc_box_dec_weak",
    // CUDA runtime functions
    "rt_cuda_available",
    "rt_webgpu_is_available",
    "rt_webgpu_init",
    "rt_webgpu_shutdown",
    "rt_webgpu_create_surface",
    "rt_webgpu_destroy_surface",
    "rt_webgpu_upload_pixels",
    "rt_webgpu_present",
    "rt_webgpu_compute_draw",
    "rt_cuda_init",
    "rt_cuda_device_count",
    "rt_cuda_device_get",
    "rt_cuda_device_identity",
    "rt_cuda_device_name",
    "rt_cuda_device_compute_capability",
    "rt_cuda_ctx_create",
    "rt_cuda_ctx_set_current",
    "rt_cuda_ctx_destroy",
    "rt_cuda_ctx_synchronize",
    "rt_cuda_event_create",
    "rt_cuda_mem_host_alloc",
    "rt_cuda_mem_host_free",
    "rt_cuda_mem_host_get_device_pointer",
    "rt_cuda_device_get_attribute",
    "rt_cuda_event_record",
    "rt_cuda_event_synchronize",
    "rt_cuda_event_elapsed_ns",
    "rt_cuda_event_destroy",
    "rt_cuda_event_elapsed_ms",
    "rt_cuda_stream_create",
    "rt_cuda_stream_destroy",
    "rt_cuda_stream_synchronize",
    "rt_cuda_memcpy_htod_async",
    "rt_cuda_memcpy_dtoh_async",
    "rt_cuda_launch_kernel_ex",
    "rt_vulkan_timestamp_supported",
    "rt_vulkan_timestamp_period_fnum",
    "rt_vulkan_query_elapsed_ns",
    "rt_cuda_mem_alloc",
    "rt_cuda_mem_free",
    "rt_cuda_memcpy_htod",
    "rt_cuda_memcpy_dtoh",
    "rt_cuda_memcpy_dtod",
    "rt_cuda_memset",
    "rt_cuda_memset_d32",
    "rt_cuda_f64_binary_op",
    "rt_cuda_f64_sum",
    "rt_cuda_f64_minmax",
    "rt_cuda_f64_sum_axis",
    "rt_cuda_f64_scalar_div",
    "rt_cuda_f64_slice_1d",
    "rt_cuda_f64_slice_2d",
    "rt_cuda_module_load",
    "rt_cuda_module_load_data",
    "rt_cuda_module_unload",
    "rt_cuda_module_get_function",
    "rt_cuda_launch_kernel",
    "rt_cuda_sync",
    "rt_cuda_get_error_string",
];

/// Prelude names that a user `fn` must NEVER be able to rebind.
///
/// `evaluate_call`'s Priority-1 `has_local_def` escape hatch (see
/// `interpreter_call/mod.rs`) exists so a *coincidental* runtime-symbol
/// registration -- `rt_array_len_safe` and friends, bulk-seeded from
/// `RUNTIME_SYMBOL_NAMES` -- loses to a real local definition. But
/// `PRELUDE_EXTERN_FUNCTIONS` lands in the same `EXTERN_FUNCTIONS` set, so the
/// hatch silently applied to prelude builtins too: a top-level `fn exit`
/// anywhere in a module's *transitive* import closure rebound `exit` for the
/// whole program, and because such a shim need not terminate, failure paths
/// kept running and the process exited 0. That is a false-GREEN generator for
/// any harness that reads exit status.
///
/// Process-control names are therefore fenced: they always dispatch to the
/// builtin, never to a local definition. Every one of the 16 top-level
/// `fn exit` definitions in `src/**` delegates to `rt_exit`, so fencing `exit`
/// is behaviour-preserving for the interpreter lane; the baremetal kernel
/// `cstart.spl` variants (which map `exit` to `__spl_exit`) are never
/// interpreted.
///
/// See doc/08_tracking/bug/prelude_builtins_rebindable_by_transitive_import_2026-08-10.md
///
/// `dprint` (debug print) is fenced too: no Simple source defines a `fn dprint`,
/// so a transitive one can only hijack debug output (fencing is behaviour-preserving).
pub const PRELUDE_UNSHADOWABLE: &[&str] = &["exit", "dprint", "panic"];

/// True for the user-facing prelude names (`print`, `exit`, `abs`, ...) as
/// opposed to the `rt_*` / `compiler__*` runtime-bridge entries that share
/// `PRELUDE_EXTERN_FUNCTIONS`. Shadowing an `rt_*` symbol is legitimate (that
/// is what the escape hatch is for); shadowing a user-facing prelude name is
/// the hazard we want to be loud about.
pub fn is_user_facing_prelude(name: &str) -> bool {
    !name.starts_with("rt_")
        && !name.starts_with("compiler__")
        && !name.starts_with("__")
        && PRELUDE_EXTERN_FUNCTIONS.contains(&name)
}

pub(crate) fn initialize_extern_functions() {
    EXTERN_FUNCTIONS.with(|cell| {
        let mut externs = cell.borrow_mut();
        externs.clear();
        for &name in PRELUDE_EXTERN_FUNCTIONS {
            externs.insert(name.to_string());
        }
        for &name in RUNTIME_SYMBOL_NAMES {
            externs.insert(name.to_string());
        }
        for name in plugin_manifest::registered_plugin_symbols() {
            externs.insert(name);
        }
    });
}

/// Main module evaluation implementation.
/// Processes all top-level items and executes the main function if present.
pub(super) fn evaluate_module_impl(items: &[Node]) -> Result<i32, CompileError> {
    evaluate_module_items(ModuleItems::Borrowed(items))
}

/// Like [`evaluate_module_impl`], but owns the items and frees them once both
/// registration passes are done -- before `main` runs. Every definition the
/// program can reach afterwards was already copied into `functions`,
/// `classes`, `env`, ... (the borrow checker proves nothing borrowed from
/// `items` outlives the drop), so a long `main` no longer pins the whole
/// flattened entry module (~325 MB for `src/app/browser/main.spl`).
pub(super) fn evaluate_module_impl_owned(items: Vec<Node>) -> Result<i32, CompileError> {
    evaluate_module_items(ModuleItems::Owned(items))
}

/// Items for one module evaluation, borrowed from the caller or owned.
enum ModuleItems<'a> {
    Borrowed(&'a [Node]),
    Owned(Vec<Node>),
}

impl ModuleItems<'_> {
    fn as_slice(&self) -> &[Node] {
        match self {
            ModuleItems::Borrowed(items) => items,
            ModuleItems::Owned(items) => items,
        }
    }
}

fn evaluate_module_items(module_items: ModuleItems<'_>) -> Result<i32, CompileError> {
    // Same-named classes of different flattened modules are identified by
    // their OWNER (owner decision 2026-11-27): rename them to the owner-exact
    // symbols HIR lowering uses, before any registration. A unit with no such
    // collision is evaluated untouched (no copy).
    let collisions = crate::hir::lower::module_lowering::interpreter_class_collisions(module_items.as_slice());
    let module_items = if collisions.is_empty() {
        module_items
    } else {
        let mut owned = match module_items {
            ModuleItems::Owned(items) => items,
            ModuleItems::Borrowed(items) => items.to_vec(),
        };
        crate::hir::lower::module_lowering::qualify_flattened_classes_for_interpreter(&mut owned, &collisions);
        crate::interpreter::enable_owner_qualified_classes();
        ModuleItems::Owned(owned)
    };
    let items = module_items.as_slice();
    crate::interpreter::record_module_namespaces(items.iter().filter_map(|item| match item {
        Node::Const(marker) => crate::interpreter::decode_module_namespace_marker(&marker.name),
        _ => None,
    }));
    if let Some(message) = crate::impl_duplicate_check::find_duplicate_impl_method(items) {
        return Err(CompileError::semantic(message));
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
    if let Some(message) = crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(items) {
        return Err(CompileError::semantic(message));
    }
    if crate::interpreter::is_coverage_enabled() {
        // Coverage denominator: every decision/condition site of the entry
        // module (and of every import flattened into it), visited or not.
        crate::interpreter::register_module_sites(items, Some("<entry>"));
    }
    if std::env::var_os("SIMPLE_TRY_PROBE").is_some() {
        let dump = format!("{:?}", items);
        eprintln!(
            "[mod-probe] items={} has_try={} has_unwrap_or_return={}",
            items.len(),
            dump.contains("Try("),
            dump.contains("UnwrapOrReturn")
        );
    }
    // Clear const names, extern functions, and moved variables from previous runs
    CONST_NAMES.with(|cell| cell.borrow_mut().clear());
    super::clear_moved_vars();
    initialize_extern_functions();
    // Clear macro definition order from previous runs
    MACRO_DEFINITION_ORDER.with(|cell| cell.borrow_mut().clear());
    // Clear unit family info from previous runs
    UNIT_SUFFIX_TO_FAMILY.with(|cell| cell.borrow_mut().clear());
    UNIT_FAMILY_CONVERSIONS.with(|cell| cell.borrow_mut().clear());
    UNIT_FAMILY_ARITHMETIC.with(|cell| cell.borrow_mut().clear());
    COMPOUND_UNIT_DIMENSIONS.with(|cell| cell.borrow_mut().clear());
    BASE_UNIT_DIMENSIONS.with(|cell| cell.borrow_mut().clear());
    SI_BASE_UNITS.with(|cell| cell.borrow_mut().clear());
    USER_UNIT_SUFFIX_TO_FAMILY.with(|cell| cell.borrow_mut().clear());
    USER_SI_BASE_UNITS.with(|cell| cell.borrow_mut().clear());
    crate::units::scope::unit_scope_reset();
    // Clear module-level globals from previous runs
    MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
    crate::interpreter::reset_owned_globals_from_initial();
    // Bitfields are module declarations; clear stale definitions before registration.
    super::BITFIELDS.with(|cell| cell.borrow_mut().clear());
    // Clear the struct/class overload registry from previous runs.
    CLASS_OVERLOADS.with(|cell| cell.borrow_mut().clear());
    // The entry script is being (re-)evaluated: drop the previous entry's
    // owner-keyed classes and flattened function registrations so they cannot
    // answer for this one.
    crate::interpreter::clear_entry_owner_classes();
    crate::interpreter::reset_eval_unit_functions();

    let mut env = Env::new();
    let mut selective = SelectiveFunctions::default();
    let mut functions: HashMap<String, Arc<FunctionDef>> = HashMap::new();
    let _merged_fn_tables_guard = crate::interpreter::MergedFnTablesGuard::enter();
    let mut classes: HashMap<String, Arc<ClassDef>> = HashMap::new();
    let mut enums: Enums = HashMap::new();
    // Builtin Option/Result are compiler-special enums with no source
    // declaration, so they were absent from this registry and every
    // QUALIFIED construction (`Result.Ok(x)`, `Option.Some(y)`) failed under
    // the interpreter with "variable `Result` not found" (direct) or
    // "unknown class Result" (imported-module context) — making every
    // Result-wrapped API untestable via `bin/simple test`, which forces
    // SIMPLE_EXECUTION_MODE=interpret. Register synthetic definitions,
    // parsed from source so the EnumDef shape always matches the AST, and
    // let the ordinary user-enum machinery construct the values (bare
    // `Ok(x)` and pattern matching already used these enum names).
    {
        let builtin_src = "enum Option:\n    Some(value)\n    None\n\nenum Result:\n    Ok(value)\n    Err(error)\n";
        if let Ok(module) = simple_parser::Parser::new(builtin_src).parse() {
            for item in module.items {
                if let Node::Enum(e) = item {
                    let def = Arc::new(e);
                    // GLOBAL_ENUMS too: imported/lazily-loaded module code
                    // resolves qualified names through the thread-local
                    // registries, not this module-local map.
                    super::interpreter_state::GLOBAL_ENUMS.with(|cell| {
                        cell.borrow_mut()
                            .entry(def.name.clone())
                            .or_insert_with(|| Arc::clone(&def));
                    });
                    enums.entry(def.name.clone()).or_insert(def);
                }
            }
        }
    }
    let mut impl_methods: ImplMethods = HashMap::new();
    let mut extern_functions: ExternFunctions = HashMap::new();
    let mut macros: Macros = HashMap::new();
    let mut pending_flattened_global_owner: Option<Arc<str>> = None;
    let mut global_views = FlattenedGlobalViews::default();
    // Owner of the next imported top-level statement (statement-owner marker).
    let mut pending_statement_owner: Option<Arc<str>> = None;
    let mut units: Units = HashMap::new();
    let mut unit_families: UnitFamilies = HashMap::new();
    let mut traits: Traits = HashMap::new();
    let mut imported_traits = HashMap::<String, String>::new();
    let mut trait_impls: TraitImpls = HashMap::new();
    let mut trait_impl_registry: HashMap<String, TraitImplRegistry> = HashMap::new();

    // First pass: register all functions, structs, enums, and classes
    // (needed for forward references — structs defined after describe blocks)
    for item in items {
        super::interpreter_state::set_current_node_span(item.span().map(Into::into));
        match item {
            Node::Function(f) => {
                // Never register an inactive `@cfg(<arch>)` variant: the
                // interpreter executes on the HOST, and `functions.insert` is
                // last-wins / overload push is order-driven, so a wrong-arch
                // body would otherwise be dispatched (bug
                // x64_freestanding_cfg_multivariant_misdispatch). Recording the
                // name lets the undefined-function error explain "no active
                // @cfg variant" when EVERY variant was stripped.
                if crate::pipeline::cfg_strip::fn_inactive_cfg_arch_for_host(&f.attributes) {
                    crate::pipeline::cfg_strip::note_stripped_fn(&f.name);
                    continue;
                }
                // Two ACTIVE same-name @cfg(<arch>) variants are a duplicate
                // definition that first-wins would silently collapse; warn
                // (kept a warning, not an error -- see cfg_strip module docs).
                if crate::pipeline::cfg_strip::fn_active_cfg_arch_for_host(&f.attributes) {
                    if let Some(prev) = functions.get(&f.name) {
                        if prev.params.len() == f.params.len()
                            && crate::pipeline::cfg_strip::fn_active_cfg_arch_for_host(&prev.attributes)
                        {
                            eprintln!(
                                "warning: duplicate active @cfg variants of `{}` for this host \
                                 architecture; the first definition wins -- remove or re-gate \
                                 the duplicates",
                                f.name
                            );
                            continue;
                        }
                    }
                }
                if (f.is_abstract || f.body.statements.is_empty()) && functions.contains_key(&f.name) {
                    continue;
                }
                let func = Arc::new(f.clone());
                // This is the only registration pass exercised by the
                // `bin/simple run`/`-c` entry path: imports were already
                // flattened into `items` before we got here (see
                // `pipeline::module_loader::strip_flattened_import_nodes`),
                // which tagged each flattened-in function with its true owning
                // module via a synthetic attribute whose name starts with
                // FLATTEN_MODULE_OWNER_ATTR_PREFIX. Read it back here (per-node,
                // collision-proof). Functions genuinely defined in the
                // entry/root script itself carry no such attribute and fall
                // back to a fixed sentinel, which still keeps them in a
                // distinct tie-break bucket from any imported module's
                // same-named functions. See FUNCTION_MODULE_OWNER's doc comment
                // in interpreter_state.rs.
                let owner: Arc<str> = f
                    .attributes
                    .iter()
                    .find_map(|a| {
                        a.name
                            .strip_prefix(FLATTEN_MODULE_OWNER_ATTR_PREFIX)
                            .map(|raw| Arc::from(normalize_path_key(Path::new(raw)).to_string_lossy().as_ref()))
                    })
                    .unwrap_or_else(|| Arc::from("<entry>"));
                FUNCTION_MODULE_OWNER.with(|cell| {
                    cell.borrow_mut().insert(Arc::as_ptr(&func) as usize, Arc::clone(&owner));
                });
                crate::interpreter::note_eval_unit_function(Arc::as_ptr(&func) as usize, &owner);
                crate::interpreter::insert_global_fn(&mut functions, f.name.clone(), Arc::clone(&func));
                FUNCTION_OVERLOADS.with(|cell| {
                    crate::interpreter::record_overload_in_map(&mut cell.borrow_mut(), &f.name, &func);
                });
            }
            Node::Struct(s) => {
                // Pre-register struct constructor and class definition
                env.insert(
                    s.name.clone(),
                    Value::Constructor {
                        class_name: s.name.clone(),
                    },
                );
                // Keep the flattening loader's owner tag via `attributes`: an imported
                // `struct` must not be mistaken for an entry-declared class.
                let struct_class = Arc::new(crate::interpreter::core_types::struct_def_to_class_def(s));
                crate::interpreter::record_flattened_owner_class(&struct_class);
                crate::interpreter::record_entry_owner_class(&struct_class);
                classes.insert(s.name.clone(), Arc::clone(&struct_class));
                register_bare_source_class(&s.name, &struct_class, &mut env, &mut classes);
                CLASS_OVERLOADS.with(|cell| {
                    cell.borrow_mut().entry(crate::interpreter::flatten_owner_source_name(&s.name).to_string()).or_default().push(struct_class);
                });
            }
            Node::Enum(e) => {
                // Pre-register enum (and its positional discriminants)
                simple_runtime::value::register_enum_variants(e.variants.iter().map(|v| v.name.as_str()));
                let arc_e = Arc::new(e.clone());
                crate::interpreter::record_flattened_owner_enum(&arc_e);
                crate::interpreter::record_entry_owner_enum(&arc_e);
                // Census before any static registers (second pass): an enum's
                // statics, and an `impl` of it anywhere in the unit, key by
                // `enum_static_key`.
                crate::interpreter::note_enum_owner(&e.name, &flattened_decl_owner(&e.attributes));
                enums.insert(e.name.clone(), Arc::clone(&arc_e));
                GLOBAL_ENUMS.with(|cell| {
                    crate::interpreter::interpreter_module::module_evaluator::evaluation_helpers::warn_on_ambiguous_bare_enum_name(
                        cell.borrow().get(&e.name),
                        &arc_e,
                    );
                    cell.borrow_mut().insert(e.name.clone(), arc_e.clone());
                });
                env.insert(
                    e.name.clone(),
                    Value::EnumType {
                        enum_name: e.name.clone(),
                    },
                );
            }
            Node::Class(c) => {
                // Pre-register class name AND full ClassDef (needed for default field values)
                env.insert(
                    c.name.clone(),
                    Value::Constructor {
                        class_name: c.name.clone(),
                    },
                );
                let arc_c = Arc::new(c.clone());
                crate::interpreter::record_flattened_owner_class(&arc_c);
                crate::interpreter::record_entry_owner_class(&arc_c);
                classes.insert(c.name.clone(), Arc::clone(&arc_c));
                register_bare_source_class(&c.name, &arc_c, &mut env, &mut classes);
                CLASS_OVERLOADS.with(|cell| {
                    cell.borrow_mut().entry(crate::interpreter::flatten_owner_source_name(&c.name).to_string()).or_default().push(arc_c);
                });
            }
            Node::Bitfield(bitfield) => {
                super::register_bitfield(bitfield);
            }
            Node::Newtype(nt) => {
                crate::interpreter_unit::register_record_unit_class(&nt.name);
                // Lower newtype to a synthetic class with single `value` field.
                // `Width(value: 3)` then routes through normal class instantiation.
                let synth_field = simple_parser::ast::Field {
                    span: nt.span,
                    name: "value".to_string(),
                    ty: nt.inner_type.clone(),
                    default: None,
                    mutability: simple_parser::ast::Mutability::Immutable,
                    visibility: simple_parser::ast::Visibility::Public,
                    bit_width: None,
                };
                env.insert(
                    nt.name.clone(),
                    Value::Constructor {
                        class_name: nt.name.clone(),
                    },
                );
                classes.insert(
                    nt.name.clone(),
                    Arc::new(ClassDef {
                        span: nt.span,
                        name: nt.name.clone(),
                        generic_params: Vec::new(),
                        where_clause: vec![],
                        fields: vec![synth_field],
                        methods: vec![],
                        parent: None,
                        visibility: nt.visibility,
                        effects: Vec::new(),
                        attributes: Vec::new(),
                        doc_comment: nt.doc_comment.clone(),
                        invariant: None,
                        macro_invocations: Vec::new(),
                        mixins: vec![],
                        is_generic_template: false,
                        specialization_of: None,
                        type_bindings: std::collections::HashMap::new(),
                        is_value_type: false,
                    }),
                );
            }
            Node::SecurityPolicy(_)
            | Node::SecurityGate(_)
            | Node::SandboxPolicy(_)
            | Node::CapabilityPolicy(_)
            | Node::UiPolicy(_) => {}
            _ => {}
        }
    }

    // Post-Pass-1 alias registration: pre-record all TypeAlias/ClassAlias/FunctionAlias
    // declarations after all Functions/Structs/Classes/Enums are registered so
    // forward-declared aliases (`fn total = sum; fn sum = add; fn add(...)`,
    // `alias P2 = Point` before `struct Point`) resolve regardless of order, and
    // direct or mutual alias cycles are rejected fail-closed.
    {
        let mut type_alias_links: HashMap<String, String> = HashMap::new();
        let mut fn_alias_links: HashMap<String, String> = HashMap::new();
        for item in items {
            match item {
                Node::TypeAlias(t) => {
                    super::record_declared_type_alias(&t.name, &t.ty);
                    if let Type::Simple(tgt) = &t.ty {
                        type_alias_links.insert(t.name.clone(), tgt.clone());
                    }
                }
                Node::ClassAlias(ca) => {
                    let target_ty = ca
                        .target_type
                        .clone()
                        .unwrap_or_else(|| Type::Simple(ca.target.clone()));
                    super::record_declared_type_alias(&ca.name, &target_ty);
                    if !ca.target.is_empty() {
                        type_alias_links.insert(ca.name.clone(), ca.target.clone());
                    }
                }
                Node::FunctionAlias(fa) => {
                    fn_alias_links.insert(fa.name.clone(), fa.target.clone());
                }
                _ => {}
            }
        }
        for (alias_name, target) in &type_alias_links {
            let mut cur = target.as_str();
            let mut seen = std::collections::HashSet::new();
            seen.insert(alias_name.as_str());
            while let Some(next) = type_alias_links.get(cur) {
                if !seen.insert(cur) {
                    return Err(CompileError::semantic(format!("cyclic type alias `{alias_name}`")));
                }
                cur = next.as_str();
            }
        }
        for (alias_name, target) in &fn_alias_links {
            let mut cur = target.as_str();
            let mut seen = std::collections::HashSet::new();
            seen.insert(alias_name.as_str());
            while let Some(next) = fn_alias_links.get(cur) {
                if !seen.insert(cur) {
                    return Err(CompileError::semantic(format!("cyclic function alias `{alias_name}`")));
                }
                cur = next.as_str();
            }
        }
        // Pre-bind same-module TypeAlias/ClassAlias/FunctionAlias targets so
        // forward references work before Pass 2 runs.
        for item in items {
            match item {
                Node::TypeAlias(t) => {
                    let resolved_ty = super::resolve_declared_type_alias(&t.ty);
                    let target_name = match &resolved_ty {
                        Type::Simple(name) => Some(name.clone()),
                        Type::Generic { name, .. } => Some(name.clone()),
                        _ => None,
                    };
                    if let Some(ref tgt) = target_name {
                        if let Some(class_def) = classes.get(tgt).cloned() {
                            classes.insert(t.name.clone(), class_def);
                            env.insert(t.name.clone(), Value::Constructor { class_name: tgt.clone() });
                        } else if enums.contains_key(tgt) {
                            env.insert(t.name.clone(), Value::EnumType { enum_name: tgt.clone() });
                        }
                    }
                }
                Node::ClassAlias(ca) => {
                    let target_ty = ca
                        .target_type
                        .clone()
                        .unwrap_or_else(|| Type::Simple(ca.target.clone()));
                    let resolved_ty = super::resolve_declared_type_alias(&target_ty);
                    let target_name = match &resolved_ty {
                        Type::Simple(name) => Some(name.clone()),
                        Type::Generic { name, .. } => Some(name.clone()),
                        _ => if !ca.target.is_empty() { Some(ca.target.clone()) } else { None },
                    };
                    if let Some(ref tgt) = target_name {
                        if let Some(class_def) = classes.get(tgt).cloned() {
                            classes.insert(ca.name.clone(), class_def);
                            env.insert(ca.name.clone(), Value::Constructor { class_name: tgt.clone() });
                        } else if enums.contains_key(tgt) {
                            env.insert(ca.name.clone(), Value::EnumType { enum_name: tgt.clone() });
                        }
                    }
                }
                Node::FunctionAlias(fa) => {
                    let mut cur = fa.target.as_str();
                    while let Some(next) = fn_alias_links.get(cur) {
                        cur = next.as_str();
                    }
                    if let Some(target_fn) = functions.get(cur).cloned() {
                        functions.insert(fa.name.clone(), target_fn.clone());
                        env.insert(
                            fa.name.clone(),
                            Value::Function {
                                name: target_fn.name.clone(),
                                def: target_fn,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    } else if matches!(
                        cur,
                        "print" | "eprint" | "len" | "sqrt" | "floor" | "ceil" | "abs" | "exit" | "panic" | "str" | "int" | "float" | "bool" | "assert"
                    ) {
                        super::interpreter_state::record_builtin_function_alias(&fa.name, cur);
                        env.insert(
                            fa.name.clone(),
                            Value::NativeFunction(crate::value::NativeFunction {
                                name: format!("__builtin_alias__:{cur}"),
                                func: std::sync::Arc::new(|_| Ok(Value::Nil)),
                            }),
                        );
                    }
                }
                _ => {}
            }
        }
    }

    // Capture the entry module's `main` as registered by the first pass, BEFORE the
    // second pass merges imported functions into the flat `functions` map. The
    // pipeline flattener strips imported `main` from flattened imports
    // (strip_flattened_import_nodes), but when the import graph is large enough that
    // some modules are loaded lazily during the second pass, their `fn main` is NOT
    // stripped and gets merged into `functions`, clobbering the entry's `main`.
    // Without this capture the program silently runs the wrong `main` (no output,
    // exit code of an unrelated function). See bug doc
    // selfhost_bootstrap_unresolved_symbols_2026-06-24.md.
    let entry_main = functions.get("main").cloned();

    // A direct top-level `main()` statement counts as the program's entry
    // invocation: the default (JIT/native) engine runs `main` exactly once
    // for such scripts (and uses that call's value as the exit code), while
    // this interpreter used to run the top-level call AND the automatic
    // entry call below — every direct-execution probe printed its output
    // twice (the "Also observed" double-print in
    // doc/08_tracking/bug/test_harness_execution_divergence_2026-07-29.md).
    // Holds the value of the last direct top-level `main()` call.
    let mut top_level_main_result: Option<Value> = None;

    // Second pass: apply decorators and register other items.
    //
    // Type declarations written AFTER the first top-level expression are
    // registered before that expression runs: a `describe` block may call a
    // method whose `impl` block (or class) is declared further down, and the
    // first pass above registers constructors but not impl-block methods.
    // Everything up to the first top-level expression keeps source order.
    // A leading module docstring is inert. Treating it as the first call
    // would hoist impls ahead of the imports that provide trait defaults.
    let first_expr = items
        .iter()
        .enumerate()
        .position(|(i, n)| matches!(n, Node::Expression(_)) && !(i == 0 && matches!(n, Node::Expression(Expr::String(_)))))
        .unwrap_or(items.len());
    let is_type_decl = |n: &&Node| {
        matches!(
            n,
            Node::Struct(_) | Node::Enum(_) | Node::Class(_) | Node::Impl(_) | Node::Trait(_) | Node::Mixin(_)
        )
    };
    let mut entry_imported_names: std::collections::HashSet<String> = std::collections::HashSet::new();
    let ordered = items[..first_expr]
        .iter()
        .chain(items[first_expr..].iter().filter(is_type_decl))
        .chain(items[first_expr..].iter().filter(|n| !is_type_decl(n)));
    for item in ordered {
        super::interpreter_state::set_current_node_span(item.span().map(Into::into));
        let is_initializer = match item {
            Node::Let(_) | Node::Static(_) => true,
            Node::Const(c) => !is_flatten_marker_name(&c.name),
            _ => false,
        };
        if let (true, Some(owner)) = (is_initializer, pending_flattened_global_owner.as_deref()) {
            global_views.apply_owner_view(&mut env, owner);
        }
        // The marker sits right before its statement; only type declarations
        // hoisted past the first top-level expression may come between them.
        let statement_owner = if is_top_level_statement(item) {
            pending_statement_owner.take()
        } else {
            if !is_type_decl(&item) {
                pending_statement_owner = None;
            }
            None
        };
        if let Some(owner) = statement_owner.as_deref() {
            global_views.apply_owner_view(&mut env, owner);
            global_views.sync_owner_globals(&mut env, owner);
        }
        if !global_views.foreign_written.is_empty() {
            let entry_code = match item {
                Node::Let(_) | Node::Static(_) | Node::Const(_) => {
                    is_initializer && pending_flattened_global_owner.is_none()
                }
                _ => is_top_level_statement(item) && statement_owner.is_none(),
            };
            if entry_code {
                global_views.apply_entry_view(&mut env);
            }
        }
        let _exec_module_guard = ExecModuleGuard::enter(statement_owner.as_ref());
        match item {
            Node::Function(f) => {
                // Skip inactive @cfg(<arch>) variants (mirrors the first
                // registration pass above).
                if crate::pipeline::cfg_strip::fn_inactive_cfg_arch_for_host(&f.attributes) {
                    continue;
                }
                // If function has decorators, apply them. Directive/metadata
                // decorators are skipped by the shared helper; a genuine
                // user-defined decorator rebinds the name to `dec(original)`.
                // For top-level functions, captured_env is empty (they don't capture anything)
                let plain = Value::Function {
                    name: f.name.clone(),
                    def: Arc::new(f.clone()),
                    captured_env: Arc::new(Env::new()),
                };
                let decorate = |env: &mut Env| {
                    crate::decorator_apply::apply_runtime_decorators(
                        f,
                        plain,
                        true,
                        env,
                        &mut functions,
                        &mut classes,
                        &enums,
                        &impl_methods,
                    )
                };
                // A decorator and its arguments are written in the module of `f`.
                let owner = (!f.decorators.is_empty())
                    .then(|| flattened_decl_owner(&f.attributes))
                    .filter(|owner| &**owner != "<entry>");
                let decorated = match &owner {
                    Some(_) => super::interpreter_call::with_definition_env(
                        owner.as_ref(),
                        &Env::shared_empty(),
                        &mut env,
                        decorate,
                    )?,
                    None => decorate(&mut env)?,
                };
                if let Some(decorated) = decorated {
                    // NOTE: the entry in `functions` is deliberately left in place.
                    // `evaluate_call` checks `functions` (Priority 5) before `env`
                    // (Priority 6), so a MODULE-level decorator is still bypassed by
                    // a call from inside another function -- but removing the entry
                    // here breaks resolution outright ("function `add_one` not
                    // found"), because a callee body does not see this top-level
                    // `env`. Fixing the module-level case needs a real binding for
                    // the wrapper in the function namespace and is tracked
                    // separately; the block-level paths (nested `fn`, which is what
                    // `test/feature/usage/decorators_spec.spl` exercises) are fixed
                    // in `interpreter_call/block_execution.rs` and
                    // `interpreter/node_exec.rs`.
                    env.insert(f.name.clone(), decorated);
                }
            }
            Node::Struct(s) => {
                // Register struct as a constructor-like callable
                // Store in env as Constructor value so it can be called like Point(x, y)
                env.insert(
                    s.name.clone(),
                    Value::Constructor {
                        class_name: s.name.clone(),
                    },
                );
                // Also register as a class so instantiation works
                classes.insert(
                    s.name.clone(),
                    Arc::new(crate::interpreter::core_types::struct_def_to_class_def(s)),
                );
                // Register static methods as mangled free functions (StructName__method)
                for method in &s.methods {
                    let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                    if is_static {
                        let mangled = format!("{}__{}", s.name, method.name);
                        let arc_method = Arc::new(method.clone());
                        crate::interpreter::insert_global_fn(&mut functions, mangled.clone(), Arc::clone(&arc_method));
                        FUNCTION_OVERLOADS.with(|cell| {
                            crate::interpreter::record_overload_in_map(&mut cell.borrow_mut(), &mangled, &arc_method);
                        });
                        env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }
            }
            Node::Enum(e) => {
                simple_runtime::value::register_enum_variants(e.variants.iter().map(|v| v.name.as_str()));
                enums.insert(e.name.clone(), Arc::new(e.clone()));
                // Also register in env so EnumName.VariantName syntax works
                env.insert(
                    e.name.clone(),
                    Value::EnumType {
                        enum_name: e.name.clone(),
                    },
                );
                // Register static methods as mangled free functions (EnumName__method),
                // overload-tracked like a class's, so `Opt__make(..)` is scored.
                // Keyed by owner (`enum_static_key`): same-named enums of two
                // flattened modules must not pool their statics.
                let static_key = crate::interpreter::enum_static_key(&e.name, &flattened_decl_owner(&e.attributes));
                for method in &e.methods {
                    let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                    if is_static {
                        let mangled = flattened_static_name(&static_key, &e.name, &method.name);
                        let arc_method = Arc::new(method.clone());
                        crate::interpreter::insert_global_fn(&mut functions, mangled.clone(), Arc::clone(&arc_method));
                        FUNCTION_OVERLOADS.with(|cell| {
                            crate::interpreter::record_overload_in_map(&mut cell.borrow_mut(), &mangled, &arc_method);
                        });
                        env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }
            }
            Node::Class(c) => {
                // Enter class scope for field introduction tracking
                enter_class_scope(c.name.clone());

                // Process macro invocations in class body to get introduced fields
                let mut additional_fields = Vec::new();
                for macro_invoc in &c.macro_invocations {
                    // Evaluate the macro invocation
                    let _result = evaluate_macro_invocation(
                        &macro_invoc.name,
                        &macro_invoc.args,
                        &mut env,
                        &mut functions,
                        &mut classes,
                        &enums,
                        &impl_methods,
                    )?;

                    // Check for introduced fields from macro contract
                    if let Some(contract_result) = take_macro_introduced_symbols() {
                        additional_fields.extend(contract_result.introduced_fields);
                    }
                }

                // Exit class scope
                exit_class_scope();

                // Inject mixin fields and methods into class (with transitive resolution)
                let mut mixin_fields = Vec::new();
                let mut mixin_methods = Vec::new();
                if !c.mixins.is_empty() {
                    let existing_method_names: std::collections::HashSet<_> =
                        c.methods.iter().map(|m| m.name.clone()).collect();
                    let mut seen_field_names: std::collections::HashSet<String> =
                        c.fields.iter().map(|f| f.name.clone()).collect();
                    let mut seen_method_names = existing_method_names;
                    MIXINS.with(|cell| {
                        let mixins_registry = cell.borrow();
                        // Transitive resolution: BFS through mixin dependencies
                        let mut seen_mixins = std::collections::HashSet::new();
                        let mut queue: std::collections::VecDeque<String> =
                            c.mixins.iter().map(|m| m.name.clone()).collect();
                        while let Some(mixin_name) = queue.pop_front() {
                            if !seen_mixins.insert(mixin_name.clone()) {
                                continue; // Diamond dedup
                            }
                            if let Some(mixin_def) = mixins_registry.get(&mixin_name) {
                                // Queue transitive dependencies
                                for req in &mixin_def.required_mixins {
                                    queue.push_back(req.clone());
                                }
                                // Collect fields (dedup by name)
                                for field in &mixin_def.fields {
                                    if seen_field_names.insert(field.name.clone()) {
                                        mixin_fields.push(field.clone());
                                    }
                                }
                                // Collect methods (skip if already defined)
                                for method in &mixin_def.methods {
                                    if seen_method_names.insert(method.name.clone()) {
                                        mixin_methods.push(method.clone());
                                    }
                                }
                            }
                        }
                    });
                }

                // Create class with additional fields/methods from macros and mixins
                let has_additions =
                    !additional_fields.is_empty() || !mixin_fields.is_empty() || !mixin_methods.is_empty();
                let final_class = if !has_additions {
                    c.clone()
                } else {
                    let mut updated = c.clone();
                    // Prepend mixin fields before class fields
                    let mut all_extra_fields = mixin_fields;
                    all_extra_fields.extend(additional_fields);
                    updated.fields.splice(0..0, all_extra_fields);
                    updated.methods.extend(mixin_methods);
                    updated
                };

                let final_arc = Arc::new(final_class.clone());
                crate::interpreter::record_flattened_owner_class(&final_arc);
                classes.insert(final_class.name.clone(), final_arc);
                // Store in env as Constructor value so it can be called like MyClass()
                env.insert(
                    final_class.name.clone(),
                    Value::Constructor {
                        class_name: final_class.name.clone(),
                    },
                );
                // Register static methods as mangled free functions (ClassName__method)
                for method in &final_class.methods {
                    let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                    if is_static {
                        let mangled = format!("{}__{}", final_class.name, method.name);
                        let arc_method = Arc::new(method.clone());
                        crate::interpreter::insert_global_fn(&mut functions, mangled.clone(), Arc::clone(&arc_method));
                        FUNCTION_OVERLOADS.with(|cell| {
                            crate::interpreter::record_overload_in_map(&mut cell.borrow_mut(), &mangled, &arc_method);
                        });
                        env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }
            }
            Node::Impl(impl_block) => {
                // Check if this is a blanket impl: has #[default] attribute AND generic params
                // Blanket impls apply to any type that doesn't have a concrete impl
                let is_default_impl = impl_block.attributes.iter().any(|attr| attr.name == "default");
                let has_generic_params = !impl_block.generic_params.is_empty();
                let is_blanket_impl = is_default_impl && has_generic_params;

                if is_blanket_impl {
                    // Register as blanket impl - keyed by trait name
                    if let Some(ref trait_name) = impl_block.trait_name {
                        BLANKET_IMPL_METHODS.with(|cell| {
                            let mut blanket_impls = cell.borrow_mut();
                            let methods = blanket_impls.entry(trait_name.clone()).or_insert_with(Vec::new);
                            methods.extend(impl_block.methods.iter().map(|m| Arc::new(m.clone())));
                        });
                    }
                } else {
                    // Regular impl - register as before
                    register_trait_impl(&mut trait_impl_registry, impl_block)?;
                    let type_name = get_type_name(&impl_block.target_type);
                    // Owner-tag every method pulled from this impl block, mirroring
                    // interpreter_module/module_evaluator/evaluation_helpers.rs's
                    // `tagged_method` fix (see
                    // doc/08_tracking/bug/coverage_entry_placeholder_two_root_causes_2026-08-08.md).
                    // This is the script-eval path (`bin/simple run`/`-c`), which has
                    // no `module_ident`, so it uses the same `"<entry>"` sentinel that
                    // Node::Function registration below already tags entry-script
                    // functions with -- without this, impl-block methods registered
                    // here got NO owner tag at all (not even the `<entry>` fallback),
                    // so a call from another module's frame left `CURRENT_EXEC_MODULE`
                    // holding the CALLER's owner and mis-attributed coverage rows to
                    // the wrong file instead of merely falling back to `<entry>`.
                    let tagged_method = |m: &FunctionDef| -> FunctionDef {
                        let mut method = method_with_impl_driver_attrs(m, &impl_block.attributes);
                        tag_function_module_owner(&mut method, "<entry>");
                        method
                    };
                    let methods = impl_methods.entry(type_name.clone()).or_default();
                    for method in &impl_block.methods {
                        methods.push(Arc::new(tagged_method(method)));
                    }

                    // Populate GLOBAL_IMPL_METHODS for cross-module fallback
                    GLOBAL_IMPL_METHODS.with(|cell| {
                        let mut global_impls = cell.borrow_mut();
                        let global_methods = global_impls.entry(type_name.clone()).or_default();
                        global_methods.extend(impl_block.methods.iter().map(|m| Arc::new(tagged_method(m))));
                    });

                    // Also add impl methods to class/struct definition for Constructor method dispatch
                    if let Some(class_def) = classes.get_mut(&type_name) {
                        Arc::make_mut(class_def)
                            .methods
                            .extend(impl_block.methods.iter().map(tagged_method));
                    }

                    // Register static methods from impl blocks as mangled free functions.
                    // An `impl` of an enum its own module declares keys them like
                    // the enum's own statics, wherever the `impl` sits.
                    let impl_owner = flattened_decl_owner(&impl_block.attributes);
                    let static_key = if crate::interpreter::enum_declared_by(&type_name, &impl_owner) {
                        crate::interpreter::enum_static_key(&type_name, &impl_owner)
                    } else {
                        type_name.clone()
                    };
                    for method in &impl_block.methods {
                        let method = tagged_method(method);
                        let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                        if is_static {
                            let mangled = flattened_static_name(&static_key, &type_name, &method.name);
                            let arc_method = Arc::new(method);
                            FUNCTION_MODULE_OWNER.with(|cell| {
                                cell.borrow_mut()
                                    .insert(Arc::as_ptr(&arc_method) as usize, Arc::from("<entry>"));
                            });
                            crate::interpreter::insert_global_fn(&mut functions, mangled.clone(), Arc::clone(&arc_method));
                            FUNCTION_OVERLOADS.with(|cell| {
                                crate::interpreter::record_overload_in_map(&mut cell.borrow_mut(), &mangled, &arc_method);
                            });
                            env.insert(
                                mangled.clone(),
                                Value::Function {
                                    name: mangled,
                                    def: arc_method,
                                    captured_env: Arc::new(Env::new()),
                                },
                            );
                        }
                    }

                    // If this is a trait implementation, verify and register it
                    if let Some(ref trait_name) = impl_block.trait_name {
                        // Resolve the visible alias through its declaring module.
                        // A second module may export a different trait of the same name.
                        let imported = imported_traits.get(trait_name).and_then(|key| {
                            super::TRAITS.with(|cell| cell.borrow().get(key).cloned())
                        });
                        if let Some(trait_candidates) = traits
                            .get(trait_name)
                            .map(Vec::as_slice)
                            .or_else(|| imported.as_ref().map(std::slice::from_ref))
                        {
                            // Check all abstract trait methods are implemented
                            let impl_method_names: std::collections::HashSet<_> =
                                impl_block.methods.iter().map(|m| m.name.clone()).collect();
                            let impl_methods_by_name: HashMap<&str, &FunctionDef> =
                                impl_block.methods.iter().map(|m| (m.name.as_str(), m)).collect();

                            // Accumulate EVERY conformance problem before reporting.  This used to
                            // `return Err` on the first missing name, which reported a multi-method
                            // drift one method per rebuild and made a three-method drift look like a
                            // one-method problem.
                            //
                            // Same-named traits from different flattened modules are all
                            // registered; an impl is conformant when it satisfies ANY
                            // candidate. If none matches, report the problems against the
                            // closest candidate (fewest problems) so the diagnostic names
                            // the trait the impl most plausibly targets.
                            let mut best_problems: Option<Vec<String>> = None;
                            let mut matched_trait: Option<&simple_parser::ast::TraitDef> = None;
                            for trait_def in trait_candidates {
                                let mut problems: Vec<String> = Vec::new();
                                for trait_method in &trait_def.methods {
                                    match impl_methods_by_name.get(trait_method.name.as_str()) {
                                        None => {
                                            // Only require implementation of abstract methods; a default
                                            // method the impl does not override is not a problem.
                                            if trait_method.is_abstract {
                                                problems.push(format!(
                                                    "type `{}` does not implement required method `{}` from trait `{}`",
                                                    type_name, trait_method.name, trait_name
                                                ));
                                            }
                                        }
                                        Some(impl_method) => {
                                            // Arity conformance, receiver-normalised on both sides.
                                            let declared = trait_conformance_arity(trait_method);
                                            let implemented = trait_conformance_arity(impl_method);
                                            if declared != implemented {
                                                problems.push(format!(
                                                    "type `{}` implements method `{}` from trait `{}` with {} parameter(s), but the trait declares {}",
                                                    type_name, trait_method.name, trait_name, implemented, declared
                                                ));
                                            }
                                        }
                                    }
                                }
                                if problems.is_empty() {
                                    matched_trait = Some(trait_def);
                                    break;
                                }
                                let is_better = match &best_problems {
                                    Some(current) => problems.len() < current.len(),
                                    None => true,
                                };
                                if is_better {
                                    best_problems = Some(problems);
                                }
                            }
                            let trait_def = match matched_trait {
                                Some(def) => def,
                                None => {
                                    return Err(CompileError::Semantic(best_problems.unwrap_or_default().join("; ")));
                                }
                            };

                            // Build combined methods: impl methods + default trait methods
                            let mut combined_methods: Vec<Arc<FunctionDef>> =
                                impl_block.methods.iter().map(|m| Arc::new(m.clone())).collect();
                            for trait_method in &trait_def.methods {
                                // Add default implementations that weren't overridden
                                if !trait_method.is_abstract && !impl_method_names.contains(&trait_method.name) {
                                    let arc_tm = Arc::new(trait_method.clone());
                                    combined_methods.push(Arc::clone(&arc_tm));
                                    // Also add to impl_methods so method dispatch can find it
                                    methods.push(arc_tm);
                                }
                            }

                            // Store the trait implementation with combined methods
                            trait_impls.insert((trait_name.clone(), type_name.clone()), combined_methods.clone());

                            // Also store in thread-local registry for method dispatch
                            TRAIT_IMPLS.with(|cell| {
                                cell.borrow_mut()
                                    .insert((trait_name.clone(), type_name.clone()), combined_methods);
                            });
                        }
                        // Note: If trait not found, it might be defined in another module
                        // For now, we silently allow this for forward compatibility
                    }
                }
            }
            Node::Extern(ext) => {
                extern_functions.insert(ext.name.clone(), ext.clone());
                crate::interpreter::register_extern_decl(ext, None);
            }
            Node::ExternClass(ec) => {
                // Register extern class as a type for SFFI object creation
                // In the interpreter, extern classes are handled via runtime SFFI calls
                env.insert(ec.name.clone(), Value::Nil);
            }
            Node::Macro(m) => {
                macros.insert(m.name.clone(), m.clone());
                USER_MACROS.with(|cell| cell.borrow_mut().insert(m.name.clone(), m.clone()));

                // Track macro definition order for one-pass LL(1) validation (#1304)
                MACRO_DEFINITION_ORDER.with(|cell| cell.borrow_mut().push(m.name.clone()));

                // Process macro contracts at definition time for parameterless macros (#1303)
                // For macros without const parameters, we can process the contract once
                // and cache it, avoiding redundant processing on each invocation.
                // Macros with const params still require invocation-time processing.
                if let Err(e) = preprocess_macro_contract_at_definition(m, &mut env, &functions, &classes) {
                    // Log the error but don't fail - contract will be processed at invocation time
                    // This can happen if the contract references types not yet defined
                    eprintln!("Warning: Could not pre-process contract for macro '{}': {}", m.name, e);
                }
            }
            Node::Trait(t) => {
                // Register trait definition for use in impl checking.
                // Same-named traits from different modules all survive here;
                // the impl check picks the candidate that fully conforms.
                traits.entry(t.name.clone()).or_default().push(t.clone());
                env.insert(t.name.clone(), Value::Nil);
            }
            Node::Mixin(mixin_def) => {
                // Register mixin definition in thread-local registry
                MIXINS.with(|cell| {
                    cell.borrow_mut().insert(mixin_def.name.clone(), mixin_def.clone());
                });
            }
            Node::Actor(a) => {
                // Register actor as a class-like type for instantiation
                // Actors have fields (state) and methods like classes
                classes.insert(
                    a.name.clone(),
                    Arc::new(ClassDef {
                        span: a.span,
                        name: a.name.clone(),
                        generic_params: Vec::new(),
                        where_clause: vec![],
                        fields: a.fields.clone(),
                        methods: a.methods.clone(),
                        parent: None,
                        visibility: a.visibility,
                        effects: Vec::new(),
                        attributes: vec![],
                        doc_comment: None,
                        invariant: None,
                        macro_invocations: Vec::new(),
                        mixins: vec![],
                        is_generic_template: false,
                        specialization_of: None,
                        type_bindings: std::collections::HashMap::new(),
                        is_value_type: false,
                    }),
                );
                env.insert(
                    a.name.clone(),
                    Value::Object {
                        class: a.name.clone(),
                        fields: Arc::new(HashMap::new()),
                    },
                );
            }
            Node::TypeAlias(t) => {
                super::record_declared_type_alias(&t.name, &t.ty);
                let resolved_ty = super::resolve_declared_type_alias(&t.ty);
                // Resolve type alias: if target is a known class, register alias as constructor
                let target_name = match &resolved_ty {
                    Type::Simple(name) => Some(name.clone()),
                    Type::Generic { name, .. } => Some(name.clone()),
                    _ => None,
                };
                let mut resolved = false;
                if let Some(ref tgt) = target_name {
                    if let Some(class_def) = classes.get(tgt).cloned() {
                        classes.insert(t.name.clone(), class_def);
                        env.insert(
                            t.name.clone(),
                            Value::Constructor {
                                class_name: tgt.clone(),
                            },
                        );
                        resolved = true;
                    } else if enums.contains_key(tgt) {
                        env.insert(
                            t.name.clone(),
                            Value::EnumType {
                                enum_name: tgt.clone(),
                            },
                        );
                        resolved = true;
                    }
                }
                if !resolved {
                    env.insert(t.name.clone(), Value::Nil);
                }
            }
            Node::ClassAlias(ca) => {
                let target_ty = ca
                    .target_type
                    .clone()
                    .unwrap_or_else(|| Type::Simple(ca.target.clone()));
                super::record_declared_type_alias(&ca.name, &target_ty);
                let resolved_ty = super::resolve_declared_type_alias(&target_ty);
                let target_name = match &resolved_ty {
                    Type::Simple(name) => Some(name.clone()),
                    Type::Generic { name, .. } => Some(name.clone()),
                    _ => if !ca.target.is_empty() { Some(ca.target.clone()) } else { None },
                };
                let mut resolved = false;
                if let Some(ref tgt) = target_name {
                    if let Some(class_def) = classes.get(tgt).cloned() {
                        classes.insert(ca.name.clone(), class_def);
                        env.insert(
                            ca.name.clone(),
                            Value::Constructor {
                                class_name: tgt.clone(),
                            },
                        );
                        resolved = true;
                    } else if enums.contains_key(tgt) {
                        env.insert(
                            ca.name.clone(),
                            Value::EnumType {
                                enum_name: tgt.clone(),
                            },
                        );
                        resolved = true;
                    }
                }
                if !resolved {
                    env.insert(ca.name.clone(), Value::Nil);
                }
            }
            Node::FunctionAlias(fa) => {
                if fa.name == fa.target {
                    return Err(CompileError::semantic(format!("cyclic function alias `{}`", fa.name)));
                }
                // Already pre-bound in Post-Pass-1 if target was a local fn or builtin;
                // resolve again here to cover imported targets loaded during Pass 2.
                if functions.contains_key(&fa.name) || super::interpreter_state::resolve_builtin_function_alias(&fa.name).is_some() {
                    // Already resolved in Post-Pass-1
                } else if let Some(target_fn) = functions.get(&fa.target).cloned() {
                    functions.insert(fa.name.clone(), target_fn.clone());
                    let val = env.get(&fa.target).cloned().unwrap_or(Value::Function {
                        name: target_fn.name.clone(),
                        def: target_fn,
                        captured_env: Arc::new(Env::new()),
                    });
                    env.insert(fa.name.clone(), val);
                } else if let Some(existing_val) = env.get(&fa.target).cloned() {
                    env.insert(fa.name.clone(), existing_val);
                } else if matches!(
                    fa.target.as_str(),
                    "print" | "eprint" | "len" | "sqrt" | "floor" | "ceil" | "abs" | "exit" | "panic" | "str" | "int" | "float" | "bool" | "assert"
                ) || super::interpreter_state::resolve_builtin_function_alias(&fa.target).is_some() {
                    let resolved_builtin = super::interpreter_state::resolve_builtin_function_alias(&fa.target)
                        .unwrap_or_else(|| fa.target.clone());
                    super::interpreter_state::record_builtin_function_alias(&fa.name, &resolved_builtin);
                    env.insert(fa.name.clone(), Value::NativeFunction(crate::value::NativeFunction {
                        name: format!("__builtin_alias__:{resolved_builtin}"),
                        func: std::sync::Arc::new(|_| Ok(Value::Nil)),
                    }));
                } else {
                    return Err(CompileError::semantic(format!(
                        "unresolved function alias target `{}` for `{}`",
                        fa.target, fa.name
                    )));
                }
            }
            Node::Unit(u) => {
                // Unit types define a newtype wrapper with a literal suffix
                // Register the unit type name and its suffix for later use
                if !u.suffix.is_empty() {
                    units.insert(u.suffix.clone(), u.clone());
                    UNIT_SUFFIX_TO_FAMILY.with(|cell| {
                        cell.borrow_mut().insert(u.suffix.clone(), u.name.clone());
                    });
                    USER_UNIT_SUFFIX_TO_FAMILY.with(|cell| {
                        cell.borrow_mut().insert(u.suffix.clone(), u.name.clone());
                    });
                }
                if let Some(class) = crate::interpreter_unit::unit_constructor_class(u) {
                    env.insert(
                        u.name.clone(),
                        Value::Constructor {
                            class_name: u.name.clone(),
                        },
                    );
                    crate::interpreter_unit::register_record_unit_class(&u.name);
                    classes.insert(u.name.clone(), Arc::new(class));
                } else {
                    env.insert(u.name.clone(), Value::Nil);
                }
            }
            Node::UnitFamily(uf) => {
                // Unit family defines multiple related units with conversion factors
                // Register each variant as a standalone unit
                let mut conversions = HashMap::new();
                for variant in &uf.variants {
                    // Create a synthetic UnitDef for each variant
                    // Unit families have a single base type
                    let unit_def = UnitDef {
                        span: uf.span,
                        name: format!("{}_{}", uf.name, variant.suffix),
                        base_types: vec![uf.base_type.clone()],
                        suffix: variant.suffix.clone(),
                        visibility: uf.visibility,
                    };
                    units.insert(variant.suffix.clone(), unit_def);
                    // Store conversion factor for to_X() methods
                    conversions.insert(variant.suffix.clone(), variant.factor);
                    // Register suffix -> family mapping in thread-local for expression evaluation
                    UNIT_SUFFIX_TO_FAMILY.with(|cell| {
                        cell.borrow_mut().insert(variant.suffix.clone(), uf.name.clone());
                    });
                    USER_UNIT_SUFFIX_TO_FAMILY.with(|cell| {
                        cell.borrow_mut().insert(variant.suffix.clone(), uf.name.clone());
                    });
                }
                // Store the family with all conversion factors
                unit_families.insert(
                    uf.name.clone(),
                    UnitFamilyInfo {
                        base_type: uf.base_type.clone(),
                        conversions: conversions.clone(),
                    },
                );
                // Register family conversions in thread-local for method dispatch
                UNIT_FAMILY_CONVERSIONS.with(|cell| {
                    cell.borrow_mut().insert(uf.name.clone(), conversions);
                });
                // Store arithmetic rules if present
                if let Some(arith) = &uf.arithmetic {
                    let rules = UnitArithmeticRules {
                        binary_rules: arith
                            .binary_rules
                            .iter()
                            .map(|r| {
                                (
                                    r.op,
                                    type_to_family_name(&r.operand_type),
                                    type_to_family_name(&r.result_type),
                                )
                            })
                            .collect(),
                        unary_rules: arith
                            .unary_rules
                            .iter()
                            .map(|r| (r.op, type_to_family_name(&r.result_type)))
                            .collect(),
                    };
                    UNIT_FAMILY_ARITHMETIC.with(|cell| {
                        cell.borrow_mut().insert(uf.name.clone(), rules);
                    });
                }
                // Store the family name for reference
                env.insert(uf.name.clone(), Value::Nil);
                // Register this as a base dimension (self-referential)
                // e.g., "length" has dimension {length: 1}
                BASE_UNIT_DIMENSIONS.with(|cell| {
                    cell.borrow_mut().insert(uf.name.clone(), Dimension::base(&uf.name));
                });
                // Register the base unit (factor = 1.0) for SI prefix support
                // e.g., for length: "m" -> "length", so "km" can be parsed as "k" + "m"
                for variant in &uf.variants {
                    if (variant.factor - 1.0).abs() < f64::EPSILON {
                        SI_BASE_UNITS.with(|cell| {
                            cell.borrow_mut().insert(variant.suffix.clone(), uf.name.clone());
                        });
                        USER_SI_BASE_UNITS.with(|cell| {
                            cell.borrow_mut().insert(variant.suffix.clone(), uf.name.clone());
                        });
                        break; // Only one base unit per family
                    }
                }
            }
            Node::CompoundUnit(cu) => {
                // Compound unit defines a derived unit (e.g., velocity = length / time)
                // Register the compound unit name in the environment
                env.insert(cu.name.clone(), Value::Nil);
                // Store arithmetic rules if present
                if let Some(arith) = &cu.arithmetic {
                    let rules = UnitArithmeticRules {
                        binary_rules: arith
                            .binary_rules
                            .iter()
                            .map(|r| {
                                (
                                    r.op,
                                    type_to_family_name(&r.operand_type),
                                    type_to_family_name(&r.result_type),
                                )
                            })
                            .collect(),
                        unary_rules: arith
                            .unary_rules
                            .iter()
                            .map(|r| (r.op, type_to_family_name(&r.result_type)))
                            .collect(),
                    };
                    UNIT_FAMILY_ARITHMETIC.with(|cell| {
                        cell.borrow_mut().insert(cu.name.clone(), rules);
                    });
                }
                // Convert the UnitExpr to a Dimension and store it
                let dimension = Dimension::from_unit_expr(&cu.expr);
                COMPOUND_UNIT_DIMENSIONS.with(|cell| {
                    cell.borrow_mut().insert(cu.name.clone(), dimension);
                });
            }
            Node::Const(marker) if marker.name.starts_with(FLATTEN_GLOBAL_OWNER_MARKER_PREFIX) => {
                let raw_owner = marker
                    .name
                    .strip_prefix(FLATTEN_GLOBAL_OWNER_MARKER_PREFIX)
                    .unwrap_or_default();
                let owner: Arc<str> = Arc::from(
                    normalize_path_key(Path::new(raw_owner)).to_string_lossy().as_ref(),
                );
                FLATTENED_OWNERS.with(|cell| cell.borrow_mut().insert(Arc::clone(&owner)));
                pending_flattened_global_owner = Some(owner);
            }
            Node::Const(marker) if marker.name.starts_with(FLATTEN_IMPORT_BINDING_MARKER_PREFIX) => {
                record_flattened_import_binding(&marker.name, marker.visibility.is_public());
                if let Some(("<entry>", local, _, _)) = crate::interpreter::decode_import_binding_marker(&marker.name) {
                    if local != "*" {
                        global_views.apply_entry_binding(&mut env, local);
                    }
                }
            }
            Node::Const(marker) if marker.name.starts_with(FLATTEN_STATEMENT_OWNER_MARKER_PREFIX) => {
                let raw_owner = marker
                    .name
                    .strip_prefix(FLATTEN_STATEMENT_OWNER_MARKER_PREFIX)
                    .unwrap_or_default();
                let owner: Arc<str> = Arc::from(
                    normalize_path_key(Path::new(raw_owner)).to_string_lossy().as_ref(),
                );
                FLATTENED_OWNERS.with(|cell| cell.borrow_mut().insert(Arc::clone(&owner)));
                pending_statement_owner = Some(owner);
            }
            // HIR-lowering metadata only; the interpreter resolves namespaces itself.
            Node::Const(marker) if marker.name.starts_with(FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX) => {}
            Node::Let(let_stmt) => {
                use super::Control;
                // A flattened global initializer is lexically in its owner module.
                let _origin = flattened_initializer_origin(pending_flattened_global_owner.as_ref());
                if let Control::Return(val) =
                    exec_node(item, &mut env, &mut functions, &mut classes, &enums, &impl_methods)?
                {
                    return val.as_int().map(|v| v as i32);
                }
                // Sync module-level variables to MODULE_GLOBALS for function/method access
                // Both mutable (var) and immutable (val) need to be accessible
                {
                    if let Some(name) = get_pattern_name(&let_stmt.pattern) {
                        let declared = match (&let_stmt.ty, &let_stmt.pattern) {
                            (Some(ty), _) => Some(ty),
                            (None, simple_parser::ast::Pattern::Typed { ty, .. }) => Some(ty),
                            _ => None,
                        };
                        super::record_global_declared_slot_type(
                            pending_flattened_global_owner.as_deref(),
                            &name,
                            declared,
                        );
                        if let Some(value) = env.get(&name) {
                            if pending_flattened_global_owner.is_some() {
                                global_views.foreign_written.push(name.clone());
                            }
                            if !let_stmt.mutability.is_mutable() {
                                record_immutable_module_global(pending_flattened_global_owner.as_ref(), &name);
                            }
                            record_flattened_global(pending_flattened_global_owner.as_ref(), name, value.clone());
                        }
                    }
                }
                pending_flattened_global_owner = None;
            }
            Node::Const(const_stmt) => {
                use super::Control;
                let _origin = flattened_initializer_origin(pending_flattened_global_owner.as_ref());
                if let Control::Return(val) =
                    exec_node(item, &mut env, &mut functions, &mut classes, &enums, &impl_methods)?
                {
                    return val.as_int().map(|v| v as i32);
                }
                if let Some(value) = env.get(&const_stmt.name) {
                    if pending_flattened_global_owner.is_some() {
                        global_views.foreign_written.push(const_stmt.name.clone());
                    }
                    record_immutable_module_global(pending_flattened_global_owner.as_ref(), &const_stmt.name);
                    record_flattened_global(
                        pending_flattened_global_owner.as_ref(),
                        const_stmt.name.clone(),
                        value.clone(),
                    );
                }
                pending_flattened_global_owner = None;
            }
            Node::Static(static_stmt) => {
                use super::Control;
                let _origin = flattened_initializer_origin(pending_flattened_global_owner.as_ref());
                if let Control::Return(val) =
                    exec_node(item, &mut env, &mut functions, &mut classes, &enums, &impl_methods)?
                {
                    return val.as_int().map(|v| v as i32);
                }
                if let Some(value) = env.get(&static_stmt.name) {
                    super::record_global_declared_slot_type(
                        pending_flattened_global_owner.as_deref(),
                        &static_stmt.name,
                        static_stmt.ty.as_ref(),
                    );
                    if pending_flattened_global_owner.is_some() {
                        global_views.foreign_written.push(static_stmt.name.clone());
                    }
                    if !static_stmt.mutability.is_mutable() {
                        record_immutable_module_global(pending_flattened_global_owner.as_ref(), &static_stmt.name);
                    }
                    record_flattened_global(
                        pending_flattened_global_owner.as_ref(),
                        static_stmt.name.clone(),
                        value.clone(),
                    );
                }
                pending_flattened_global_owner = None;
            }
            Node::Assignment(assign)
                if statement_owner.is_none()
                    && matches!(assign.op, simple_parser::ast::AssignOp::Assign)
                    && matches!(
                        &assign.target,
                        Expr::Identifier(name)
                            if !name.ends_with('_')
                                && !crate::pipeline::module_loader::is_all_caps_ident(name)
                                && !entry_imported_names.contains(name)
                                && !entry_glob_exports_name(name)
                                && crate::interpreter::owned_global("<entry>", name).is_none()
                                && !crate::interpreter::owner_bindings("<entry>")
                                    .is_some_and(|b| b.get(name).is_some())
                    ) =>
            {
                use super::Control;
                let Expr::Identifier(name) = &assign.target else { unreachable!() };
                // Isolate an entry file's first unbound lowercase non-`_` bare
                // assignment from any foreign module's CONST_NAMES/MODULE_GLOBALS
                // while preserving IMMUTABLE_VARS tracking in node_exec.rs.
                let saved_const = CONST_NAMES.with(|cell| cell.borrow_mut().remove(name));
                let saved_immut = IMMUTABLE_VARS.with(|cell| cell.borrow_mut().remove(name));
                let saved_global = MODULE_GLOBALS.with(|cell| cell.borrow_mut().remove(name));
                let saved_env = env.remove(name);
                match exec_node(item, &mut env, &mut functions, &mut classes, &enums, &impl_methods) {
                    Ok(Control::Return(val)) => return val.as_int().map(|v| v as i32),
                    Ok(_) => {
                        if let Some(value) = env.get(name).cloned() {
                            if saved_global.is_some() {
                                global_views.entry_rebound.insert(name.clone());
                            }
                            record_flattened_global(None, name.clone(), value);
                        }
                    }
                    Err(err) => {
                        if saved_const {
                            CONST_NAMES.with(|cell| cell.borrow_mut().insert(name.clone()));
                        }
                        if saved_immut {
                            IMMUTABLE_VARS.with(|cell| cell.borrow_mut().insert(name.clone()));
                        }
                        if let Some(g) = saved_global {
                            MODULE_GLOBALS.with(|cell| cell.borrow_mut().insert(name.clone(), g));
                        }
                        if let Some(v) = saved_env {
                            env.insert(name.clone(), v);
                        }
                        return Err(err);
                    }
                }
            }
            Node::Assignment(_)
            | Node::If(_)
            | Node::For(_)
            | Node::While(_)
            | Node::Loop(_)
            | Node::Match(_)
            | Node::Context(_)
            | Node::With(_) => {
                use super::Control;
                if let Control::Return(val) =
                    exec_node(item, &mut env, &mut functions, &mut classes, &enums, &impl_methods)?
                {
                    return val.as_int().map(|v| v as i32);
                }
            }
            Node::Return(ret) => {
                if let Some(expr) = &ret.value {
                    let val = evaluate_expr(expr, &mut env, &mut functions, &mut classes, &enums, &impl_methods)?;
                    return val.as_int().map(|v| v as i32);
                }
                return Ok(0);
            }
            Node::Expression(expr) => {
                // See `top_level_main_result` above: a direct `main()`
                // statement is the entry invocation; remember its value so
                // the automatic entry call is suppressed and the exit code
                // still comes from `main` (matching the default engine's
                // run-once behavior).
                let is_top_level_main_call = matches!(
                    expr,
                    Expr::Call { callee, .. }
                        if matches!(callee.as_ref(), Expr::Identifier(name) if name == "main")
                );
                if let Expr::FunctionalUpdate { target, method, args } = expr {
                    if let Some((name, new_value)) = handle_functional_update(
                        target,
                        method,
                        args,
                        &mut env,
                        &mut functions,
                        &mut classes,
                        &enums,
                        &impl_methods,
                    )? {
                        super::sync_module_global_write(&mut env, &name, &new_value);
                        env.insert(name, new_value);
                        continue;
                    }
                }
                // Handle method calls on objects - need to persist mutations to self
                let (expr_value, update) = handle_method_call_with_self_update(
                    expr,
                    &mut env,
                    &mut functions,
                    &mut classes,
                    &enums,
                    &impl_methods,
                )?;
                if is_top_level_main_call {
                    top_level_main_result = Some(expr_value);
                }
                if let Some((name, new_self)) = update {
                    env.insert(name, new_self);
                }

                // Register macro-introduced symbols (#1303)
                // After macro invocation, check if any symbols were introduced
                if let Some(mut contract_result) = take_macro_introduced_symbols() {
                    // Register introduced functions
                    for (name, func_def) in contract_result.introduced_functions {
                        crate::interpreter::insert_global_fn(&mut functions, name.clone(), func_def);
                        // Also add to env as a callable
                        env.insert(
                            name.clone(),
                            Value::Function {
                                name: name.clone(),
                                def: Arc::clone(functions.get(&name).unwrap()),
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }

                    // Register introduced classes
                    for (name, class_def) in contract_result.introduced_classes {
                        classes.insert(name.clone(), class_def);
                        // Add to env as a constructor
                        env.insert(name.clone(), Value::Constructor { class_name: name });
                    }

                    // Register introduced types (stored as Nil for now)
                    for (name, _ty) in contract_result.introduced_types {
                        env.insert(name, Value::Nil);
                    }

                    // Register introduced variables
                    for (name, _ty, _is_const) in contract_result.introduced_vars {
                        let value = contract_result
                            .introduced_var_values
                            .remove(&name)
                            .unwrap_or(Value::Nil);
                        env.insert(name, value);
                    }
                }
            }
            Node::Break(_) => {
                let ctx = ErrorContext::new()
                    .with_code(codes::BREAK_OUTSIDE_LOOP)
                    .with_help("break statement can only be used inside a loop");
                return Err(CompileError::semantic_with_context(
                    "break outside of loop".to_string(),
                    ctx,
                ));
            }
            Node::Continue(_) => {
                let ctx = ErrorContext::new()
                    .with_code(codes::CONTINUE_OUTSIDE_LOOP)
                    .with_help("continue statement can only be used inside a loop");
                return Err(CompileError::semantic_with_context(
                    "continue outside of loop".to_string(),
                    ctx,
                ));
            }
            Node::Assert(assert_stmt) => {
                // Evaluate the condition
                let condition_value = evaluate_expr(
                    &assert_stmt.condition,
                    &mut env,
                    &mut functions,
                    &mut classes,
                    &enums,
                    &impl_methods,
                )?;
                match condition_value {
                    Value::Bool(true) => {
                        // Assertion passed, continue
                    }
                    Value::Bool(false) => {
                        // An error, never a Rust panic: same text and exit
                        // status as a failed `assert` inside a `fn` body.
                        return Err(super::interpreter_control::assert_stmt_failure(
                            assert_stmt,
                            &condition_value,
                        ));
                    }
                    _ => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::TYPE_MISMATCH)
                            .with_help("assert condition must be a boolean");
                        return Err(CompileError::semantic_with_context(
                            "assert condition must be a boolean".to_string(),
                            ctx,
                        ));
                    }
                }
            }
            // Module system nodes
            Node::UseStmt(use_stmt) => {
                crate::units::scope::unit_scope_record_use(use_stmt);
                // `use lazy`: register only; loaded on first use of a bound
                // name (interpreter_module/lazy_imports.rs).
                if use_stmt.is_lazy {
                    let current_file = super::get_current_file();
                    crate::interpreter::interpreter_module::register_lazy_import(
                        use_stmt,
                        current_file.as_deref(),
                        Some(Arc::from("<entry>")),
                    );
                    continue;
                }
                // Handle runtime module loading
                // Determine the binding name (alias or imported item name)
                let binding_name = match &use_stmt.target {
                    ImportTarget::Single(name) => name.clone(),
                    ImportTarget::Aliased { alias, .. } => alias.clone(),
                    ImportTarget::Glob | ImportTarget::Group(_) => {
                        // For glob/group imports, use module name
                        use_stmt
                            .path
                            .segments
                            .last()
                            .cloned()
                            .unwrap_or_else(|| "module".to_string())
                    }
                };

                // Try to load the module and merge its definitions into global state
                // Use the current file path from thread-local storage for module resolution
                let current_file = super::get_current_file();
                // Preserve live post-statement globals of any already-flattened module
                // so building the export table here cannot overwrite them with pre-statement
                // initializer values (`var hits = 0` after `if hits == 0: hits = hits + 5`).
                let saved_flattened_owned: Vec<(Arc<str>, Arc<HashMap<String, Value>>)> =
                    MODULE_GLOBALS_BY_OWNER.with(|cell| {
                        let by_owner = cell.borrow();
                        FLATTENED_OWNERS.with(|owners| {
                            owners
                                .borrow()
                                .iter()
                                .filter_map(|owner| by_owner.get(owner).map(|m| (Arc::clone(owner), Arc::clone(m))))
                                .collect()
                        })
                    });
                let saved_flattened_flat: Vec<(String, Value)> = MODULE_GLOBALS.with(|cell| {
                    let globals = cell.borrow();
                    let mut out = Vec::new();
                    for (_, map) in &saved_flattened_owned {
                        for name in map.keys() {
                            if let Some(val) = globals.get(name) {
                                out.push((name.clone(), val.clone()));
                            }
                        }
                    }
                    out
                });
                let saved_entry_functions: Vec<(String, Arc<FunctionDef>)> = functions
                    .iter()
                    .filter(|(name, _)| entry_explicitly_binds(name, &functions))
                    .map(|(name, def)| (name.clone(), Arc::clone(def)))
                    .collect();
                let saved_entry_flat_globals: Vec<(String, Value)> = MODULE_GLOBALS.with(|cell| {
                    cell.borrow()
                        .iter()
                        .filter(|(name, _)| entry_explicitly_binds(name, &functions))
                        .map(|(name, val)| (name.clone(), val.clone()))
                        .collect()
                });
                let loaded = load_and_merge_module(
                    use_stmt,
                    current_file.as_deref(),
                    &mut functions,
                    &mut classes,
                    &mut enums,
                );
                if !saved_flattened_owned.is_empty() {
                    MODULE_GLOBALS_BY_OWNER.with(|cell| {
                        let mut by_owner = cell.borrow_mut();
                        let by_owner = Arc::make_mut(&mut *by_owner);
                        for (owner, map) in saved_flattened_owned {
                            by_owner.insert(owner, map);
                        }
                    });
                }
                if !saved_flattened_flat.is_empty() || !saved_entry_flat_globals.is_empty() {
                    MODULE_GLOBALS.with(|cell| {
                        let mut globals = cell.borrow_mut();
                        for (name, val) in saved_flattened_flat {
                            globals.insert(name, val);
                        }
                        for (name, val) in saved_entry_flat_globals {
                            globals.insert(name, val);
                        }
                    });
                }
                for (name, def) in saved_entry_functions {
                    crate::interpreter::insert_global_fn(&mut functions, name, def);
                }
                match loaded {
                    Ok(value) => {
                        let mut selected_binding_claims_module_name = false;
                        let source_owner = crate::interpreter::module_cache::module_exports_owner(&value);
                        let mut bind_trait = |local: &str, export: &Value| {
                            if let (Some(owner), Value::TraitType { trait_name }) = (&source_owner, export) {
                                imported_traits.insert(local.to_owned(), format!("{owner}::{trait_name}"));
                            } else {
                                imported_traits.remove(local);
                            }
                        };
                        // Unpack module exports into current namespace
                        // For Group imports, only import specified items
                        // For Glob imports, import everything
                        // For Single/Aliased imports, don't unpack (just bind the module)
                        match &use_stmt.target {
                            ImportTarget::Group(items) => {
                                // Group import: use module.{Item1, Item2}
                                // Only add the specified items to env
                                if let Value::Dict(exports) = &value {
                                    if let Some(owner) = &source_owner {
                                        crate::interpreter::record_selective_import_source(
                                            Arc::from("<entry>"),
                                            Arc::clone(owner),
                                        );
                                    }
                                    // The entry's own import: bind each named item to its declaring
                                    // module under `<entry>`, the owner a call from the entry resolves
                                    // through (`use m.{Name}` of an enum several modules declare,
                                    // or of a class an already-loaded module's enum shares the
                                    // name with, or of a module global written at entry scope).
                                    let mut bind_entry = |local: &str, source_name: &str, imported: &Value| -> Result<(), CompileError> {
                                        bind_trait(local, imported);
                                        if let Some(owner) = &source_owner {
                                            let binds_selective_fn = matches!(
                                                imported,
                                                Value::EnumType { .. } | Value::Constructor { .. } | Value::Function { .. }
                                            );
                                            if binds_selective_fn {
                                                selective.bind(local, owner, imported)?;
                                            }
                                            let resolved_binding = crate::interpreter::owner_bindings(owner)
                                                .and_then(|b| b.get(source_name).map(std::borrow::Cow::into_owned))
                                                .unwrap_or_else(|| (Arc::clone(owner), source_name.to_owned()));
                                            crate::interpreter::record_owner_binding(
                                                Arc::from("<entry>"),
                                                local.to_owned(),
                                                resolved_binding,
                                            );
                                            crate::interpreter::record_owner_explicit_source(
                                                Arc::from("<entry>"),
                                                local.to_owned(),
                                                (Arc::clone(owner), source_name.to_owned()),
                                            );
                                        }
                                        Ok(())
                                    };
                                    for item_target in items {
                                        let item_name = match item_target {
                                            ImportTarget::Single(name) => name.clone(),
                                                ImportTarget::Aliased { name, alias } => {
                                                // Import with alias: {Item as alias}
                                                if let Some(export_value) = crate::interpreter::module_dict_get(exports, name) {
                                                    let export_value = live_flattened_export(
                                                        source_owner.as_ref(),
                                                        name,
                                                        export_value,
                                                    );
                                                    bind_entry(alias, name, &export_value)?;
                                                    if let Value::Function { def, .. } = &export_value {
                                                        crate::interpreter::insert_global_fn(&mut functions, alias.clone(), Arc::clone(def));
                                                    }
                                                    env.insert(alias.clone(), export_value.clone());
                                                    MODULE_GLOBALS.with(|cell| {
                                                        cell.borrow_mut().insert(alias.clone(), export_value.clone());
                                                    });
                                                    entry_imported_names.insert(alias.clone());
                                                    selected_binding_claims_module_name |= alias == &binding_name;
                                                }
                                                continue;
                                            }
                                            _ => continue, // Nested groups not supported
                                        };
                                        if let Some(export_value) = crate::interpreter::module_dict_get(exports, &item_name) {
                                            let export_value = live_flattened_export(
                                                source_owner.as_ref(),
                                                &item_name,
                                                export_value,
                                            );
                                            bind_entry(&item_name, &item_name, &export_value)?;
                                            if let Value::Function { def, .. } = &export_value {
                                                crate::interpreter::insert_global_fn(&mut functions, item_name.clone(), Arc::clone(def));
                                            }
                                            env.insert(item_name.clone(), export_value.clone());
                                            MODULE_GLOBALS.with(|cell| {
                                                cell.borrow_mut().insert(item_name.clone(), export_value.clone());
                                            });
                                            entry_imported_names.insert(item_name.clone());
                                            selected_binding_claims_module_name |= item_name == binding_name;
                                        }
                                    }
                                }
                            }
                            ImportTarget::Glob => {
                                // Glob import: use module.*
                                // Add all exports to env
                                if let Some(owner) = &source_owner {
                                    crate::interpreter::record_owner_glob_binding(
                                        Arc::from("<entry>"),
                                        "*".to_string(),
                                        (Arc::clone(owner), "*".to_string()),
                                    );
                                }
                                if let Value::Dict(exports) = &value {
                                    // The module's whole visible surface (its export
                                    // dict holds only its own entries; see ModuleTable).
                                    let mut visible: Vec<(String, Value)> = Vec::new();
                                    crate::interpreter::module_dict_for_each_visible(exports, |name, export_value| {
                                        visible.push((name.clone(), export_value.clone()));
                                    });
                                    for (name, export_value) in visible.iter() {
                                        // Don't add a glob-imported "main" function to
                                        // `functions`, `env`, or `MODULE_GLOBALS` at all --
                                        // it would leak into the `entry_main`/`main_to_run`
                                        // fallback below (auto-invoked instead of the entry
                                        // script's own main) or into the final `env.get("main")
                                        // -> as_int()` exit-code fallback (a `fn main` Value
                                        // there fails "cannot convert function to int" even
                                        // though the entry file never declared its own main).
                                        // Matches the guard in
                                        // evaluation_helpers.rs::process_use_stmt and
                                        // register_definitions. A NAMED import
                                        // (`use mod.{main}`) is an explicit opt-in and is not
                                        // covered by this guard.
                                        if let Value::Function { .. } = export_value {
                                            if name == "main" {
                                                continue;
                                            }
                                        }
                                        // Do not let a glob / bare whole-module `use c`
                                        // shadow an entry global, entry fn, or explicit
                                        // entry import (e.g. `use a.{X, a_x}`); the `c`
                                        // namespace dict is still bound below (`c.X`).
                                        if entry_explicitly_binds(name, &functions) {
                                            continue;
                                        }
                                        if let Value::Function { def, .. } = export_value {
                                            crate::interpreter::insert_global_fn(&mut functions, name.clone(), Arc::clone(def));
                                        }
                                        if let Some(owner) = &source_owner {
                                            let binding = crate::interpreter::owner_bindings(owner)
                                                .and_then(|b| b.get(name).map(std::borrow::Cow::into_owned))
                                                .unwrap_or_else(|| (Arc::clone(owner), name.clone()));
                                            crate::interpreter::record_owner_glob_binding(
                                                Arc::from("<entry>"),
                                                name.clone(),
                                                binding,
                                            );
                                        }
                                        bind_trait(name, export_value);
                                        let export_value = live_flattened_export(
                                            source_owner.as_ref(),
                                            name,
                                            export_value.clone(),
                                        );
                                        env.insert(name.clone(), export_value.clone());
                                        MODULE_GLOBALS.with(|cell| {
                                            cell.borrow_mut().insert(name.clone(), export_value.clone());
                                        });
                                        entry_imported_names.insert(name.clone());
                                    }
                                }
                            }
                            ImportTarget::Single(name) => {
                                // Single: bind module dict / symbol, do NOT unpack
                                entry_imported_names.insert(name.clone());
                                entry_imported_names.insert(binding_name.clone());
                            }
                            ImportTarget::Aliased { alias, .. } => {
                                // Aliased: bind module dict under alias, do NOT unpack
                                entry_imported_names.insert(alias.clone());
                            }
                        }
                        // Also keep the module dict under its name for qualified access,
                        // unless a Group import explicitly selected that same local name.
                        // The explicit symbol wins; callers that need both can alias the
                        // module namespace. Also skip Glob/Group imports whose `binding_name` is only
                        // "main" because the imported module's *file* happens to be named
                        // `main.spl` (binding_name is derived from the last path segment
                        // for those two targets, not chosen by the importer) -- binding a
                        // whole-module Dict under the reserved key "main" collides with
                        // the `env.get("main") -> as_int()` exit-code fallback below and
                        // fails every such import with "cannot convert dict to int" even
                        // though the entry file never declared its own main (e.g. any spec
                        // doing `use compiler.tools.lint.main.{Linter, ...}`). A Single or
                        // Aliased import is explicit user intent and is left untouched.
                        if bind_module_namespace_after_import(
                            &mut env,
                            &binding_name,
                            &use_stmt.target,
                            &value,
                            selected_binding_claims_module_name,
                        ) {
                            // Explicit whole-module bindings (`use m`, `use m as alias`)
                            // must be visible in `<entry>`'s `GlobalScope` inside
                            // function bodies even when the alias shares a name with
                            // a class declared in the imported module
                            // (`use shapes3 as Counter`). Without this, `local_env`
                            // misses the binding and `literals.rs` falls through to
                            // `classes.contains_key("Counter")`, turning the module
                            // namespace into a class constructor.
                            if matches!(use_stmt.target, ImportTarget::Single(_) | ImportTarget::Aliased { .. }) {
                                let entry_owner: Arc<str> = Arc::from("<entry>");
                                crate::interpreter::set_owned_global(&entry_owner, &binding_name, value.clone(), true);
                            }
                            // Sync module binding to MODULE_GLOBALS so functions can access it
                            MODULE_GLOBALS.with(|cell| {
                                cell.borrow_mut().insert(binding_name.clone(), value);
                            });
                        }
                    }
                    Err(e) => {
                        tracing::debug!("Module loading failed for '{}': {:?}", binding_name, e);
                        return Err(e);
                    }
                }
            }
            Node::InterfaceBinding(binding) => {
                // Store interface binding for static polymorphism dispatch
                // bind Interface = ImplType
                use crate::interpreter::INTERFACE_BINDINGS;
                let impl_type_name = match &binding.impl_type {
                    simple_parser::ast::Type::Simple(name) => name.clone(),
                    simple_parser::ast::Type::Generic { name, .. } => name.clone(),
                    _ => format!("{:?}", binding.impl_type),
                };
                INTERFACE_BINDINGS.with(|bindings| {
                    bindings
                        .borrow_mut()
                        .insert(binding.interface_name.clone(), impl_type_name);
                });
            }
            Node::LiteralFunction(lit_fn) => {
                // Register literal function for custom string suffix handling
                use super::interpreter_state::{LITERAL_FUNCTIONS, LiteralFunctionInfo};
                LITERAL_FUNCTIONS.with(
                    |cell: &std::cell::RefCell<std::collections::HashMap<String, LiteralFunctionInfo>>| {
                        cell.borrow_mut().insert(
                            lit_fn.suffix.clone(),
                            LiteralFunctionInfo {
                                suffix: lit_fn.suffix.clone(),
                                return_type: lit_fn.return_type.clone(),
                                param_name: lit_fn.param_name.clone(),
                                body: lit_fn.body.clone(),
                            },
                        );
                    },
                );
            }
            Node::ModDecl(mod_decl) => {
                // Handle inline modules with a body
                if let Some(body_items) = &mod_decl.body {
                    // Create a module dict to hold the module's exports
                    let mut module_dict = crate::value::DictMap::new();

                    // Process items in the inline module body
                    for item in body_items {
                        match item {
                            Node::Function(f) => {
                                // Register function in parent scope with module prefix for internal use
                                let prefixed_name = format!("{}.{}", mod_decl.name, f.name);
                                let arc_f = Arc::new(f.clone());
                                crate::interpreter::insert_global_fn(&mut functions, prefixed_name, Arc::clone(&arc_f));

                                // Also add to module dict for module.func() calls
                                let func_value = Value::Function {
                                    name: f.name.clone(),
                                    def: arc_f,
                                    captured_env: Arc::new(Env::new()),
                                };
                                module_dict.insert(f.name.clone(), func_value);
                            }
                            Node::Class(c) => {
                                // Register class in parent scope with module prefix
                                let prefixed_name = format!("{}.{}", mod_decl.name, c.name);
                                let arc_c = Arc::new(c.clone());
                                classes.insert(prefixed_name, Arc::clone(&arc_c));
                                classes.insert(c.name.clone(), arc_c); // Also register unqualified for internal use

                                // Add constructor to module dict
                                module_dict.insert(
                                    c.name.clone(),
                                    Value::Constructor {
                                        class_name: c.name.clone(),
                                    },
                                );
                            }
                            Node::Struct(s) => {
                                // Convert struct to class-like for simple handling
                                let class_def = ClassDef {
                                    span: s.span,
                                    name: s.name.clone(),
                                    generic_params: s.generic_params.clone(),
                                    where_clause: s.where_clause.clone(),
                                    fields: s.fields.clone(),
                                    methods: s.methods.clone(),
                                    parent: None,
                                    visibility: s.visibility,
                                    effects: vec![],
                                    attributes: s.attributes.clone(),
                                    doc_comment: s.doc_comment.clone(),
                                    invariant: s.invariant.clone(),
                                    macro_invocations: vec![],
                                    mixins: vec![],
                                    is_generic_template: s.is_generic_template,
                                    specialization_of: s.specialization_of.clone(),
                                    type_bindings: s.type_bindings.clone(),
                                    is_value_type: true,
                                };
                                let prefixed_name = format!("{}.{}", mod_decl.name, s.name);
                                let arc_class_def = Arc::new(class_def);
                                classes.insert(prefixed_name, Arc::clone(&arc_class_def));
                                classes.insert(s.name.clone(), arc_class_def);

                                module_dict.insert(
                                    s.name.clone(),
                                    Value::Constructor {
                                        class_name: s.name.clone(),
                                    },
                                );
                            }
                            Node::Enum(e) => {
                                let prefixed_name = format!("{}.{}", mod_decl.name, e.name);
                                let arc_e = Arc::new(e.clone());
                                simple_runtime::value::register_enum_variants(e.variants.iter().map(|v| v.name.as_str()));
                                enums.insert(prefixed_name, Arc::clone(&arc_e));
                                enums.insert(e.name.clone(), arc_e);

                                // `X.Kind` is the enum type, as for a file-level
                                // module. Never replaces an entry: a variant of an
                                // earlier enum spelled `Kind` keeps its value, and
                                // this enum's own variants are inserted after.
                                module_dict
                                    .entry(e.name.clone())
                                    .or_insert_with(|| Value::EnumType {
                                        enum_name: e.name.clone(),
                                    });

                                // Add enum variants to the module dict: a unit variant
                                // is its enum value, a payload variant a constructor
                                // (same rule as `Enum.Variant` in interpreter/expr/calls.rs).
                                // Storing unit variants as constructors made `X.F32`
                                // unequal to itself and unmatchable
                                // (match_on_callable_scrutinee_silently_takes_first_arm_2026-11-14).
                                for variant in &e.variants {
                                    let has_fields = variant.fields.as_ref().is_some_and(|f| !f.is_empty());
                                    let value = if has_fields {
                                        Value::EnumVariantConstructor {
                                            enum_name: e.name.clone(),
                                            variant_name: variant.name.clone(),
                                        }
                                    } else {
                                        Value::Enum {
                                            enum_name: e.name.clone(),
                                            variant: variant.name.clone(),
                                            payload: None,
                                        }
                                    };
                                    module_dict.insert(variant.name.clone(), value);
                                }
                            }
                            Node::Const(c) => {
                                // Evaluate const value and add to module dict
                                if let Ok(val) = evaluate_expr(
                                    &c.value,
                                    &mut env,
                                    &mut functions,
                                    &mut classes,
                                    &enums,
                                    &impl_methods,
                                ) {
                                    module_dict.insert(c.name.clone(), val);
                                }
                            }
                            Node::Bitfield(bitfield) => {
                                super::register_bitfield(bitfield);
                            }
                            _ => {
                                // Other items are not yet supported in inline modules
                            }
                        }
                    }

                    // Store module dict in environment, and as a global of its
                    // declaring file (like a top-level `val`) so function bodies
                    // can name it. A block flattened in from an imported file
                    // carries that file as an owner attribute
                    // (`strip_flattened_import_nodes`); none means the entry script.
                    let module_value = Value::Dict(Arc::new(module_dict));
                    env.insert(mod_decl.name.clone(), module_value.clone());
                    let owner: Option<Arc<str>> = mod_decl.attributes.iter().find_map(|a| {
                        a.name
                            .strip_prefix(FLATTEN_MODULE_OWNER_ATTR_PREFIX)
                            .map(|raw| Arc::from(normalize_path_key(Path::new(raw)).to_string_lossy().as_ref()))
                    });
                    record_flattened_global(owner.as_ref(), mod_decl.name.clone(), module_value);
                }
                // External module declarations (no body) are handled by the module resolver
            }
            // `on pc{...} use advice <kind> priority N` — register the advice
            // so the call path can run it. Previously listed in the no-op arm
            // below, which is why no advice ever executed.
            Node::AopAdvice(advice) => {
                let declared = resolve_advice_function(&advice.interceptor, statement_owner.as_ref(), &functions);
                if let Some(declared) = declared {
                    super::interpreter_call::aop_runtime::register_module_advice_fn(advice, declared)?;
                } else {
                    super::interpreter_call::aop_runtime::register_module_advice(advice, &functions)?;
                }
            }
            Node::MultiUse(_)
            | Node::CommonUseStmt(_)
            | Node::ExportUseStmt(_)
            | Node::StructuredExportStmt(_)
            | Node::AutoImportStmt(_)
            | Node::RequiresCapabilities(_)
            | Node::FriendDecl(_)
            | Node::InternalExportDecl(_)
            | Node::LayerDecl(_)
            | Node::HandlePool(_)
            | Node::DiBinding(_)
            | Node::InjectGraph(_)
            | Node::SecurityPolicy(_)
            | Node::SecurityGate(_)
            | Node::SandboxPolicy(_)
            | Node::CapabilityPolicy(_)
            | Node::UiPolicy(_)
            | Node::ArchitectureRule(_)
            | Node::MockDecl(_)
            | Node::LeanBlock(_)
            | Node::Assume(_)
            | Node::Admit(_)
            | Node::ProofHint(_)
            | Node::Calc(_)
            | Node::Pass(_)
            | Node::Skip(_)
            | Node::Guard(_)
            | Node::Defer(_)
            | Node::ErrDefer(_)
            | Node::Mixin(_)
            | Node::Newtype(_)
            | Node::Extend(_) => {
                // Module system is handled by the module resolver
                // HandlePool is processed at compile time for allocation
                // AOP nodes are declarative configuration handled at compile time
                // Mixin composition is handled at compile time
                // LeanBlock is embedded Lean code for verification (not runtime)
                // Assume/Admit are verification statements (similar to assert)
                // ProofHint is a tactic hint for Lean (not runtime)
                // Calc is a calculational proof block for Lean (not runtime)
                // ClassAlias/FunctionAlias are compile-time declarations
                // Pass is a no-op statement
                // Defer at module level is a no-op (only meaningful inside function bodies)
                // These are no-ops in the interpreter
            }
            Node::Bitfield(bitfield) => {
                super::register_bitfield(bitfield);
            }
            Node::InlineAsm(asm_stmt) => {
                if std::env::var("SIMPLE_DEBUG_ASM").as_deref() == Ok("1") {
                    eprintln!(
                        "[asm] interpreter skipped inline asm block with {} instruction(s)",
                        asm_stmt.instructions.len()
                    );
                }
            }
            Node::DomainBlock(_) => {
                // Domain block declarations (schema/style/ui/music/bim/city/cad/rtl)
                // are compile-time type declarations — no-op in the interpreter
            }
        }
    }

    // Both passes are done: free owned items before `main` runs (a no-op for
    // borrowed items). Nothing below reads `items`.
    drop(module_items);

    // Check if main is defined as a function and call it. Prefer the entry module's
    // `main` captured after the first pass (see above) so a lazily-imported module's
    // `main` cannot clobber it; fall back to the flat map for programs whose entry
    // file defines no `main` of its own.
    let main_to_run = entry_main.clone().or_else(|| functions.get("main").cloned());
    if let Some(result) = top_level_main_result {
        // The module's own top-level `main()` statement already ran as the
        // entry invocation (see `top_level_main_result` above); calling
        // `main` again here double-executed every such script. The exit
        // code comes from that call's value, mapped exactly like the
        // automatic entry call below (unit/nil -> 0), matching the default
        // engine's run-once, value-propagating behavior.
        let result = await_value(result)?;
        if main_to_run.as_deref().is_some_and(main_declares_unit_return) {
            return Ok(0);
        }
        return match &result {
            Value::Tuple(t) if t.is_empty() => Ok(0),
            Value::Nil => Ok(0),
            _ => result.as_int().map(|v| v as i32),
        };
    }
    if let Some(main_func) = main_to_run {
        let result = exec_function(
            &main_func,
            &[], // No arguments
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
            None, // No self context
        )?;
        // Await the result if it's a Promise (async function)
        let result = await_value(result)?;
        // A unit-typed `main` (`-> ()` / `-> Nil`) exits 0 whatever its tail
        // expression evaluated to: the interpreter returns the implicit tail
        // value, which leaked (`describe(...)` -> true -> exit 1). Bug:
        // seed_unit_main_leaks_tail_value_as_exit_code_2026-11-16.
        if main_declares_unit_return(&main_func) {
            return Ok(0);
        }
        // If main returns unit/tuple (void), treat it as exit code 0
        return match &result {
            Value::Tuple(t) if t.is_empty() => Ok(0),
            Value::Nil => Ok(0),
            _ => result.as_int().map(|v| v as i32),
        };
    }

    // Fall back to checking for `main = <value>` binding
    let main_val = env.get("main").cloned().unwrap_or(Value::Int(0));
    // Await the value if it's a Promise (async expression result)
    let main_val = await_value(main_val)?;
    let main_val = main_val.as_int()? as i32;
    Ok(main_val)
}

/// True when `main` explicitly declares a unit return type (`()` or `Nil`).
fn resolve_advice_function(
    interceptor: &str,
    declaring_owner: Option<&Arc<str>>,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<Arc<FunctionDef>> {
    let owner = declaring_owner
        .cloned()
        .unwrap_or_else(|| Arc::from("<entry>"));
    let find_owned = |target_owner: &str, target_name: &str| -> Option<Arc<FunctionDef>> {
        FUNCTION_OVERLOADS.with(|cell| {
            cell.borrow().get(target_name).and_then(|cands| {
                FUNCTION_MODULE_OWNER.with(|owners| {
                    let owners = owners.borrow();
                    cands
                        .iter()
                        .find(|cand| {
                            owners
                                .get(&(Arc::as_ptr(cand) as usize))
                                .is_some_and(|o| o.as_ref() == target_owner)
                        })
                        .cloned()
                })
            })
        })
    };
    if let Some(found) = find_owned(&owner, interceptor) {
        return Some(found);
    }
    if let Some((bound_owner, bound_name)) =
        crate::interpreter::owner_bindings(&owner).and_then(|b| b.get(interceptor).map(std::borrow::Cow::into_owned))
    {
        if let Some(found) = find_owned(&bound_owner, &bound_name) {
            return Some(found);
        }
    }
    functions.get(interceptor).cloned()
}

fn main_declares_unit_return(main_func: &FunctionDef) -> bool {
    match &main_func.return_type {
        Some(Type::Tuple(elems)) => elems.is_empty(),
        Some(Type::Simple(name)) => name == "Nil" || name == "()",
        _ => false,
    }
}

#[cfg(test)]
mod function_value_call_tests {
    use super::*;
    use simple_parser::{ast::Block, ast::Expr, ast::Node, ast::Parameter, ast::Visibility, Span};

    #[test]
    fn call_value_with_args_function_preserves_implicit_tail_return() {
        let span = Span::new(0, 0, 1, 1);
        let def = Arc::new(FunctionDef {
            span,
            name: "mk_implicit".to_string(),
            generic_params: vec![],
            where_clause: vec![],
            params: vec![Parameter {
                span,
                name: "x".to_string(),
                ty: None,
                default: None,
                mutability: simple_parser::ast::Mutability::Immutable,
                inject: false,
                variadic: false,
                call_site_label: None,
            }],
            return_type: None,
            return_constraint: None,
            body: Block {
                span,
                statements: vec![Node::Expression(Expr::Binary {
                    op: simple_parser::ast::BinOp::Add,
                    left: Box::new(Expr::Identifier("x".to_string())),
                    right: Box::new(Expr::Integer(1)),
                })],
            },
            effects: vec![],
            decorators: vec![],
            visibility: Visibility::Public,
            bounds_block: None,
            attributes: vec![],
            doc_comment: None,
            is_static: false,
            is_abstract: false,
            is_me_method: false,
            is_sync: false,
            is_generator: false,
            contract: None,
            is_generic_template: false,
            specialization_of: None,
            type_bindings: HashMap::new(),
        });
        let fn_val = Value::Function {
            name: "mk_implicit".to_string(),
            def,
            captured_env: Arc::new(Env::new()),
        };
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let out = call_value_with_args(
            &fn_val,
            vec![Value::Int(41)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("call_value_with_args should succeed");
        assert_eq!(out, Value::Int(42));
    }

    #[test]
    fn expected_target_type_does_not_leak_across_calls_or_unannotated_lets() {
        let src = r#"
trait FromIter:
    fn from_iter(v: i64) -> Self

struct Bag:
    tag: i64
    items: [i64]

impl FromIter for Bag:
    static fn from_iter(v: i64) -> Self:
        Bag(tag: 99, items: [v])

impl FromIter for [i64]:
    static fn from_iter(v: i64) -> Self:
        [v]

struct Step:
    n: i64

impl Step:
    fn collect<C: FromIter>(self) -> C:
        return C.from_iter(self.n)

fn wrap(x: [i64]) -> Bag:
    # `x` must arrive as default `[i64]` (len == 1), NOT `Bag`!
    return Bag(tag: x.len(), items: x)

fn helper() -> Bag:
    val tmp = Step(n: 5).collect()
    # Unannotated `val tmp` inside helper must stay `[i64]`, not inherit caller's `Bag`.
    return Bag(tag: 10 + tmp.len(), items: tmp)

fn main() -> i64:
    val direct: Bag = Step(n: 7).collect()
    val wrapped: Bag = wrap(Step(n: 3).collect())
    val via_helper: Bag = helper()
    val in_if: Bag = if true:
        val nested = Step(n: 4).collect()
        Bag(tag: 20 + nested.len(), items: nested)
    else:
        Bag(tag: 0, items: [])
    if direct.tag != 99:
        return 1
    if wrapped.tag != 1 or wrapped.items[0] != 3:
        return 2
    if via_helper.tag != 11 or via_helper.items[0] != 5:
        return 3
    if in_if.tag != 21 or in_if.items[0] != 4:
        return 4
    return 0
"#;
        let module = simple_parser::Parser::new(src).parse().expect("parse source");
        let code = evaluate_module_impl(&module.items).expect("evaluate_module_impl");
        assert_eq!(code, 0);
    }

    #[test]
    fn expected_target_type_isolated_across_if_unsafe_match_conditions_and_lambdas() {
        let src = r#"
trait FromIter:
    fn from_iter(v: i64) -> Self

struct Bag:
    tag: i64
    items: [i64]

struct OtherBag:
    tag: i64
    items: [i64]

impl FromIter for Bag:
    static fn from_iter(v: i64) -> Self:
        Bag(tag: 99, items: [v])

impl FromIter for OtherBag:
    static fn from_iter(v: i64) -> Self:
        OtherBag(tag: 77, items: [v])

impl FromIter for [i64]:
    static fn from_iter(v: i64) -> Self:
        [v]

struct Step:
    n: i64

impl Step:
    fn collect<C: FromIter>(self) -> C:
        return C.from_iter(self.n)

fn implicit_unsafe_tail(v: i64) -> Bag:
    unsafe:
        Step(n: v).collect()

fn implicit_if_tail(v: i64) -> Bag:
    if true:
        Step(n: v).collect()
    else:
        Bag(tag: 0, items: [])

fn helper_cases() -> Bag:
    # Unannotated if-expr inside fn() -> Bag must stay [i64], not Bag
    val unann_if = if true:
        Step(n: 1).collect()
    else:
        []
    # Explicit local annotation over if/unsafe/match-nested-if must NOT be clobbered by Bag
    val ann_if: OtherBag = if true:
        Step(n: 2).collect()
    else:
        OtherBag(tag: 0, items: [])
    val ann_unsafe: OtherBag = unsafe:
        Step(n: 3).collect()
    val ann_match_if: OtherBag = match 1:
        case 1:
            if true:
                Step(n: 4).collect()
            else:
                OtherBag(tag: 0, items: [])
        case _:
            OtherBag(tag: 0, items: [])
    # Non-tail unsafe block must see None, not Bag
    unsafe:
        val inner = Step(n: 5).collect()
        if inner.len() != 1:
            return Bag(tag: -1, items: [])
    # Bare tail expression inside non-tail unsafe block must see None, not Bag
    unsafe:
        Step(n: 15).collect().len()
    val unann_unsafe = unsafe:
        Step(n: 16).collect()
    if unann_unsafe.len() != 1 or unann_unsafe[0] != 16:
        return Bag(tag: -7, items: [])
    # DoBlock lambda explicit return inside fn() -> Bag must see None, not Bag
    val lam = \:
        return Step(n: 6).collect()
    val lam_res = lam()
    if unann_if.len() != 1 or unann_if[0] != 1:
        return Bag(tag: -2, items: [])
    if ann_if.tag != 77 or ann_if.items[0] != 2:
        return Bag(tag: -3, items: [])
    if ann_unsafe.tag != 77 or ann_unsafe.items[0] != 3:
        return Bag(tag: -4, items: [])
    if ann_match_if.tag != 77 or ann_match_if.items[0] != 4:
        return Bag(tag: -5, items: [])
    if lam_res.len() != 1 or lam_res[0] != 6:
        return Bag(tag: -6, items: [])
    return Bag(tag: 100, items: [1])

fn main() -> i64:
    val b_unsafe = implicit_unsafe_tail(8)
    if b_unsafe.tag != 99 or b_unsafe.items[0] != 8:
        return 1
    val b_if = implicit_if_tail(9)
    if b_if.tag != 99 or b_if.items[0] != 9:
        return 2
    val b_help = helper_cases()
    if b_help.tag != 100:
        return 3
    # If condition / Match subject / Match guard must see None under val x: Bag = ...
    val cond_bag: Bag = if Step(n: 10).collect().len() == 1:
        Step(n: 11).collect()
    else:
        Bag(tag: 0, items: [])
    if cond_bag.tag != 99 or cond_bag.items[0] != 11:
        return 4
    val subj_bag: Bag = match Step(n: 12).collect().len():
        case 1 if Step(n: 13).collect().len() == 1:
            Step(n: 14).collect()
        case _:
            Bag(tag: 0, items: [])
    if subj_bag.tag != 99 or subj_bag.items[0] != 14:
        return 5
    return 0
"#;
        let module = simple_parser::Parser::new(src).parse().expect("parse source");
        let code = evaluate_module_impl(&module.items).expect("evaluate_module_impl");
        assert_eq!(code, 0);
    }
}

#[cfg(test)]
mod imported_toplevel_statement_tests {
    use super::*;
    use std::collections::HashSet;
    use tempfile::TempDir;

    fn run_project(files: &[(&str, &str)]) -> i32 {
        let dir = TempDir::new().expect("tempdir");
        for (rel, contents) in files {
            let path = dir.path().join(rel);
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent).expect("create_dir_all");
            }
            std::fs::write(&path, contents).expect("write fixture");
        }
        let main_path = dir.path().join("main.spl");
        crate::interpreter::set_current_file(Some(main_path.clone()));
        let module = crate::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
            .expect("load_module_with_imports");
        let res = evaluate_module_impl(&module.items).expect("evaluate_module_impl");
        crate::interpreter::set_current_file(None);
        res
    }

    #[test]
    fn imported_toplevel_direct_assignment_visible_to_module_fn() {
        let code = run_project(&[
            (
                "hmod.spl",
                "var hits: i64 = 0\nhits = hits + 5\nfn hits_now() -> i64:\n    hits\n",
            ),
            (
                "main.spl",
                "use hmod.{hits_now}\nfn main() -> i64:\n    if hits_now() == 5: 0 else: 1\n",
            ),
        ]);
        assert_eq!(code, 0);
    }

    #[test]
    fn imported_toplevel_if_assignment_visible_to_module_fn() {
        let code = run_project(&[
            (
                "hmod.spl",
                "var hits: i64 = 0\nif hits == 0:\n    hits = hits + 5\nfn hits_now() -> i64:\n    hits\n",
            ),
            (
                "main.spl",
                "use hmod.{hits_now}\nfn main() -> i64:\n    if hits_now() == 5: 0 else: 1\n",
            ),
        ]);
        assert_eq!(code, 0);
    }

    #[test]
    fn imported_toplevel_while_assignment_visible_to_module_fn() {
        let code = run_project(&[
            ("amod.spl", "val X: i64 = 1000\n"),
            (
                "bmod.spl",
                "val X: i64 = 2000\nvar w: i64 = 0\nwhile w < X:\n    w = w + 700\n    if w > 1500:\n        break\nfn b_w() -> i64:\n    w\n",
            ),
            (
                "main.spl",
                "use amod.{X}\nuse bmod.{b_w}\nfn main() -> i64:\n    if X == 1000 and b_w() == 2100: 0 else: 1\n",
            ),
        ]);
        assert_eq!(code, 0);
    }

    #[test]
    fn imported_toplevel_for_assignment_visible_to_module_fn() {
        let code = run_project(&[
            (
                "hmod.spl",
                "var hits: i64 = 0\nfor i in 0..3:\n    hits = hits + 5\nfn hits_now() -> i64:\n    hits\n",
            ),
            (
                "main.spl",
                "use hmod.{hits_now}\nfn main() -> i64:\n    if hits_now() == 15: 0 else: 1\n",
            ),
        ]);
        assert_eq!(code, 0);
    }

    #[test]
    fn imported_toplevel_compound_aug_assign_method_and_same_name_isolation() {
        let code = run_project(&[
            (
                "amod.spl",
                "var hits: i64 = 100\nif hits == 100:\n    hits += 7\nfn a_hits() -> i64:\n    hits\n",
            ),
            (
                "bmod.spl",
                "var hits: i64 = 0\nvar log: [i64] = []\nfor i in 0..2:\n    hits += 3\n    log.push(i)\nfn b_hits() -> i64:\n    hits\nfn b_log_len() -> i64:\n    log.len()\n",
            ),
            (
                "main.spl",
                "use amod.{a_hits}\nuse bmod.{b_hits, b_log_len, hits}\nfn main() -> i64:\n    if a_hits() == 107 and b_hits() == 6 and b_log_len() == 2 and hits == 6: 0 else: 1\n",
            ),
        ]);
        assert_eq!(code, 0);
    }

    #[test]
    fn mid_module_whole_import_does_not_shadow_explicit_import() {
        let dir = TempDir::new().expect("tempdir");
        let log = dir.path().join("out.txt");
        let log_str = log.display().to_string().replace('\\', "/");
        let files = [
            ("a.spl", "val X: i64 = 1\nfn a_x() -> i64:\n    X\n".to_string()),
            ("c.spl", "val X: i64 = 3\n".to_string()),
            (
                "main.spl",
                format!(
                    "extern fn rt_file_append_text(path: text, content: text) -> bool\n\
                     use a.{{X, a_x}}\n\
                     rt_file_append_text(\"{log_str}\", \"A1 {{X}}\\n\")\n\
                     use c\n\
                     rt_file_append_text(\"{log_str}\", \"A2 {{X}} {{a_x()}} {{c.X}}\\n\")\n"
                ),
            ),
        ];
        for (rel, contents) in &files {
            std::fs::write(dir.path().join(rel), contents).expect("write fixture");
        }
        crate::interpreter::clear_interpreter_state();
        crate::interpreter::clear_module_cache();
        let main_path = dir.path().join("main.spl");
        crate::interpreter::set_current_file(Some(main_path.clone()));
        let module = crate::pipeline::module_loader::load_module_with_imports_deferring_lazy(
            &main_path,
            &mut HashSet::new(),
        )
        .expect("load_module_with_imports_deferring_lazy");
        let code = evaluate_module_impl(&module.items).expect("evaluate_module_impl");
        crate::interpreter::set_current_file(None);
        assert_eq!(code, 0);
        let out = std::fs::read_to_string(&log).expect("read out.txt");
        assert_eq!(out, "A1 1\nA2 1 1 3\n");
    }

    #[test]
    fn mid_module_whole_import_preserves_explicit_fn_and_unshadowed_exports() {
        let dir = TempDir::new().expect("tempdir");
        let log = dir.path().join("out.txt");
        let log_str = log.display().to_string().replace('\\', "/");
        let files = [
            (
                "a.spl",
                "val X: i64 = 1\nfn a_x() -> i64:\n    X\nfn shared_fn() -> i64:\n    10\n".to_string(),
            ),
            (
                "c.spl",
                "val X: i64 = 3\nval C_ONLY: i64 = 30\nfn shared_fn() -> i64:\n    30\n".to_string(),
            ),
            (
                "main.spl",
                format!(
                    "extern fn rt_file_append_text(path: text, content: text) -> bool\n\
                     use a.{{X, a_x, shared_fn}}\n\
                     rt_file_append_text(\"{log_str}\", \"A1 {{X}} {{shared_fn()}}\\n\")\n\
                     use c\n\
                     rt_file_append_text(\"{log_str}\", \"A2 {{X}} {{a_x()}} {{shared_fn()}} {{c.X}} {{c.shared_fn()}} {{C_ONLY}}\\n\")\n"
                ),
            ),
        ];
        for (rel, contents) in &files {
            std::fs::write(dir.path().join(rel), contents).expect("write fixture");
        }
        crate::interpreter::clear_interpreter_state();
        crate::interpreter::clear_module_cache();
        let main_path = dir.path().join("main.spl");
        crate::interpreter::set_current_file(Some(main_path.clone()));
        let module = crate::pipeline::module_loader::load_module_with_imports_deferring_lazy(
            &main_path,
            &mut HashSet::new(),
        )
        .expect("load_module_with_imports_deferring_lazy");
        let code = evaluate_module_impl(&module.items).expect("evaluate_module_impl");
        crate::interpreter::set_current_file(None);
        assert_eq!(code, 0);
        let out = std::fs::read_to_string(&log).expect("read out.txt");
        assert_eq!(out, "A1 1 10\nA2 1 1 10 3 30 30\n");
    }
}
