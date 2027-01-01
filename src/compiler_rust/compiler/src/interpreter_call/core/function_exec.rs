// Core function execution logic

use super::arg_binding::{bind_args, bind_args_with_places, bind_args_with_values, bind_args_with_values_named, name_callee};
use super::async_support::{is_async_function, wrap_async_result};
use super::macros::*;
use crate::error::CompileError;
use crate::interpreter::{
    evaluate_expr, exec_block_fn, Control, CONST_NAMES, IMMUTABLE_VARS, IN_IMMUTABLE_FN_METHOD, GENERATOR_YIELDS, CURRENT_EXEC_MODULE,
    FUNCTION_MODULE_OWNER, MODULE_ENV_BY_OWNER, MODULE_GLOBALS, owned_global, owned_globals_snapshot, owner_bindings,
    owner_has_globals, seed_owner_globals, set_owned_global, visit_pattern_binding_names,
};

fn enter_generic_type_bindings(
    func: &FunctionDef,
    local_env: &Env,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> crate::interpreter::GenericTypeBindingsGuard {
    let pending = crate::interpreter::take_pending_call_generics();
    let self_val = local_env.get("self");
    let self_class_def = self_val
        .as_ref()
        .and_then(|v| v.aggregate_class())
        .and_then(|name| classes.get(name));
    let pending_class_def = pending
        .as_ref()
        .and_then(|p| p.class_name.as_deref())
        .and_then(|name| classes.get(name));
    let effective_class_def = self_class_def.or(pending_class_def);

    let has_generic_params = !func.generic_params.is_empty()
        || !func.type_bindings.is_empty()
        || pending.is_some()
        || effective_class_def.is_some_and(|c| !c.generic_params.is_empty());

    if !has_generic_params {
        return crate::interpreter::GenericTypeBindingsGuard::enter(HashMap::new());
    }

    let mut bindings: HashMap<String, Type> = func.type_bindings.clone();
    if let Some(pending) = pending {
        if let Some(class_args) = pending.class_args {
            if let Some(class_def) = effective_class_def {
                for (param, arg_ty) in class_def.generic_params.iter().zip(class_args.into_iter()) {
                    bindings.insert(param.clone(), arg_ty);
                }
            }
        }
        if let Some(fn_args) = pending.fn_args {
            if !func.generic_params.is_empty() {
                for (param, arg_ty) in func.generic_params.iter().zip(fn_args.into_iter()) {
                    bindings.insert(param.clone(), arg_ty);
                }
            } else if let Some(class_def) = effective_class_def {
                for (param, arg_ty) in class_def.generic_params.iter().zip(fn_args.into_iter()) {
                    bindings.entry(param.clone()).or_insert(arg_ty);
                }
            }
        }
    }

    let mut type_param_names: std::collections::HashSet<String> = func.generic_params.iter().cloned().collect();
    if let Some(class_def) = effective_class_def {
        type_param_names.extend(class_def.generic_params.iter().cloned());
        if let Some(sv) = &self_val {
            for field in &class_def.fields {
                if let Some(fval) = sv.aggregate_field(&field.name) {
                    crate::interpreter::unify_generic_type_value(&field.ty, &fval, &type_param_names, &mut bindings);
                }
            }
        }
    }

    for param in &func.params {
        if let Some(param_ty) = &param.ty {
            if let Some(arg_val) = local_env.get(&param.name) {
                crate::interpreter::unify_generic_type_value(param_ty, &arg_val, &type_param_names, &mut bindings);
            }
        }
    }

    crate::interpreter::GenericTypeBindingsGuard::enter(bindings)
}
use crate::interpreter_unit::{is_unit_type, validate_unit_type};
use crate::value::*;
use simple_parser::ast::{
    Argument, Attribute, Block, ClassDef, EnumDef, Expr, FStringPart, FunctionDef, LetStmt, Mutability, Node, Parameter, Pattern, ReturnStmt,
    SelfMode, StorageClass, Type,
};
use simple_runtime::value::diagram_sffi;
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::{Arc, LazyLock, Weak};
use std::time::Instant;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

/// Primitive trait methods receive the runtime value directly, like enum
/// methods. Preserve the selected impl's signed width on the implicit binding
/// so another trait call on `self` does not collapse back to the i64 impl.
fn bind_direct_method_self(env: &mut Env, owner: &str, value: Value) {
    let width = if matches!(&value, Value::Int(_)) {
        match owner {
            "i8" => Some(8),
            "i16" => Some(16),
            "i32" => Some(32),
            _ => None,
        }
    } else {
        None
    };
    env.insert("self".into(), value);
    env.set_declared_int_width("self", width);
}

/// Origin of the value presented to the SFFI v2 return-contract boundary.
/// Keeping this separate from `Value` prevents fallthrough from first being
/// laundered into `Value::Nil` (and then into `Option::None`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SffiReturnOrigin {
    ExplicitReturn,
    TailValue,
    UnitFallthrough,
    ExplicitOptionalNone,
    ForeignRawResult,
    MissingReturn,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SffiReturnContract {
    Unit,
    Optional,
    NonOptional,
}

fn sffi_return_contract(return_type: Option<&Type>) -> SffiReturnContract {
    match return_type {
        None => SffiReturnContract::Unit,
        Some(Type::Tuple(elements)) if elements.is_empty() => SffiReturnContract::Unit,
        // All three void spellings must classify as Unit. `unit` and `void`
        // are the keyword forms; the compiler already maps all of
        // "void" | "unit" | "()" to TypeId::VOID (type_inference_config.rs,
        // hir/lower/type_resolver.rs). Missing them here made a bare
        // `return` in a `-> unit` fn yield Value::Nil under a NonOptional
        // contract, faulting with "nil is forbidden by the non-optional
        // return contract".
        Some(Type::Simple(name)) if name == "()" || name == "unit" || name == "void" => SffiReturnContract::Unit,
        Some(Type::Optional(_)) => SffiReturnContract::Optional,
        // Explicit generic spelling `Option<T>` / `Optional<T>` is equivalent
        // to the `T?` sugar (which parses to `Type::Optional`) and must be
        // classified the same way, or `return nil` faults under the
        // non-optional contract for a semantically-optional return type.
        Some(Type::Generic { name, args }) if args.len() == 1 && (name == "Option" || name == "Optional") => {
            SffiReturnContract::Optional
        }
        Some(_) => SffiReturnContract::NonOptional,
    }
}

fn is_language_unit_return_type(return_type: Option<&Type>) -> bool {
    matches!(sffi_return_contract(return_type), SffiReturnContract::Unit)
}

pub(crate) fn validate_sffi_return_contract(
    function_name: &str,
    return_type: Option<&Type>,
    origin: SffiReturnOrigin,
    value: Option<Value>,
) -> Result<Value, CompileError> {
    let contract = sffi_return_contract(return_type);
    match (origin, contract, value) {
        (SffiReturnOrigin::UnitFallthrough, SffiReturnContract::Unit, None) => Ok(Value::Nil),
        (SffiReturnOrigin::MissingReturn, _, None) => {
            let ctx = crate::error::ErrorContext::new()
                .with_code(crate::error::codes::SFFI_MISSING_RETURN)
                .with_help("return a contract-valid value explicitly");
            Err(CompileError::semantic_with_context(
                format!("missing return in non-unit function '{function_name}'"),
                ctx,
            ))
        }
        (_, SffiReturnContract::NonOptional, Some(Value::Nil)) => {
            let ctx = crate::error::ErrorContext::new()
                .with_code(crate::error::codes::SFFI_NULL_FORBIDDEN)
                .with_help("return a non-nil value or declare an optional return type");
            Err(CompileError::semantic_with_context(
                format!("nil is forbidden by the non-optional return contract of '{function_name}'"),
                ctx,
            ))
        }
        (_, _, Some(value)) => {
            if let Some(Type::Simple(type_name)) = return_type {
                if is_unit_type(type_name) {
                    if let Err(error) = validate_unit_type(&value, type_name) {
                        let ctx = crate::error::ErrorContext::new()
                            .with_code(crate::error::codes::TYPE_MISMATCH)
                            .with_help("ensure the value matches the expected unit type");
                        return Err(CompileError::semantic_with_context(
                            format!("return type mismatch in '{function_name}': {error}"),
                            ctx,
                        ));
                    }
                }
            }
            Ok(value)
        }
        (_, _, None) => {
            let ctx = crate::error::ErrorContext::new()
                .with_code(crate::error::codes::SFFI_MISSING_RETURN)
                .with_help("return a contract-valid value explicitly");
            Err(CompileError::semantic_with_context(
                format!("missing return in non-unit function '{function_name}'"),
                ctx,
            ))
        }
    }
}

pub(crate) fn function_module_owner(func: &FunctionDef) -> Option<Arc<str>> {
    let key = func as *const FunctionDef as usize;
    FUNCTION_MODULE_OWNER
        .with(|cell| cell.borrow().get(&key).cloned())
        .or_else(|| {
            func.attributes.iter().find_map(|attribute| {
                attribute
                    .name
                    .strip_prefix(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX)
                    .map(|raw| {
                        Arc::from(
                            crate::interpreter::normalize_path_key(Path::new(raw))
                                .to_string_lossy()
                                .as_ref(),
                        )
                    })
            })
        })
}

// Per-call environment setup is O(args), not O(globals): the callee frame gets
// a `GlobalScope` — four `Arc` handles to the owner's static module env, its
// import table and the live per-owner global stores — and resolves every
// global through that parent pointer. Nothing is materialized, so there is no
// template to cache and no generation to invalidate. The previous design
// (cached per-owner env template + write-log patching, 2026-08-21) still
// cloned a growing overlay per call and rescanned every binding per changed
// global; measured at 2.1 GB RSS and >150 s on `lint driver_types.spl`.
// The caller-side publish/refresh walks that still run on every call out of a
// frame iterate `publish_candidate_entries` (names the frame wrote or
// synced), so a wide module-level caller frame no longer pays
// O(module globals) per call either (2026-11-27, same bug doc).
// doc/08_tracking/bug/seed_interpreter_env_rebuild_per_call_o_globals_2026-08-21.md

/// The module scope for functions owned by `owner`, over the CURRENT live
/// stores. Seeds the owner's live store from its module-load values on first
/// use, as the materializing path did.
pub(crate) fn owner_scope(owner: &Arc<str>) -> GlobalScope {
    seed_owner_globals(owner);
    let module_env = MODULE_ENV_BY_OWNER.with(|cell| cell.borrow().get(owner).cloned());
    GlobalScope::new(
        Arc::clone(owner),
        module_env,
        owner_bindings(owner),
        owned_globals_snapshot(),
    )
}

pub(crate) fn captured_env_with_live_globals(func: &FunctionDef, captured_env: &Env) -> Env {
    env_in_module(function_module_owner(func).as_ref(), captured_env)
}

/// `captured_env` over the module scope of `owner`: the frame of a function
/// that `owner` declares. A nested `fn` carries no owner of its own: it belongs to
/// the module of the frame it captured, not to the one that happens to call it.
fn env_in_module(owner: Option<&Arc<str>>, captured_env: &Env) -> Env {
    let nested = owner.is_none();
    let captured_owner = captured_env.scope().map(|scope| scope.owner());
    let Some(owner) = owner.or(captured_owner) else {
        let mut initial_env = captured_env.clone();
        let live_globals = MODULE_GLOBALS.with(|cell| {
            let globals = cell.borrow();
            captured_env
                .keys()
                .filter_map(|name| {
                    if captured_env.is_local(name) {
                        return None;
                    }
                    globals.get(name).map(|value| (name.clone(), value.clone()))
                })
                .collect::<Vec<_>>()
        });
        initial_env.extend(live_globals);
        return initial_env;
    };
    // The captured env's own entries (a closure's captured locals) stay in the
    // overlay and shadow the scope, exactly as they shadowed the materialized
    // base before; the owner's live globals and imports sit above any base
    // the captured env carried, and the static module env below it.
    let mut env = captured_env.clone();
    if !nested {
        env.clear_dirty();
    }
    env.set_scope(owner_scope(owner));
    if nested {
        // The captured frame's copies of its globals date from the capture.
        env.drop_published_globals();
        env.clear_dirty();
    }
    env
}

/// Runs `body` with a frame of the module that wrote it, while a caller in
/// another module runs: a parameter or field default, a constructor body. Its
/// names, functions and classes are those of `owner`, never the caller's, and
/// its writes reach the caller as those of a call do. Code without an owner
/// (a nested `fn`) runs over the environment it captured.
pub(crate) fn with_definition_env<R>(
    owner: Option<&Arc<str>>,
    captured_env: &Env,
    caller_env: &mut Env,
    body: impl FnOnce(&mut Env) -> R,
) -> R {
    use crate::interpreter::interpreter_module::ClosureOriginGuard;
    publish_and_repoint(caller_env);
    let mut env = env_in_module(owner, captured_env);
    caller_env.release_scope();
    let result = {
        let _origin = match owner {
            Some(_) => ClosureOriginGuard::enter(None),
            None => ClosureOriginGuard::enter_closure(&env),
        };
        crate::interpreter::with_exec_owner(owner.cloned(), || body(&mut env))
    };
    env.release_scope();
    sync_globals_of_module(owner.cloned(), &[], &env, caller_env);
    result
}

/// True for a default that names nothing: it has the same value in every module,
/// so it needs no frame of its own.
fn default_names_nothing(expr: &Expr) -> bool {
    match expr {
        Expr::Integer(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Nil | Expr::String(_) => true,
        Expr::FString { parts, .. } => parts.iter().all(|part| matches!(part, FStringPart::Literal(_))),
        Expr::Unary { operand, .. } => matches!(operand.as_ref(), Expr::Integer(_) | Expr::Float(_)),
        Expr::Array(items) => items.is_empty(),
        Expr::Dict(entries) => entries.is_empty(),
        _ => false,
    }
}

/// The value of a default that only names a scalar of `owner`, or one that it
/// imports: what the frame of `with_definition_env` would find, without the
/// frame. `None` when that is not certain, as while the caller holds a write to
/// a module variable that it has not published.
fn named_scalar_default(expr: &Expr, owner: &Arc<str>, caller_env: &Env) -> Option<Value> {
    let Expr::Identifier(name) = expr else {
        return None;
    };
    if caller_env.nonlocal_overlay_len() != 0 {
        return None;
    }
    let value = owned_global(owner, name).or_else(|| {
        let bindings = owner_bindings(owner)?;
        let (source, source_name) = bindings.get(name)?.into_owned();
        owned_global(&source, &source_name)
    })?;
    matches!(value, Value::Int(_) | Value::Float(_) | Value::Bool(_)).then_some(value)
}

/// Evaluates the default of a parameter or a field, written in module `owner`.
/// `captured_env` is what a function without an owner closed over; with neither
/// (a type declared in a block) the default sees the constructing frame.
#[allow(clippy::too_many_arguments)] // reason: mirrors evaluate_expr
pub(crate) fn evaluate_default(
    default: &Expr,
    owner: Option<&Arc<str>>,
    captured_env: Option<&Env>,
    caller_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    if default_names_nothing(default) || (owner.is_none() && captured_env.is_none()) {
        return evaluate_expr(default, caller_env, functions, classes, enums, impl_methods);
    }
    if let Some(value) = owner.and_then(|owner| named_scalar_default(default, owner, caller_env)) {
        return Ok(value);
    }
    let empty = Env::shared_empty();
    with_definition_env(owner, captured_env.unwrap_or(&empty), caller_env, |env| {
        evaluate_expr(default, env, functions, classes, enums, impl_methods)
    })
}

/// Call-entry publish for a frame about to call out: drop the frame's store
/// snapshot FIRST so the publish writes into uniquely-owned maps (no
/// `Arc::make_mut` copy of the owner's whole global map), then re-point so
/// default-argument evaluation in this frame still sees live globals.
pub(crate) fn publish_and_repoint(env: &mut Env) {
    env.release_scope();
    publish_live_bound_globals(env);
    if env.scope().is_some() {
        env.refresh_scope(owned_globals_snapshot());
        env.drop_published_globals();
    }
    env.mark_published_globals_refreshed();
}

/// Control-flow frames (if-expression and match arms, `unsafe` blocks, spec
/// examples) run in a CLONE of `env` and later `copy_back_block_writes` refreshes
/// `env` from the store, so a callee reached from the clone can update a global
/// the frame also holds. Publish first, exactly as a call does: the frame then
/// holds no unpublished write that the refresh could revert, and no copy that
/// could be published over the callee's newer value. A frame with no bound
/// global candidates pays one O(1) length check.
pub(crate) fn publish_before_block_clone(env: &mut Env) {
    if env.has_bound_publish_candidates() {
        publish_and_repoint(env);
    }
}

/// `SIMPLE_ENV_AUDIT=1`: recompute the `nonlocal_overlay` superset on every
/// call-entry publish and abort if it is missing a name. One relaxed atomic
/// load when off.
fn env_audit_enabled() -> bool {
    use std::sync::atomic::{AtomicU8, Ordering};
    static STATE: AtomicU8 = AtomicU8::new(0);
    match STATE.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => {
            let on = std::env::var("SIMPLE_ENV_AUDIT").is_ok_and(|v| v == "1");
            STATE.store(if on { 2 } else { 1 }, Ordering::Relaxed);
            on
        }
    }
}

pub(crate) fn publish_live_bound_globals(env: &Env) {
    // Counted, not guessed: this scan is O(names the frame wrote or synced)
    // and runs on every call out of the frame. See the PUBLISH_GLOBALS_*
    // comment in perf_counters.rs.
    // This runs on EVERY call out of a frame, so the instrumentation is behind
    // ONE `enabled()` load rather than one per counter.
    if crate::perf_counters::enabled() {
        crate::perf_counters::bump(&crate::perf_counters::PUBLISH_GLOBALS_CALLS, 1);
        crate::perf_counters::bump(
            &crate::perf_counters::PUBLISH_GLOBALS_SCANNED,
            env.bound_publish_candidate_len() as u64,
        );
        crate::perf_counters::bump(
            &crate::perf_counters::PUBLISH_GLOBALS_NONLOCAL,
            env.nonlocal_overlay_len() as u64,
        );
        // Fail-closed audit of the superset invariant: any overlay name the
        // superset does not cover would have its global write dropped here.
        // Kept with the counters so the off-path cost of both is one load; a
        // suite run arms them together (SIMPLE_PERF_COUNTERS=1 SIMPLE_ENV_AUDIT=1).
        if env_audit_enabled() {
            let missed = env.nonlocal_overlay_audit_misses();
            assert!(
                missed.is_empty(),
                "CowEnv nonlocal_overlay superset is missing publishable overlay name(s): {missed:?}"
            );
        }
    }
    if !env.has_bound_publish_candidates() {
        return;
    }
    // Candidate-driven (see CowEnv::bound_publish_candidate_entries): walks
    // the smallest set among nonlocal_overlay, (dirty_names U refreshed_globals),
    // and (when scope is None) global_bindings. Initialized module-top-level
    // var/val globals carry no scope and no global_bindings entry, and
    // function-local writes do not enter nonlocal_overlay, so both scan 0
    // entries per call.
    let changed = env
        .bound_publish_candidate_entries()
        .filter(|(name, _)| !env.is_refreshed_global(name))
        .filter_map(|(name, value)| {
            env.global_binding(name)
                .map(|(owner, source_name)| (owner, source_name, value.clone()))
        })
        .collect::<Vec<_>>();
    if changed.is_empty() {
        return;
    }
    crate::perf_counters::bump(
        &crate::perf_counters::PUBLISH_GLOBALS_PUBLISHED,
        changed.len() as u64,
    );
    for (owner, name, value) in &changed {
        set_owned_global(owner, name, value.clone(), false);
    }
    MODULE_GLOBALS.with(|cell| {
        let mut globals = cell.borrow_mut();
        for (_, name, value) in changed {
            globals.insert(name, value);
        }
    });
}

/// Make a frame see the current live globals: O(1) scope re-point, plus a
/// refresh of any stale global copy sitting in the frame's own overlay.
pub(crate) fn refresh_live_bound_globals(env: &mut Env) {
    if env.scope().is_some() {
        env.refresh_scope(owned_globals_snapshot());
    }
    if !env.has_bound_publish_candidates() {
        return;
    }
    // Same set the superset walk produced, off the bound publish candidates
    // (see CowEnv::bound_publish_candidate_entries).
    let stale = env
        .bound_publish_candidate_entries()
        .filter_map(|(name, _)| env.global_binding(name))
        .collect::<HashSet<_>>();
    for (owner, name) in stale {
        if let Some(value) = owned_global(&owner, &name) {
            env.refresh_bound_global(&owner, &name, value);
        }
    }
}

pub(crate) fn sync_live_bound_globals(local_env: &Env, outer_env: &mut Env) {
    publish_live_bound_globals(local_env);
    if outer_env.scope().is_some() {
        outer_env.refresh_scope(owned_globals_snapshot());
    }
    let mut packets = local_env
        .forwarded_globals()
        .map(|((owner, name), value)| ((Arc::clone(owner), name.clone()), value.clone()))
        .collect::<HashMap<_, _>>();
    for (local_name, _) in local_env.bound_publish_candidate_entries() {
        let Some((owner, source_name)) = local_env.global_binding(local_name) else {
            continue;
        };
        if let Some(value) = owned_global(&owner, &source_name) {
            packets.insert((owner, source_name), value);
        }
    }
    let caller_owner = CURRENT_EXEC_MODULE.with(|cell| cell.borrow().clone());
    for ((owner, name), _) in packets {
        let Some(value) = owned_global(&owner, &name) else {
            continue;
        };
        let refreshed = outer_env.refresh_bound_global(&owner, &name, value.clone());
        if caller_owner.as_ref() != Some(&owner) || !refreshed {
            outer_env.forward_globals(owner, [(name, value)]);
        }
    }
}

/// The caller released its store snapshot for the callee's lifetime. It is
/// re-pointed here AFTER the store writes below — never before: a snapshot
/// taken first would share the owner map with the store, and the write's
/// `Arc::make_mut` would then copy every global of that owner
/// (tests/interpreter_call_env_o_args.rs caught exactly that ordering).
pub(crate) fn sync_owned_captured_globals(func: &FunctionDef, local_env: &Env, outer_env: &mut Env) {
    sync_globals_of_module(function_module_owner(func), &func.params, local_env, outer_env);
}

/// [`sync_owned_captured_globals`] for a frame of module `owner` with `params`.
fn sync_globals_of_module(owner: Option<Arc<str>>, params: &[Parameter], local_env: &Env, outer_env: &mut Env) {
    let caller_owner = CURRENT_EXEC_MODULE.with(|cell| cell.borrow().clone());
    let owner = owner.or_else(|| local_env.scope().map(|scope| Arc::clone(scope.owner())));
    let Some(owner) = owner.or_else(|| caller_owner.clone()) else {
        if outer_env.scope().is_some() {
            outer_env.refresh_scope(owned_globals_snapshot());
        }
        return;
    };
    if !owner_has_globals(&owner) {
        if outer_env.scope().is_some() {
            outer_env.refresh_scope(owned_globals_snapshot());
        }
        return;
    }
    let mut changed = Vec::new();
    let mut live_for_caller = Vec::new();
    // Candidate-driven (see CowEnv::publish_candidate_entries): the `is_local`
    // half of this filter is now structural, so the walk is O(names written or
    // synced), not O(callee frame width).
    for (local_name, value) in local_env.publish_candidate_entries() {
        if params.iter().any(|param| param.name == *local_name) {
            continue;
        }
        let (target_owner, target_name) = local_env
            .global_binding(local_name)
            .unwrap_or_else(|| (Arc::clone(&owner), local_name.clone()));
        let Some(current) = owned_global(&target_owner, &target_name) else {
            continue;
        };
        if local_env.is_refreshed_global(local_name) {
            live_for_caller.push((target_owner, target_name, current));
        } else {
            let entry = (target_owner, target_name, value.clone());
            changed.push(entry.clone());
            live_for_caller.push(entry);
        }
    }
    for (target_owner, target_name, value) in &changed {
        set_owned_global(target_owner, target_name, value.clone(), false);
    }
    // Mirror mutated owned globals into the shared flat MODULE_GLOBALS. Deferred
    // lazy imports keep each module's globals in MODULE_GLOBALS_BY_OWNER, but a
    // cross-module read of an *imported/exported* global (e.g. the AST arena
    // `expr_tag` defined in compiler.core.ast_expr and read from the desugar and
    // MIR modules) resolves a bare identifier through the flat MODULE_GLOBALS
    // fallback. That flat entry is only seeded with the owner's *initial* value
    // at module-load time, so subsequent growth of an exported array was invisible
    // across the module boundary and indexing it read length 0 -> "array index out
    // of bounds". Keeping the flat map in step with the owner map restores the
    // shared-global liveness the pre-defer flat model had, while per-owner reads
    // (env / MODULE_GLOBALS_BY_OWNER) still take precedence so same-named private
    // globals stay isolated.
    if !changed.is_empty() {
        MODULE_GLOBALS.with(|cell| {
            let mut globals = cell.borrow_mut();
            for (_, name, value) in &changed {
                globals.insert(name.clone(), value.clone());
            }
        });
    }
    // Store writes are done: now the caller may hold a snapshot again. It
    // reads every live global through the re-pointed scope; only stale copies
    // in its overlay still need the explicit refresh below.
    if outer_env.scope().is_some() {
        outer_env.refresh_scope(owned_globals_snapshot());
    }
    let Some(caller_owner) = caller_owner else {
        return;
    };
    let mut forwarded = local_env
        .forwarded_globals()
        .map(|((owner, name), value)| ((Arc::clone(owner), name.clone()), value.clone()))
        .collect::<HashMap<_, _>>();
    for (target_owner, name, value) in live_for_caller {
        forwarded.insert((target_owner, name), value);
    }
    let mut refreshed = Vec::new();
    for ((entry_owner, name), fallback) in forwarded {
        let value = owned_global(&entry_owner, &name).unwrap_or(fallback);
        if entry_owner == caller_owner {
            if !outer_env.is_local(&name) {
                refreshed.push((name, value));
            } else {
                outer_env.forward_globals(entry_owner, [(name, value)]);
            }
        } else {
            outer_env.refresh_bound_global(&entry_owner, &name, value.clone());
            outer_env.forward_globals(entry_owner, [(name, value)]);
        }
    }
    let through_scope = outer_env.scope().is_some();
    let refreshed = refreshed
        .into_iter()
        .filter(|(name, _)| !through_scope || outer_env.has_overlay_entry(name))
        .collect::<Vec<_>>();
    outer_env.refresh_globals(refreshed);
}

fn mark_pattern_locals(pattern: &Pattern, env: &mut Env) {
    visit_pattern_binding_names(pattern, &mut |name| env.mark_local(name.to_owned()));
}

pub(crate) fn mark_nodes_locals(nodes: &[Node], env: &mut Env) {
    for node in nodes {
        match node {
            Node::Let(stmt) => mark_pattern_locals(&stmt.pattern, env),
            Node::Const(stmt) => env.mark_local(stmt.name.clone()),
            Node::Static(stmt) => env.mark_local(stmt.name.clone()),
            Node::Function(def) => env.mark_local(def.name.clone()),
            Node::Struct(def) => env.mark_local(def.name.clone()),
            Node::Class(def) => env.mark_local(def.name.clone()),
            Node::Enum(def) => env.mark_local(def.name.clone()),
            Node::Newtype(def) => env.mark_local(def.name.clone()),
            _ => {}
        }
    }
}

fn mark_block_locals(block: &Block, env: &mut Env) {
    mark_nodes_locals(&block.statements, env);
}

static INTERPRETER_CALL_TRACE: LazyLock<Option<String>> =
    LazyLock::new(|| std::env::var("SIMPLE_INTERPRETER_CALL_TRACE").ok());

pub(crate) fn is_call_trace_active() -> bool {
    INTERPRETER_CALL_TRACE.is_some()
}

fn trace_interpreter_call_enter(func: &FunctionDef) -> Option<Instant> {
    let filter = INTERPRETER_CALL_TRACE.as_deref()?;
    if filter == "1" || filter == "all" || func.name.contains(filter) {
        if func.name == "empty" {
            let key = func as *const FunctionDef as usize;
            let owner = FUNCTION_MODULE_OWNER.with(|cell| cell.borrow().get(&key).cloned());
            let params = func
                .params
                .iter()
                .map(|param| param.name.as_str())
                .collect::<Vec<_>>()
                .join(",");
            eprintln!(
                "[interp-call] enter {} owner={} params=[{}] static={}",
                func.name,
                owner.as_deref().unwrap_or("<unknown>"),
                params,
                func.is_static
            );
        } else {
            eprintln!("[interp-call] enter {}", func.name);
        }
        Some(Instant::now())
    } else {
        None
    }
}

fn trace_interpreter_call_exit(start: Option<Instant>, name: &str, status: &str) {
    if let Some(start) = start {
        eprintln!(
            "[interp-call] exit {name} status={status} elapsed_ms={}",
            start.elapsed().as_millis()
        );
    }
}

fn is_driver_stub_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, .. } => {
            if let Expr::Identifier(name) = callee.as_ref() {
                matches!(name.as_str(), "pass_todo" | "pass_do_nothing" | "pass_dn" | "todo")
            } else {
                false
            }
        }
        Expr::Identifier(name) => matches!(name.as_str(), "pass_todo" | "pass_do_nothing" | "pass_dn" | "todo"),
        _ => false,
    }
}

fn is_driver_stub_body(body: &Block) -> bool {
    match body.statements.as_slice() {
        [] => true,
        [Node::Pass(_)] => true,
        [Node::Expression(expr)] => is_driver_stub_expr(expr),
        _ => false,
    }
}

fn driver_manifest_attr(func: &FunctionDef) -> Option<&Attribute> {
    func.attributes
        .iter()
        .find(|attr| attr.name == "driver" || attr.name == "native_lib")
}

fn driver_attr_arg(func: &FunctionDef, key: &str, fallback_idx: usize) -> Option<Expr> {
    let attr = driver_manifest_attr(func)?;
    if let Some(named) = &attr.named_args {
        for (name, value) in named {
            if name == key {
                return Some(value.clone());
            }
        }
    }
    attr.args.as_ref()?.get(fallback_idx).cloned()
}

fn driver_ops_arg(func: &FunctionDef) -> Option<Expr> {
    let attr = driver_manifest_attr(func)?;
    let named = attr.named_args.as_ref()?;
    named
        .iter()
        .find_map(|(name, value)| if name == "ops" { Some(value.clone()) } else { None })
}

fn positional_arg(value: Expr, span: simple_parser::Span) -> Argument {
    Argument {
        name: None,
        value,
        span,
        label: None,
    }
}

fn synthetic_driver_registration_body(func: &FunctionDef, ops_expr: Expr) -> Block {
    let span = func.span;
    let is_native_lib = driver_manifest_attr(func).is_some_and(|attr| attr.name == "native_lib");
    let version_fallback_idx = if is_native_lib { 1 } else { 3 };
    let version_expr =
        driver_attr_arg(func, "version", version_fallback_idx).unwrap_or_else(|| Expr::String("0.1".to_string()));
    let manifest_call = if is_native_lib {
        Expr::MethodCall {
            receiver: Box::new(Expr::Identifier("DriverManifest".to_string())),
            method: "for_native_lib".to_string(),
            args: vec![
                positional_arg(Expr::String(func.name.clone()), span),
                positional_arg(version_expr, span),
            ],
            generic_args: vec![],
        }
    } else {
        let class_expr = driver_attr_arg(func, "class", 0)
            .or_else(|| driver_attr_arg(func, "dclass", 0))
            .unwrap_or(Expr::Integer(0));
        let vendor_expr = driver_attr_arg(func, "vendor", 1).unwrap_or(Expr::Integer(0));
        let device_expr = driver_attr_arg(func, "device", 2)
            .or_else(|| driver_attr_arg(func, "devices", 2))
            .unwrap_or_else(|| Expr::Array(vec![]));

        Expr::MethodCall {
            receiver: Box::new(Expr::Identifier("DriverManifest".to_string())),
            method: "for_driver".to_string(),
            args: vec![
                positional_arg(Expr::String(func.name.clone()), span),
                positional_arg(version_expr, span),
                positional_arg(class_expr, span),
                positional_arg(vendor_expr, span),
                positional_arg(device_expr, span),
            ],
            generic_args: vec![],
        }
    };
    let register_call = Expr::Call {
        callee: Box::new(Expr::Identifier("register_static_driver".to_string())),
        args: vec![
            positional_arg(Expr::Identifier("m".to_string()), span),
            positional_arg(Expr::Identifier("ops".to_string()), span),
        ],
    };

    Block {
        span,
        statements: vec![
            Node::Let(LetStmt {
                span,
                pattern: Pattern::Identifier("m".to_string()),
                ty: None,
                value: Some(manifest_call),
                mutability: Mutability::Immutable,
                storage_class: StorageClass::Auto,
                is_ghost: false,
                is_suspend: false,
            }),
            Node::Let(LetStmt {
                span,
                pattern: Pattern::Identifier("ops".to_string()),
                ty: None,
                value: Some(ops_expr),
                mutability: Mutability::Immutable,
                storage_class: StorageClass::Auto,
                is_ghost: false,
                is_suspend: false,
            }),
            Node::Return(ReturnStmt {
                span,
                value: Some(register_call),
            }),
        ],
    }
}

// Only skip extended binding marks for ordinary scalar bodies. Other syntax,
// including closures and delayed evaluation, may consume or capture the marks.
// Limit classification work on large functions; those keep normal tracking.
fn scalar_body(block: &Block, budget: &mut u8) -> bool {
    use simple_parser::ast::{BinOp, Expr, Node, Pattern, UnaryOp};
    fn scalar_expr(expr: &Expr, budget: &mut u8) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match expr {
            Expr::Integer(_)
            | Expr::Float(_)
            | Expr::TypedInteger(..)
            | Expr::TypedFloat(..)
            | Expr::Bool(_)
            | Expr::String(_)
            | Expr::Identifier(_) => true,
            Expr::Binary { op, left, right } => {
                matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Mod
                        | BinOp::Eq
                        | BinOp::NotEq
                        | BinOp::Lt
                        | BinOp::Gt
                        | BinOp::LtEq
                        | BinOp::GtEq
                        | BinOp::And
                        | BinOp::Or
                ) && scalar_expr(left, budget)
                    && scalar_expr(right, budget)
            }
            Expr::Unary {
                op: UnaryOp::Neg | UnaryOp::Not | UnaryOp::BitNot,
                operand,
            } => scalar_expr(operand, budget),
            Expr::FieldAccess { receiver, .. } => scalar_expr(receiver, budget),
            Expr::MethodCall { receiver, args, .. } => args.is_empty() && scalar_expr(receiver, budget),
            Expr::Call { callee, args } => {
                matches!(callee.as_ref(), Expr::Identifier(n) if n == "print" || n == "println")
                    && args.iter().all(|arg| scalar_expr(&arg.value, budget))
            }
            _ => false,
        }
    }
    block.statements.iter().all(|node| {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match node {
            Node::Expression(expr) => scalar_expr(expr, budget),
            Node::Return(stmt) => stmt.value.as_ref().is_none_or(|expr| scalar_expr(expr, budget)),
            Node::Let(stmt) => {
                matches!(&stmt.pattern, Pattern::Identifier(_) | Pattern::MutIdentifier(_))
                    && stmt.value.as_ref().is_some_and(|expr| scalar_expr(expr, budget))
            }
            Node::Assignment(stmt) => matches!(&stmt.target, Expr::Identifier(_)) && scalar_expr(&stmt.value, budget),
            Node::While(stmt) => {
                stmt.let_pattern.is_none()
                    && stmt.invariants.is_empty()
                    && scalar_expr(&stmt.condition, budget)
                    && scalar_body(&stmt.body, budget)
            }
            _ => false,
        }
    })
}

fn effective_function_body(func: &FunctionDef) -> Option<Block> {
    if is_driver_stub_body(&func.body) {
        driver_ops_arg(func).map(|ops_expr| synthetic_driver_registration_body(func, ops_expr))
    } else {
        None
    }
}

/// Order the already bound arguments by declaration for the runtime ABI.
fn runtime_call_args(func: &FunctionDef, bound: &HashMap<String, Value>, local_env: &Env)
    -> Result<Vec<Value>, CompileError>
{
    let mut values = Vec::with_capacity(func.params.len());
    for param in &func.params {
        let value = match bound.get(&param.name) {
            Some(value) => Some(value),
            None if param.name == "self" => local_env.get("self"),
            None => None,
        }.ok_or_else(|| CompileError::runtime(format!(
            "unbound parameter '{}' for runtime declaration '{}'", param.name, func.name
        )))?;
        if param.variadic {
            let Value::Tuple(items) = value else {
                return Err(CompileError::runtime(format!("invalid variadic binding for '{}'", param.name)));
            };
            values.extend(items.iter().cloned().map(unwrap_aggregate_borrow));
        } else {
            values.push(unwrap_aggregate_borrow(value.clone()));
        }
    }
    Ok(values)
}

/// Execute a function body with bound arguments in a local environment.
///
/// This helper consolidates the common pattern of:
/// 1. Inserting bound arguments into local environment
/// 2. Executing the function body
/// 3. Validating the return type
/// 4. Wrapping in Promise if async
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn execute_function_body(
    func: &FunctionDef,
    bound_args: HashMap<String, Value>,
    local_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    wrap_async: bool,
) -> Result<Value, CompileError> {
    // Coverage tracking - enabled via SIMPLE_COVERAGE env var.
    //
    // This is the SINGLE choke point every interpreted function body passes
    // through, so it is the only place the collector's `functions` section can
    // see instance-method dispatch. The recording used to live in the three
    // `exec_function*_inner` helpers plus the writeback variant, all of which
    // are plain-call paths; `exec_function_with_values_and_self` (class/enum
    // method dispatch), `exec_function_with_captured_env` (closures/lambdas),
    // `interpreter_control::exec_method_body` (with-statement + `call_method_if_exists`)
    // and `interpreter_method::special::execution::exec_function_with_self_return`
    // (mutating-self dispatch) all reach a body WITHOUT going through them, so
    // a `me name()` body never entered the map and the reporter's
    // called-function gate scored it 0 however thoroughly it was tested. See
    // the KNOWN CAP note in src/app/test_runner_new/test_runner_single.spl.
    //
    // Recording here rather than at each entry point is also what keeps the
    // call counts honest: every one of those entry points funnels into exactly
    // one `execute_function_body` call, so moving the hook down (and deleting
    // the four upstream copies) preserves the previous counts exactly instead
    // of double-counting the paths that already recorded.
    // Per-call phase timers (SIMPLE_PERF_COUNTERS=1): everything before the
    // body's locals are marked, the marking walk, the body, and the restore
    // epilogue. Off: one atomic load each, no clock read.
    let body_prelude_start = crate::perf_counters::phase_start();
    crate::perf_counters::bump(&crate::perf_counters::BODY_CALLS, 1);
    clear_param_forwards();
    if let Some(cov) = crate::coverage::get_global_coverage() {
        cov.lock().unwrap().record_function_call(&func.name);
    }
    // Big-alloc attribution: name the interpreted function on a TLS stack so an
    // oversized-allocation report can say WHICH .spl function's loop allocated.
    // No-op (one cached-bool branch) unless the guard is enabled.
    let _mem_frame = crate::mem_trace::InterpFrame::enter(&func.name);
    // SIGPROF sampler frame (SIMPLE_INTERP_SAMPLE=1), default OFF.
    let _sample_frame = crate::interpreter::sampler::Frame::enter(&func.name);

    // Stack overflow detection: push depth, auto-pop on drop
    let _depth_guard = crate::interpreter::push_call_depth(&func.name)?;

    // Save current CONST_NAMES and IMMUTABLE_VARS, clear for function scope
    // Use std::mem::take to swap+clear in one step (avoids clone allocation)
    let saved_const_names = CONST_NAMES.with(|cell| {
        let mut r = cell.borrow_mut();
        if r.is_empty() {
            HashSet::new()
        } else {
            std::mem::take(&mut *r)
        }
    });
    let saved_immutable_vars = IMMUTABLE_VARS.with(|cell| {
        let mut r = cell.borrow_mut();
        if r.is_empty() {
            HashSet::new()
        } else {
            std::mem::take(&mut *r)
        }
    });
    if let Some(traced) = crate::interpreter::const_trace_target() {
        if saved_const_names.contains(traced) {
            eprintln!(
                "[const-trace] fnexec:take fn={} saved-set-contains={}",
                func.name, traced
            );
        }
    }

    // Track which module's function is currently executing (innermost frame),
    // used only to break ties in unqualified same-name/same-arity overload
    // resolution (see `select_overload` in interpreter_call/mod.rs). If this
    // function has no recorded owner (e.g. a lambda), leave the inherited
    // value from the caller's frame untouched rather than clearing it.
    let func_owner_module = function_module_owner(func);
    let saved_exec_module = CURRENT_EXEC_MODULE.with(|cell| {
        let mut current = cell.borrow_mut();
        let saved = current.clone();
        if let Some(owner) = &func_owner_module {
            *current = Some(Arc::clone(owner));
        }
        saved
    });
    // Lexical caller for the private-fn call rule: an owned named function is
    // its own caller (drop any enclosing closure's origin); an owner-less one
    // (a nested `fn` value) is where it was written, as stamped on the env it
    // captured. A fresh/flat-path env carries no stamp, so it stays strict.
    let _closure_origin = if func_owner_module.is_none() {
        crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(local_env)
    } else {
        crate::interpreter::interpreter_module::ClosureOriginGuard::enter(None)
    };
    // COVERAGE: expression-level decision sites (if-expressions, standalone
    // `and`/`or`) anchor on the function that owns them; follows the same
    // owner rule as CURRENT_EXEC_MODULE (lambdas inherit). Off: no work.
    let saved_cov_anchor = if func_owner_module.is_some() && crate::interpreter::is_coverage_enabled() {
        Some(crate::interpreter::swap_fn_anchor((
            func.span.line as u32,
            func.span.column as u32,
        )))
    } else {
        None
    };
    if simple_runtime::value::heap::rt_mem_attr_enabled() != 0 {
        if let Some(owner) = &func_owner_module {
            simple_runtime::value::heap::set_current_owner(owner.as_ref());
        }
    }

    // Check if this is an immutable fn method (has self but not is_me_method)
    // Save and set IN_IMMUTABLE_FN_METHOD flag in single borrow
    let is_method_with_self = local_env.contains_key("self") || bound_args.contains_key("self");
    let is_immutable_fn_method = is_method_with_self && !func.is_me_method;
    let saved_in_immutable_fn = IN_IMMUTABLE_FN_METHOD.with(|cell| {
        let mut flag = cell.borrow_mut();
        let saved = *flag;
        *flag = is_immutable_fn_method;
        saved
    });

    let synthetic_body = effective_function_body(func);
    let body = synthetic_body.as_ref().unwrap_or(&func.body);
    let previous_tracking = local_env.track_array_provenance;
    local_env.track_array_provenance = func.contract.is_some() || func.bounds_block.is_some()
        || func.params.iter().any(|param| matches!(param.ty.as_ref(), Some(Type::Array { .. })))
        || !scalar_body(body, &mut 64);
    for param in &func.params {
        // An explicitly spelled but untyped self parameter still derives its
        // type from the selected impl, not from the widthless runtime Int.
        let implicit_self_width = if param.name == "self" && param.ty.is_none() {
            local_env.declared_int_width("self")
        } else {
            None
        };
        let resolved_param_ty = param
            .ty
            .as_ref()
            .map(crate::interpreter::resolve_declared_type_alias);
        // `fn f(x: i32)`: the parameter's declared narrow width is its static
        // receiver type for `x.m()` trait dispatch (see `CowEnv::declared_int_widths`).
        let width = if local_env.track_array_provenance {
            Env::declared_binding_mark_of(resolved_param_ty.as_ref())
        } else {
            Env::declared_scalar_mark_of(resolved_param_ty.as_ref())
        }.or(implicit_self_width);
        let narrow_slot_ty = resolved_param_ty
            .as_ref()
            .filter(|ty| crate::interpreter::should_record_declared_slot_type(ty))
            .cloned();
        local_env.mark_local_with_width(param.name.as_str(), width);
        local_env.set_declared_slot_type(param.name.as_str(), narrow_slot_ty);
        if local_env.track_array_provenance && width.is_none() {
            let owner = match resolved_param_ty.as_ref() {
                Some(Type::Simple(name)) => classes.get(name),
                None if param.name == "self" && is_method_with_self => local_env
                    .get("self").and_then(Value::aggregate_class).and_then(|name| classes.get(name)),
                _ => None,
            };
            if let Some(class) = owner {
                local_env.record_binding_class(&param.name, class);
            }
        }
        if param_is_borrow_mut(param) {
            local_env.insert(crate::interpreter::place::borrow_param_marker(&param.name), Value::Nil);
        }
    }

    // Insert bound arguments into environment
    let runtime_call = crate::hir::lower::module_lowering::ast_extern_runtime_target(func)
        .map(|symbol| (symbol, runtime_call_args(func, &bound_args, local_env)));
    // Whether this body runs as a method (`self` bound by the method executor
    // before the call), decided before the arguments are inserted.
    let method_receiver_bound = local_env.contains_key(METHOD_SELF);
    for (name, val) in bound_args {
        if matches!(val, Value::BorrowMut(_)) {
            local_env.insert(crate::interpreter::place::borrow_param_marker(&name), val.clone());
        }
        local_env.insert(name, unwrap_aggregate_borrow(val));
    }

    // Generator function support: set up GENERATOR_YIELDS before execution
    if func.is_generator {
        GENERATOR_YIELDS.with(|cell| *cell.borrow_mut() = Some(Vec::new()));
    }

    crate::perf_counters::phase_end(&crate::perf_counters::BODY_NS_PRELUDE, body_prelude_start);
    let mark_start = crate::perf_counters::phase_start();
    if runtime_call.is_none() {
        mark_block_locals(body, local_env);
    }
    crate::perf_counters::phase_end(&crate::perf_counters::BODY_NS_MARK_LOCALS, mark_start);

    // Execute function body - handle result manually to ensure flag restoration
    let _generic_bindings = enter_generic_type_bindings(func, local_env, classes);
    let _fn_return_guard = crate::interpreter::push_current_fn_return_type(func.return_type.clone());
    let _expected_target_guard = crate::interpreter::push_expected_target_type(None);
    let param_frame = if runtime_call.is_none() {
        open_param_replacement_frame(func, local_env, classes, method_receiver_bound)
    } else {
        None
    };
    let exec_start = crate::perf_counters::phase_start();
    let exec_result = if let Some((symbol, args)) = runtime_call {
        args.and_then(|values| crate::interpreter::interpreter_extern::call_runtime_symbol_with_values(
            &symbol, &values, local_env, functions, classes, enums, impl_methods,
        )).map(|value| (Control::Return(value), None))
    } else {
        crate::interpreter::exec_block_fn_with_target(
            body, local_env, functions, classes, enums, impl_methods, func.return_type.clone(),
        )
    };
    local_env.track_array_provenance = previous_tracking;
    // `?` and arm-return exits become ordinary return values below, so the
    // caller writes back after them exactly as after a normal return.
    let completed = matches!(
        exec_result,
        Ok(_) | Err(CompileError::TryError(_) | CompileError::ArmReturn(_))
    );
    // Forwards are only ever this body's own: an inner body's unconsumed
    // forwards are dropped here, never read by this body's caller.
    clear_param_forwards();
    if let Some(frame) = param_frame {
        close_param_replacement_frame(frame, local_env, completed);
    }
    crate::perf_counters::phase_end(&crate::perf_counters::BODY_NS_EXEC_BLOCK, exec_start);
    let epilogue_start = crate::perf_counters::phase_start();

    // ALWAYS restore flags before handling the result to avoid flag leaking on error
    IN_IMMUTABLE_FN_METHOD.with(|cell| *cell.borrow_mut() = saved_in_immutable_fn);
    if let Some(traced) = crate::interpreter::const_trace_target() {
        let live_has = CONST_NAMES.with(|cell| cell.borrow().contains(traced));
        if live_has || saved_const_names.contains(traced) {
            eprintln!(
                "[const-trace] fnexec:restore fn={} live-had={} restoring-to-contains={}",
                func.name,
                live_has,
                saved_const_names.contains(traced)
            );
        }
    }
    CONST_NAMES.with(|cell| {
        if !saved_const_names.is_empty() || !cell.borrow().is_empty() {
            *cell.borrow_mut() = saved_const_names;
        }
    });
    IMMUTABLE_VARS.with(|cell| {
        if !saved_immutable_vars.is_empty() || !cell.borrow().is_empty() {
            *cell.borrow_mut() = saved_immutable_vars;
        }
    });
    if simple_runtime::value::heap::rt_mem_attr_enabled() != 0 {
        if let Some(owner) = &saved_exec_module {
            simple_runtime::value::heap::set_current_owner(owner.as_ref());
        }
    }
    CURRENT_EXEC_MODULE.with(|cell| *cell.borrow_mut() = saved_exec_module);
    if let Some(anchor) = saved_cov_anchor {
        crate::interpreter::swap_fn_anchor(anchor);
    }

    // Generator function: collect yields and return GeneratorValue
    if func.is_generator {
        let yields = GENERATOR_YIELDS.with(|cell| cell.borrow_mut().take().unwrap_or_default());
        let gen = GeneratorValue::new_with_values(yields);
        return Ok(Value::Generator(gen));
    }

    // Now extract result, potentially returning error.
    // The ORIGIN of the value is tracked alongside it: a body that produced no
    // value at all must not first be laundered into `Value::Nil` (and then, for
    // an optional return type, into `Option::None`). Only a UNIT contract may
    // fall through without a value; every other contract fails closed with
    // E-SFFI-016. Bug:
    // doc/08_tracking/bug/sffi_non_optional_fallthrough_fabricates_nil_2026-08-21.md
    let return_contract = sffi_return_contract(func.return_type.as_ref());
    let (return_origin, extracted) = match exec_result {
        Ok((Control::Return(v), _)) => (
            if matches!(v, Value::Nil) {
                SffiReturnOrigin::ExplicitOptionalNone
            } else {
                SffiReturnOrigin::ExplicitReturn
            },
            Some(v),
        ),
        Ok((_, Some(v))) => (SffiReturnOrigin::TailValue, Some(v)),
        Ok((_, None)) => (
            if matches!(return_contract, SffiReturnContract::Unit) {
                SffiReturnOrigin::UnitFallthrough
            } else {
                SffiReturnOrigin::MissingReturn
            },
            None,
        ),
        Err(CompileError::TryError(val) | CompileError::ArmReturn(val)) => (SffiReturnOrigin::ForeignRawResult, Some(*val)),
        Err(e) => return Err(e),
    };
    let result = match extracted {
        Some(value) => value,
        None => validate_sffi_return_contract(&func.name, func.return_type.as_ref(), return_origin, None)?,
    };

    // Auto-wrap return value in Some() when the declared return type is T? (Optional)
    // and the actual return value is not already an Option enum.
    // This handles `fn f() -> i32?: return 42` without explicit `return Some(42)`.
    //
    // EXCEPTION: `-> any?`. For a dynamically-typed optional return there is no
    // static call-site unwrap (the `any` erases the type info that drives the
    // Some-unwrap for concrete `T?`), so wrapping delivers a raw Option enum to
    // the caller ("cannot convert enum to float", `as i64` == 0). For `any?`,
    // nil itself is the none sentinel: pass values and nil through untouched.
    // Bugs: doc/08_tracking/bug/free_fn_optional_wrap_2026-06-26.md,
    // doc/08_tracking/bug/llm_caret_json_parse_nil_contract_and_any_option_wrap_2026-08-25.md
    let optional_inner_is_any = matches!(
        &func.return_type,
        Some(Type::Optional(inner)) if matches!(inner.as_ref(), Type::Simple(name) if name == "any")
    );
    let result = if optional_inner_is_any {
        result
    } else if matches!(func.return_type, Some(Type::Optional(_))) {
        match &result {
            Value::Enum { enum_name, .. } if enum_name == "Option" => result,
            Value::Nil => Value::Enum {
                enum_name: "Option".to_string(),
                variant: "None".to_string(),
                payload: None,
            },
            _ => {
                // WRITE side of the enum-payload provenance diagnostic
                // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1): the implicit
                // `T -> Option<T>` wrap on a function return, the exact shape
                // behind `emit_call() -> LocalId?`.
                crate::interpreter::note_enum_payload_function("fn-return-some-wrap", "Option", "Some", 0, &result);
                Value::Enum {
                    enum_name: "Option".to_string(),
                    variant: "Some".to_string(),
                    payload: Some(Box::new(result)),
                }
            }
        }
    } else if let (
        Some(rt),
        Value::Enum {
            enum_name,
            variant,
            payload,
        },
    ) = (&func.return_type, &result)
    {
        // Symmetric counterpart to the auto-wrap above. When `-> T?` functions
        // Some-wrap their plain returns, callers that funnel that value into a
        // CONCRETE non-Optional return — e.g. `fn require() -> T:
        //   val v = get_opt(); if v != nil: return v` — would otherwise return
        // `Some(v)` where a bare `T` is declared, and any field/method access on
        // the result fails with "… on Option". Unwrap Some(x) -> x when the
        // declared return type is a concrete non-Option type. Only `Some` is
        // unwrapped; `None` against a concrete return type is left for the
        // existing return-type validation to flag.
        if enum_name == "Option" && variant == "Some" && return_type_unwraps_option_some(rt) {
            match payload {
                Some(inner) => (**inner).clone(),
                None => result,
            }
        } else {
            result
        }
    } else {
        result
    };

    // Validate the full return contract (total, not unit-only).
    let result = validate_sffi_return_contract(&func.name, func.return_type.as_ref(), return_origin, Some(result))?;
    // A declared narrow/unsigned/float scalar return (`-> i32`, `-> u8`,
    // `-> u64`, `-> f32`) must wrap/coerce at the return boundary so direct
    // expression use matches binding to a `val`.
    let result = crate::interpreter::coerce_to_declared_signed_type(result, func.return_type.as_ref());
    let result = crate::interpreter::coerce_to_declared_unsigned(result, func.return_type.as_ref());
    let result = crate::interpreter::coerce_to_declared_float(result, func.return_type.as_ref());

    // Wrap in a ready future if async and requested. When the program has
    // the std.async Future class this builds the Future.from_value shape;
    // otherwise it falls back to the legacy Promise wrap.
    let result = if wrap_async && is_async_function(func) {
        wrap_async_result(result, classes.contains_key("Future"))
    } else {
        result
    };

    crate::perf_counters::phase_end(&crate::perf_counters::BODY_NS_EPILOGUE, epilogue_start);
    Ok(result)
}

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn exec_function(
    func: &FunctionDef,
    args: &[Argument],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_ctx: Option<(&str, &Arc<HashMap<String, Value>>)>,
) -> Result<Value, CompileError> {
    super::reject_accessor_args(&func.name, &func.params, args, outer_env, functions, classes, enums)?;
    with_effect_check!(func, {
        exec_function_inner(func, args, outer_env, functions, classes, enums, impl_methods, self_ctx)
    })
}

pub(crate) fn exec_function_with_values(
    func: &FunctionDef,
    args: &[Value],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    with_effect_check!(func, {
        exec_function_with_values_inner(func, args, outer_env, functions, classes, enums, impl_methods, None)
    })
}

/// `exec_function_with_values` for a UFCS call `recv.f(args)` of a free
/// function, plus the value the method-call site must publish to the
/// receiver's place so the call matches the direct call `f(recv, args)`
/// (`write_back_mutable_arguments`' identifier arm):
/// * parameter 0 writes back (`param_writes_back`: free `me` receiver or
///   `mut`) -> its final value;
/// * otherwise a by-value value-type struct or enum receiver -> the caller's
///   value with the callee's container handles merged in
///   (`merge_shared_collection_fields`), so `b.items.push(v)` inside
///   `fn add(b: B, v)` reaches the caller as it does for `add(b, v)`;
/// * otherwise a reference container (array, dict, class object) -> the
///   final value; anything else -> `None`.
/// Bugs: doc/08_tracking/bug/seed_ufcs_free_me_receiver_write_dropped_2026-12-15.md
pub(crate) fn exec_ufcs_function_with_values(
    func: &FunctionDef,
    args: &[Value],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Value, Option<Value>), CompileError> {
    let Some(first) = func.params.first() else {
        return exec_function_with_values(func, args, outer_env, functions, classes, enums, impl_methods)
            .map(|v| (v, None));
    };
    let writes_back = param_writes_back(func, first, SelfMode::IncludeSelf) || param_is_borrow_mut(first);
    let mut receiver_out = None;
    let result = with_effect_check!(func, {
        exec_function_with_values_inner(
            func,
            args,
            outer_env,
            functions,
            classes,
            enums,
            impl_methods,
            Some(&mut receiver_out),
        )
    })?;
    let Some(final_recv) = receiver_out else {
        return Ok((result, None));
    };
    if writes_back {
        return Ok((result, Some(peel_borrow_mut(&final_recv))));
    }
    let publish = match args.first() {
        Some(caller) if is_value_type_struct(caller, classes) || matches!(caller, Value::Enum { .. }) => {
            let mut merged = caller.clone();
            merge_shared_collection_fields(&mut merged, &final_recv).then_some(merged)
        }
        Some(_)
            if matches!(
                final_recv,
                Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Object { .. } | Value::Tuple(_)
            ) =>
        {
            Some(final_recv)
        }
        _ => None,
    };
    Ok((result, publish))
}

/// Like `exec_function_with_values`, but also writes mutated `mut`
/// container-typed parameters (Array/Dict/Object/Tuple) back to the caller's
/// bindings — the same write-back `exec_function_inner` performs for the
/// plain single-definition call path (Bug #19's `write_back_mutable_arguments`).
///
/// The unqualified-call overload-resolution path (interpreter_call/mod.rs
/// Priority 4, used whenever `FUNCTION_OVERLOADS[name].len() > 1`) used to
/// call plain `exec_function_with_values` with already-evaluated `Value`s
/// and no caller-side identifier info, so a `mut`-parameter mutation was
/// silently dropped for any call routed through it — including a call to a
/// function with only ONE real definition that happened to be registered
/// twice (e.g. once per module-export unpacking site), which is common for
/// any cross-module `use module.{name}` import. This variant additionally
/// takes the original call-site `Argument` expressions (unevaluated — only
/// used to map a callee parameter back to a caller identifier/field, exactly
/// like `write_back_mutable_arguments`'s normal contract) so the mutation is
/// observed via the same mechanism the non-overloaded path already used. See
/// doc/08_tracking/bug/sspec_it_block_loses_cross_module_class_mutation_2026-07-17.md.
#[allow(clippy::too_many_arguments)] // reason: mirrors exec_function_with_values plus one extra param
pub(crate) fn exec_function_with_values_and_writeback(
    func: &FunctionDef,
    args: Vec<Value>,
    arg_places: Vec<Option<crate::interpreter::place::Place>>,
    original_args: &[Argument],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    with_effect_check!(func, {
        exec_function_with_values_and_writeback_inner(
            func,
            args,
            original_args,
            arg_places,
            outer_env,
            None,
            functions,
            classes,
            enums,
            impl_methods,
        )
    })
}

/// `exec_function_with_captured_env` for arguments the caller has ALREADY
/// evaluated: the closure body runs over `captured_env`, while `original_args`
/// only map parameters back to caller places for write-back (never evaluated
/// again). Used when the unqualified-call overload probe evaluated the
/// arguments and then fell through to an env-bound function value.
/// Bug: seed_call_arg_double_eval_after_overload_probe_2026-11-28.
#[allow(clippy::too_many_arguments)] // reason: mirrors exec_function_with_captured_env with pre-evaluated values
pub(crate) fn exec_function_with_values_and_captured_env(
    func: &FunctionDef,
    args: Vec<Value>,
    arg_places: Vec<Option<crate::interpreter::place::Place>>,
    original_args: &[Argument],
    outer_env: &mut Env,
    captured_env: &Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    with_effect_check!(func, {
        exec_function_with_values_and_writeback_inner(
            func,
            args,
            original_args,
            arg_places,
            outer_env,
            Some(captured_env),
            functions,
            classes,
            enums,
            impl_methods,
        )
    })
}

/// Execute function with already-evaluated Values and self context for method calls
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn exec_function_with_values_and_self(
    func: &FunctionDef,
    args: &[Value],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_ctx: Option<(&str, &Arc<HashMap<String, Value>>)>,
) -> Result<Value, CompileError> {
    with_effect_check!(func, {
        publish_and_repoint(outer_env);
        let mut local_env = captured_env_with_live_globals(func, &Env::new());

        // Set up self context if provided
        if let Some((class_name, fields)) = self_ctx {
            // Check if this is an enum method (fields contains just "self")
            if fields.len() == 1 && fields.contains_key("self") {
                // For enum methods, self should be the enum value directly
                bind_direct_method_self(&mut local_env, class_name, fields.get("self").unwrap().clone());
            } else {
                // For class methods, self is an Object — Arc::clone is O(1)
                local_env.insert(
                    "self".into(),
                    Value::Object {
                        class: class_name.to_string(),
                        fields: Arc::clone(fields),
                    },
                );
            }
        }

        let self_mode = if self_ctx.is_some() {
            SelfMode::SkipSelf
        } else {
            SelfMode::IncludeSelf
        };

        let bound = bind_args_with_values(
            func,
            None,
            args,
            outer_env,
            functions,
            classes,
            enums,
            impl_methods,
            self_mode,
        ).map_err(|e| name_callee(e, func))?;

        outer_env.release_scope();
        let result = execute_function_body(
            func,
            bound,
            &mut local_env,
            functions,
            classes,
            enums,
            impl_methods,
            false,
        );
        // The callee is done executing: drop its snapshot so the sync below
        // writes the store in place instead of copying the owner map.
        local_env.release_scope();
        sync_owned_captured_globals(func, &local_env, outer_env);
        result
    })
}

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn exec_function_with_captured_env(
    func: &FunctionDef,
    args: &[Argument],
    outer_env: &mut Env,
    captured_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    super::reject_accessor_args(&func.name, &func.params, args, outer_env, functions, classes, enums)?;
    with_effect_check!(func, {
        publish_and_repoint(outer_env);
        let mut local_env = captured_env_with_live_globals(func, captured_env);

        let self_mode = SelfMode::IncludeSelf;
        let (bound_args, arg_places) = bind_args_with_places(
            func,
            Some(captured_env),
            args,
            outer_env,
            functions,
            classes,
            enums,
            impl_methods,
            self_mode,
        ).map_err(|e| name_callee(e, func))?;

        let parked = park_written_back_arguments(func, args, outer_env, classes, self_mode);
        let pre_global_args = snapshot_nonlocal_container_args(func, args, outer_env, self_mode);
        outer_env.release_scope();
        let result = execute_function_body(
            func,
            bound_args,
            &mut local_env,
            functions,
            classes,
            enums,
            impl_methods,
            false,
        );
        // The callee is done executing: drop its snapshot so the sync below
        // writes the store in place instead of copying the owner map.
        local_env.release_scope();
        sync_owned_captured_globals(func, &local_env, outer_env);
        if result.is_ok() {
            write_back_mutable_arguments(
                func,
                args,
                &arg_places,
                &pre_global_args,
                outer_env,
                &local_env,
                classes,
                self_mode,
            );
        }
        drop(pre_global_args);
        restore_parked_arguments(&parked, outer_env, &local_env);
        if result.is_ok() {
            write_back_borrow_arguments(func, args, Some(&arg_places), outer_env, &local_env, functions, classes, enums, impl_methods, self_mode)?;
        }
        result
    })
}

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
/// True when a function whose body produced an `Option::Some(x)` should have it
/// unwrapped to `x` to satisfy a CONCRETE non-Optional declared return type.
/// Conservative by design: anything that could legitimately hold an Option
/// (`any`, `Option`/`Result`, bare generic params, unions, trait objects, …)
/// is left wrapped. Mirrors the `-> T?` auto-wrap so the two stay in lockstep.
pub(crate) fn return_type_unwraps_option_some(t: &Type) -> bool {
    match t {
        Type::Optional(_) => false,
        Type::Simple(n) => {
            n != "any"
                && n != "Any"
                && n != "Option"
                && n != "Result"
                // exclude lone generic type params (e.g. `T`, `U`)
                && !(n.len() == 1 && n.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
        }
        Type::Generic { name, .. } => name != "Option" && name != "Result",
        Type::Array { .. } | Type::Tuple(_) | Type::LabeledTuple(_) => true,
        Type::Capability { inner, .. } => return_type_unwraps_option_some(inner),
        _ => false,
    }
}

/// True when `v` is an Object whose class was synthesized from a value-type
/// `struct` declaration (ClassDef::is_value_type). Structs have VALUE semantics:
/// callee mutations to a struct parameter must NOT propagate back to the caller,
/// so such values are excluded from the Bug #19 mutable-param write-back. Real
/// `class` values (is_value_type == false) keep REFERENCE semantics and ARE
/// written back. Task #91.
pub(super) fn is_value_type_struct(v: &Value, classes: &HashMap<String, Arc<ClassDef>>) -> bool {
    matches!(v, Value::Object { class, .. } if classes.get(class).is_some_and(|cd| cd.is_value_type))
}

/// Collection fields of a value-type `struct` are SHARED HANDLES, not copied
/// storage (the "shallow struct copy" resolution, option B of
/// `doc/08_tracking/bug/struct_dict_field_mutation_engine_divergence_2026-08-10.md`).
///
/// Before this, `fn f(self: S, ...)` doing `self.values[k] = v` on a `Dict`/array
/// field was a SILENT NO-OP in the interpreter while the JIT and native/AOT lanes
/// made the write visible — identical source producing opposite state depending
/// on the lane, invisible to any positive assertion. The interpreter models
/// dicts/arrays as `Arc<..>` with copy-on-write, so a callee mutation forks the
/// Arc and dies with the frame unless it is explicitly propagated.
///
/// The propagation is deliberately field-kind-scoped, NOT a whole-struct
/// write-back: scalar and nested-struct fields keep strict value semantics (a
/// callee writing `self.count = 1` still cannot reach the caller), which is what
/// "struct is a value type" means and what task #91 established. Only
/// container-valued fields — the ones the compiled lanes back with a real heap
/// handle — are carried back, which is exactly what makes the three engines
/// agree.
/// Returns true when any field of `caller_val` was replaced. Containers are
/// compared by HANDLE identity (`Arc::ptr_eq`), never by content: a deep
/// `PartialEq` here walked every token of a parser object's array on every
/// method call (the top frame in 4/5 samples of `lint driver_types.spl`
/// once per-call env setup was O(args)). A handle that changed carries the
/// callee's new container; writing back a value-equal one is observably a
/// no-op, so identity is the right — and O(1) — test.
/// Enum payloads participate in the same shared-container contract as
/// struct fields: `DriverInstance.RamFs(d)` binds `d` to the payload struct,
/// and a container mutation through that binding (`d.fd_table.push(..)`)
/// must carry back through the variant into the caller's enum value. Same
/// variant only; scalars inside the payload stay value-copied exactly like
/// top-level struct fields, and a payload the callee replaced wholesale is
/// not carried (value semantics for the payload itself).
pub(crate) fn merge_shared_collection_fields(caller_val: &mut Value, callee_val: &Value) -> bool {
    if let (
        Value::Enum {
            enum_name: caller_name,
            variant: caller_variant,
            payload: Some(caller_payload),
        },
        Value::Enum {
            enum_name: callee_name,
            variant: callee_variant,
            payload: Some(callee_payload),
        },
    ) = (&mut *caller_val, callee_val)
    {
        if caller_name != callee_name || caller_variant != callee_variant {
            return false;
        }
        let mut merged = (**caller_payload).clone();
        if merge_shared_collection_fields(&mut merged, callee_payload) {
            **caller_payload = merged;
            return true;
        }
        return false;
    }
    let (
        Value::Object {
            fields: caller_fields, ..
        },
        Value::Object {
            fields: callee_fields, ..
        },
    ) = (&mut *caller_val, callee_val)
    else {
        return false;
    };
    if Arc::ptr_eq(caller_fields, callee_fields) {
        return false;
    }
    let mut updates: Vec<(String, Value)> = Vec::new();
    for (name, new_field) in callee_fields.iter() {
        let Some(old_field) = caller_fields.get(name) else {
            continue;
        };
        match (old_field, new_field) {
            (Value::Array(old), Value::Array(new)) if !Arc::ptr_eq(old, new) => {
                updates.push((name.clone(), new_field.clone()));
            }
            (Value::Dict(old), Value::Dict(new)) if !Arc::ptr_eq(old, new) => {
                updates.push((name.clone(), new_field.clone()));
            }
            (Value::ByteArray(old), Value::ByteArray(new)) if !Arc::ptr_eq(old, new) => {
                updates.push((name.clone(), new_field.clone()));
            }
            // A struct-typed field is itself value-copied, but the containers
            // NESTED inside it are still shared handles, so recurse rather than
            // stopping at depth one. `self.inner.values[k] = v` through a
            // by-value receiver must reach the caller for the same reason
            // `self.values[k] = v` does.
            (Value::Object { .. }, Value::Object { .. }) => {
                let mut merged = old_field.clone();
                if merge_shared_collection_fields(&mut merged, new_field) {
                    updates.push((name.clone(), merged));
                }
            }
            _ => {}
        }
    }
    if updates.is_empty() {
        return false;
    }
    let slots = Arc::make_mut(caller_fields);
    for (name, value) in updates {
        slots.insert(name, value);
    }
    true
}

/// Write a method call's non-receiver argument back to the caller's binding
/// `var_name` (the method-call twin of `write_back_mutable_arguments`'s
/// identifier arm). A `mut` parameter, or a container that is not a
/// value-type struct (array, dict, tuple, class object), is written back
/// whole. A by-value value-type struct keeps VALUE semantics: only its shared
/// container handles are merged back (`merge_shared_collection_fields`), so
/// `other.n = 99` inside `me absorb(other: Box)` cannot reach the caller.
/// Bug: doc/08_tracking/bug/seed_me_method_non_receiver_arg_written_back_2026-12-15.md
pub(crate) fn write_back_method_identifier_arg(
    outer_env: &mut Env,
    var_name: &str,
    param: &simple_parser::ast::Parameter,
    callee_val: &Value,
    classes: &HashMap<String, Arc<ClassDef>>,
) {
    if !matches!(
        callee_val,
        Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Object { .. } | Value::Tuple(_)
    ) {
        return;
    }
    if param.mutability.is_mutable() || !is_value_type_struct(callee_val, classes) {
        outer_env.insert(var_name.to_string(), callee_val.clone());
        return;
    }
    if let Some(mut caller_val) = outer_env.get(var_name).cloned() {
        if merge_shared_collection_fields(&mut caller_val, callee_val) {
            outer_env.insert(var_name.to_string(), caller_val);
        }
    }
}

/// Scalar snapshot of a plain (non-`me`) method's value-struct receiver.
///
/// A plain `fn` method's receiver is a VALUE COPY (the JIT's semantics): no
/// write to it, direct (`self.n = v`) or through a `me`/`mut` callee
/// (`free_me(self.inner)`, `self.inner.me_method()`), reaches the caller,
/// except through a shared container handle. The method-call executors used
/// to publish the callee's final local `self` whatever the method's kind.
///
/// The snapshot holds only the NON-container fields (recursively through
/// nested objects); Array/Dict/ByteArray fields are not captured, so it pins
/// no container and an in-place `self.items.push(v)` never copies the array.
/// `publish_method_receiver` restores the captured fields into the callee's
/// final `self`, keeping its containers: the container writes carry, the
/// scalar writes do not -- the by-value argument lane's result
/// (`merge_shared_collection_fields`) without holding the caller's map.
///
/// No snapshot at all when `plain_method_self_container_fields` proves every
/// write-capable use of `self` is a container field (getters, pure pushes).
/// `None` for a `me` method or a reference-type receiver.
///
/// A container (or nested struct) the body REPLACES (`self.items = []`,
/// `self.inner = Inner(..)`, `self.inner.xs = [..]`, `self = ..`) is not a
/// shared-handle write: the snapshot also opens a replacement frame for
/// `local_env`, and `note_receiver_field_replacement` (called by
/// `exec_assignment`) keeps the handle each such assignment overwrites, at
/// the moment it is overwritten -- so nothing is pinned while the body
/// mutates in place, and an earlier in-place push still carries (the JIT's
/// shared-handle result). `publish_method_receiver` puts those handles back.
/// Bugs: doc/08_tracking/bug/seed_plain_fn_receiver_hop_propagates_to_caller_2026-12-15.md,
/// doc/08_tracking/bug/seed_plain_fn_receiver_container_replacement_reaches_caller_2026-12-15.md
pub(crate) fn plain_method_value_receiver(
    func: &FunctionDef,
    class_name: &str,
    fields: &Arc<HashMap<String, Value>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    local_env: &Env,
) -> Option<ReceiverSnapshot> {
    if func.is_me_method || !classes.get(class_name).is_some_and(|cd| cd.is_value_type) {
        return None;
    }
    let container_only = PLAIN_METHOD_SELF_WRITES.with(|cell| {
        let key = func as *const FunctionDef as usize;
        let mut cache = cell.borrow_mut();
        let entry = cache.entry(key).or_insert_with(|| plain_method_self_container_fields(&func.body));
        entry.as_ref().is_some_and(|names| {
            names.iter().all(|name| {
                matches!(fields.get(name.as_str()), Some(Value::Array(_) | Value::Dict(_) | Value::ByteArray(_)))
            })
        })
    });
    if container_only {
        return None;
    }
    let scalars = receiver_scalars(fields);
    let depth = RECEIVER_REPLACEMENTS.with(|cell| {
        let mut frames = cell.borrow_mut();
        frames.push(ReceiverFrame {
            env: local_env as *const Env as usize,
            scalars,
            kept: Vec::new(),
        });
        frames.len() - 1
    });
    Some(ReceiverSnapshot { depth })
}

/// A plain method's receiver snapshot: the replacement frame it opened
/// (closed on drop, so an error path that never publishes cannot leave a
/// stale frame behind).
pub(crate) struct ReceiverSnapshot {
    depth: usize,
}

impl Drop for ReceiverSnapshot {
    fn drop(&mut self) {
        RECEIVER_REPLACEMENTS.with(|cell| cell.borrow_mut().truncate(self.depth));
    }
}

/// Field path (from `self`) and the value an assignment overwrote there.
type ReceiverReplacement = (Vec<String>, Value);

/// One live plain-method call with a receiver snapshot.
struct ReceiverFrame {
    /// Address of the call's `local_env`: a nested frame of any other function
    /// never matches, so its own `self` is not recorded here.
    env: usize,
    /// The receiver's non-container fields at entry (restored on publish).
    scalars: ReceiverScalars,
    /// Containers / nested structs the body replaced, in replacement order.
    kept: Vec<ReceiverReplacement>,
}

thread_local! {
    static RECEIVER_REPLACEMENTS: std::cell::RefCell<Vec<ReceiverFrame>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Called by `exec_assignment` once the right-hand side is evaluated (`new`),
/// just before the store, and by `exec_augmented_assignment` before an
/// in-place `+=` (`new` = `None`): when the target is `self` or a pure field
/// chain of `self` in the innermost plain-method frame, and the value about to
/// be overwritten is a container or a nested struct that is not `new` itself
/// (`self.items = self.items.push(v)` stores the same handle), keep that value
/// (an `Arc` handle: O(1), taken only now, so in-place writes made before --
/// including by the right-hand side -- are never copied). The first
/// replacement of a path wins; a path under an already-kept one is skipped.
pub(crate) fn note_receiver_field_replacement(target: &simple_parser::ast::Expr, env: &Env, new: Option<&Value>) {
    use simple_parser::ast::Expr;
    let mut root = target;
    while let Expr::FieldAccess { receiver, .. } = root {
        root = receiver;
    }
    let Expr::Identifier(root_name) = root else {
        return;
    };
    note_param_replacement(root_name, target, env, new);
    if root_name != METHOD_SELF {
        return;
    }
    RECEIVER_REPLACEMENTS.with(|cell| {
        let mut frames = cell.borrow_mut();
        let Some(frame) = frames.last_mut() else {
            return;
        };
        if frame.env != env as *const Env as usize {
            return;
        }
        // A field that was a scalar at entry (the common `self.n = v`) is
        // restored from `scalars`: decided on the snapshot, no env lookup.
        if matches!(scalar_at(target, &frame.scalars), Some(ReceiverScalar::Value(_))) {
            return;
        }
        let Some(old @ (Value::Array(_) | Value::Dict(_) | Value::ByteArray(_) | Value::Object { .. })) =
            receiver_value_at(target, env)
        else {
            return;
        };
        if new.is_some_and(|new| same_handle(old, new)) {
            return;
        }
        let mut path: Vec<String> = Vec::new();
        let mut e = target;
        while let Expr::FieldAccess { receiver, field } = e {
            path.push(field.clone());
            e = receiver;
        }
        path.reverse();
        if !frame.kept.iter().any(|(p, _)| path.starts_with(p)) {
            frame.kept.push((path, old.clone()));
        }
    });
}

/// Same container / struct allocation (identity, O(1)).
fn same_handle(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Array(x), Value::Array(y)) => Arc::ptr_eq(x, y),
        (Value::Dict(x), Value::Dict(y)) => Arc::ptr_eq(x, y),
        (Value::ByteArray(x), Value::ByteArray(y)) => Arc::ptr_eq(x, y),
        (Value::Object { fields: x, .. }, Value::Object { fields: y, .. }) => Arc::ptr_eq(x, y),
        _ => false,
    }
}

/// The entry snapshot entry for a `self` field chain, if it was captured.
fn scalar_at<'a>(e: &simple_parser::ast::Expr, scalars: &'a ReceiverScalars) -> Option<&'a ReceiverScalar> {
    use simple_parser::ast::Expr;
    let Expr::FieldAccess { receiver, field } = e else {
        return None;
    };
    let level = match receiver.as_ref() {
        Expr::FieldAccess { .. } => match scalar_at(receiver, scalars)? {
            ReceiverScalar::Nested(sub) => sub,
            ReceiverScalar::Value(_) => return None,
        },
        _ => scalars,
    };
    level.iter().find(|(name, _)| name == field).map(|(_, s)| s)
}

/// The current value at a `self` field chain (`self`, `self.a.b`).
fn receiver_value_at<'a>(e: &simple_parser::ast::Expr, env: &'a Env) -> Option<&'a Value> {
    use simple_parser::ast::Expr;
    match e {
        Expr::Identifier(_) => env.get(METHOD_SELF),
        Expr::FieldAccess { receiver, field } => match receiver_value_at(receiver, env)? {
            Value::Object { fields, .. } => fields.get(field.as_str()),
            _ => None,
        },
        _ => None,
    }
}

/// Put `old` back at `path` inside `value` (a missing intermediate is left alone).
fn restore_receiver_path(value: &mut Value, path: &[String], old: Value) {
    let Some((first, rest)) = path.split_first() else {
        *value = old;
        return;
    };
    let Value::Object { fields, .. } = value else {
        return;
    };
    let slots = Arc::make_mut(fields);
    if rest.is_empty() {
        slots.insert(first.clone(), old);
    } else if let Some(child) = slots.get_mut(first.as_str()) {
        restore_receiver_path(child, rest, old);
    }
}

/// One live function body whose value-struct parameters (or `me` receiver)
/// may have containers / nested structs REPLACED by the body.
///
/// A by-value struct parameter shares its container handles with the caller
/// (`merge_shared_collection_fields` carries an in-place push back), so a
/// replacement (`o.items = []`) used to look like a push and reach the caller.
/// The frame keeps the handle each such assignment overwrites, at the moment
/// it is overwritten (`note_param_replacement`), and on close puts it back
/// into the by-value parameter's binding: every write-back path then sees the
/// pre-replacement handle, so only in-place writes carry (the JIT result).
/// A write-back root (`me` receiver, `mut` parameter) is by reference: its
/// replacements reach the direct caller, so they are not undone; they are
/// handed to the caller's write-back (`take_param_forwards`), which records
/// them against the caller's own root, so a replacement two hops down still
/// stops at the first value copy (`fn m(): reset(self)` in a plain method).
/// Bug: doc/08_tracking/bug/seed_by_value_struct_param_container_replacement_reaches_caller_2026-12-15.md
struct ParamFrame {
    /// Address of the body's `local_env` (same keying as `ReceiverFrame`).
    env: usize,
    /// Root binding name and whether it writes back whole (by reference).
    roots: Vec<(String, bool)>,
    /// Kept replacements, in replacement order.
    kept: Vec<ParamKept>,
}

/// One kept replacement of a `ParamFrame`.
struct ParamKept {
    root: String,
    path: Vec<String>,
    /// The handle to put back at close (for a linked entry: refreshed from
    /// the binding when it is folded or closed).
    old: Value,
    /// Re-link entry: the body stored the caller's original container back
    /// at `path` while an entry still restores a temporary there (`val t =
    /// p.items; p.items = []; p = W(..); p.items = t`). Applied after every
    /// plain entry, so the caller keeps that container with the body's
    /// in-place writes.
    /// Bug: doc/08_tracking/bug/db/seed_by_value_param_whole_reassignment_reaches_caller_2026-12-16.sdn
    derived: bool,
    /// Still linked: the caller keeps whatever the binding holds at `path`
    /// at close; a store at or above `path` first folds that value into `old`.
    linked: bool,
    /// True when the entry is linked or was unlinked by an exact-path store
    /// (never cleared by a strict-ancestor reassignment alone), so storing back
    /// the kept handle re-links it.
    relinkable: bool,
}

/// Replacements of a finished body's write-back roots, for its caller.
struct ParamForwards {
    env: usize,
    kept: Vec<(String, Vec<String>, Value, bool)>,
}

thread_local! {
    static PARAM_REPLACEMENTS: std::cell::RefCell<Vec<ParamFrame>> =
        const { std::cell::RefCell::new(Vec::new()) };
    static PARAM_FORWARDS: std::cell::RefCell<Option<ParamForwards>> =
        const { std::cell::RefCell::new(None) };
}

/// An open `ParamFrame` (closed on drop, so an error path cannot leave a
/// stale frame behind).
pub(crate) struct ParamFrameGuard {
    depth: usize,
}

impl Drop for ParamFrameGuard {
    fn drop(&mut self) {
        PARAM_REPLACEMENTS.with(|cell| cell.borrow_mut().truncate(self.depth));
    }
}

/// A list, dictionary or tuple, the values `write_back_mutable_arguments`
/// carries to the caller whole.
fn is_plain_container(value: &Value) -> bool {
    matches!(
        value,
        Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Tuple(_)
    )
}

fn is_exclusive_capability(ty: Option<&Type>) -> bool {
    matches!(
        ty,
        Some(Type::Capability {
            capability: simple_parser::ast::ReferenceCapability::Exclusive,
            ..
        })
    )
}

/// Open a frame when the body binds a value-type struct or a container
/// parameter (or is a `me` method on a value-type struct). `None` -- no thread-local touched --
/// for every other call.
fn open_param_replacement_frame(
    func: &FunctionDef,
    local_env: &Env,
    classes: &HashMap<String, Arc<ClassDef>>,
    method_receiver_bound: bool,
) -> Option<ParamFrameGuard> {
    let mut roots: Vec<(String, bool)> = Vec::new();
    if method_receiver_bound && func.is_me_method {
        if local_env.get(METHOD_SELF).is_some_and(|v| is_value_type_struct(v, classes)) {
            roots.push((METHOD_SELF.to_string(), true));
        }
    }
    for (idx, p) in func.params.iter().enumerate() {
        if (p.name == METHOD_SELF && method_receiver_bound) || p.ty.as_ref().is_some_and(is_non_writeback_scalar_type) {
            continue;
        }
        let Some(value) = local_env.get(p.name.as_str()) else {
            continue;
        };
        if is_plain_container(value) {
            // A write into the container reaches the caller today, a new value
            // for the name never does; only `mut` replaces the caller's.
            if !p.mutability.is_mutable() && !is_exclusive_capability(p.ty.as_ref()) {
                roots.push((p.name.clone(), false));
            }
            continue;
        }
        if !is_value_type_struct(value, classes) {
            continue;
        }
        let writes_back = p.mutability.is_mutable()
            || is_exclusive_capability(p.ty.as_ref())
            || (!method_receiver_bound && func.is_me_method && !func.is_static && idx == 0);
        roots.push((p.name.clone(), writes_back));
    }
    if roots.is_empty() {
        return None;
    }
    let depth = PARAM_REPLACEMENTS.with(|cell| {
        let mut frames = cell.borrow_mut();
        frames.push(ParamFrame {
            env: local_env as *const Env as usize,
            roots,
            kept: Vec::new(),
        });
        frames.len() - 1
    });
    Some(ParamFrameGuard { depth })
}

/// Close the body's frame: put every replaced handle back into its by-value
/// parameter (latest first, so a replaced parent wins over a path replaced
/// inside it) and publish the write-back roots' replacements for the caller.
fn close_param_replacement_frame(guard: ParamFrameGuard, local_env: &mut Env, ok: bool) {
    let frame = PARAM_REPLACEMENTS.with(|cell| {
        let mut frames = cell.borrow_mut();
        if frames.len() <= guard.depth {
            return None;
        }
        frames.truncate(guard.depth + 1);
        frames.pop()
    });
    drop(guard);
    let Some(mut frame) = frame else {
        return;
    };
    if frame.kept.is_empty() || !ok {
        return;
    }
    // `p: &mut T` or `f(&mut x)`: `write_back_borrow_arguments` gives the
    // caller's place the final value, so a replaced field stays, and so does a
    // new value for the name itself (`p = ..`).
    // Asked here, not at entry, because only a body that replaced something
    // needs the answer.
    for (name, writes_back) in frame.roots.iter_mut().filter(|(_, wb)| !*wb) {
        if !local_env.contains_key(&crate::interpreter::place::borrow_param_marker(name)) {
            continue;
        }
        *writes_back = true;
    }
    let mut forwards: Vec<(String, Vec<String>, Value, bool)> = Vec::new();
    let mut relinks: Vec<(String, Vec<String>, Value)> = Vec::new();
    for kept in frame.kept.iter().filter(|k| k.derived) {
        // A linked entry keeps what the binding holds now, read before any
        // restore below replaces its parent.
        let value = if kept.linked {
            value_at_path(local_env.get(kept.root.as_str()), &kept.path).cloned()
        } else {
            Some(kept.old.clone())
        };
        if let Some(value) = value {
            relinks.push((kept.root.clone(), kept.path.clone(), value));
        }
    }
    for kept in frame.kept.into_iter().rev().filter(|k| !k.derived) {
        let ParamKept { root, path, old, .. } = kept;
        let writes_back = frame.roots.iter().any(|(name, wb)| *name == root && *wb);
        if writes_back {
            forwards.push((root, path, old, false));
            continue;
        }
        if let Some(mut value) = local_env.get(root.as_str()).cloned() {
            restore_receiver_path(&mut value, &path, old);
            local_env.insert(root, value);
        }
    }
    // Back to replacement order (first wins in the caller as well).
    forwards.reverse();
    // Re-links win over the plain entries, in creation order. A write-back
    // root forwards them after its plain entries.
    for (root, path, value) in relinks {
        if frame.roots.iter().any(|(name, wb)| *name == root && *wb) {
            forwards.push((root, path, value, true));
            continue;
        }
        if let Some(mut current) = local_env.get(root.as_str()).cloned() {
            restore_receiver_path(&mut current, &path, value);
            local_env.insert(root, current);
        }
    }
    if !forwards.is_empty() {
        PARAM_FORWARDS.with(|cell| {
            *cell.borrow_mut() = Some(ParamForwards {
                env: local_env as *const Env as usize,
                kept: forwards,
            })
        });
    }
}

/// Drop any unconsumed forwards: called on every body entry and exit (before
/// the exiting body publishes its own), so a forward is only ever read by the
/// write-back that directly follows the body that produced it.
fn clear_param_forwards() {
    PARAM_FORWARDS.with(|cell| {
        if cell.borrow().is_some() {
            *cell.borrow_mut() = None;
        }
    });
}

/// Take the forwarded replacements of `root` from the body that ran in
/// `callee_env` (`None` = the last finished body, whatever its env: the
/// method-receiver write-back in `calls.rs` does not see the callee env).
pub(crate) fn take_param_forwards(callee_env: Option<&Env>, root: &str) -> Vec<(Vec<String>, Value, bool)> {
    PARAM_FORWARDS.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(fw) = slot.as_mut() else {
            return Vec::new();
        };
        if callee_env.is_some_and(|env| fw.env != env as *const Env as usize) {
            return Vec::new();
        }
        let mut taken = Vec::new();
        fw.kept.retain(|(r, path, old, relink)| {
            if r == root {
                taken.push((path.clone(), old.clone(), *relink));
                false
            } else {
                true
            }
        });
        taken
    })
}

/// Record, in the caller (`env`), the replacements a by-reference callee made
/// under `root` + `prefix`: they replace the caller's own binding there. A
/// re-link (flag set) becomes a linked re-link entry of the caller's frame
/// unless the caller had already replaced `root.full` (or an ancestor) before
/// this call.
pub(crate) fn note_forwarded_replacements(env: &Env, root: &str, prefix: &[String], forwards: Vec<(Vec<String>, Value, bool)>) {
    let mut pre_existing_relink_check: Option<(usize, Vec<Vec<String>>)> = None;
    if forwards.iter().any(|(_, _, relink)| *relink) {
        PARAM_REPLACEMENTS.with(|cell| {
            let frames = cell.borrow();
            let Some(frame) = frames.last() else {
                return;
            };
            if frame.env != env as *const Env as usize || !frame.roots.iter().any(|(name, _)| name == root) {
                return;
            }
            let pre_len = frame.kept.len();
            let linked_paths = frame
                .kept
                .iter()
                .filter(|k| k.derived && k.linked && k.root == root)
                .map(|k| k.path.clone())
                .collect();
            pre_existing_relink_check = Some((pre_len, linked_paths));
        });
    }
    let current = env.get(root);
    for (path, old, relink) in forwards {
        let mut full = prefix.to_vec();
        full.extend(path);
        if relink {
            if let Some((pre_len, ref linked_paths)) = pre_existing_relink_check {
                record_param_relink(env, root, &full, old, pre_len, linked_paths, current);
            }
            continue;
        }
        record_param_path(env, root, &full, old.clone());
        if root == METHOD_SELF {
            record_receiver_path(env, &full, old);
        }
    }
}

/// Add (or refresh) a linked re-link entry for `root.path` in the innermost
/// `ParamFrame` of `env` when a by-reference callee stored the caller's
/// container back there.
fn record_param_relink(
    env: &Env,
    root: &str,
    path: &[String],
    value: Value,
    pre_len: usize,
    pre_linked_paths: &[Vec<String>],
    current: Option<&Value>,
) {
    PARAM_REPLACEMENTS.with(|cell| {
        let mut frames = cell.borrow_mut();
        let Some(frame) = frames.last_mut() else {
            return;
        };
        if frame.env != env as *const Env as usize || !frame.roots.iter().any(|(name, _)| name == root) {
            return;
        }
        if let Some(idx) = frame.kept.iter().rposition(|k| k.derived && k.root == root && k.path == path) {
            let was_linked = pre_linked_paths.iter().any(|p| p.as_slice() == path);
            let entry_matches = value_at_path(current, path)
                .is_some_and(|ev| same_handle(&frame.kept[idx].old, ev));
            if was_linked || (entry_matches && frame.kept[idx].relinkable) {
                frame.kept[idx].old = value;
                frame.kept[idx].linked = true;
                frame.kept[idx].relinkable = true;
            }
            return;
        }
        let blocked_by_caller = frame.kept[..pre_len.min(frame.kept.len())]
            .iter()
            .any(|k| !k.derived && k.root == root && path.starts_with(&k.path));
        if blocked_by_caller {
            return;
        }
        frame.kept.push(ParamKept {
            root: root.to_string(),
            path: path.to_vec(),
            old: value,
            derived: true,
            linked: true,
            relinkable: true,
        });
    });
}

/// A method-call site is about to store a `me` method's updated receiver at
/// `root` + `prefix`: record the receiver containers that method replaced.
pub(crate) fn forward_receiver_replacements(env: &Env, root: &str, prefix: &[String]) {
    let forwards = take_param_forwards(None, METHOD_SELF);
    if !forwards.is_empty() {
        note_forwarded_replacements(env, root, prefix, forwards);
    }
}

/// `note_receiver_field_replacement`'s twin for the innermost `ParamFrame`.
fn note_param_replacement(root_name: &str, target: &simple_parser::ast::Expr, env: &Env, new: Option<&Value>) {
    use simple_parser::ast::Expr;
    let tracked = PARAM_REPLACEMENTS.with(|cell| {
        let frames = cell.borrow();
        frames.last().is_some_and(|frame| {
            frame.env == env as *const Env as usize && frame.roots.iter().any(|(name, _)| name == root_name)
        })
    });
    if !tracked {
        return;
    }
    let mut path: Vec<String> = Vec::new();
    let mut e = target;
    while let Expr::FieldAccess { receiver, field } = e {
        path.push(field.clone());
        e = receiver;
    }
    path.reverse();
    // Storing back the handle the caller keeps at this path (`val t =
    // p.items; p.items = []; p.items = t`) undoes that replacement, so the
    // close must not restore over later in-place writes: drop the kept entry,
    // or -- when a later entry at or above the path would restore a value
    // holding the temporary (`p = W(..)` in between) or the handle only lives
    // inside such an entry -- add a re-link entry that wins at close.
    let current = env.get(root_name);
    let relinked = PARAM_REPLACEMENTS.with(|cell| {
        let mut frames = cell.borrow_mut();
        let Some(frame) = frames.last_mut() else {
            return false;
        };
        // A store at or above a linked path overwrites what it holds now:
        // that value (with the body's in-place writes) is the caller's.
        // Only an exact-path store leaves the entry re-linkable; a strict
        // ancestor reassignment (e.g. `p = W(..)`) freezes it without
        // permitting a later `p.items = t2` re-link unless `p.items` itself
        // was also replaced.
        for kept in frame.kept.iter_mut() {
            if kept.linked && kept.root == root_name && kept.path.starts_with(&path) {
                if let Some(value) = value_at_path(current, &kept.path) {
                    kept.old = value.clone();
                }
                kept.linked = false;
                kept.relinkable = kept.path.len() == path.len();
            }
        }
        let Some(new) = new else {
            return false;
        };
        // The value the caller ends with at `path`: the latest re-link there,
        // else the earliest plain entry at or above it (latest-first restore).
        if let Some(idx) = frame.kept.iter().rposition(|k| k.derived && k.root == root_name && k.path == path) {
            if frame.kept[idx].relinkable && same_handle(&frame.kept[idx].old, new) {
                frame.kept[idx].linked = true;
                return true;
            }
            return false;
        }
        // Only an exact-path entry re-links: a handle that lives only inside
        // a kept parent (`val t = p.items; p = W(..); p.items = t`) stays
        // restored with that parent (the JIT result).
        let Some(idx) = frame.kept.iter().position(|k| !k.derived && k.root == root_name && path.starts_with(&k.path)) else {
            return false;
        };
        if frame.kept[idx].path != path || !same_handle(&frame.kept[idx].old, new) {
            return false;
        }
        let shadowed = frame.kept[idx + 1..]
            .iter()
            .any(|k| !k.derived && k.root == root_name && path.starts_with(&k.path));
        if !shadowed {
            frame.kept.remove(idx);
            return true;
        }
        if !matches!(
            new,
            Value::Array(_) | Value::Dict(_) | Value::ByteArray(_) | Value::Object { .. }
        ) {
            return false;
        }
        frame.kept.push(ParamKept {
            root: root_name.to_string(),
            path: path.clone(),
            old: new.clone(),
            derived: true,
            linked: true,
            relinkable: true,
        });
        true
    });
    if relinked {
        return;
    }
    let Some(old) = value_at_path(env.get(root_name), &path) else {
        return;
    };
    if !is_plain_container(old) && !matches!(old, Value::Object { .. }) {
        return;
    }
    if new.is_some_and(|new| same_handle(old, new)) {
        return;
    }
    let old = old.clone();
    record_param_path(env, root_name, &path, old);
}

/// Keep `old` for `root.path` in the innermost `ParamFrame` of `env` (first
/// replacement of a path wins; a path under an already-kept one is skipped).
fn record_param_path(env: &Env, root: &str, path: &[String], old: Value) {
    let current = env.get(root);
    PARAM_REPLACEMENTS.with(|cell| {
        let mut frames = cell.borrow_mut();
        let Some(frame) = frames.last_mut() else {
            return;
        };
        if frame.env != env as *const Env as usize || !frame.roots.iter().any(|(name, _)| name == root) {
            return;
        }
        // A forwarded replacement at or above a linked path overwrites what it
        // holds now: snapshot that value before the caller writes back.
        for kept in frame.kept.iter_mut() {
            if kept.linked && kept.root == root && kept.path.starts_with(path) {
                if let Some(value) =
                    value_at_path(Some(&old), &kept.path[path.len()..]).or_else(|| value_at_path(current, &kept.path))
                {
                    kept.old = value.clone();
                }
                kept.linked = false;
                kept.relinkable = kept.path.len() == path.len();
            }
        }
        if !frame.kept.iter().any(|k| !k.derived && k.root == root && path.starts_with(&k.path)) {
            frame.kept.push(ParamKept {
                root: root.to_string(),
                path: path.to_vec(),
                old,
                derived: false,
                linked: false,
                relinkable: false,
            });
        } else {
            // A struct-valued re-link (`derived`, `linked`) supersedes any
            // plain ancestor covering it, so a subsequent child container
            // replacement under it must still snapshot that child path.
            let under_linked_derived = frame
                .kept
                .iter()
                .filter(|k| k.derived && k.root == root && path.starts_with(&k.path) && k.path.len() < path.len())
                .max_by_key(|k| k.path.len())
                .is_some_and(|k| k.linked);
            if under_linked_derived
                && !frame.kept.iter().any(|k| k.derived && k.root == root && k.path == path)
            {
                frame.kept.push(ParamKept {
                    root: root.to_string(),
                    path: path.to_vec(),
                    old,
                    derived: true,
                    linked: false,
                    relinkable: true,
                });
            }
        }
    });
}

/// Keep `old` for `self.path` in the innermost plain-method `ReceiverFrame`
/// of `env` (path form of `note_receiver_field_replacement`).
fn record_receiver_path(env: &Env, path: &[String], old: Value) {
    RECEIVER_REPLACEMENTS.with(|cell| {
        let mut frames = cell.borrow_mut();
        let Some(frame) = frames.last_mut() else {
            return;
        };
        if frame.env != env as *const Env as usize {
            return;
        }
        if scalar_at_path(path, &frame.scalars) {
            return;
        }
        if !frame.kept.iter().any(|(p, _)| path.starts_with(p)) {
            frame.kept.push((path.to_vec(), old));
        }
    });
}

/// True when `path` names a field that was a scalar at entry.
fn scalar_at_path(path: &[String], scalars: &ReceiverScalars) -> bool {
    let Some((first, rest)) = path.split_first() else {
        return false;
    };
    match scalars.iter().find(|(name, _)| name == first).map(|(_, s)| s) {
        Some(ReceiverScalar::Value(_)) => rest.is_empty(),
        Some(ReceiverScalar::Nested(sub)) => scalar_at_path(rest, sub),
        None => false,
    }
}

/// The value at a field path below `root`.
fn value_at_path<'a>(root: Option<&'a Value>, path: &[String]) -> Option<&'a Value> {
    let mut current = root?;
    for field in path {
        match current {
            Value::Object { fields, .. } => current = fields.get(field.as_str())?,
            _ => return None,
        }
    }
    Some(current)
}

/// Non-container fields of a receiver, nested objects recursively.
pub(crate) type ReceiverScalars = Vec<(String, ReceiverScalar)>;

pub(crate) enum ReceiverScalar {
    Value(Value),
    Nested(ReceiverScalars),
}

fn receiver_scalars(fields: &HashMap<String, Value>) -> ReceiverScalars {
    fields
        .iter()
        .filter_map(|(name, value)| match value {
            Value::Array(_) | Value::Dict(_) | Value::ByteArray(_) => None,
            Value::Object { fields, .. } => Some((name.clone(), ReceiverScalar::Nested(receiver_scalars(fields)))),
            other => Some((name.clone(), ReceiverScalar::Value(other.clone()))),
        })
        .collect()
}

/// Cheap identity: primitives and text by value, class handles by pointer;
/// anything else counts as changed (restoring it is one clone).
fn receiver_scalar_unchanged(current: Option<&Value>, saved: &Value) -> bool {
    match (current, saved) {
        (Some(Value::ClassInstance(a)), Value::ClassInstance(b)) => Arc::ptr_eq(a, b),
        (
            Some(cur @ (Value::Int(_) | Value::UInt { .. } | Value::Float(_) | Value::Float32(_) | Value::Bool(_) | Value::Nil | Value::Str(_) | Value::Symbol(_))),
            saved,
        ) => cur == saved,
        _ => false,
    }
}

fn receiver_scalars_changed(fields: &HashMap<String, Value>, saved: &ReceiverScalars) -> bool {
    saved.iter().any(|(name, scalar)| match scalar {
        ReceiverScalar::Value(v) => !receiver_scalar_unchanged(fields.get(name), v),
        ReceiverScalar::Nested(sub) => match fields.get(name) {
            Some(Value::Object { fields, .. }) => receiver_scalars_changed(fields, sub),
            _ => false,
        },
    })
}

fn restore_receiver_scalars(value: &mut Value, saved: &ReceiverScalars) {
    let Value::Object { fields, .. } = value else {
        return;
    };
    if !receiver_scalars_changed(fields, saved) {
        return;
    }
    let slots = Arc::make_mut(fields);
    for (name, scalar) in saved {
        match scalar {
            ReceiverScalar::Value(v) => {
                if !receiver_scalar_unchanged(slots.get(name), v) {
                    slots.insert(name.clone(), v.clone());
                }
            }
            ReceiverScalar::Nested(sub) => {
                if let Some(child) = slots.get_mut(name) {
                    restore_receiver_scalars(child, sub);
                }
            }
        }
    }
}

thread_local! {
    /// `plain_method_self_container_fields` per method body, keyed by the
    /// `FunctionDef` address (same keying as `FUNCTION_MODULE_OWNER`, and
    /// cleared with it by `clear_plain_method_self_writes`, so a reused
    /// address never inherits another body's verdict).
    static PLAIN_METHOD_SELF_WRITES: std::cell::RefCell<HashMap<usize, Option<Vec<String>>>> =
        std::cell::RefCell::new(HashMap::new());
}

/// Drop the per-`FunctionDef` scan cache; called wherever
/// `FUNCTION_MODULE_OWNER` (the other address-keyed side table) is cleared.
pub(crate) fn clear_plain_method_self_writes() {
    PLAIN_METHOD_SELF_WRITES.with(|cell| cell.borrow_mut().clear());
}

/// The `self` fields a plain method body may write, when every such write is
/// rooted at a single field of `self`: a method call on `self.f` (`self.f.push(v)`),
/// an assignment into `self.f[..]`, or `self.f` passed as an argument. `None`
/// (snapshot needed) for any other write-capable use -- bare `self` as a value
/// or receiver, an assignment to `self.f` / `self.a.b`, a deeper receiver
/// (`self.a.b.m()`) -- and, failing closed, for any construct the scan does not
/// model or a body over its budget. Reads (`self.a.b`, `self.f[i]`) are free.
fn plain_method_self_container_fields(body: &Block) -> Option<Vec<String>> {
    use simple_parser::ast::{Expr, FStringPart, Node};
    struct Scan {
        fields: Vec<String>,
        budget: u32,
    }
    /// `self.f` exactly: the field name.
    fn self_field(e: &Expr) -> Option<&str> {
        match e {
            Expr::FieldAccess { receiver, field } if matches!(receiver.as_ref(), Expr::Identifier(n) if n == METHOD_SELF) => {
                Some(field.as_str())
            }
            _ => None,
        }
    }
    fn is_self(e: &Expr) -> bool {
        matches!(e, Expr::Identifier(n) if n == METHOD_SELF)
    }
    fn mentions_self(e: &Expr) -> bool {
        match e {
            Expr::Identifier(n) => n == METHOD_SELF,
            Expr::FieldAccess { receiver, .. } | Expr::Index { receiver, .. } => mentions_self(receiver),
            _ => false,
        }
    }
    impl Scan {
        fn note(&mut self, field: &str) {
            if !self.fields.iter().any(|f| f == field) {
                self.fields.push(field.to_string());
            }
        }
        /// A value passed where the callee may write it back: exactly `self.f`
        /// (noted), never `self` or a deeper place (`self.a.b`, `self.f[i]`).
        fn arg(&mut self, e: &Expr) -> bool {
            if let Some(f) = self_field(e) {
                self.note(f);
                return true;
            }
            !mentions_self(e) && self.read(e)
        }
        fn read(&mut self, e: &Expr) -> bool {
            if self.budget == 0 {
                return false;
            }
            self.budget -= 1;
            match e {
                Expr::Integer(_)
                | Expr::Float(_)
                | Expr::TypedInteger(..)
                | Expr::TypedFloat(..)
                | Expr::Bool(_)
                | Expr::String(_)
                | Expr::Nil
                | Expr::Path(_) => true,
                // A bare `self` read as a value may be bound and handed on;
                // only field chains are plain reads.
                Expr::Identifier(n) => n != METHOD_SELF,
                Expr::FieldAccess { receiver, .. } | Expr::Index { receiver, .. } if mentions_self(e) => {
                    match e {
                        Expr::Index { index, .. } => self.read(index) && self.read_chain(receiver),
                        _ => self.read_chain(receiver),
                    }
                }
                Expr::FieldAccess { receiver, .. } => self.read(receiver),
                Expr::Index { receiver, index } => self.read(receiver) && self.read(index),
                Expr::Binary { left, right, .. } => self.read(left) && self.read(right),
                Expr::Unary { operand, .. } => self.read(operand),
                Expr::Tuple(items) | Expr::Array(items) => items.iter().all(|i| self.read(i)),
                Expr::FString { parts, .. } => parts.iter().all(|p| match p {
                    FStringPart::Literal(_) => true,
                    FStringPart::Expr(x) | FStringPart::DebugExpr(x) => self.read(x),
                    #[allow(unreachable_patterns)]
                    _ => false,
                }),
                Expr::Call { callee, args } => {
                    matches!(callee.as_ref(), Expr::Identifier(n) if n != METHOD_SELF)
                        && args.iter().all(|a| self.arg(&a.value))
                }
                Expr::MethodCall { receiver, args, .. } => {
                    let recv_ok = if let Some(f) = self_field(receiver) {
                        self.note(f);
                        true
                    } else if mentions_self(receiver) {
                        false
                    } else {
                        self.read(receiver)
                    };
                    recv_ok && args.iter().all(|a| self.arg(&a.value))
                }
                _ => false,
            }
        }
        /// The receiver part of a `self`-rooted read chain.
        fn read_chain(&mut self, e: &Expr) -> bool {
            match e {
                Expr::Identifier(n) if n == METHOD_SELF => true,
                Expr::FieldAccess { receiver, .. } => self.read_chain(receiver),
                Expr::Index { receiver, index } => self.read(index) && self.read_chain(receiver),
                _ => false,
            }
        }
        /// An assignment target: a local, or an element of a `self` container
        /// field (`self.f[i]`, `self.f[i][j]`); never `self` or `self.f` itself.
        fn target(&mut self, e: &Expr) -> bool {
            match e {
                Expr::Identifier(n) => n != METHOD_SELF,
                Expr::Index { receiver, index } => {
                    if !self.read(index) {
                        return false;
                    }
                    let mut base = receiver.as_ref();
                    while let Expr::Index { receiver, index } = base {
                        if !self.read(index) {
                            return false;
                        }
                        base = receiver.as_ref();
                    }
                    if let Some(f) = self_field(base) {
                        self.note(f);
                        true
                    } else {
                        !mentions_self(base) && self.read(base)
                    }
                }
                other => !mentions_self(other) && self.read(other),
            }
        }
        fn block(&mut self, b: &Block) -> bool {
            b.statements.iter().all(|n| self.node(n))
        }
        fn node(&mut self, n: &Node) -> bool {
            if self.budget == 0 {
                return false;
            }
            self.budget -= 1;
            match n {
                Node::Expression(e) => self.read(e),
                Node::Return(r) => r.value.as_ref().is_none_or(|e| self.read(e)),
                Node::Let(l) => l.value.as_ref().is_none_or(|e| self.read(e)),
                Node::Assignment(a) => self.target(&a.target) && self.read(&a.value),
                Node::If(i) => {
                    self.read(&i.condition)
                        && self.block(&i.then_block)
                        && i.elif_branches.iter().all(|(_, c, b)| self.read(c) && self.block(b))
                        && i.else_block.as_ref().is_none_or(|b| self.block(b))
                }
                Node::While(w) => self.read(&w.condition) && self.block(&w.body),
                Node::For(f) => self.read(&f.iterable) && self.block(&f.body),
                Node::Break(_) | Node::Continue(_) | Node::Pass(_) => true,
                _ => false,
            }
        }
    }
    let mut scan = Scan { fields: Vec::new(), budget: 512 };
    scan.block(body).then_some(scan.fields)
}

/// The receiver a method call publishes to its caller: the callee's final
/// `self`. For a plain method (`plain_method_value_receiver` opened a frame),
/// every container / nested struct the body replaced is put back (latest
/// first, so a replaced parent wins over a path replaced inside it), then the
/// entry scalars are restored over them, so only in-place container writes
/// reach the caller.
pub(crate) fn publish_method_receiver(snapshot: Option<ReceiverSnapshot>, mut updated_self: Value) -> Value {
    if let Some(snapshot) = snapshot {
        let frame = RECEIVER_REPLACEMENTS.with(|cell| {
            let mut frames = cell.borrow_mut();
            if frames.len() <= snapshot.depth {
                return None;
            }
            frames.truncate(snapshot.depth + 1);
            frames.pop()
        });
        if let Some(frame) = frame {
            // Replaced handles first (a kept struct may carry a scalar the body
            // wrote before replacing it), then the entry scalars over them.
            for (path, old) in frame.kept.into_iter().rev() {
                restore_receiver_path(&mut updated_self, &path, old);
            }
            restore_receiver_scalars(&mut updated_self, &frame.scalars);
        }
    }
    updated_self
}

/// A caller binding parked for the duration of a call: the caller's variable
/// name and the callee parameter it was bound to.
type ParkedArg = (String, String);

/// Map identifier arguments to their parameter names, using exactly the rules
/// `write_back_mutable_arguments` uses, so the park set can never contain a
/// binding the write-back will not restore.
///
/// Returns `None` when the mapping is not reconstructible (a spread argument),
/// in which case nothing may be parked.
fn identifier_arg_bindings(func: &FunctionDef, args: &[Argument], self_mode: SelfMode) -> Option<Vec<ParkedArg>> {
    let params_to_bind: Vec<_> = func
        .params
        .iter()
        .filter(|p| !(self_mode == SelfMode::SkipSelf && p.name == METHOD_SELF))
        .collect();
    let mut out: Vec<ParkedArg> = Vec::new();
    let mut positional_idx = 0usize;
    for arg in args {
        if matches!(&arg.value, simple_parser::ast::Expr::Spread(_)) {
            return None;
        }
        let simple_parser::ast::Expr::Identifier(caller) = &arg.value else {
            if arg.name.is_none() {
                positional_idx += 1;
            }
            continue;
        };
        let param_name = if let Some(name) = &arg.name {
            if params_to_bind.iter().any(|p| p.name == name.as_str() && p.variadic) {
                continue;
            }
            name.clone()
        } else {
            let param = params_to_bind.get(positional_idx);
            positional_idx += 1;
            match param {
                Some(p) if !p.variadic => p.name.clone(),
                // A variadic parameter swallows the rest, so no later
                // positional argument can be mapped safely.
                Some(_) => return None,
                None => continue,
            }
        };
        if caller == METHOD_SELF && self_mode == SelfMode::SkipSelf {
            continue;
        }
        out.push((caller.clone(), param_name));
    }
    Some(out)
}

/// Release the CALLER's handle on a reference-semantics argument for the
/// duration of the call, so the callee owns it uniquely.
///
/// `interpreter/expr/calls.rs`'s MECALL-OWNED fast path makes `w.put(x)` — a
/// `me` method that mutates `self.field.push(..)` — an in-place `Arc::make_mut`
/// by taking the receiver out of the frame that calls the method. That frame is
/// then the only holder, so the push is O(1). But when the receiver reached that
/// frame as a PARAMETER, every frame it travelled through still holds its own
/// binding of the same object, `Arc::strong_count > 1`, and the push deep-copies
/// the whole backing Vec. Accumulating n items through even one extra hop was
/// therefore O(n^2): measured 80,000 pushes = 80,000 clones / 3.2e9 elements /
/// 595 s, against 4 clones / 0.57 s for the direct shape. Every generated
/// `hc_enc_*` HIR encoder is exactly the multi-hop shape.
///
/// This is unobservable, not a semantic change: the caller frame is suspended
/// for the whole call and cannot read the binding, and the value it will hold
/// afterwards is already fixed — `write_back_mutable_arguments` overwrites it
/// with the callee's final value for precisely these argument shapes. A
/// `Value::Nil` placeholder is left behind so the write-back's
/// `outer_env.contains_key` test still sees the binding, and
/// `restore_parked_arguments` fills in anything the write-back declined (and is
/// the only restore on the error path).
///
/// What is deliberately NOT parked, because another observer would then see a
/// hole rather than a copy: non-local names (module globals are reachable
/// through MODULE_GLOBALS and the owner stores), `self`, a name passed more than
/// once in the same call, value-type structs (they keep value semantics and are
/// never written back wholesale), and non-container values. A genuine alias —
/// a second live binding of the same object elsewhere — is untouched by this and
/// still forces the copy-on-write clone, which is what preserves value
/// semantics.
///
/// Record: doc/08_tracking/bug/seed_receiver_multi_hop_cow_clone_2026-08-22.md
/// Diagnostic trap: report any write into an OUTER frame's `self` binding with
/// a value that cannot be a receiver. Gated on SIMPLE_DEBUG_FIELD_ACCESS.
/// Record: doc/08_tracking/bug/hir_register_imported_symbol_inner_self_bound_to_bool_2026-09-01.md
fn trap_self_write(site: &str, func_name: &str, caller_name: &str, value: &Value) {
    if caller_name != METHOD_SELF || !crate::interpreter::field_access_debug_enabled() {
        return;
    }
    if matches!(value, Value::Object { .. } | Value::Nil) {
        return;
    }
    eprintln!(
        "[self-write-trap] site={site} func={func_name} value_type={} value={}",
        value.type_name(),
        value.to_debug_string().chars().take(200).collect::<String>()
    );
}

/// One navigation step of a field-argument receiver path.
#[derive(Debug, Clone)]
enum FieldStep {
    /// Intermediate or leaf struct/class field.
    Field(String),
    /// Literal array index (`obj.items[0]`). ONLY integer literals are
    /// tracked: a non-literal index expression is never re-evaluated for
    /// write-back (its side effects would run twice), so arguments through
    /// one keep their previous no-write-back behavior.
    Index(i64),
}

/// Render a step list the way `mut_field_written` keys are compared
/// (`starts_with` guards): `mounts.[0].driver`.
fn render_field_steps(steps: &[FieldStep]) -> String {
    let mut out = String::new();
    for step in steps {
        match step {
            FieldStep::Field(name) => {
                if !out.is_empty() {
                    out.push('.');
                }
                out.push_str(name);
            }
            FieldStep::Index(i) => out.push_str(&format!("[{i}]")),
        }
    }
    out
}

/// Split a field-argument receiver into its root identifier and the
/// intermediate steps: `o.h` -> ("o", [Field("h")]), `o` -> ("o", []),
/// `o.items[0].h` -> ("o", [Field("items"), Index(0)]).
fn field_receiver_path(receiver: &simple_parser::ast::Expr) -> Option<(String, Vec<FieldStep>)> {
    match receiver {
        simple_parser::ast::Expr::Identifier(obj) => Some((obj.clone(), Vec::new())),
        simple_parser::ast::Expr::FieldAccess { receiver, field } => {
            let (obj, mut path) = field_receiver_path(receiver)?;
            path.push(FieldStep::Field(field.clone()));
            Some((obj, path))
        }
        simple_parser::ast::Expr::Index { receiver, index } => {
            // Literal indices only — see `FieldStep::Index`.
            let simple_parser::ast::Expr::Integer(idx) = index.as_ref() else {
                return None;
            };
            let (obj, mut path) = field_receiver_path(receiver)?;
            path.push(FieldStep::Index(*idx));
            Some((obj, path))
        }
        _ => None,
    }
}

/// Set `root.<steps...> = new`, copy-on-write along the path. False when the
/// path does not resolve through objects/arrays.
fn set_nested_path(root: &mut Value, steps: &[FieldStep], new: Value) -> bool {
    let Some((head, rest)) = steps.split_first() else {
        return false;
    };
    match (head, root) {
        (FieldStep::Field(name), Value::Object { fields, .. }) => {
            if rest.is_empty() {
                Arc::make_mut(fields).insert(name.clone(), new);
                true
            } else {
                match Arc::make_mut(fields).get_mut(name) {
                    Some(child) => set_nested_path(child, rest, new),
                    None => false,
                }
            }
        }
        // Reference-semantics class on the path (`o.h.items` with `o`/`h`
        // classes): write into the shared cell so every handle sees it. The
        // child is cloned out rather than recursed into under the write lock,
        // so a self-referencing chain cannot deadlock.
        (FieldStep::Field(name), Value::ClassInstance(instance)) => {
            if rest.is_empty() {
                instance.set_field(name.clone(), new);
                return true;
            }
            let Some(mut child) = instance.field(name) else {
                return false;
            };
            if !set_nested_path(&mut child, rest, new) {
                return false;
            }
            if !matches!(child, Value::ClassInstance(_)) {
                instance.set_field(name.clone(), child);
            }
            true
        }
        (FieldStep::Index(idx), Value::Array(items)) => {
            let raw = if *idx < 0 { *idx + items.len() as i64 } else { *idx };
            if raw < 0 || raw as usize >= items.len() {
                return false;
            }
            let idx = raw as usize;
            if rest.is_empty() {
                Arc::make_mut(items)[idx] = new;
                true
            } else {
                set_nested_path(&mut Arc::make_mut(items)[idx], rest, new)
            }
        }
        _ => false,
    }
}

static DEBUG_WBMA: LazyLock<bool> = LazyLock::new(|| std::env::var("SIMPLE_DEBUG_WBMA").is_ok());

fn is_non_writeback_scalar_type(ty: &Type) -> bool {
    match ty {
        Type::Simple(name) => matches!(
            name.as_str(),
            "i8" | "i16"
                | "i32"
                | "i64"
                | "isize"
                | "u8"
                | "u16"
                | "u32"
                | "u64"
                | "usize"
                | "f32"
                | "f64"
                | "bool"
                | "text"
                | "str"
                | "char"
                | "unit"
                | "void"
                | "()"
                | "nil"
        ),
        Type::Tuple(elems) => elems.is_empty(),
        Type::Function { .. } => true,
        Type::Optional(inner) => is_non_writeback_scalar_type(inner),
        Type::Capability { capability, inner } => {
            *capability != simple_parser::ast::ReferenceCapability::Exclusive
                && is_non_writeback_scalar_type(inner)
        }
        _ => false,
    }
}

/// True when parameter `p` of `func` writes its final value back to the
/// caller's argument place: an explicit `mut` parameter, or the receiver of a
/// `me` function. The receiver is parameter 0 of a `me` function whose
/// arguments bind it (`SelfMode::IncludeSelf`: a free `me f(self: T)`, or
/// `me f(w: T)` — the position decides, not the name). Without this a
/// value-type struct receiver took the by-value lane and every scalar field
/// write was dropped (seed_toplevel_me_no_writeback_under_interpreter_2026-12-15,
/// backend_interp_free_me_receiver_not_named_self_2026-12-15). Under
/// `SkipSelf` the receiver was bound by the method call, not from the args.
fn param_writes_back(func: &FunctionDef, p: &simple_parser::ast::Parameter, self_mode: SelfMode) -> bool {
    p.mutability.is_mutable()
        || (self_mode == SelfMode::IncludeSelf
            && func.is_me_method
            && !func.is_static
            && func.params.first().is_some_and(|first| std::ptr::eq(first, p)))
}

/// Fast O(params) predicate returning true when any non-skipped parameter of
/// `func` can participate in container, object/struct, `mut`, or `me self`
/// writeback. Scalar-only non-mut functions short-circuit both parking and
/// writeback with zero heap allocations.
fn func_has_writeback_candidates(func: &FunctionDef, self_mode: SelfMode) -> bool {
    func.params.iter().any(|p| {
        if self_mode == SelfMode::SkipSelf && p.name == METHOD_SELF {
            return false;
        }
        if param_writes_back(func, p, self_mode) {
            return true;
        }
        if p.name == METHOD_SELF && func.is_me_method {
            return true;
        }
        match &p.ty {
            Some(ty) => !is_non_writeback_scalar_type(ty),
            None => true,
        }
    })
}

fn park_written_back_arguments(
    func: &FunctionDef,
    args: &[Argument],
    outer_env: &mut Env,
    classes: &HashMap<String, Arc<ClassDef>>,
    self_mode: SelfMode,
) -> Vec<ParkedArg> {
    if args.is_empty() || !func_has_writeback_candidates(func, self_mode) {
        return Vec::new();
    }
    let has_parkable_ident = args.iter().any(|arg| {
        if let Expr::Identifier(caller) = &arg.value {
            if caller == METHOD_SELF && self_mode == SelfMode::SkipSelf {
                return false;
            }
            outer_env.is_local(caller.as_str())
                && matches!(
                    outer_env.get(caller.as_str()),
                    Some(
                        Value::Array(_)
                            | Value::ByteArray(_)
                            | Value::Dict(_)
                            | Value::Tuple(_)
                            | Value::Object { .. }
                    )
                )
        } else {
            false
        }
    });
    if !has_parkable_ident {
        return Vec::new();
    }
    let Some(bindings) = identifier_arg_bindings(func, args, self_mode) else {
        return Vec::new();
    };
    let mut parked: Vec<ParkedArg> = Vec::new();
    for (caller_name, param_name) in bindings.iter() {
        // Passed twice in the same call: the two parameters legitimately alias,
        // and only one write-back wins. Leave it alone.
        if bindings.iter().filter(|(c, _)| c == caller_name).count() > 1 {
            continue;
        }
        if !outer_env.is_local(caller_name.as_str()) {
            continue;
        }
        // `f(x.items, x)`: the Field write-back reads `x` from the caller
        // frame, so a Nil placeholder there would drop the write.
        let is_field_receiver_root = args.iter().any(|a| match &a.value {
            simple_parser::ast::Expr::FieldAccess { receiver, .. } => {
                field_receiver_path(receiver).is_some_and(|(root, _)| root == *caller_name)
            }
            _ => false,
        });
        if is_field_receiver_root {
            continue;
        }
        let parkable = match outer_env.get(caller_name.as_str()) {
            Some(v @ (Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Tuple(_) | Value::Object { .. })) => {
                !is_value_type_struct(v, classes)
            }
            _ => false,
        };
        if !parkable {
            continue;
        }
        // Drop the caller's Arc, keeping the name bound so the write-back's
        // `contains_key` gate still passes.
        // No trap here: this site writes `Value::Nil`, which `trap_self_write`
        // classifies as benign and ignores, so a truthful call is a guaranteed
        // no-op. (It previously passed a synthetic `Value::Bool(false)` purely
        // to force the trap to fire, which reported a value never written.)
        outer_env.insert(caller_name.clone(), Value::Nil);
        crate::perf_counters::bump(&crate::perf_counters::PARK_ARG_OK, 1);
        parked.push((caller_name.clone(), param_name.clone()));
    }
    parked
}

/// Refill any parked binding the write-back did not (error path, or a callee
/// that rebound the parameter to a non-container). Idempotent: a binding the
/// write-back already restored is left alone.
fn restore_parked_arguments(parked: &[ParkedArg], outer_env: &mut Env, local_env: &Env) {
    for (caller_name, param_name) in parked {
        if !matches!(outer_env.get(caller_name.as_str()), Some(Value::Nil)) {
            continue;
        }
        if let Some(value) = local_env.get(param_name.as_str()) {
            trap_self_write("restore_parked", param_name, caller_name, value);
            outer_env.insert(caller_name.clone(), value.clone());
        }
        crate::perf_counters::bump(&crate::perf_counters::PARK_ARG_RESTORED, 1);
    }
}

/// Peel every `&mut` layer off a value.
fn peel_borrow_mut(value: &Value) -> Value {
    let mut current = value.clone();
    while let Value::BorrowMut(borrow) = &current {
        let inner = borrow.inner().clone();
        current = inner;
    }
    current
}

/// A `&mut` argument to a non-scalar binds as the plain value, so every mutation
/// form in the callee (`p.f = v`, `p.a.b = v`, `p[i] = v`, `p.push(v)`) works on
/// it without each one having to know about `Value::BorrowMut`;
/// `write_back_borrow_arguments` stores the result back into the borrowed place.
/// A scalar has no projections to write through and keeps its wrapper so that
/// `*p` stays valid.
fn unwrap_aggregate_borrow(value: Value) -> Value {
    if !matches!(value, Value::BorrowMut(_)) {
        return value;
    }
    let peeled = peel_borrow_mut(&value);
    match peeled {
        Value::Int(_)
        | Value::UInt { .. }
        | Value::Float(_)
        | Value::Float32(_)
        | Value::Bool(_)
        | Value::Str(_)
        | Value::Symbol(_)
        | Value::Nil => value,
        aggregate => aggregate,
    }
}

/// True when `param` is declared `&mut T` or `mut T` (exclusive capability).
/// Both forms pass the caller's place by mutable reference and write back
/// reassigned values (including scalars into variables, fields, and list
/// elements) — matching HIR `borrowed_param_of_type`.
fn param_is_borrow_mut(param: &simple_parser::ast::Parameter) -> bool {
    matches!(
        &param.ty,
        Some(
            Type::Pointer {
                kind: simple_parser::ast::PointerKind::BorrowMut,
                ..
            } | Type::Capability {
                capability: simple_parser::ast::ReferenceCapability::Exclusive,
                ..
            }
        )
    )
}

/// Store a callee's final `&mut` / `mut T` parameter value into the place the caller
/// borrowed: `f(&mut x)`, `f(&mut a.b[i])`, or a bare `f(x)` / `f(xs[1])` against a
/// parameter declared `&mut T` or `mut T`.
///
/// The interpreter copies values into a callee (copy-on-write `Arc`s), so a
/// borrow is modelled as copy-in/copy-out. Unlike the by-value write-back below,
/// this one deliberately ignores the task #91 value-type exclusion: an explicit
/// `&mut` / `mut T` is what opts a `struct` out of value semantics. A throwing
/// callee publishes nothing, matching the by-value write-back's contract.
/// When `arg_places` is supplied (captured once at argument evaluation time),
/// pre-resolved places are reused so indexed places like `xs[next_idx()]` are
/// never evaluated a second time on write-back.
#[allow(clippy::too_many_arguments)]
pub(crate) fn write_back_borrow_arguments(
    func: &FunctionDef,
    args: &[Argument],
    arg_places: Option<&[Option<crate::interpreter::place::Place>]>,
    outer_env: &mut Env,
    local_env: &Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_mode: SelfMode,
) -> Result<(), CompileError> {
    let is_ref_mut = |arg: &Argument| {
        matches!(
            &arg.value,
            Expr::Unary {
                op: simple_parser::ast::UnaryOp::RefMut,
                ..
            }
        )
    };
    if !args.iter().any(is_ref_mut) && !func.params.iter().any(param_is_borrow_mut) {
        return Ok(());
    }
    let params: Vec<_> = func
        .params
        .iter()
        .filter(|p| !(self_mode == SelfMode::SkipSelf && p.name == METHOD_SELF))
        .collect();
    let named_params: HashSet<&str> = args.iter().filter_map(|a| a.name.as_deref()).collect();
    let mut positional_idx = 0usize;
    for (arg_idx, arg) in args.iter().enumerate() {
        if matches!(&arg.value, Expr::Spread(_)) {
            return Ok(());
        }
        let param = match &arg.name {
            Some(name) => params.iter().find(|p| p.name == name.as_str()),
            None => {
                while positional_idx < params.len() && named_params.contains(params[positional_idx].name.as_str()) {
                    positional_idx += 1;
                }
                positional_idx += 1;
                params.get(positional_idx - 1)
            }
        };
        let Some(param) = param.copied() else {
            continue;
        };
        if param.variadic {
            return Ok(());
        }
        let place_expr = match &arg.value {
            Expr::Unary {
                op: simple_parser::ast::UnaryOp::RefMut,
                operand,
            } => operand.as_ref(),
            bare if param_is_borrow_mut(param) => bare,
            _ => continue,
        };
        let Some(callee_val) = local_env.get(&param.name) else {
            continue;
        };
        let new_val = peel_borrow_mut(callee_val);
        // A field replaced behind the borrow is replaced in this caller too:
        // if it holds the struct by value, its own caller must keep the old one.
        if let Some((root, steps)) = field_receiver_path(place_expr) {
            let prefix: Option<Vec<String>> = steps
                .into_iter()
                .map(|step| match step {
                    FieldStep::Field(name) => Some(name),
                    FieldStep::Index(_) => None,
                })
                .collect();
            if let Some(prefix) = prefix {
                let forwards = take_param_forwards(Some(local_env), &param.name);
                if !forwards.is_empty() {
                    note_forwarded_replacements(outer_env, &root, &prefix, forwards);
                }
            }
        }
        // The place the `&mut` expression resolved when it was evaluated.
        if is_ref_mut(arg) {
            if let Some(Value::BorrowMut(borrow)) =
                local_env.get(&crate::interpreter::place::borrow_param_marker(&param.name))
            {
                if let Some(place) = borrow.place() {
                    crate::interpreter::place::write_place(outer_env, place, new_val);
                    continue;
                }
            }
        }
        // A caller variable that is itself a live borrow keeps its wrapper.
        if let Expr::Identifier(name) = place_expr {
            if let Some(Value::BorrowMut(borrow)) = outer_env.get(name) {
                *borrow.inner_mut() = new_val;
                continue;
            }
        }
        // Reuse the place captured once at argument-evaluation time so index
        // expressions like `xs[next_idx()]` are never evaluated twice.
        if let Some(place) = arg_places.and_then(|places| places.get(arg_idx)).and_then(|p| p.as_ref()) {
            if !place.root.is_empty()
                && !outer_env.is_local(&place.root)
                && !outer_env.contains_key(&place.root)
            {
                crate::interpreter::place::refresh_module_global_root(outer_env, &place.root);
            }
            if crate::interpreter::place::write_place(outer_env, place, new_val.clone()) {
                continue;
            }
        }
        match crate::interpreter::place::resolve_place(
            place_expr, outer_env, functions, classes, enums, impl_methods,
        )? {
            Some(place) => {
                if !place.root.is_empty()
                    && !outer_env.is_local(&place.root)
                    && !outer_env.contains_key(&place.root)
                {
                    crate::interpreter::place::refresh_module_global_root(outer_env, &place.root);
                }
                crate::interpreter::place::write_place(outer_env, &place, new_val);
            }
            // Not a place (a call result, say): the borrow was of a temporary,
            // which nothing can observe. A module global not promoted into this
            // frame is the one identifier case left.
            None => {
                if let Expr::Identifier(name) = place_expr {
                    if MODULE_GLOBALS.with(|cell| cell.borrow().contains_key(name)) {
                        crate::interpreter::interpreter_helpers::sync_flat_global(name, &new_val);
                    }
                }
            }
        }
    }
    Ok(())
}

/// Three-way merge of the final values of an all-`mut` aliased parameter group
/// against the shared pre-call array handle.
///
/// When the SAME caller array reaches two or more `mut` parameters, every
/// mutation inside the callee copy-on-write-forks its own `Arc` off that
/// shared handle (the interpreter's mutation paths re-read the binding and
/// `Arc::make_mut` while any sibling slot still holds a strong ref). The
/// pre-call handle itself is never parked for a multi-bound caller name, so
/// `base` here is still the pristine fork point. Each fork is replayed in
/// argument order:
///   * ptr-equal to `base` -> the parameter was never mutated; no contribution;
///   * `base`'s length-or-longer with `base` as an elementwise prefix ->
///     append-only (push/append/extend/insert-at-end); everything past
///     `base.len()` is new and is appended to the running result;
///   * same length as `base` -> in-place slot edits; only the changed slots
///     overwrite the running result;
///   * anything else (shrink, or a rewrite that is not a prefix extension) ->
///     the fork is the newest whole state; last replace wins, matching
///     shared-storage last-writer semantics.
///
/// Returns `None` when no fork contributed (the caller binding is left
/// untouched, exactly as the per-argument write-back would have). No
/// synchronization is introduced: this runs on the calling thread after the
/// callee has returned, and the decision uses only `Arc::ptr_eq` /
/// elementwise compares — compare-and-swap style handle identity, never a
/// lock, so concurrent execution semantics are unchanged.
///
/// Residual divergence, documented not hidden: a fork cannot record the
/// interleaving of a sibling's destructive op (pop/remove of a region a
/// sibling appended), so `push`-then-`pop` mixes across two `mut` aliases may
/// still differ from the JIT's truly-shared storage. The filed defect class
/// (append-only and in-place-edit traffic through aliased `mut` params) is
/// exact.
fn merge_aliased_seq_group<T: Clone + PartialEq>(base: &[T], forks: &[&[T]]) -> Option<Vec<T>> {
    let base_len = base.len();
    let mut merged: Vec<T> = base.to_vec();
    let mut changed = false;
    for &fork in forks {
        if fork.len() >= base_len && fork[..base_len] == *base {
            merged.extend_from_slice(&fork[base_len..]);
        } else if fork.len() == base_len {
            for (i, item) in fork.iter().enumerate() {
                if item != &base[i] {
                    merged[i] = item.clone();
                }
            }
        } else {
            merged = fork.to_vec();
        }
        changed = true;
    }
    changed.then_some(merged)
}

fn merge_aliased_dict_group(base: &DictMap, forks: &[&DictMap]) -> Option<DictMap> {
    let mut merged = base.clone();
    let mut changed = false;
    for &fork in forks {
        for k in base.keys() {
            if !fork.contains_key(k) {
                merged.shift_remove(k);
                changed = true;
            }
        }
        for (k, v) in fork.iter() {
            if base.get(k) != Some(v) {
                merged.insert(k.clone(), v.clone());
                changed = true;
            }
        }
    }
    changed.then_some(merged)
}

fn merge_aliased_mut_array_group(base: &Arc<ArrayData>, forks: &[Value]) -> Option<Vec<Value>> {
    let slices: Vec<&[Value]> = forks
        .iter()
        .filter_map(|fork| match fork {
            Value::Array(fork_arc) if !Arc::ptr_eq(fork_arc, base) => Some(fork_arc.as_slice()),
            _ => None,
        })
        .collect();
    if slices.is_empty() {
        return None;
    }
    merge_aliased_seq_group(base.as_slice(), &slices)
}

/// Reconcile shared container fields across two or more aliased by-value
/// struct/enum parameters (`f(a, a)`) against the caller's pre-call `base`.
fn merge_aliased_shared_collection_fields(base: &mut Value, forks: &[&Value]) -> bool {
    if forks.is_empty() {
        return false;
    }
    if let Value::Enum {
        enum_name: base_name,
        variant: base_variant,
        payload: Some(base_payload),
    } = base
    {
        let child_forks: Vec<&Value> = forks
            .iter()
            .filter_map(|fork| match fork {
                Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(payload),
                } if enum_name == base_name && variant == base_variant => Some(payload.as_ref()),
                _ => None,
            })
            .collect();
        let mut merged = (**base_payload).clone();
        if merge_aliased_shared_collection_fields(&mut merged, &child_forks) {
            **base_payload = merged;
            return true;
        }
        return false;
    }
    let Value::Object {
        fields: base_fields, ..
    } = base
    else {
        return false;
    };
    let fork_maps: Vec<&Arc<HashMap<String, Value>>> = forks
        .iter()
        .filter_map(|fork| match fork {
            Value::Object { fields, .. } if !Arc::ptr_eq(fields, base_fields) => Some(fields),
            _ => None,
        })
        .collect();
    if fork_maps.is_empty() {
        return false;
    }
    let mut updates: Vec<(String, Value)> = Vec::new();
    for (name, base_field) in base_fields.iter() {
        match base_field {
            Value::Array(base_arr) => {
                let changed: Vec<&Arc<ArrayData>> = fork_maps
                    .iter()
                    .filter_map(|m| match m.get(name) {
                        Some(Value::Array(f_arr)) if !Arc::ptr_eq(f_arr, base_arr) => Some(f_arr),
                        _ => None,
                    })
                    .collect();
                if changed.len() == 1 {
                    updates.push((name.clone(), Value::Array(Arc::clone(changed[0]))));
                } else if changed.len() >= 2 {
                    let slices: Vec<&[Value]> = changed.iter().map(|a| a.as_slice()).collect();
                    if let Some(merged) = merge_aliased_seq_group(base_arr.as_slice(), &slices) {
                        updates.push((name.clone(), Value::Array(Arc::new(ArrayData::from(merged)))));
                    }
                }
            }
            Value::ByteArray(base_bytes) => {
                let changed: Vec<&Arc<Vec<u8>>> = fork_maps
                    .iter()
                    .filter_map(|m| match m.get(name) {
                        Some(Value::ByteArray(f_bytes)) if !Arc::ptr_eq(f_bytes, base_bytes) => Some(f_bytes),
                        _ => None,
                    })
                    .collect();
                if changed.len() == 1 {
                    updates.push((name.clone(), Value::ByteArray(Arc::clone(changed[0]))));
                } else if changed.len() >= 2 {
                    let slices: Vec<&[u8]> = changed.iter().map(|b| b.as_slice()).collect();
                    if let Some(merged) = merge_aliased_seq_group(base_bytes.as_slice(), &slices) {
                        updates.push((name.clone(), Value::ByteArray(Arc::new(merged))));
                    }
                }
            }
            Value::Dict(base_dict) => {
                let changed: Vec<&Arc<DictMap>> = fork_maps
                    .iter()
                    .filter_map(|m| match m.get(name) {
                        Some(Value::Dict(f_dict)) if !Arc::ptr_eq(f_dict, base_dict) => Some(f_dict),
                        _ => None,
                    })
                    .collect();
                if changed.len() == 1 {
                    updates.push((name.clone(), Value::Dict(Arc::clone(changed[0]))));
                } else if changed.len() >= 2 {
                    let maps: Vec<&DictMap> = changed.iter().map(|d| d.as_ref()).collect();
                    if let Some(merged) = merge_aliased_dict_group(base_dict.as_ref(), &maps) {
                        updates.push((name.clone(), Value::Dict(Arc::new(merged))));
                    }
                }
            }
            Value::Object {
                fields: base_child, ..
            } => {
                let child_forks: Vec<&Value> = fork_maps
                    .iter()
                    .filter_map(|m| match m.get(name) {
                        Some(v @ Value::Object { fields, .. }) if !Arc::ptr_eq(fields, base_child) => Some(v),
                        _ => None,
                    })
                    .collect();
                if !child_forks.is_empty() {
                    let mut merged = base_field.clone();
                    if merge_aliased_shared_collection_fields(&mut merged, &child_forks) {
                        updates.push((name.clone(), merged));
                    }
                }
            }
            _ => {}
        }
    }
    if updates.is_empty() {
        return false;
    }
    let slots = Arc::make_mut(base_fields);
    for (name, value) in updates {
        slots.insert(name, value);
    }
    true
}

/// True when every index expression on the place path of `expr` can be
/// evaluated a second time without running user code, so the argument may be
/// read by plain evaluation after `resolve_place` already ran each index.
///
/// Literals, bound names and field reads never dispatch. An operator or a
/// nested index can: `a + b` calls a user `__add__` and `o[k]` a user
/// `__getitem__` when the operand is an `Object`. Receiver types are only known
/// at run time, so those shapes are decided on the CURRENT values: operator
/// operands must be builtin scalars and a nested index receiver a builtin
/// container, read from `env` (a name or a field chain on a name). Anything
/// else (an object, an unbound or module-level name, a call) takes the
/// hidden-binding path, which reads every index once.
/// Bug: doc/08_tracking/bug/seed_call_arg_operator_index_may_run_twice_2026-11-30.md
pub(crate) fn place_indices_side_effect_free(expr: &Expr, env: &Env) -> bool {
    fn literal(expr: &Expr) -> bool {
        matches!(
            expr,
            Expr::Integer(_) | Expr::TypedInteger(..) | Expr::Float(_) | Expr::Bool(_) | Expr::String(_) | Expr::Nil
        )
    }
    fn is_scalar(value: &Value) -> bool {
        matches!(
            value,
            Value::Int(_)
                | Value::UInt { .. }
                | Value::Float(_)
                | Value::Float32(_)
                | Value::Bool(_)
                | Value::Str(_)
                | Value::StrBytes(_)
                | Value::Nil
        )
    }
    fn is_builtin_container(value: &Value) -> bool {
        matches!(
            value,
            Value::Array(_)
                | Value::FrozenArray(_)
                | Value::ByteArray(_)
                | Value::FrozenByteArray(_)
                | Value::FixedSizeArray { .. }
                | Value::Tuple(_)
                | Value::LabeledTuple { .. }
                | Value::Dict(_)
                | Value::FrozenDict(_)
                | Value::Str(_)
                | Value::StrBytes(_)
        )
    }
    // Stored value of `name.f.g`; `None` for anything that is not a plain
    // field chain on a bound name.
    fn field_value(receiver: &Expr, field: &str, env: &Env) -> Option<Value> {
        match receiver {
            Expr::Identifier(name) => env.get(name)?.aggregate_field(field),
            Expr::FieldAccess { receiver, field: inner } => field_value(receiver, inner, env)?.aggregate_field(field),
            _ => None,
        }
    }
    // Is the current value of `expr` (a name or a field chain) of the kind `want` accepts?
    fn value_is(expr: &Expr, env: &Env, want: fn(&Value) -> bool) -> bool {
        match expr {
            Expr::Identifier(name) => env.get(name).is_some_and(want),
            Expr::FieldAccess { receiver, field } => field_value(receiver, field, env).is_some_and(|v| want(&v)),
            _ => false,
        }
    }
    // Operand of an operator: a builtin scalar, so no `__add__` / `__neg__` /
    // ... overload can be selected.
    fn scalar(expr: &Expr, env: &Env) -> bool {
        match expr {
            Expr::Identifier(_) | Expr::FieldAccess { .. } => value_is(expr, env, is_scalar),
            Expr::Unary { operand, .. } => scalar(operand, env),
            Expr::Binary { left, right, .. } => scalar(left, env) && scalar(right, env),
            other => literal(other),
        }
    }
    fn pure(expr: &Expr, env: &Env) -> bool {
        match expr {
            Expr::Identifier(_) => true,
            Expr::FieldAccess { receiver, .. } => pure(receiver, env),
            // Receiver of a nested index: a builtin container, so no `__getitem__`.
            Expr::Index { receiver, index } => value_is(receiver, env, is_builtin_container) && pure(index, env),
            Expr::Unary { .. } | Expr::Binary { .. } => scalar(expr, env),
            other => literal(other),
        }
    }
    match expr {
        Expr::Index { receiver, index } => pure(index, env) && place_indices_side_effect_free(receiver, env),
        Expr::FieldAccess { receiver, .. } | Expr::TupleIndex { receiver, .. } | Expr::ForceUnwrap(receiver) => {
            place_indices_side_effect_free(receiver, env)
        }
        _ => true,
    }
}

/// Snapshot the pre-call handles of non-local (module-global) container
/// identifier arguments so `write_back_mutable_arguments` can skip writing
/// back a stale unmutated parameter over a direct global mutation performed by
/// the callee (e.g. `f(SHARED)` doing `a = a + [7]; SHARED.push(3)`).
///
/// Holding this snapshot across `execute_function_body` pins the pre-call
/// container `Arc` at `strong_count >= 2`, which guarantees any in-place
/// mutation through the parameter MUST COW-fork a distinct `Arc`. Therefore
/// `same_container_handle(callee_val, pre_val)` at write-back time proves the
/// parameter was never mutated in place.
fn read_nonlocal_global(env: &Env, name: &str) -> Option<Value> {
    if let Some(val) = env.get(name) {
        return Some(val.clone());
    }
    if let Some((owner, source_name)) = env.global_binding(name) {
        if let Some(val) = crate::interpreter::owned_global(&owner, &source_name) {
            return Some(val);
        }
    }
    if env.scope().is_none() {
        let owner = crate::interpreter::CURRENT_EXEC_MODULE
            .with(|cell| cell.borrow().clone())
            .unwrap_or_else(|| std::sync::Arc::from("<entry>"));
        if let Some(val) = crate::interpreter::owned_global(&owner, name) {
            return Some(val);
        }
    }
    MODULE_GLOBALS.with(|cell| cell.borrow().get(name).cloned())
}

fn caller_binding_exists(env: &Env, name: &str) -> bool {
    if env.contains_key(name) {
        return true;
    }
    if env.is_local(name) {
        return false;
    }
    read_nonlocal_global(env, name).is_some()
}

fn read_caller_binding(env: &Env, name: &str) -> Option<Value> {
    if env.is_local(name) {
        env.get(name).cloned()
    } else {
        read_nonlocal_global(env, name)
    }
}

fn snapshot_nonlocal_container_args(
    func: &FunctionDef,
    args: &[Argument],
    outer_env: &Env,
    self_mode: SelfMode,
) -> Vec<(String, Value)> {
    if args.is_empty() || !func_has_writeback_candidates(func, self_mode) {
        return Vec::new();
    }
    let has_nonlocal_ident = args.iter().any(|arg| match &arg.value {
        Expr::Identifier(caller) => {
            !(caller == METHOD_SELF && self_mode == SelfMode::SkipSelf) && !outer_env.is_local(caller.as_str())
        }
        _ => false,
    });
    if !has_nonlocal_ident {
        return Vec::new();
    }
    let Some(bindings) = identifier_arg_bindings(func, args, self_mode) else {
        return Vec::new();
    };
    let mut snapshots = Vec::new();
    for (caller_name, _) in bindings {
        if outer_env.is_local(caller_name.as_str()) || snapshots.iter().any(|(n, _)| *n == caller_name) {
            continue;
        }
        if let Some(val) = read_nonlocal_global(outer_env, caller_name.as_str()) {
            if matches!(
                val,
                Value::Array(_)
                    | Value::ByteArray(_)
                    | Value::Dict(_)
                    | Value::Object { .. }
                    | Value::Tuple(_)
            ) {
                snapshots.push((caller_name, val));
            }
        }
    }
    snapshots
}

fn same_container_handle(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Array(x), Value::Array(y)) => Arc::ptr_eq(x, y),
        (Value::ByteArray(x), Value::ByteArray(y)) => Arc::ptr_eq(x, y),
        (Value::Dict(x), Value::Dict(y)) => Arc::ptr_eq(x, y),
        (Value::Object { class: ca, fields: fa }, Value::Object { class: cb, fields: fb }) => {
            ca == cb && Arc::ptr_eq(fa, fb)
        }
        (Value::Tuple(x), Value::Tuple(y)) => x == y,
        _ => false,
    }
}

/// Evaluate ONE call argument, at its turn in source order, together with the
/// caller place it designates (for the post-call `mut` write-back).
///
/// The place is resolved first; `resolve_place` runs each index expression
/// exactly once. When an index could run user code (`f(xs[c.next()])`,
/// `f(g[g.len() - 1])`), the argument value is then read through that same
/// place: the expression is evaluated with every index replaced by a hidden
/// binding holding the value the index already produced, so no index runs a
/// second time and any index value (int, text, float, object) works. Arguments
/// whose indices are pure keep the plain evaluation. A non-place argument
/// (call result, literal) gets `None`: `resolve_place` returns `None` before
/// evaluating any index there, so it is evaluated exactly once as written.
/// Bug: seed_call_arg_double_eval_after_overload_probe_2026-11-28.
pub(crate) fn evaluate_argument_with_place(
    expr: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Value, Option<crate::interpreter::place::Place>), CompileError> {
    use crate::interpreter::place::{resolve_place, Place, Projection};
    // Projection chain rooted at a call (`raise(k.held().r)`,
    // `raise(k.held().rs[0])`, `grow(k.held().xs)`): when the call returns a
    // reference-semantics `ClassInstance`, the projected slot is a live place
    // whose root is that shared instance. Evaluate the call root ONCE so side
    // effects never repeat.
    if matches!(
        expr,
        Expr::FieldAccess { .. } | Expr::Index { .. } | Expr::TupleIndex { .. } | Expr::ForceUnwrap(_)
    ) {
        fn call_root_of(e: &Expr) -> &Expr {
            match e {
                Expr::FieldAccess { receiver, .. }
                | Expr::Index { receiver, .. }
                | Expr::TupleIndex { receiver, .. } => call_root_of(receiver),
                Expr::ForceUnwrap(inner) => call_root_of(inner),
                other => other,
            }
        }
        fn replace_call_root(e: &Expr, name: &str) -> Expr {
            match e {
                Expr::FieldAccess { receiver, field } => Expr::FieldAccess {
                    receiver: Box::new(replace_call_root(receiver, name)),
                    field: field.clone(),
                },
                Expr::Index { receiver, index } => Expr::Index {
                    receiver: Box::new(replace_call_root(receiver, name)),
                    index: index.clone(),
                },
                Expr::TupleIndex { receiver, index } => Expr::TupleIndex {
                    receiver: Box::new(replace_call_root(receiver, name)),
                    index: *index,
                },
                Expr::ForceUnwrap(inner) => Expr::ForceUnwrap(Box::new(replace_call_root(inner, name))),
                _ => Expr::Identifier(name.to_string()),
            }
        }
        let root = call_root_of(expr);
        if matches!(root, Expr::Call { .. } | Expr::MethodCall { .. }) {
            let root_val = if matches!(root, Expr::MethodCall { .. }) {
                let (val, upd) = crate::interpreter::interpreter_helpers::handle_method_call_with_self_update(
                    root,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                if let Some((obj_name, new_self)) = upd {
                    env.insert(obj_name.clone(), new_self);
                    if !env.is_local(&obj_name) {
                        crate::interpreter::place::sync_module_global(env, &obj_name);
                    }
                }
                val
            } else {
                evaluate_expr(root, env, functions, classes, enums, impl_methods)?
            };
            thread_local! {
                static ARG_CALL_ROOT_SEQ: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
            }
            let seq = ARG_CALL_ROOT_SEQ.with(|c| {
                let id = c.get().wrapping_add(1);
                c.set(id);
                id
            });
            let tmp_name = format!("\u{0}arg_call_root_{seq}");
            let class_inst = match &root_val {
                Value::ClassInstance(inst) => Some(Arc::clone(inst)),
                _ => None,
            };
            env.insert(tmp_name.clone(), root_val);
            let rewritten = replace_call_root(expr, &tmp_name);
            let res = evaluate_argument_with_place(&rewritten, env, functions, classes, enums, impl_methods);
            env.remove(&tmp_name);
            let (value, place) = res?;
            let final_place = match (class_inst, place) {
                (Some(inst), Some(p)) if !p.projections.is_empty() => Some(Place {
                    root: String::new(),
                    root_instance: Some(inst),
                    projections: p.projections,
                }),
                _ => None,
            };
            return Ok((value, final_place));
        }
    }
    if place_indices_side_effect_free(expr, env) {
        let place = resolve_place(expr, env, functions, classes, enums, impl_methods).unwrap_or(None);
        let value = evaluate_expr(expr, env, functions, classes, enums, impl_methods)?;
        return Ok((value, place));
    }
    let Some(place) = resolve_place(expr, env, functions, classes, enums, impl_methods)? else {
        return Ok((evaluate_expr(expr, env, functions, classes, enums, impl_methods)?, None));
    };
    // Same root-first order `resolve_place` pushed the index projections in.
    fn bind_indices(expr: &Expr, names: &mut Vec<String>) -> Expr {
        match expr {
            Expr::Index { receiver, .. } => {
                let receiver = bind_indices(receiver, names);
                // NUL-prefixed: no Simple program can spell this binding.
                let name = format!("\u{0}arg_index_{}", names.len());
                names.push(name.clone());
                Expr::Index { receiver: Box::new(receiver), index: Box::new(Expr::Identifier(name)) }
            }
            Expr::FieldAccess { receiver, field } => {
                Expr::FieldAccess { receiver: Box::new(bind_indices(receiver, names)), field: field.clone() }
            }
            Expr::TupleIndex { receiver, index } => {
                Expr::TupleIndex { receiver: Box::new(bind_indices(receiver, names)), index: *index }
            }
            Expr::ForceUnwrap(inner) => Expr::ForceUnwrap(Box::new(bind_indices(inner, names))),
            other => other.clone(),
        }
    }
    let mut names = Vec::new();
    let read = bind_indices(expr, &mut names);
    let indices = place.projections.iter().filter_map(|p| match p {
        Projection::Index(value) => Some(value.clone()),
        _ => None,
    });
    let mut saved = Vec::with_capacity(names.len());
    for (name, value) in names.iter().zip(indices) {
        saved.push((name.clone(), env.get(name).cloned()));
        env.insert(name.clone(), value);
    }
    let value = evaluate_expr(&read, env, functions, classes, enums, impl_methods);
    for (name, old) in saved.into_iter().rev() {
        match old {
            Some(old) => {
                env.insert(name, old);
            }
            None => {
                env.remove(&name);
            }
        }
    }
    Ok((value?, Some(place)))
}

/// Evaluate every argument once, left to right, with its write-back place
/// (see `evaluate_argument_with_place`). A spread argument has no place.
pub(crate) fn evaluate_arguments_with_places(
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Vec<Value>, Vec<Option<crate::interpreter::place::Place>>), CompileError> {
    let mut values = Vec::with_capacity(args.len());
    let mut places = Vec::with_capacity(args.len());
    for arg in args {
        if matches!(arg.value, Expr::Spread(_)) {
            values.push(evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?);
            places.push(None);
        } else {
            let (value, place) = evaluate_argument_with_place(&arg.value, env, functions, classes, enums, impl_methods)?;
            values.push(value);
            places.push(place);
        }
    }
    Ok((values, places))
}

pub(crate) fn evaluate_arguments_with_places_for_candidates(
    args: &[Argument],
    candidates: &[&FunctionDef],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Vec<Value>, Vec<Option<crate::interpreter::place::Place>>), CompileError> {
    if candidates.is_empty() || args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
        return evaluate_arguments_with_places(args, env, functions, classes, enums, impl_methods);
    }
    let named_params: std::collections::HashSet<&str> = args.iter().filter_map(|a| a.name.as_deref()).collect();
    let mut values = Vec::with_capacity(args.len());
    let mut places = Vec::with_capacity(args.len());
    let mut positional_idx = 0usize;
    for arg in args {
        let mut expected_bool = true;
        for cand in candidates {
            let params_to_bind: Vec<&simple_parser::ast::Parameter> = cand
                .params
                .iter()
                .filter(|p| p.name != "self")
                .collect();
            let param = if let Some(name) = &arg.name {
                params_to_bind.iter().copied().find(|p| &p.name == name)
            } else {
                params_to_bind
                    .iter()
                    .filter(|p| !named_params.contains(p.name.as_str()))
                    .nth(positional_idx)
                    .copied()
            };
            let is_bool = param.and_then(|p| p.ty.as_ref()).is_some_and(|ty| {
                matches!(
                    crate::interpreter::resolve_declared_type_alias(ty),
                    Type::Simple(ref n) if n == "bool"
                )
            });
            if !is_bool {
                expected_bool = false;
                break;
            }
        }
        if arg.name.is_none() {
            positional_idx += 1;
        }
        let target = expected_bool.then(|| Type::Simple("bool".to_string()));
        let _guard = crate::interpreter::push_expected_target_type(target);
        let (value, place) = evaluate_argument_with_place(&arg.value, env, functions, classes, enums, impl_methods)?;
        values.push(value);
        places.push(place);
    }
    Ok((values, places))
}

// Bug #19 fix: write back mutable-container parameters to caller's bindings.
//
// When a function is called with a simple identifier argument (e.g., `f(a)`)
// and the parameter is a mutable container type (Array / Dict / Object /
// Tuple), any mutation the callee performed to its local parameter binding
// should be observed by the caller. The interpreter stores arrays / dicts /
// objects as `Arc<_>` with copy-on-write semantics, so mutations inside the
// callee produce a new Arc in the callee's local env and are NOT visible to
// the caller unless we explicitly propagate the final callee value back.
//
// This is only done for identifier arguments and positional one-level field
// arguments, and only for container types; primitives keep value semantics.
fn write_back_mutable_arguments(
    func: &FunctionDef,
    args: &[Argument],
    arg_places: &[Option<crate::interpreter::place::Place>],
    pre_global_args: &[(String, Value)],
    outer_env: &mut Env,
    local_env: &Env,
    classes: &HashMap<String, Arc<ClassDef>>,
    self_mode: SelfMode,
) {
    if args.is_empty() || !func_has_writeback_candidates(func, self_mode) {
        return;
    }
    let has_writeback_arg = args.iter().enumerate().any(|(idx, arg)| match &arg.value {
        Expr::Identifier(caller) => !(caller == METHOD_SELF && self_mode == SelfMode::SkipSelf),
        Expr::FieldAccess { .. } => arg.name.is_none(),
        _ => arg.name.is_none() && arg_places.get(idx).is_some_and(Option::is_some),
    });
    if !has_writeback_arg {
        return;
    }
    if *DEBUG_WBMA {
        eprintln!(
            "[wbma-enter] func={} nargs={} outer_env_has_b={}",
            func.name,
            args.len(),
            outer_env.contains_key("b")
        );
    }
    let params_to_bind: Vec<_> = func
        .params
        .iter()
        .filter(|p| !(self_mode == SelfMode::SkipSelf && p.name == METHOD_SELF))
        .collect();
    let mut positional_idx = 0usize;
    let mut positional_mapping_valid = true;
    // Caller bindings already written back on behalf of a `mut` parameter.
    // When the SAME caller variable is passed to both a `mut` and a non-`mut`
    // parameter (aliasing, e.g. `touch(arr, arr)` against
    // `fn touch(mut a: [i64], b: [i64])`), the non-`mut` parameter still holds
    // the pre-call snapshot. Writing that snapshot back afterwards silently
    // reverts the mutation the `mut` parameter legitimately made, with no
    // diagnostic and exit code 0. Track the mutated names and never let a
    // non-`mut` parameter clobber one.
    let mut mut_written: std::collections::HashSet<String> = std::collections::HashSet::new();
    // Same rule for `obj.field` arguments: `f(h.items, h.items)` against
    // `fn f(mut a, b)` must not let `b`'s stale snapshot revert `a`'s write.
    let mut mut_field_written: std::collections::HashSet<(String, String)> = std::collections::HashSet::new();

    // All-`mut` aliased groups (both-aliases-`mut` residual of this bug's doc):
    // when the SAME caller array binding reaches two or more `mut` parameters,
    // each body mutation legitimately COW-forks its own `Arc`, and the
    // per-argument last-wins write-back below drops every fork but the last
    // (`push_both(z, z)` kept [1,8], losing the [1,7] fork — interpreter 2 vs
    // JIT 3). The caller handle is never parked for a multi-bound name (see
    // `park_written_back_arguments`), so it is still the pristine pre-call
    // base at this point: merge each all-`mut` group's forks back against it
    // and write ONE reconciled value, then skip the group's members in the
    // per-argument loop. Groups mixing `mut` and non-`mut` members keep the
    // existing per-argument path (the mut/immut clobber guard above).
    let mut merged_group_params: HashSet<String> = HashSet::new();
    if let Some(bindings) = identifier_arg_bindings(func, args, self_mode) {
        let mut groups: HashMap<String, Vec<(String, bool)>> = HashMap::new();
        for (caller_name, param_name) in &bindings {
            let param_is_mut = params_to_bind
                .iter()
                .find(|p| p.name == param_name.as_str())
                .map(|p| param_writes_back(func, p, self_mode))
                .unwrap_or(false);
            groups
                .entry(caller_name.clone())
                .or_default()
                .push((param_name.clone(), param_is_mut));
        }
        // A `mut` class parameter mutated the caller's object through the
        // shared cell. Record it up front, before any argument is written
        // back, so a non-`mut` `obj.field` sibling holding the pre-call
        // snapshot cannot clobber it regardless of argument order
        // (`f(x, x.items)` and `f(x.items, x)` alike).
        for (caller_name, members) in &groups {
            let class_mutated = members.iter().any(|(param_name, is_mut)| {
                *is_mut && matches!(local_env.get(param_name.as_str()), Some(Value::ClassInstance(_)))
            });
            if class_mutated {
                mut_written.insert(caller_name.clone());
            }
        }
        for (caller_name, members) in &groups {
            if members.len() < 2 {
                continue;
            }
            if members.iter().all(|(_, is_mut)| *is_mut) {
                let Some(Value::Array(base)) = outer_env.get(caller_name.as_str()) else {
                    continue;
                };
                let base = Arc::clone(base);
                let mut forks: Vec<Value> = Vec::with_capacity(members.len());
                for (param_name, _) in members {
                    if let Some(v) = local_env.get(param_name.as_str()) {
                        forks.push(v.clone());
                    }
                }
                if let Some(merged) = merge_aliased_mut_array_group(&base, &forks) {
                    let new_val = Value::Array(Arc::new(ArrayData::from(merged)));
                    trap_self_write("write_back_ident_merged", &func.name, caller_name, &new_val);
                    outer_env.insert(caller_name.clone(), new_val);
                    if !outer_env.is_local(caller_name) {
                        crate::interpreter::place::sync_module_global(outer_env, caller_name);
                    }
                }
                for (param_name, _) in members {
                    merged_group_params.insert(param_name.clone());
                }
            } else if !members.iter().any(|(_, is_mut)| *is_mut)
                && outer_env
                    .get(caller_name.as_str())
                    .is_some_and(|v| is_value_type_struct(v, classes) || matches!(v, Value::Enum { .. }))
            {
                let taken = outer_env.take_frame_owned(caller_name);
                let took = taken.is_some();
                if let Some(mut caller_val) = taken.or_else(|| outer_env.get(caller_name.as_str()).cloned()) {
                    let forks: Vec<&Value> = members
                        .iter()
                        .filter_map(|(param_name, _)| local_env.get(param_name.as_str()))
                        .collect();
                    if merge_aliased_shared_collection_fields(&mut caller_val, &forks) {
                        outer_env.insert(caller_name.clone(), caller_val);
                        if !outer_env.is_local(caller_name) {
                            crate::interpreter::place::sync_module_global(outer_env, caller_name);
                        }
                    } else if took {
                        outer_env.restore_frame_owned(caller_name.clone(), caller_val);
                    }
                }
                for (param_name, _) in members {
                    merged_group_params.insert(param_name.clone());
                }
            }
        }
    }

    for (arg_idx, arg) in args.iter().enumerate() {
        // A spread can bind multiple parameters, so later positional arguments
        // cannot be reconstructed safely without binder provenance. Named
        // arguments remain safe because they identify their parameter.
        if matches!(&arg.value, simple_parser::ast::Expr::Spread(_)) {
            positional_mapping_valid = false;
            continue;
        }
        // Determine the caller binding name and the callee parameter name.
        // For FieldAccess args (e.g., `self.values`), we track separately
        // so we can write back into the object field after the call.
        enum ArgSource {
            Ident {
                caller_name: String,
                param_name: String,
            },
            Field {
                obj_name: String,
                // Intermediate steps between `obj_name` and `field_name`
                // (`o.h.items` -> [Field("h")], `o.items[0].h` ->
                // [Field("items"), Index(0)]); empty for the one-level case.
                path: Vec<FieldStep>,
                field_name: String,
                param_name: String,
            },
            // General place argument (`o.items[i].driver`, including
            // non-literal index expressions): the place was captured
            // before the call, at argument-evaluation time.
            Place {
                place: crate::interpreter::place::Place,
                param_name: String,
            },
        }
        let source = if let Some(name) = &arg.name {
            // Named argument: match param by name
            if params_to_bind.iter().any(|p| p.name == name.as_str() && p.variadic) {
                continue;
            }
            if let simple_parser::ast::Expr::Identifier(caller) = &arg.value {
                ArgSource::Ident {
                    caller_name: caller.clone(),
                    param_name: name.clone(),
                }
            } else {
                continue;
            }
        } else {
            if !positional_mapping_valid {
                continue;
            }
            let param = match params_to_bind.get(positional_idx) {
                Some(p) => p,
                None => {
                    positional_idx += 1;
                    continue;
                }
            };
            positional_idx += 1;
            if param.variadic {
                positional_mapping_valid = false;
                continue;
            }
            if let simple_parser::ast::Expr::Identifier(caller) = &arg.value {
                ArgSource::Ident {
                    caller_name: caller.clone(),
                    param_name: param.name.clone(),
                }
            } else if let simple_parser::ast::Expr::FieldAccess { receiver, field } = &arg.value {
                match field_receiver_path(receiver) {
                    Some((obj, path)) => ArgSource::Field {
                        obj_name: obj,
                        path,
                        field_name: field.clone(),
                        param_name: param.name.clone(),
                    },
                    None => match arg_places.get(arg_idx).cloned().flatten() {
                        Some(place) => ArgSource::Place {
                            place,
                            param_name: param.name.clone(),
                        },
                        None => continue,
                    },
                }
            } else {
                match arg_places.get(arg_idx).cloned().flatten() {
                    Some(place) => ArgSource::Place {
                        place,
                        param_name: param.name.clone(),
                    },
                    None => continue,
                }
            }
        };
        match source {
            ArgSource::Ident {
                caller_name,
                param_name,
            } => {
                if caller_name == METHOD_SELF && self_mode == SelfMode::SkipSelf {
                    continue;
                }
                if merged_group_params.contains(&param_name) {
                    // Member of an all-`mut` aliased group already reconciled
                    // by the three-way merge pre-pass above.
                    continue;
                }
                let param_is_mut = params_to_bind
                    .iter()
                    .find(|p| p.name == param_name)
                    .map(|p| param_writes_back(func, p, self_mode))
                    .unwrap_or(false);
                // Aliased argument: a non-`mut` parameter must never overwrite a
                // caller binding that a `mut` parameter has already updated.
                if !param_is_mut
                    && (mut_written.contains(&caller_name)
                        || mut_field_written.iter().any(|(o, _)| *o == caller_name))
                {
                    continue;
                }
                if *DEBUG_WBMA {
                    eprintln!(
                        "[wbma-ident] func={} caller_name={} param_name={} callee_present={} outer_has={}",
                        func.name,
                        caller_name,
                        param_name,
                        local_env.get(&param_name).is_some(),
                        outer_env.contains_key(&caller_name)
                    );
                }
                if let Some(callee_val) = local_env.get(&param_name) {
                    // A `mut` class parameter mutated the caller's object through
                    // the shared cell (recorded in `mut_written` by the pre-pass):
                    // nothing to write back.
                    if param_is_mut && matches!(callee_val, Value::ClassInstance(_)) {
                        mut_written.insert(caller_name.clone());
                        continue;
                    }
                    // `x: mut i64` (type-position `mut` capability) binds a plain
                    // caller variable by reference: write a scalar reassignment
                    // back. See mut_param_annotation_no_reference_propagation_2026-07-20.
                    let param_type_is_mut = params_to_bind.iter().any(|p| {
                        p.name == param_name
                            && matches!(
                                p.ty,
                                Some(Type::Capability {
                                    capability: simple_parser::ast::ReferenceCapability::Exclusive,
                                    ..
                                })
                            )
                    });
                    if param_type_is_mut
                        && !matches!(
                            callee_val,
                            Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Object { .. } | Value::Tuple(_)
                        )
                        && outer_env.contains_key(&caller_name)
                    {
                        let new_val = callee_val.clone();
                        mut_written.insert(caller_name.clone());
                        outer_env.insert(caller_name.clone(), new_val);
                        if !outer_env.is_local(&caller_name) {
                            crate::interpreter::place::sync_module_global(outer_env, &caller_name);
                        }
                        continue;
                    }
                    // Value-type structs (task #91) keep VALUE semantics: never
                    // write callee mutations back to the caller's binding, unless the
                    // parameter is an explicit `mut` one (then full write-back).
                    if (param_is_mut || !is_value_type_struct(callee_val, classes))
                        && matches!(
                            callee_val,
                            Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Object { .. } | Value::Tuple(_)
                        )
                        && caller_binding_exists(outer_env, &caller_name)
                    {
                        // A module-level binding passed as an argument whose
                        // parameter handle is still identical to its pre-call
                        // snapshot was never mutated via the parameter (or was
                        // replaced and restored to its unmutated pre-call
                        // handle). Skip writing it back so any direct mutation
                        // performed on the global by its own name during the
                        // call (`f(SHARED)` doing `a = a + [7]; SHARED.push(3)`)
                        // is not clobbered by the stale snapshot.
                        if !outer_env.is_local(&caller_name)
                            && pre_global_args
                                .iter()
                                .any(|(name, pre)| name == &caller_name && same_container_handle(callee_val, pre))
                        {
                            continue;
                        }
                        let new_val = callee_val.clone();
                        trap_self_write("write_back_ident", &func.name, &caller_name, &new_val);
                        if param_is_mut {
                            mut_written.insert(caller_name.clone());
                            let forwards = take_param_forwards(Some(local_env), &param_name);
                            if !forwards.is_empty() {
                                note_forwarded_replacements(outer_env, &caller_name, &[], forwards);
                            }
                        }
                        outer_env.insert(caller_name.clone(), new_val);
                        // A module-level `var` passed from module scope: reads
                        // resolve through the module-global stores, so the
                        // frame insert alone is invisible to the caller.
                        if !outer_env.is_local(&caller_name) {
                            crate::interpreter::place::sync_module_global(outer_env, &caller_name);
                        }
                    } else if !param_is_mut
                        && (is_value_type_struct(callee_val, classes)
                            || matches!(callee_val, Value::Enum { .. }))
                    {
                        // Value-type struct or enum: fields stay value-copied,
                        // but container-valued fields (including containers
                        // nested inside an enum variant payload, e.g.
                        // `DriverInstance.RamFs(d)` reaching `d.fd_table`) are
                        // shared handles. See merge_shared_collection_fields.
                        // Take the caller's handle OUT of the frame before
                        // mutating: `get().cloned()` leaves `outer_env` holding
                        // the same `Arc`, so the `Arc::make_mut` inside
                        // merge_shared_collection_fields ALWAYS deep-copies the
                        // struct's whole field map -- copy-on-write against an
                        // alias that is dead, since the binding is overwritten
                        // immediately after. `take_frame_owned` fires only when
                        // this frame is the value's sole home, and the
                        // no-change path restores it exactly.
                        let taken = outer_env.take_frame_owned(&caller_name);
                        let took = taken.is_some();
                        if let Some(mut caller_val) = taken.or_else(|| {
                            if outer_env.is_local(&caller_name) {
                                outer_env.get(&caller_name).cloned()
                            } else {
                                read_nonlocal_global(outer_env, &caller_name)
                            }
                        }) {
                            if merge_shared_collection_fields(&mut caller_val, callee_val) {
                                outer_env.insert(caller_name.clone(), caller_val);
                                if !outer_env.is_local(&caller_name) {
                                    crate::interpreter::place::sync_module_global(outer_env, &caller_name);
                                }
                            } else if took {
                                outer_env.restore_frame_owned(caller_name, caller_val);
                            }
                        }
                    }
                }
            }
            ArgSource::Field {
                obj_name,
                path,
                field_name,
                param_name,
            } => {
                // Write back mutated field value into the caller's object.
                // e.g., `write_first(self.values, next)` — after the call,
                // write the callee's `values` param back into `self.values`.
                let field_param_is_mut = params_to_bind
                    .iter()
                    .find(|p| p.name == param_name)
                    .map(|p| param_writes_back(func, p, self_mode))
                    .unwrap_or(false);
                if !path.is_empty() {
                    // Nested receiver (`o.h.items`, `o.items[0].driver`): an
                    // explicit `mut` parameter writes back the whole parameter
                    // through the path; a non-mut parameter carries only shared
                    // container handles (the same value semantics as a top-level
                    // value-type struct argument). Without the non-mut merge, a
                    // container mutation through a by-value argument nested in an
                    // array element or enum payload is silently dropped — the
                    // two-hop place chain of
                    // doc/08_tracking/bug/seed_interpreter_cross_module_struct_field_read_zero_2026-11-05.md.
                    let callee_val = local_env.get(&param_name).cloned();
                    if field_param_is_mut {
                        if let Some(callee_val) = callee_val {
                            if matches!(
                                callee_val,
                                Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Object { .. } | Value::Tuple(_) | Value::Enum { .. }
                            ) {
                                if let Some(mut root) = read_caller_binding(outer_env, &obj_name) {
                                    let mut steps = path.clone();
                                    steps.push(FieldStep::Field(field_name.clone()));
                                    let prefix: Option<Vec<String>> = steps
                                        .iter()
                                        .map(|step| match step {
                                            FieldStep::Field(name) => Some(name.clone()),
                                            FieldStep::Index(_) => None,
                                        })
                                        .collect();
                                    if let Some(prefix) = prefix {
                                        let forwards = take_param_forwards(Some(local_env), &param_name);
                                        if !forwards.is_empty() {
                                            note_forwarded_replacements(outer_env, &obj_name, &prefix, forwards);
                                        }
                                    }
                                    if set_nested_path(&mut root, &steps, callee_val) {
                                        mut_field_written
                                            .insert((obj_name.clone(), render_field_steps(&steps)));
                                        outer_env.insert(obj_name.clone(), root);
                                        if !outer_env.is_local(&obj_name) {
                                            crate::interpreter::place::sync_module_global(outer_env, &obj_name);
                                        }
                                    }
                                }
                            }
                        }
                        continue;
                    }
                    if mut_written.contains(&obj_name) {
                        continue;
                    }
                    if let Some(callee_val) = callee_val {
                        if matches!(
                            callee_val,
                            Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Tuple(_)
                        ) {
                            let mut steps = path.clone();
                            steps.push(FieldStep::Field(field_name.clone()));
                            let key = render_field_steps(&steps);
                            if mut_field_written.iter().any(|(o, f)| {
                                *o == obj_name && (*f == key || f.starts_with(&format!("{key}.")))
                            }) {
                                continue;
                            }
                            let taken = outer_env.take_frame_owned(&obj_name);
                            let took = taken.is_some();
                            if let Some(mut root) = taken.or_else(|| read_caller_binding(outer_env, &obj_name)) {
                                if set_nested_path(&mut root, &steps, callee_val) {
                                    outer_env.insert(obj_name.clone(), root);
                                    if !outer_env.is_local(&obj_name) {
                                        crate::interpreter::place::sync_module_global(outer_env, &obj_name);
                                    }
                                } else if took {
                                    outer_env.restore_frame_owned(obj_name, root);
                                }
                            }
                        } else if matches!(callee_val, Value::Object { .. } | Value::Enum { .. }) {
                            let taken = outer_env.take_frame_owned(&obj_name);
                            let took = taken.is_some();
                            if let Some(mut root) = taken.or_else(|| read_caller_binding(outer_env, &obj_name)) {
                                let mut steps: Vec<crate::interpreter::place::SubjectStep> = path
                                    .iter()
                                    .map(|step| match step {
                                        FieldStep::Field(name) => {
                                            crate::interpreter::place::SubjectStep::Field(name.clone())
                                        }
                                        FieldStep::Index(idx) => crate::interpreter::place::SubjectStep::Index(*idx),
                                    })
                                    .collect();
                                steps.push(crate::interpreter::place::SubjectStep::Field(field_name.clone()));
                                if crate::interpreter::place::merge_subject_step(&mut root, &steps, &callee_val) {
                                    outer_env.insert(obj_name.clone(), root);
                                    if !outer_env.is_local(&obj_name) {
                                        crate::interpreter::place::sync_module_global(outer_env, &obj_name);
                                    }
                                } else if took {
                                    outer_env.restore_frame_owned(obj_name, root);
                                }
                            }
                        }
                    }
                    continue;
                }
                if !field_param_is_mut
                    && (mut_field_written.iter().any(|(o, f)| {
                        *o == obj_name && (*f == field_name || f.starts_with(&format!("{field_name}.")))
                    }) || mut_written.contains(&obj_name))
                {
                    continue;
                }
                if let Some(callee_val) = local_env.get(&param_name).cloned() {
                    // Value-type structs (task #91) keep VALUE semantics: a
                    // struct passed as `obj.field` is not mutated back either,
                    // unless the parameter writes back (`mut`, or a `me`
                    // receiver: `f(o.inner)` against `me f(self: Inner)`).
                    // Mirrors the identifier-argument arm above.
                    if (field_param_is_mut || !is_value_type_struct(&callee_val, classes))
                        && matches!(
                            callee_val,
                            Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Object { .. } | Value::Tuple(_)
                        )
                    {
                        // Same dead-alias copy-on-write as the value-type path
                        // above: with `get().cloned()` the frame still holds the
                        // other handle, so `Arc::make_mut` is guaranteed to copy
                        // the object's whole field map on every `f(obj.field)`
                        // write-back. Take it when this frame owns it outright.
                        let taken = outer_env.take_frame_owned(&obj_name);
                        let took = taken.is_some();
                        if let Some(obj_val) = taken.or_else(|| read_caller_binding(outer_env, &obj_name)) {
                            match obj_val {
                                Value::Object { class, mut fields } => {
                                    if crate::perf_counters::enabled() {
                                        crate::perf_counters::bump(&crate::perf_counters::FIELD_WRITEBACK_CALLS, 1);
                                        if Arc::strong_count(&fields) > 1 {
                                            crate::perf_counters::bump(
                                                &crate::perf_counters::FIELD_WRITEBACK_MAP_CLONES,
                                                1,
                                            );
                                        }
                                    }
                                    if field_param_is_mut {
                                        mut_field_written.insert((obj_name.clone(), field_name.clone()));
                                        let forwards = take_param_forwards(Some(local_env), &param_name);
                                        if !forwards.is_empty() {
                                            note_forwarded_replacements(
                                                outer_env,
                                                &obj_name,
                                                std::slice::from_ref(&field_name),
                                                forwards,
                                            );
                                        }
                                    }
                                    Arc::make_mut(&mut fields).insert(field_name, callee_val);
                                    outer_env.insert(obj_name.clone(), Value::Object { class, fields });
                                    if !outer_env.is_local(&obj_name) {
                                        crate::interpreter::place::sync_module_global(outer_env, &obj_name);
                                    }
                                }
                                // Reference-semantics class: write the field
                                // into the shared cell; every handle sees it.
                                Value::ClassInstance(instance) => {
                                    instance.set_field(field_name, callee_val);
                                    if took {
                                        outer_env.restore_frame_owned(obj_name, Value::ClassInstance(instance));
                                    }
                                }
                                other => {
                                    if took {
                                        outer_env.restore_frame_owned(obj_name, other);
                                    }
                                }
                            }
                        }
                    } else if !field_param_is_mut
                        && (is_value_type_struct(&callee_val, classes)
                            || matches!(callee_val, Value::Enum { .. }))
                    {
                        // Value-type struct / enum field argument (`f(o.cfg)`):
                        // shared containers merge back into the field while
                        // scalars keep value semantics — the field-argument
                        // twin of the identifier-argument merge above. Without
                        // it, a container mutation through the parameter is
                        // silently dropped.
                        let taken = outer_env.take_frame_owned(&obj_name);
                        let took = taken.is_some();
                        if let Some(mut obj_val) = taken.or_else(|| read_caller_binding(outer_env, &obj_name)) {
                            let merged = match &mut obj_val {
                                Value::Object { fields, .. } if fields.contains_key(&field_name) => {
                                    let field = Arc::make_mut(fields)
                                        .get_mut(&field_name)
                                        .expect("field presence checked");
                                    merge_shared_collection_fields(field, &callee_val)
                                }
                                _ => false,
                            };
                            if merged {
                                outer_env.insert(obj_name.clone(), obj_val);
                                if !outer_env.is_local(&obj_name) {
                                    crate::interpreter::place::sync_module_global(outer_env, &obj_name);
                                }
                            } else if took {
                                outer_env.restore_frame_owned(obj_name, obj_val);
                            }
                        }
                    }
                }
            }
            ArgSource::Place {
                place,
                param_name,
            } => {
                // General place argument (`self.mounts[i].driver`): the place
                // was captured at argument-evaluation time, so non-literal
                // index expressions resolve to the same element the argument
                // was read from. `mut` parameters write back the whole value;
                // non-mut value-type structs/enums merge shared containers
                // only (value semantics for scalars).
                if merged_group_params.contains(&param_name) {
                    continue;
                }
                let param_is_mut = params_to_bind
                    .iter()
                    .find(|p| p.name == param_name)
                    .map(|p| param_writes_back(func, p, self_mode))
                    .unwrap_or(false);
                if !param_is_mut
                    && !place.root.is_empty()
                    && (mut_written.contains(&place.root)
                        || mut_field_written.iter().any(|(o, _)| *o == place.root))
                {
                    continue;
                }
                if let Some(callee_val) = local_env.get(&param_name).cloned() {
                    if param_is_mut {
                        if matches!(
                            callee_val,
                            Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Object { .. } | Value::Tuple(_) | Value::Enum { .. }
                        ) {
                            if !place.root.is_empty() {
                                mut_field_written.insert((place.root.clone(), format!("@{}", place.root)));
                                if !outer_env.is_local(&place.root) && !outer_env.contains_key(&place.root) {
                                    crate::interpreter::place::refresh_module_global_root(outer_env, &place.root);
                                }
                            }
                            crate::interpreter::place::write_place(outer_env, &place, callee_val);
                        }
                        continue;
                    }
                    if matches!(
                        callee_val,
                        Value::Array(_) | Value::ByteArray(_) | Value::Dict(_) | Value::Tuple(_)
                    ) {
                        if !place.root.is_empty()
                            && !outer_env.is_local(&place.root)
                            && !outer_env.contains_key(&place.root)
                        {
                            crate::interpreter::place::refresh_module_global_root(outer_env, &place.root);
                        }
                        crate::interpreter::place::write_place(outer_env, &place, callee_val);
                    } else if matches!(callee_val, Value::Object { .. } | Value::Enum { .. }) {
                        if let Some(instance) = &place.root_instance {
                            let mut root = Value::ClassInstance(Arc::clone(instance));
                            crate::interpreter::place::merge_place_containers(&mut root, &place.projections, &callee_val);
                        } else {
                            let taken = outer_env.take_frame_owned(&place.root);
                            let took = taken.is_some();
                            if let Some(mut root) = taken.or_else(|| read_caller_binding(outer_env, &place.root)) {
                                if crate::interpreter::place::merge_place_containers(&mut root, &place.projections, &callee_val) {
                                    outer_env.insert(place.root.clone(), root);
                                    if !outer_env.is_local(&place.root) {
                                        crate::interpreter::place::sync_module_global(outer_env, &place.root);
                                    }
                                } else if took {
                                    outer_env.restore_frame_owned(place.root.clone(), root);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

fn exec_function_inner(
    func: &FunctionDef,
    args: &[Argument],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_ctx: Option<(&str, &Arc<HashMap<String, Value>>)>,
) -> Result<Value, CompileError> {
    let trace_start = trace_interpreter_call_enter(func);

    // Layout recording for 4KB page locality optimization
    crate::layout_recorder::record_function_call(&func.name);

    // Diagram tracing for call flow profiling
    if diagram_sffi::is_diagram_enabled() {
        if let Some((class_name, _)) = self_ctx {
            // Method call on a class
            diagram_sffi::trace_method(class_name, &func.name);
        } else {
            // Free function call
            diagram_sffi::trace_call(&func.name);
        }
    }

    // Runtime profiler hooks
    if crate::runtime_profile::is_profiling_active() {
        let call_type = if self_ctx.is_some() {
            crate::runtime_profile::CallType::Method
        } else {
            crate::runtime_profile::CallType::Direct
        };
        crate::runtime_profile::record_full_call(&func.name, self_ctx.map(|(c, _)| c), vec![], call_type);
    }

    publish_and_repoint(outer_env);
    let mut local_env = captured_env_with_live_globals(func, &Env::new());

    if let Some((class_name, fields)) = self_ctx {
        // Check if this is an enum method (fields contains just "self")
        if fields.len() == 1 && fields.contains_key("self") {
            // For enum methods, self should be the enum value directly, not wrapped in Object
            let self_val = fields.get("self").unwrap().clone();
            bind_direct_method_self(&mut local_env, class_name, self_val);
        } else {
            // For class methods, self is an Object — Arc::clone is O(1)
            local_env.insert(
                "self".into(),
                Value::Object {
                    class: class_name.to_string(),
                    fields: Arc::clone(fields),
                },
            );
        }
    }
    let self_mode = if self_ctx.is_some() {
        SelfMode::SkipSelf
    } else {
        SelfMode::IncludeSelf
    };
    let (bound, arg_places) = bind_args_with_places(
        func,
        None,
        args,
        outer_env,
        functions,
        classes,
        enums,
        impl_methods,
        self_mode,
    ).map_err(|e| name_callee(e, func))?;

    // Record function return for layout call graph tracking
    crate::layout_recorder::record_function_return();

    let parked = park_written_back_arguments(func, args, outer_env, classes, self_mode);
    let pre_global_args = snapshot_nonlocal_container_args(func, args, outer_env, self_mode);
    outer_env.release_scope();
    let result = execute_function_body(
        func,
        bound,
        &mut local_env,
        functions,
        classes,
        enums,
        impl_methods,
        true,
    );
    // The callee is done executing: drop its snapshot so the sync below
    // writes the store in place instead of copying the owner map.
    local_env.release_scope();
    sync_owned_captured_globals(func, &local_env, outer_env);

    if result.is_ok() {
        write_back_mutable_arguments(
            func,
            args,
            &arg_places,
            &pre_global_args,
            outer_env,
            &local_env,
            classes,
            self_mode,
        );
    }
    drop(pre_global_args);
    restore_parked_arguments(&parked, outer_env, &local_env);
    if result.is_ok() {
        write_back_borrow_arguments(func, args, Some(&arg_places), outer_env, &local_env, functions, classes, enums, impl_methods, self_mode)?;
    }

    // Runtime profiler return hook
    if crate::runtime_profile::is_profiling_active() {
        crate::runtime_profile::record_full_return(None);
    }

    trace_interpreter_call_exit(trace_start, &func.name, if result.is_ok() { "ok" } else { "err" });

    result
}

#[allow(clippy::too_many_arguments)] // reason: mirrors exec_function_with_values_inner plus one extra param
fn exec_function_with_values_and_writeback_inner(
    func: &FunctionDef,
    args: Vec<Value>,
    original_args: &[Argument],
    arg_places: Vec<Option<crate::interpreter::place::Place>>,
    outer_env: &mut Env,
    captured_env: Option<&Env>,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let trace_start = trace_interpreter_call_enter(func);

    crate::layout_recorder::record_function_call(&func.name);

    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_call(&func.name);
    }

    if crate::runtime_profile::is_profiling_active() {
        crate::runtime_profile::record_full_call(&func.name, None, vec![], crate::runtime_profile::CallType::Direct);
    }

    use crate::perf_counters::{self as pc, phase_end, phase_start};
    pc::bump(&pc::OWNED_CALLS, 1);
    let t = phase_start();
    publish_and_repoint(outer_env);
    phase_end(&pc::OWNED_NS_PUBLISH_REPOINT, t);
    let t = phase_start();
    let mut local_env = captured_env_with_live_globals(func, captured_env.unwrap_or(&Env::new()));
    phase_end(&pc::OWNED_NS_SCOPE, t);
    let self_mode = SelfMode::IncludeSelf;
    let t = phase_start();
    let bound = bind_args_with_values_named(
        func,
        captured_env,
        &args,
        // Spread arguments expand to several values, so names only line up 1:1.
        if original_args.len() == args.len() { original_args } else { &[] },
        outer_env,
        functions,
        classes,
        enums,
        impl_methods,
        self_mode,
    ).map_err(|e| name_callee(e, func))?;
    phase_end(&pc::OWNED_NS_BIND, t);
    // The pre-evaluated argument vector holds its own handle on every
    // argument. Kept alive across the body, it pins a parked receiver's field
    // Arc (strong_count > 1), so each `me` push deep-copies the backing Vec —
    // O(n^2) for every cross-module call, since imported functions dispatch
    // through this overload path. The callee's bound copies are all it needs.
    // Record: doc/08_tracking/bug/seed_receiver_multi_hop_cow_clone_2026-08-22.md
    drop(args);

    crate::layout_recorder::record_function_return();

    let t = phase_start();
    let parked = park_written_back_arguments(func, original_args, outer_env, classes, self_mode);
    let pre_global_args = snapshot_nonlocal_container_args(func, original_args, outer_env, self_mode);
    outer_env.release_scope();
    phase_end(&pc::OWNED_NS_PARK, t);
    let t = phase_start();
    let result = execute_function_body(
        func,
        bound,
        &mut local_env,
        functions,
        classes,
        enums,
        impl_methods,
        // A captured-env (closure) call does not wrap async, matching
        // `exec_function_with_captured_env`.
        captured_env.is_none(),
    );
    phase_end(&pc::OWNED_NS_BODY, t);
    // The callee is done executing: drop its snapshot so the sync below
    // writes the store in place instead of copying the owner map.
    let t = phase_start();
    local_env.release_scope();
    sync_owned_captured_globals(func, &local_env, outer_env);
    phase_end(&pc::OWNED_NS_SYNC, t);

    let t = phase_start();
    if result.is_ok() {
        write_back_mutable_arguments(
            func,
            original_args,
            &arg_places,
            &pre_global_args,
            outer_env,
            &local_env,
            classes,
            self_mode,
        );
    }
    drop(pre_global_args);
    phase_end(&pc::OWNED_NS_WRITEBACK, t);
    let t = phase_start();
    restore_parked_arguments(&parked, outer_env, &local_env);
    phase_end(&pc::OWNED_NS_RESTORE, t);
    let t = phase_start();
    if result.is_ok() {
        write_back_borrow_arguments(func, original_args, Some(&arg_places), outer_env, &local_env, functions, classes, enums, impl_methods, self_mode)?;
    }
    phase_end(&pc::OWNED_NS_BORROW_WB, t);

    if crate::runtime_profile::is_profiling_active() {
        crate::runtime_profile::record_full_return(None);
    }

    trace_interpreter_call_exit(trace_start, &func.name, if result.is_ok() { "ok" } else { "err" });

    result
}

#[allow(clippy::too_many_arguments)] // reason: shared core plus the UFCS receiver out-slot
fn exec_function_with_values_inner(
    func: &FunctionDef,
    args: &[Value],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    receiver_out: Option<&mut Option<Value>>,
) -> Result<Value, CompileError> {
    let self_mode = SelfMode::IncludeSelf;
    let bound = bind_args_with_values(
        func,
        None,
        args,
        outer_env,
        functions,
        classes,
        enums,
        impl_methods,
        self_mode,
    ).map_err(|e| name_callee(e, func))?;
    exec_function_with_bound_args_inner(func, bound, outer_env, functions, classes, enums, impl_methods, receiver_out)
}

#[allow(clippy::too_many_arguments)] // reason: shared core for already-bound function execution
fn exec_function_with_bound_args_inner(
    func: &FunctionDef,
    bound_args: HashMap<String, Value>,
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    receiver_out: Option<&mut Option<Value>>,
) -> Result<Value, CompileError> {
    let trace_start = trace_interpreter_call_enter(func);

    // Layout recording for 4KB page locality optimization
    crate::layout_recorder::record_function_call(&func.name);

    // Diagram tracing for call flow profiling
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_call(&func.name);
    }

    // Runtime profiler hooks
    if crate::runtime_profile::is_profiling_active() {
        crate::runtime_profile::record_full_call(&func.name, None, vec![], crate::runtime_profile::CallType::Direct);
    }

    publish_and_repoint(outer_env);
    let mut local_env = captured_env_with_live_globals(func, &Env::new());
    // Record function return for layout call graph tracking
    crate::layout_recorder::record_function_return();

    outer_env.release_scope();
    let result = execute_function_body(
        func,
        bound_args,
        &mut local_env,
        functions,
        classes,
        enums,
        impl_methods,
        true,
    );
    // The callee is done executing: drop its snapshot so the sync below
    // writes the store in place instead of copying the owner map.
    local_env.release_scope();
    sync_owned_captured_globals(func, &local_env, outer_env);
    // UFCS receiver out-slot (`exec_ufcs_function_with_values`): hand the
    // final parameter-0 value to the method-call site to publish.
    if let (Some(out), true) = (receiver_out, result.is_ok()) {
        *out = func.params.first().and_then(|p| local_env.remove(&p.name));
    }

    // Runtime profiler return hook
    if crate::runtime_profile::is_profiling_active() {
        crate::runtime_profile::record_full_return(None);
    }

    trace_interpreter_call_exit(trace_start, &func.name, if result.is_ok() { "ok" } else { "err" });

    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use simple_parser::Parser;

    fn int_array(values: &[i64]) -> Value {
        Value::Array(Arc::new(ArrayData::from(
            values.iter().map(|v| Value::Int(*v)).collect::<Vec<_>>(),
        )))
    }

    fn int_vec(value: &Value) -> Vec<i64> {
        let Value::Array(items) = value else {
            panic!("expected array, got {value:?}");
        };
        items.iter().map(|v| v.as_int().unwrap()).collect()
    }

    // The filed both-mut-alias repro: base [1], a pushes 7 ([1,7]), b pushes 8
    // ([1,8]) -> the shared-storage answer [1,7,8].
    #[test]
    fn merge_appends_each_mut_alias_suffix_in_argument_order() {
        let base = Arc::new(ArrayData::from(vec![Value::Int(1)]));
        let forks = [int_array(&[1, 7]), int_array(&[1, 8])];
        let merged = merge_aliased_mut_array_group(&base, &forks).expect("both forks contributed");
        assert_eq!(
            merged,
            vec![Value::Int(1), Value::Int(7), Value::Int(8)]
        );
    }

    #[test]
    fn merge_skips_unmutated_forks_and_reports_no_change_when_all_untouched() {
        let base = Arc::new(ArrayData::from(vec![Value::Int(1)]));
        let untouched = Value::Array(Arc::clone(&base));
        assert!(merge_aliased_mut_array_group(&base, &[untouched]).is_none());
        // One untouched + one appended fork still merges, ignoring the untouched one.
        let merged = merge_aliased_mut_array_group(&base, [Value::Array(Arc::clone(&base)), int_array(&[1, 9])].as_slice())
            .expect("one fork contributed");
        assert_eq!(merged, vec![Value::Int(1), Value::Int(9)]);
    }

    #[test]
    fn merge_carries_same_length_slot_edits_without_dropping_sibling_appends() {
        let base = Arc::new(ArrayData::from(vec![Value::Int(1), Value::Int(2)]));
        // a edits slot 0 in place ([9,2]); b appends ([1,2,8]).
        let forks = [int_array(&[9, 2]), int_array(&[1, 2, 8])];
        let merged = merge_aliased_mut_array_group(&base, &forks).expect("both forks contributed");
        assert_eq!(merged, vec![Value::Int(9), Value::Int(2), Value::Int(8)]);
    }

    #[test]
    fn merge_last_replace_wins_for_non_prefix_rewrites() {
        let base = Arc::new(ArrayData::from(vec![Value::Int(1)]));
        // a appends ([1,7]); b rewrote the whole array ([4,5,6]).
        let forks = [int_array(&[1, 7]), int_array(&[4, 5, 6])];
        let merged = merge_aliased_mut_array_group(&base, &forks).expect("both forks contributed");
        assert_eq!(merged, vec![Value::Int(4), Value::Int(5), Value::Int(6)]);
    }

    #[test]
    fn sffi_return_contract_rejects_missing_non_optional_return() {
        let error = validate_sffi_return_contract(
            "missing_text",
            Some(&Type::Simple("text".to_string())),
            SffiReturnOrigin::MissingReturn,
            None,
        )
        .expect_err("non-optional fallthrough must fail closed");
        assert!(error
            .to_string()
            .contains("missing return in non-unit function 'missing_text'"));
    }

    #[test]
    fn sffi_return_contract_preserves_unit_fallthrough() {
        let value = validate_sffi_return_contract("unit_fn", None, SffiReturnOrigin::UnitFallthrough, None)
            .expect("unit fallthrough is valid");
        assert_eq!(value, Value::Nil);
    }

    #[test]
    fn sffi_return_contract_preserves_explicit_unit_fallthrough() {
        let explicit_unit = Type::Tuple(Vec::new());
        let value = validate_sffi_return_contract(
            "explicit_unit_fn",
            Some(&explicit_unit),
            SffiReturnOrigin::UnitFallthrough,
            None,
        )
        .expect("explicit Unit fallthrough is valid");
        assert_eq!(value, Value::Nil);
    }

    #[test]
    fn sffi_return_contract_preserves_explicit_optional_nil() {
        let optional = Type::Optional(Box::new(Type::Simple("text".to_string())));
        let value = validate_sffi_return_contract(
            "optional_fn",
            Some(&optional),
            SffiReturnOrigin::ExplicitOptionalNone,
            Some(Value::Nil),
        )
        .expect("explicit optional nil is valid");
        assert_eq!(value, Value::Nil);
    }

    #[test]
    fn sffi_return_contract_preserves_explicit_generic_option_nil() {
        // Explicit generic spelling `Option<T>` (as opposed to the `T?` sugar,
        // which parses to `Type::Optional`) must be classified as Optional
        // too, or `return nil` faults with the non-optional contract error.
        let generic_option = Type::Generic {
            name: "Option".to_string(),
            args: vec![Type::Simple("i64".to_string())],
        };
        let value = validate_sffi_return_contract(
            "generic_option_fn",
            Some(&generic_option),
            SffiReturnOrigin::ExplicitOptionalNone,
            Some(Value::Nil),
        )
        .expect("explicit Option<T> nil is valid");
        assert_eq!(value, Value::Nil);
    }

    #[test]
    fn sffi_return_contract_rejects_explicit_nil_for_non_optional_return() {
        let error = validate_sffi_return_contract(
            "non_optional_text",
            Some(&Type::Simple("text".to_string())),
            SffiReturnOrigin::ExplicitReturn,
            Some(Value::Nil),
        )
        .expect_err("non-optional return must reject nil");
        assert!(error
            .to_string()
            .contains("nil is forbidden by the non-optional return contract"));
    }

    #[test]
    fn refreshed_globals_do_not_clobber_newer_callee_writes() {
        let mut parser = Parser::new("fn probe():\n    0\n");
        let module = parser.parse().expect("parse probe");
        let function = module
            .items
            .into_iter()
            .find_map(|node| match node {
                Node::Function(function) => Some(function),
                _ => None,
            })
            .expect("probe function");
        let owner: Arc<str> = Arc::from("test/module_global_refresh.spl");
        let function_key = &function as *const FunctionDef as usize;

        FUNCTION_MODULE_OWNER.with(|cell| {
            cell.borrow_mut().insert(function_key, Arc::clone(&owner));
        });
        CURRENT_EXEC_MODULE.with(|cell| *cell.borrow_mut() = Some(Arc::clone(&owner)));
        if simple_runtime::value::heap::rt_mem_attr_enabled() != 0 {
            simple_runtime::value::heap::set_current_owner(owner.as_ref());
        }
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
        set_owned_global(&owner, "stale", Value::Bool(false), true);
        set_owned_global(&owner, "caller_write", Value::Bool(true), true);
        set_owned_global(&owner, "items", Value::array(vec![Value::Int(1)]), true);

        let mut frame = Env::new();
        frame.refresh_globals([
            ("stale".to_string(), Value::Bool(false)),
            ("caller_write".to_string(), Value::Bool(true)),
            ("items".to_string(), Value::array(vec![Value::Int(1)])),
        ]);
        assert!(set_owned_global(&owner, "stale", Value::Bool(true), false));
        frame.insert("caller_write".to_string(), Value::Bool(false));
        let Value::Array(items) = frame.get_mut("items").expect("items") else {
            panic!("items must be an array");
        };
        Arc::make_mut(items).push(Value::Int(2));

        let mut outer = Env::new();
        sync_owned_captured_globals(&function, &frame, &mut outer);

        assert_eq!(outer.get("stale"), Some(&Value::Bool(true)));
        assert!(outer.is_refreshed_global("stale"));

        assert_eq!(owned_global(&owner, "stale"), Some(Value::Bool(true)));
        assert_eq!(owned_global(&owner, "caller_write"), Some(Value::Bool(false)));
        let Some(Value::Array(items)) = owned_global(&owner, "items") else {
            panic!("items must be an array");
        };
        assert_eq!(items.as_slice(), &[Value::Int(1), Value::Int(2)]);

        let foreign_owner: Arc<str> = Arc::from("test/foreign_frame.spl");
        FUNCTION_MODULE_OWNER.with(|cell| {
            cell.borrow_mut().insert(function_key, Arc::clone(&foreign_owner));
        });
        seed_owner_globals(&foreign_owner);
        let mut foreign_frame = Env::new();
        foreign_frame.forward_globals(Arc::clone(&owner), [("stale".to_string(), Value::Bool(false))]);
        let mut owner_frame = Env::new();
        sync_owned_captured_globals(&function, &foreign_frame, &mut owner_frame);
        assert_eq!(owner_frame.get("stale"), Some(&Value::Bool(true)));

        FUNCTION_MODULE_OWNER.with(|cell| cell.borrow_mut().remove(&function_key));
        crate::interpreter::MODULE_GLOBALS_BY_OWNER.with(|cell| {
            let mut globals = cell.borrow_mut();
            let globals = Arc::make_mut(&mut *globals);
            globals.remove(&owner);
            globals.remove(&foreign_owner);
        });
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
        CURRENT_EXEC_MODULE.with(|cell| *cell.borrow_mut() = None);
    }

    fn parse_fn(src: &str) -> FunctionDef {
        let mut parser = Parser::new(src);
        let module = parser.parse().expect("parse fn");
        module
            .items
            .into_iter()
            .find_map(|node| match node {
                Node::Function(function) => Some(function),
                _ => None,
            })
            .expect("function item")
    }

    #[test]
    fn numeric_array_provenance_body_demand() {
        let counter = parse_fn("fn main():\n    var n = 0\n    while n < 2:\n        val x = n + 1\n        n = x\n    print n\n");
        assert!(scalar_body(&counter.body, &mut 64));
        let method = parse_fn("fn read(p: Point):\n    p.read()\n");
        assert!(scalar_body(&method.body, &mut 64));
        for source in [
            "fn make(i: i64):\n    [i, 0.5]\n",
            "fn test(a, i):\n    i in a\n",
            "fn call(p):\n    p.contains(1)\n",
            "fn select(a):\n    a[0]\n",
            "fn capture(i):\n    fn inner():\n        [i, 0.5]\n    inner\n",
        ] {
            assert!(!scalar_body(&parse_fn(source).body, &mut 64), "{source}");
        }
    }

    #[test]
    fn writeback_candidates_short_circuits_scalar_only_functions() {
        let scalar_fn = parse_fn("fn add(a: i64, b: text, c: bool, d: i64?, e: ()) -> i64:\n    0\n");
        assert!(!func_has_writeback_candidates(&scalar_fn, SelfMode::IncludeSelf));
        assert!(!func_has_writeback_candidates(&scalar_fn, SelfMode::SkipSelf));

        let skip_self_fn = parse_fn("fn method_add(self: MyObj, x: i64) -> i64:\n    x\n");
        assert!(!func_has_writeback_candidates(&skip_self_fn, SelfMode::SkipSelf));
        assert!(func_has_writeback_candidates(&skip_self_fn, SelfMode::IncludeSelf));
    }

    #[test]
    fn plain_method_self_scan_admits_only_container_field_writes() {
        let scan = |src: &str| plain_method_self_container_fields(&parse_fn(src).body);
        assert_eq!(scan("fn get(k: i64) -> i64:\n    self.n + self.inner.n + k\n"), Some(vec![]));
        assert_eq!(
            scan("fn add(v: i64):\n    self.items.push(v)\n    self.items[0] = v\n"),
            Some(vec!["items".to_string()])
        );
        // `f(self.inner)` names the field; the runtime check then requires a container.
        assert_eq!(scan("fn hop(v: i64):\n    r_push(self.inner, v)\n"), Some(vec!["inner".to_string()]));
        assert_eq!(scan("fn set(v: i64):\n    self.n = v\n"), None);
        assert_eq!(scan("fn hop(v: i64):\n    r_push_h(self, v)\n"), None);
        assert_eq!(scan("fn hop(v: i64):\n    self.other(v)\n"), None);
        assert_eq!(scan("fn hop(v: i64):\n    self.inner.bump(v)\n"), Some(vec!["inner".to_string()]));
        assert_eq!(scan("fn hop(v: i64):\n    self.a.b.bump(v)\n"), None);
        assert_eq!(scan("fn alias(v: i64):\n    val s = self\n"), None);
        assert_eq!(scan("fn hop(v: i64):\n    d_push(self.mid.inner, v)\n"), None);
        assert_eq!(scan("fn hop(v: i64):\n    d_mut(self.boxes[0], v)\n"), None);
    }

    #[test]
    fn free_me_receiver_is_parameter_zero_whatever_its_name() {
        let named_self = parse_fn("me bump(self: Box, other: Box):\n    0\n");
        assert!(named_self.is_me_method, "top-level `me` must parse as a me function");
        assert!(param_writes_back(&named_self, &named_self.params[0], SelfMode::IncludeSelf));
        assert!(!param_writes_back(&named_self, &named_self.params[1], SelfMode::IncludeSelf));
        assert!(!param_writes_back(&named_self, &named_self.params[0], SelfMode::SkipSelf));

        let named_w = parse_fn("me bump(w: Box, v: i64):\n    0\n");
        assert!(param_writes_back(&named_w, &named_w.params[0], SelfMode::IncludeSelf));

        let plain = parse_fn("fn bump(self: Box, v: i64):\n    0\n");
        assert!(!param_writes_back(&plain, &plain.params[0], SelfMode::IncludeSelf));
    }

    #[test]
    fn writeback_candidates_detects_mut_container_struct_and_untyped_params() {
        let mut_fn = parse_fn("fn bump(mut x: i64):\n    x = x + 1\n");
        assert!(func_has_writeback_candidates(&mut_fn, SelfMode::IncludeSelf));

        let arr_fn = parse_fn("fn push_it(xs: [i64], v: i64):\n    0\n");
        assert!(func_has_writeback_candidates(&arr_fn, SelfMode::IncludeSelf));

        let struct_fn = parse_fn("fn touch(s: MyStruct, v: i64):\n    0\n");
        assert!(func_has_writeback_candidates(&struct_fn, SelfMode::IncludeSelf));

        let untyped_fn = parse_fn("fn dyn_fn(x):\n    x\n");
        assert!(func_has_writeback_candidates(&untyped_fn, SelfMode::IncludeSelf));
    }

    fn make_value_struct_def(name: &str) -> Arc<ClassDef> {
        let src = format!("class {name}:\n    x: i64\n");
        let mut parser = Parser::new(&src);
        let module = parser.parse().expect("parse class");
        let mut cd = module
            .items
            .into_iter()
            .find_map(|node| match node {
                Node::Class(cd) => Some(cd),
                _ => None,
            })
            .expect("class item");
        cd.is_value_type = true;
        Arc::new(cd)
    }

    fn make_object(class: &str, fields: Vec<(&str, Value)>) -> Value {
        Value::Object {
            class: class.to_string(),
            fields: Arc::new(
                fields
                    .into_iter()
                    .map(|(k, v)| (k.to_string(), v))
                    .collect::<HashMap<_, _>>(),
            ),
        }
    }

    fn field_expr(root: &str, path: &[&str]) -> simple_parser::ast::Expr {
        use simple_parser::ast::Expr;
        let mut expr = Expr::Identifier(root.to_string());
        for &field in path {
            expr = Expr::FieldAccess {
                receiver: Box::new(expr),
                field: field.to_string(),
            };
        }
        expr
    }

    fn set_object_path(root: &mut Value, path: &[&str], val: Value) {
        let names: Vec<String> = path.iter().map(|s| (*s).to_string()).collect();
        restore_receiver_path(root, &names, val);
    }

    #[test]
    fn param_relink_allows_struct_valued_store_back_and_tracks_child_clear() {
        let mut classes = HashMap::new();
        classes.insert("WrInner".to_string(), make_value_struct_def("WrInner"));
        classes.insert("WrNest".to_string(), make_value_struct_def("WrNest"));

        let func = parse_fn("fn touch(p: WrNest):\n    0\n");
        let saved_inner = make_object(
            "WrInner",
            vec![("items", int_array(&[1, 2])), ("other", int_array(&[3, 4]))],
        );
        let init_nest = make_object("WrNest", vec![("inner", saved_inner.clone()), ("n", Value::Int(0))]);

        let mut local_env = Env::new();
        local_env.insert("p".to_string(), init_nest);
        let guard = open_param_replacement_frame(&func, &local_env, &classes, false).expect("frame");

        // p.inner = WrInner(items: [], other: [])
        let empty_inner = make_object("WrInner", vec![("items", int_array(&[])), ("other", int_array(&[]))]);
        note_param_replacement("p", &field_expr("p", &["inner"]), &local_env, Some(&empty_inner));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["inner"], empty_inner);
        local_env.insert("p".to_string(), p_val);

        // p = WrNest(inner: WrInner(items: [9], other: []), n: 1)
        let new_nest = make_object(
            "WrNest",
            vec![
                (
                    "inner",
                    make_object("WrInner", vec![("items", int_array(&[9])), ("other", int_array(&[]))]),
                ),
                ("n", Value::Int(1)),
            ],
        );
        note_param_replacement("p", &field_expr("p", &[]), &local_env, Some(&new_nest));
        local_env.insert("p".to_string(), new_nest);

        // p.inner = saved_inner
        note_param_replacement("p", &field_expr("p", &["inner"]), &local_env, Some(&saved_inner));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["inner"], saved_inner);
        local_env.insert("p".to_string(), p_val);

        // p.inner.items = []
        let empty_arr = int_array(&[]);
        note_param_replacement("p", &field_expr("p", &["inner", "items"]), &local_env, Some(&empty_arr));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["inner", "items"], empty_arr);
        // Also simulate an in-place push on sibling field p.inner.other -> [3, 4, 7]
        set_object_path(&mut p_val, &["inner", "other"], int_array(&[3, 4, 7]));
        local_env.insert("p".to_string(), p_val);

        close_param_replacement_frame(guard, &mut local_env, true);
        let closed = local_env.get("p").unwrap();
        let closed_items = value_at_path(Some(closed), &["inner".to_string(), "items".to_string()]).unwrap();
        let closed_other = value_at_path(Some(closed), &["inner".to_string(), "other".to_string()]).unwrap();
        assert_eq!(int_vec(closed_items), vec![1, 2]);
        assert_eq!(int_vec(closed_other), vec![3, 4, 7]);
    }

    #[test]
    fn param_relink_ancestor_reassignment_blocks_unpaired_second_restore() {
        let mut classes = HashMap::new();
        classes.insert("WrOuter".to_string(), make_value_struct_def("WrOuter"));
        let func = parse_fn("fn touch(p: WrOuter):\n    0\n");
        let t1 = int_array(&[1, 2]);
        let init = make_object("WrOuter", vec![("items", t1.clone()), ("n", Value::Int(0))]);

        // Subcase A: second whole reassignment WITHOUT p.items = [] must NOT re-link.
        let mut local_env = Env::new();
        local_env.insert("p".to_string(), init.clone());
        let guard = open_param_replacement_frame(&func, &local_env, &classes, false).expect("frame");

        let empty = int_array(&[]);
        note_param_replacement("p", &field_expr("p", &["items"]), &local_env, Some(&empty));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["items"], empty);
        local_env.insert("p".to_string(), p_val);

        let w1 = make_object("WrOuter", vec![("items", int_array(&[9])), ("n", Value::Int(1))]);
        note_param_replacement("p", &field_expr("p", &[]), &local_env, Some(&w1));
        local_env.insert("p".to_string(), w1);

        note_param_replacement("p", &field_expr("p", &["items"]), &local_env, Some(&t1));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["items"], t1.clone());
        let t2 = int_array(&[1, 2, 1]);
        set_object_path(&mut p_val, &["items"], t2.clone());
        local_env.insert("p".to_string(), p_val);

        let w2 = make_object("WrOuter", vec![("items", int_array(&[7])), ("n", Value::Int(2))]);
        note_param_replacement("p", &field_expr("p", &[]), &local_env, Some(&w2));
        local_env.insert("p".to_string(), w2);

        // Store t2 back without an intervening p.items = []
        note_param_replacement("p", &field_expr("p", &["items"]), &local_env, Some(&t2));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["items"], int_array(&[1, 2, 1, 1]));
        local_env.insert("p".to_string(), p_val);

        close_param_replacement_frame(guard, &mut local_env, true);
        let closed_items = value_at_path(local_env.get("p"), &["items".to_string()]).unwrap();
        assert_eq!(int_vec(closed_items), vec![1, 2, 1]);

        // Subcase B: WITH p.items = [] before second whole reassignment, p.items = t2 DOES re-link.
        let mut local_env = Env::new();
        local_env.insert("p".to_string(), init);
        let guard = open_param_replacement_frame(&func, &local_env, &classes, false).expect("frame");

        let empty = int_array(&[]);
        note_param_replacement("p", &field_expr("p", &["items"]), &local_env, Some(&empty));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["items"], empty);
        local_env.insert("p".to_string(), p_val);

        let w1 = make_object("WrOuter", vec![("items", int_array(&[9])), ("n", Value::Int(1))]);
        note_param_replacement("p", &field_expr("p", &[]), &local_env, Some(&w1));
        local_env.insert("p".to_string(), w1);

        note_param_replacement("p", &field_expr("p", &["items"]), &local_env, Some(&t1));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["items"], t2.clone());
        local_env.insert("p".to_string(), p_val);

        let empty2 = int_array(&[]);
        note_param_replacement("p", &field_expr("p", &["items"]), &local_env, Some(&empty2));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["items"], empty2);
        local_env.insert("p".to_string(), p_val);

        let w2 = make_object("WrOuter", vec![("items", int_array(&[7])), ("n", Value::Int(2))]);
        note_param_replacement("p", &field_expr("p", &[]), &local_env, Some(&w2));
        local_env.insert("p".to_string(), w2);

        note_param_replacement("p", &field_expr("p", &["items"]), &local_env, Some(&t2));
        let mut p_val = local_env.get("p").unwrap().clone();
        set_object_path(&mut p_val, &["items"], int_array(&[1, 2, 1, 1]));
        local_env.insert("p".to_string(), p_val);

        close_param_replacement_frame(guard, &mut local_env, true);
        let closed_items = value_at_path(local_env.get("p"), &["items".to_string()]).unwrap();
        assert_eq!(int_vec(closed_items), vec![1, 2, 1, 1]);
    }

    #[test]
    fn merge_aliased_shared_collection_fields_reconciles_struct_container_forks() {
        let mut dict_base = DictMap::new();
        dict_base.insert("a".to_string(), Value::Int(1));
        let base_items = int_array(&[1, 2]);
        let base_bytes = Value::ByteArray(Arc::new(vec![10u8]));
        let base_dict = Value::Dict(Arc::new(dict_base.clone()));
        let base_inner = make_object("WrInner", vec![("items", int_array(&[5]))]);

        let mut base = make_object(
            "WrOuter",
            vec![
                ("items", base_items.clone()),
                ("bytes", base_bytes.clone()),
                ("dict", base_dict.clone()),
                ("inner", base_inner.clone()),
            ],
        );

        // No-op when forks share the base field handles.
        let untouched = base.clone();
        assert!(!merge_aliased_shared_collection_fields(&mut base, &[&untouched, &untouched]));

        let mut dict_a = dict_base.clone();
        dict_a.insert("b".to_string(), Value::Int(2));
        let fork_a = make_object(
            "WrOuter",
            vec![
                ("items", int_array(&[1, 2, 1])),
                ("bytes", Value::ByteArray(Arc::new(vec![10u8, 20u8]))),
                ("dict", Value::Dict(Arc::new(dict_a))),
                ("inner", make_object("WrInner", vec![("items", int_array(&[5, 6]))])),
            ],
        );

        let mut dict_b = dict_base;
        dict_b.insert("c".to_string(), Value::Int(3));
        let fork_b = make_object(
            "WrOuter",
            vec![
                ("items", int_array(&[1, 2, 2])),
                ("bytes", Value::ByteArray(Arc::new(vec![10u8, 30u8]))),
                ("dict", Value::Dict(Arc::new(dict_b))),
                ("inner", make_object("WrInner", vec![("items", int_array(&[5, 7]))])),
            ],
        );

        assert!(merge_aliased_shared_collection_fields(&mut base, &[&fork_a, &fork_b]));
        assert_eq!(int_vec(value_at_path(Some(&base), &["items".to_string()]).unwrap()), vec![1, 2, 1, 2]);
        assert_eq!(
            int_vec(value_at_path(Some(&base), &["inner".to_string(), "items".to_string()]).unwrap()),
            vec![5, 6, 7]
        );
        let Some(Value::ByteArray(bytes)) = value_at_path(Some(&base), &["bytes".to_string()]) else {
            panic!("expected ByteArray");
        };
        assert_eq!(bytes.as_slice(), &[10u8, 20u8, 30u8]);
        let Some(Value::Dict(dict)) = value_at_path(Some(&base), &["dict".to_string()]) else {
            panic!("expected Dict");
        };
        assert_eq!(dict.get("a"), Some(&Value::Int(1)));
        assert_eq!(dict.get("b"), Some(&Value::Int(2)));
        assert_eq!(dict.get("c"), Some(&Value::Int(3)));
    }

    #[test]
    fn narrow_signed_and_unsigned_return_coercion_wraps_direct_values() {
        let i32_ty = Type::Simple("i32".to_string());
        let i8_ty = Type::Simple("i8".to_string());
        let u8_ty = Type::Simple("u8".to_string());
        let opt_i32_ty = Type::Optional(Box::new(i32_ty.clone()));
        let opt_u8_ty = Type::Optional(Box::new(u8_ty.clone()));

        assert_eq!(
            crate::interpreter::coerce_to_declared_signed_type(Value::Int(8_000_000_000), Some(&i32_ty)),
            Value::Int(-589_934_592)
        );
        assert_eq!(
            crate::interpreter::coerce_to_declared_signed_type(Value::Int(200), Some(&i8_ty)),
            Value::Int(-56)
        );
        assert_eq!(
            crate::interpreter::coerce_to_declared_unsigned(Value::Int(300), Some(&u8_ty)),
            Value::UInt { value: 44, width: 8 }
        );
        assert_eq!(
            crate::interpreter::coerce_to_declared_signed_type(Value::some(Value::Int(8_000_000_000)), Some(&opt_i32_ty)),
            Value::some(Value::Int(-589_934_592))
        );
        assert_eq!(
            crate::interpreter::coerce_to_declared_unsigned(Value::some(Value::Int(300)), Some(&opt_u8_ty)),
            Value::some(Value::UInt { value: 44, width: 8 })
        );
    }
}
