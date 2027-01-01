// Block execution logic with tail injection support

use std::sync::Arc;
use std::collections::HashMap;
use simple_parser::ast::{Block, ClassDef, Expr, FunctionDef, Node, Type};
use crate::error::CompileError;
use crate::value::{strict_mem_enabled, Env, Value};

/// Check if the watchdog timeout has been exceeded (single atomic load, negligible overhead).
macro_rules! check_timeout {
    () => {
        if crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
    };
}
use super::core_types::{Control, Enums, ImplMethods, visit_pattern_binding_names};
use super::node_exec::exec_node;
use super::expr::evaluate_expr;
use super::macros::{enter_block_scope, exit_block_scope};
use super::interpreter_control::{exec_match_expr, exec_if_expr, exec_match_core, exec_if_core};
use super::interpreter_helpers::handle_method_call_with_self_update;

/// Capture the pre-block value (if any) of every name that this block directly
/// declares via `var`/`val` (`Node::Let`), `const`, or `static`.
///
/// The flat `Env` has no block-scope stack, so a `var` redeclared inside a
/// nested block (if/for/while/... body) would otherwise silently overwrite —
/// and leak past — the outer binding of the same name. Recording what each
/// name looked like immediately before this block ran lets the caller restore
/// (or remove) it once the block exits, giving nested blocks real scope. See
/// doc/08_tracking/bug/interpreter_nested_block_var_redeclare_leaks_scope_2026-07-17.md.
///
/// Only *direct* statements of this block are scanned — nested blocks (the
/// bodies of `if`/`for`/`while`/`match`/... statements within it) manage their
/// own scope via their own `exec_block`/`exec_block_fn` call, so recursing
/// into them here would double-handle (and mis-scope) their locals.
/// The names are BORROWED from `nodes`, not cloned. A loop body re-executes
/// this on every iteration, and the `String` clones it used to make were pure
/// bookkeeping: three owned copies of the same declared name (`to_owned` into a
/// scratch `Vec`, `clone` into a dedup `HashSet`, `clone` into the returned
/// vector) plus the `HashSet` and scratch `Vec` allocations themselves, all
/// freed again before the next statement ran. Borrowing keeps exactly one owned
/// copy, the one `enter_block_local` has to hand to its map key, and drops the
/// dedup set for a linear scan over the names collected so far -- a block
/// declares a handful of names, so the scan is shorter than hashing one.
/// `restore_block_scope_shadows` takes `AsRef<str>` so both this borrowed form
/// and the owned form built by the pattern-`while` binding path still fit it.
pub(crate) fn capture_node_scope_shadows<'a>(nodes: &'a [Node], env: &mut Env) -> Vec<(&'a str, Option<Value>)> {
    let mut shadows: Vec<(&'a str, Option<Value>)> = Vec::new();
    for stmt in nodes {
        match stmt {
            // The overwhelmingly common declaration is a single identifier
            // (`val t = ...`), and that case needs no collection at all. Only
            // a destructuring pattern binds several names, and only then is a
            // scratch vector allocated -- the visitor borrows `env`'s names
            // immutably, so the capture (which needs `env` mutably) cannot run
            // inside it.
            Node::Let(let_stmt) => match &let_stmt.pattern {
                simple_parser::ast::Pattern::Identifier(name)
                | simple_parser::ast::Pattern::MutIdentifier(name)
                | simple_parser::ast::Pattern::MoveIdentifier(name) => {
                    capture_one_scope_shadow(name, &mut shadows, env);
                }
                pattern => {
                    let mut names: Vec<&'a str> = Vec::new();
                    visit_pattern_binding_names(pattern, &mut |name: &'a str| names.push(name));
                    for name in names {
                        capture_one_scope_shadow(name, &mut shadows, env);
                    }
                }
            },
            Node::Const(const_stmt) => capture_one_scope_shadow(&const_stmt.name, &mut shadows, env),
            Node::Static(static_stmt) => capture_one_scope_shadow(&static_stmt.name, &mut shadows, env),
            Node::Enum(enum_def) => capture_block_enum_shadows(enum_def, &mut shadows, env),
            _ => {}
        }
    }
    capture_block_enum_cell(nodes, env);
    shadows
}

/// Capture one declared name. Only the FIRST declaration of a name in a block
/// matters: it reflects the value visible from the enclosing scope before this
/// block started executing, which is what the original `seen` set enforced.
fn capture_one_scope_shadow<'a>(name: &'a str, shadows: &mut Vec<(&'a str, Option<Value>)>, env: &mut Env) {
    if shadows.iter().any(|(seen, _)| *seen == name) {
        return;
    }
    crate::perf_counters::bump(&crate::perf_counters::BLOCK_SHADOW_NAMES, 1);
    let prior_value = env.get(name).cloned();
    // The owner write-back below needs BOTH a prior value and a non-local
    // name. Test the prior value first: for the common case (a block-local
    // `val` with no outer binding, e.g. every loop-body iteration) that skips
    // the `global_binding` probe and the `CURRENT_EXEC_MODULE` borrow, both of
    // which are pure reads. Same writes in every case where a write happened
    // before: the `or_else` arm's `source_name` was `name.clone()`, so passing
    // `name` straight through is the same write without the String.
    if let Some(value) = prior_value.as_ref() {
        if !env.is_local(name) {
            match env.global_binding(name) {
                Some((owner, source_name)) => {
                    crate::perf_counters::bump(&crate::perf_counters::BLOCK_SHADOW_OWNER_WRITES, 1);
                    crate::interpreter::set_owned_global(&owner, &source_name, value.clone(), false);
                }
                None => {
                    crate::interpreter::CURRENT_EXEC_MODULE.with(|cell| {
                        if let Some(owner) = cell.borrow().as_ref() {
                            crate::perf_counters::bump(&crate::perf_counters::BLOCK_SHADOW_OWNER_WRITES, 1);
                            crate::interpreter::set_owned_global(owner, name, value.clone(), false);
                        }
                    });
                }
            }
        }
    }
    shadows.push((name, prior_value));
    env.enter_block_local(name.to_owned());
}

/// A block-local enum does NOT bind its statics or variants until its `enum`
/// statement executes; at block entry we only shadow its name and record it in
/// the block's TDZ cell ([`capture_block_enum_cell`]) so any reference before
/// its declaration statement fails cleanly instead of half-hoisting or reaching
/// an outer/module enum of the same name.
fn capture_block_enum_shadows<'a>(
    enum_def: &'a simple_parser::ast::EnumDef,
    shadows: &mut Vec<(&'a str, Option<Value>)>,
    env: &mut Env,
) {
    capture_one_scope_shadow(&enum_def.name, shadows, env);
    let key = crate::interpreter::BLOCK_ENUMS;
    if !shadows.iter().any(|(seen, _)| *seen == key) {
        shadows.push((key, env.get(key).cloned()));
        env.enter_block_local(key.to_owned());
    }
}

/// Install a per-block [`BlockEnumCell`] listing every `Node::Enum` declared
/// directly in `nodes` (no-op when `nodes` declares no enums).
pub(crate) fn capture_block_enum_cell(nodes: &[Node], env: &mut Env) {
    let mut declared = crate::value::FrameSet::default();
    for stmt in nodes {
        if let Node::Enum(enum_def) = stmt {
            declared.insert(enum_def.name.clone());
        }
    }
    if declared.is_empty() {
        return;
    }
    let cell = crate::value::BlockEnumCell {
        declared,
        ready: HashMap::new(),
        parent: env.block_enum_cell().cloned(),
    };
    env.set_block_enum_cell(Some(Arc::new(std::sync::RwLock::new(cell))));
}

fn capture_block_scope_shadows<'a>(block: &'a Block, env: &mut Env) -> Vec<(&'a str, Option<Value>)> {
    capture_node_scope_shadows(&block.statements, env)
}

#[derive(Clone, Debug)]
pub(crate) struct ScopedUserShadow {
    pub(crate) name: String,
    pub(crate) prior_value: Option<Value>,
    pub(crate) local_use: crate::value::SavedLocalUseShadow,
}

/// Capture an outer binding + local-`use` metadata for a scoped user binding
/// (`if val`, `for`, `match`, `while val`, `with`, dict `for_each`), clear any
/// active local-`use` override so the binding satisfies `is_active_user_local`,
/// and enter a block-local scope for `name`.
pub(crate) fn capture_scoped_user_shadow(name: String, env: &mut Env) -> ScopedUserShadow {
    let prior_value = env.get(&name).cloned();
    let local_use = env.save_and_clear_local_use_override(&name);
    env.enter_block_local(name.clone());
    ScopedUserShadow {
        name,
        prior_value,
        local_use,
    }
}

/// Undo one `capture_scoped_user_shadow`: exit block-local scope, restore any
/// shadowed local-`use` metadata, and restore either the live owned global (if
/// the enclosing scope still exposes one) or the prior value.
pub(crate) fn restore_scoped_user_shadow(shadow: ScopedUserShadow, env: &mut Env) {
    let name = shadow.name;
    env.exit_block_local(&name);
    env.restore_local_use_override(&name, shadow.local_use);
    let owner_global = if !env.allows_global_binding(&name) {
        None
    } else {
        match env.global_binding(&name) {
            Some((owner, source_name)) => {
                crate::perf_counters::bump(&crate::perf_counters::BLOCK_SHADOW_OWNER_PROBES, 1);
                crate::interpreter::owned_global(&owner, &source_name)
            }
            None => crate::interpreter::CURRENT_EXEC_MODULE.with(|cell| {
                let current = cell.borrow();
                match current.as_ref() {
                    Some(owner) => {
                        crate::perf_counters::bump(&crate::perf_counters::BLOCK_SHADOW_OWNER_PROBES, 1);
                        crate::interpreter::owned_global(owner, &name)
                    }
                    None => None,
                }
            }),
        }
    };
    match (owner_global, shadow.prior_value) {
        (Some(value), _) => env.refresh_globals([(name, value)]),
        (None, Some(value)) => {
            env.insert(name, value);
        }
        (None, None) => {
            env.remove(&name);
        }
    }
}

/// Bind pattern-match `bindings` as block-local names for the duration of one
/// branch/iteration body. Returns the prior values and local-`use` metadata for
/// `restore_scoped_user_shadows`. Unlike `Env::mark_local` (frame-permanent),
/// this shadows an imported module/global only while the body runs.
pub(crate) fn bind_block_scope_shadows(
    bindings: std::collections::HashMap<String, Value>,
    env: &mut Env,
) -> Vec<ScopedUserShadow> {
    let mut saved = Vec::with_capacity(bindings.len());
    for (name, val) in bindings {
        saved.push(capture_scoped_user_shadow(name.clone(), env));
        env.insert(name, val);
    }
    saved
}

pub(crate) fn restore_scoped_user_shadows(shadows: Vec<ScopedUserShadow>, env: &mut Env) {
    for shadow in shadows.into_iter().rev() {
        restore_scoped_user_shadow(shadow, env);
    }
}

/// Undo the shadowing captured by `capture_block_scope_shadows`: restore each
/// name's pre-block value, or remove it entirely if it did not exist before
/// the block ran (so a block-local `var` never leaks into the caller).
pub(crate) fn restore_block_scope_shadows<N: AsRef<str>>(shadows: Vec<(N, Option<Value>)>, env: &mut Env) {
    for (name, prior_value) in shadows {
        let name = name.as_ref();
        env.exit_block_local(name);
        // Same two candidate owners as before, probed in the same order, but
        // without materialising the intermediate `(Arc<str>, String)` pair: the
        // `or_else` arm's source name was `name.clone()`, so the probe can pass
        // `name` straight through. That removes one String allocation and one
        // `Arc` clone per declared name per block execution -- i.e. per loop
        // iteration for a loop body that declares anything.
        let owner_global = if !env.allows_global_binding(name) {
            None
        } else {
            match env.global_binding(name) {
                Some((owner, source_name)) => {
                    crate::perf_counters::bump(&crate::perf_counters::BLOCK_SHADOW_OWNER_PROBES, 1);
                    crate::interpreter::owned_global(&owner, &source_name)
                }
                None => crate::interpreter::CURRENT_EXEC_MODULE.with(|cell| {
                    let current = cell.borrow();
                    match current.as_ref() {
                        Some(owner) => {
                            crate::perf_counters::bump(&crate::perf_counters::BLOCK_SHADOW_OWNER_PROBES, 1);
                            crate::interpreter::owned_global(owner, name)
                        }
                        None => None,
                    }
                }),
            }
        };
        match (owner_global, prior_value) {
            (Some(value), _) => env.refresh_globals([(name.to_owned(), value)]),
            (None, Some(value)) => {
                env.insert(name.to_owned(), value);
            }
            (None, None) => {
                env.remove(name);
            }
        }
    }
}

pub(crate) struct SavedBlockEnumState {
    had_block_enums: bool,
    saved_block_enums: Option<Value>,
    saved_defs: Option<Arc<HashMap<String, Arc<simple_parser::ast::EnumDef>>>>,
    saved_cell: Option<Arc<std::sync::RwLock<crate::value::BlockEnumCell>>>,
}

pub(crate) fn save_block_enum_state(env: &Env) -> SavedBlockEnumState {
    let had_block_enums = env.is_local(crate::interpreter::BLOCK_ENUMS);
    let saved_block_enums = if had_block_enums {
        env.get(crate::interpreter::BLOCK_ENUMS).cloned()
    } else {
        None
    };
    SavedBlockEnumState {
        had_block_enums,
        saved_block_enums,
        saved_defs: env.block_enum_defs_snapshot(),
        saved_cell: env.block_enum_cell().cloned(),
    }
}

pub(crate) fn restore_block_enum_state(saved: SavedBlockEnumState, env: &mut Env) {
    restore_block_enums_entry(saved.had_block_enums, saved.saved_block_enums, env);
    env.set_block_enum_defs(saved.saved_defs);
    env.set_block_enum_cell(saved.saved_cell);
}

pub(crate) fn restore_block_enums_entry(had_block_enums: bool, saved_block_enums: Option<Value>, env: &mut Env) {
    if !had_block_enums && env.is_local(crate::interpreter::BLOCK_ENUMS) {
        env.exit_block_local(crate::interpreter::BLOCK_ENUMS);
        env.remove(crate::interpreter::BLOCK_ENUMS);
    } else if had_block_enums {
        if let Some(prev) = saved_block_enums {
            let changed = match (env.get(crate::interpreter::BLOCK_ENUMS), &prev) {
                (Some(Value::Dict(cur)), Value::Dict(old)) => !Arc::ptr_eq(cur, old),
                _ => true,
            };
            if changed {
                env.insert_str(crate::interpreter::BLOCK_ENUMS, prev);
            }
        }
    }
}

pub(crate) struct SavedBlockUseScope {
    saved_global_bindings: Arc<HashMap<String, (Arc<str>, String)>>,
    saved_local_use_imports: Option<Box<crate::value::LocalUseImports>>,
}

pub(crate) fn save_block_use_scope(env: &Env) -> SavedBlockUseScope {
    SavedBlockUseScope {
        saved_global_bindings: env.global_bindings_arc(),
        saved_local_use_imports: env.local_use_imports_snapshot(),
    }
}

pub(crate) fn restore_block_use_scope(saved: SavedBlockUseScope, env: &mut Env) {
    let current_global_bindings = env.global_bindings_arc();
    if Arc::ptr_eq(&current_global_bindings, &saved.saved_global_bindings)
        && env.local_use_imports_is_none()
        && saved.saved_local_use_imports.is_none()
    {
        return;
    }
    let saved_bound_len = saved
        .saved_local_use_imports
        .as_ref()
        .map(|i| i.bound_values.len())
        .unwrap_or(0);
    let added_values = env.take_local_use_bound_values_since(saved_bound_len);
    for shadow in added_values.into_iter().rev() {
        env.restore_local_use_value(shadow);
    }
    let mut rebound_names: Vec<String> = Vec::new();
    for (name, (new_owner, new_src)) in current_global_bindings.iter() {
        let changed = saved
            .saved_global_bindings
            .get(name)
            .map(|(old_owner, old_src)| old_owner != new_owner || old_src != new_src)
            .unwrap_or(true);
        if !changed {
            continue;
        }
        if !env.is_active_user_local(name) && env.has_overlay_entry(name) && !env.is_refreshed_global(name) {
            if let Some(val) = env.get(name).cloned() {
                crate::interpreter::set_owned_global(new_owner, new_src, val.clone(), false);
                env.forward_globals(Arc::clone(new_owner), [(new_src.clone(), val)]);
            }
        }
        env.clear_dirty_name(name);
        rebound_names.push(name.clone());
    }
    env.set_global_bindings_arc(saved.saved_global_bindings);
    env.set_local_use_imports(saved.saved_local_use_imports);
    for name in rebound_names {
        if env.is_local(&name) {
            continue;
        }
        if let Some((old_owner, old_src)) = env.global_binding(&name) {
            if let Some(old_val) = crate::interpreter::owned_global(&old_owner, &old_src) {
                env.refresh_globals([(name, old_val)]);
                continue;
            }
        }
        env.remove(&name);
    }
}

pub(crate) fn exec_block(
    block: &Block,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    // Block-scoped names, block-scoped `use` bindings, and block-scoped enums end with the block on every exit, an error included.
    let _enum_scope = crate::interpreter::enter_block_enum_scope();
    let saved_enum_state = save_block_enum_state(env);
    let saved_use_scope = save_block_use_scope(env);
    let shadows = capture_block_scope_shadows(block, env);
    let result = exec_block_statements(block, env, functions, classes, enums, impl_methods);
    restore_block_use_scope(saved_use_scope, env);
    restore_block_scope_shadows(shadows, env);
    restore_block_enum_state(saved_enum_state, env);
    result
}

fn run_tail_injections(
    tail_blocks: Vec<Block>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(), CompileError> {
    // Run every deferred block in LIFO order even if one exits early via `?`
    // (`TryError`) or `return` (`ArmReturn` / `Control::Return`): earlier
    // defers still execute once and the latest defer's exit value wins,
    // matching `test/01_unit/compiler/mir/defer_question_mark_exit_spec.spl`.
    // Hard runtime/type errors still propagate immediately.
    let mut pending_exit: Option<CompileError> = None;
    for tail_block in tail_blocks {
        match exec_block(&tail_block, env, functions, classes, enums, impl_methods) {
            Ok(Control::Return(val)) => {
                pending_exit = Some(CompileError::ArmReturn(Box::new(val)));
            }
            Ok(_) => {}
            Err(err @ (CompileError::TryError(_) | CompileError::ArmReturn(_))) => {
                pending_exit = Some(err);
            }
            Err(err) => return Err(err),
        }
    }
    if let Some(exit) = pending_exit {
        return Err(exit);
    }
    Ok(())
}

fn finish_block_scope_with_defers<T>(
    body_res: Result<T, CompileError>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<T, CompileError> {
    // Always exit the block scope so BLOCK_DEPTH and pending tail injections
    // never leak into the caller on `?` / early-return / error unwinds.
    let tail_blocks = exit_block_scope();
    match body_res {
        Ok(value) => {
            run_tail_injections(tail_blocks, env, functions, classes, enums, impl_methods)?;
            Ok(value)
        }
        Err(err @ (CompileError::TryError(_) | CompileError::ArmReturn(_))) => {
            run_tail_injections(tail_blocks, env, functions, classes, enums, impl_methods)?;
            Err(err)
        }
        Err(err) => Err(err),
    }
}

// An expression can transfer control before its enclosing statement
// completes. Restore ordinary control flow at both block boundaries so
// defers run and nested value blocks copy back writes before the jump.
fn resume_loop_transfer<T>(
    result: Result<T, CompileError>,
    wrap: impl FnOnce(Control) -> T,
) -> Result<T, CompileError> {
    let flow = match result {
        Err(CompileError::LoopBreak(value)) => Control::Break(value, None),
        Err(CompileError::LoopContinue) => Control::Continue(None),
        Err(CompileError::LabeledBreak(value, label)) => Control::Break(value, Some(label)),
        Err(CompileError::LabeledContinue(label)) => Control::Continue(Some(label)),
        other => return other,
    };
    Ok(wrap(flow))
}

fn exec_block_statements(
    block: &Block,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    // Catch module-init hangs and deep call chains that bypass loop-level checks.
    check_timeout!();

    // Non-value statement blocks never forward an enclosing target type.
    let _clear_expected = super::push_expected_target_type(None);

    // Enter block scope for tail injection tracking
    let _scope_depth = enter_block_scope();

    let body_res = exec_block_statements_body(block, env, functions, classes, enums, impl_methods);
    let body_res = resume_loop_transfer(body_res, |flow| flow);
    finish_block_scope_with_defers(body_res, env, functions, classes, enums, impl_methods)
}

/// `val x = a.pop()` (also `first`, `last`) on an empty array, where nothing
/// tests `x` for presence and `x` does not flow exclusively into optional
/// places: the program stops at the binding (decision 21).
/// The scope is searched only when the array is empty.
fn reject_empty_accessor_binding(
    stmt: &simple_parser::ast::Node,
    prefix: &[simple_parser::ast::Node],
    tail: &[simple_parser::ast::Node],
    tail_is_return: bool,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<String>, CompileError> {
    use crate::hir::lower::{
        accessor_binding, accessor_binding_with_oracle, collection_element_is_optional_ast_type, is_optional_ast_type,
        AccessorBinding, OptionalPlaceOracle,
    };
    let mut tested_let_name: Option<String> = None;
    if let simple_parser::ast::Node::Let(let_stmt) = stmt {
        if let Some(AccessorBinding::Tested(_)) = accessor_binding(stmt, tail) {
            let pat = match &let_stmt.pattern {
                simple_parser::ast::Pattern::Typed { pattern, .. } => pattern.as_ref(),
                other => other,
            };
            if let simple_parser::ast::Pattern::Identifier(n) | simple_parser::ast::Pattern::MutIdentifier(n) = pat {
                tested_let_name = Some(n.clone());
            }
        }
    }
    // Without its tail every such binding must exist: this finds the receiver.
    let Some(AccessorBinding::MustExist { receiver, method }) = accessor_binding(stmt, &[]) else {
        return Ok(tested_let_name);
    };
    // A receiver that is no value (a type or module name) is the binding's own
    // business, and so is its error.
    let empty = match evaluate_expr(receiver, env, functions, classes, enums, impl_methods) {
        Ok(Value::Array(items) | Value::FrozenArray(items)) => items.len() == 0,
        Ok(Value::ByteArray(bytes) | Value::FrozenByteArray(bytes)) => bytes.is_empty(),
        _ => false,
    };
    if !empty {
        return Ok(tested_let_name);
    }

    struct InterpOptionalPlaceOracle<'a> {
        env: &'a Env,
        functions: &'a HashMap<String, Arc<FunctionDef>>,
        classes: &'a HashMap<String, Arc<ClassDef>>,
        enums: &'a Enums,
        impl_methods: &'a ImplMethods,
    }

    impl InterpOptionalPlaceOracle<'_> {
        fn resolve_place_type(&self, expr: &Expr) -> Option<Type> {
            match expr {
                Expr::Identifier(name) => {
                    if let Some(ty) = self
                        .env
                        .declared_slot_type(name)
                        .cloned()
                        .or_else(|| super::global_declared_slot_type(self.env, name))
                    {
                        return Some(super::resolve_declared_type_alias(&ty));
                    }
                    if let Some(class) = self.env.get(name).and_then(|v| v.aggregate_class()) {
                        return Some(Type::Simple(class.to_string()));
                    }
                    None
                }
                Expr::FieldAccess { receiver, field } => {
                    let class_name = self.resolve_place_class(receiver)?;
                    self.classes
                        .get(&class_name)
                        .and_then(|c| c.fields.iter().find(|f| f.name == *field))
                        .map(|f| super::resolve_declared_type_alias(&f.ty))
                }
                _ => None,
            }
        }

        fn resolve_place_class(&self, expr: &Expr) -> Option<String> {
            if let Some(ty) = self.resolve_place_type(expr) {
                let name = match ty {
                    Type::Simple(n) | Type::Generic { name: n, .. } => Some(n),
                    Type::Optional(inner) => match *inner {
                        Type::Simple(n) | Type::Generic { name: n, .. } => Some(n),
                        _ => None,
                    },
                    _ => None,
                };
                if name.as_ref().is_some_and(|n| self.classes.contains_key(n)) {
                    return name;
                }
            }
            match expr {
                Expr::Identifier(name) => self
                    .env
                    .get(name)
                    .and_then(|v| v.aggregate_class())
                    .map(str::to_string),
                Expr::FieldAccess { receiver, field } => {
                    let parent_class = self.resolve_place_class(receiver)?;
                    let field_ty = self
                        .classes
                        .get(&parent_class)
                        .and_then(|c| c.fields.iter().find(|f| f.name == *field))
                        .map(|f| super::resolve_declared_type_alias(&f.ty))?;
                    match field_ty {
                        Type::Simple(n) | Type::Generic { name: n, .. } => Some(n),
                        Type::Optional(inner) => match *inner {
                            Type::Simple(n) | Type::Generic { name: n, .. } => Some(n),
                            _ => None,
                        },
                        _ => None,
                    }
                }
                _ => None,
            }
        }

        fn params_slot_is_optional(
            params: &[simple_parser::ast::Parameter],
            arg_idx: usize,
            arg_name: Option<&str>,
            skip_self: bool,
        ) -> bool {
            let user_params = if skip_self && params.first().is_some_and(|p| p.name == "self") {
                &params[1..]
            } else {
                params
            };
            let param = match arg_name {
                Some(an) => user_params.iter().find(|p| p.name == an),
                None => user_params.get(arg_idx),
            };
            param
                .and_then(|p| p.ty.as_ref())
                .map(super::resolve_declared_type_alias)
                .as_ref()
                .is_some_and(is_optional_ast_type)
        }

        fn enum_variant_is_optional(&self, enum_name: &str, variant_name: &str, arg_idx: usize, arg_name: Option<&str>) -> bool {
            let Some(edef) = self.enums.get(enum_name) else {
                return false;
            };
            let Some(variant) = edef.variants.iter().find(|v| v.name == variant_name) else {
                return false;
            };
            let Some(fields) = variant.fields.as_ref() else {
                return false;
            };
            let field = match arg_name {
                Some(an) => fields.iter().find(|f| f.name.as_deref() == Some(an)),
                None => fields.get(arg_idx),
            };
            field
                .map(|f| super::resolve_declared_type_alias(&f.ty))
                .as_ref()
                .is_some_and(is_optional_ast_type)
        }

        fn class_method_param_is_optional(
            &self,
            class_name: &str,
            method: &str,
            arg_idx: usize,
            arg_name: Option<&str>,
            skip_self: bool,
        ) -> bool {
            if let Some(cdef) = self.classes.get(class_name) {
                if let Some(m) = cdef.methods.iter().find(|m| m.name == method) {
                    if Self::params_slot_is_optional(&m.params, arg_idx, arg_name, skip_self) {
                        return true;
                    }
                }
            }
            if let Some(methods) = self.impl_methods.get(class_name) {
                if let Some(m) = methods.iter().find(|m| m.name == method) {
                    if Self::params_slot_is_optional(&m.params, arg_idx, arg_name, skip_self) {
                        return true;
                    }
                }
            }
            false
        }
    }

    impl OptionalPlaceOracle for InterpOptionalPlaceOracle<'_> {
        fn return_is_optional(&self) -> bool {
            super::current_fn_return_type()
                .as_ref()
                .map(super::resolve_declared_type_alias)
                .as_ref()
                .is_some_and(is_optional_ast_type)
        }

        fn struct_field_is_optional(&self, struct_name: &str, field_name: &str) -> bool {
            self.classes
                .get(struct_name)
                .and_then(|c| c.fields.iter().find(|f| f.name == field_name))
                .map(|f| super::resolve_declared_type_alias(&f.ty))
                .as_ref()
                .is_some_and(is_optional_ast_type)
        }

        fn call_param_is_optional(&self, callee: &Expr, arg_idx: usize, arg_name: Option<&str>) -> bool {
            match callee {
                Expr::Identifier(name) => {
                    if let Some(f) = self.functions.get(name) {
                        if Self::params_slot_is_optional(&f.params, arg_idx, arg_name, false) {
                            return true;
                        }
                    }
                    if let Some(c) = self.classes.get(name) {
                        let field = match arg_name {
                            Some(an) => c.fields.iter().find(|f| f.name == an),
                            None => c.fields.get(arg_idx),
                        };
                        if field
                            .map(|f| super::resolve_declared_type_alias(&f.ty))
                            .as_ref()
                            .is_some_and(is_optional_ast_type)
                        {
                            return true;
                        }
                    }
                    false
                }
                Expr::FieldAccess { receiver, field } => {
                    if let Expr::Identifier(owner) = receiver.as_ref() {
                        if self.enum_variant_is_optional(owner, field, arg_idx, arg_name) {
                            return true;
                        }
                        if self.class_method_param_is_optional(owner, field, arg_idx, arg_name, false) {
                            return true;
                        }
                    }
                    false
                }
                _ => false,
            }
        }

        fn method_arg_is_optional(&self, receiver: &Expr, method: &str, arg_idx: usize, arg_name: Option<&str>) -> bool {
            if let Expr::Identifier(owner) = receiver {
                if self.enum_variant_is_optional(owner, method, arg_idx, arg_name) {
                    return true;
                }
                if self.classes.contains_key(owner)
                    && self.class_method_param_is_optional(owner, method, arg_idx, arg_name, false)
                {
                    return true;
                }
            }
            if matches!((method, arg_idx), ("push" | "append", 0) | ("insert", 1))
                && self
                    .resolve_place_type(receiver)
                    .as_ref()
                    .is_some_and(collection_element_is_optional_ast_type)
            {
                return true;
            }
            if let Some(class_name) = self.resolve_place_class(receiver) {
                if self.class_method_param_is_optional(&class_name, method, arg_idx, arg_name, true) {
                    return true;
                }
            }
            false
        }

        fn assign_target_is_optional(&self, target: &Expr) -> bool {
            match target {
                Expr::Identifier(_) | Expr::FieldAccess { .. } => self
                    .resolve_place_type(target)
                    .as_ref()
                    .is_some_and(is_optional_ast_type),
                Expr::Index { receiver, .. } => self
                    .resolve_place_type(receiver)
                    .as_ref()
                    .is_some_and(collection_element_is_optional_ast_type),
                _ => false,
            }
        }

        fn assign_target_is_plain_non_optional(&self, target: &Expr) -> bool {
            match target {
                Expr::FieldAccess { .. } => self.resolve_place_type(target).is_some_and(|ty| {
                    !is_optional_ast_type(&ty)
                        && !matches!(ty, Type::Simple(ref n) if matches!(n.as_str(), "any" | "Any"))
                }),
                Expr::Identifier(name) => {
                    if let Some(ty) = self
                        .env
                        .declared_slot_type(name)
                        .cloned()
                        .or_else(|| super::global_declared_slot_type(self.env, name))
                    {
                        let resolved = super::resolve_declared_type_alias(&ty);
                        return !is_optional_ast_type(&resolved)
                            && !matches!(resolved, Type::Simple(ref n) if matches!(n.as_str(), "any" | "Any"));
                    }
                    match self.env.get(name) {
                        Some(val) => {
                            !val.is_nil_like()
                                && !matches!(val, Value::Enum { enum_name, .. } if enum_name == "Option")
                        }
                        None => false,
                    }
                }
                _ => false,
            }
        }
    }

    let oracle = InterpOptionalPlaceOracle {
        env,
        functions,
        classes,
        enums,
        impl_methods,
    };
    if matches!(
        accessor_binding_with_oracle(stmt, prefix, tail, tail_is_return, Some(&oracle)),
        Some(AccessorBinding::MustExist { .. })
    ) {
        return Err(CompileError::semantic(format!("{method} on empty array")));
    }
    Ok(tested_let_name)
}

fn exec_block_statements_body(
    block: &Block,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    for (i, stmt) in block.statements.iter().enumerate() {
        super::interpreter_state::set_current_node_span(stmt.span().map(Into::into));
        let tested_let = reject_empty_accessor_binding(
            stmt,
            &block.statements[..i],
            &block.statements[i + 1..],
            false,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )?;
        let ctrl = exec_node(stmt, env, functions, classes, enums, impl_methods)?;
        if let Some(name) = tested_let {
            env.set_declared_slot_type(
                &name,
                Some(Type::Optional(Box::new(Type::Simple("any".to_string())))),
            );
        }
        match ctrl {
            Control::Next => {}
            flow @ (Control::Return(_) | Control::Break(..) | Control::Continue(_)) => {
                return Ok(flow);
            }
        }
    }

    Ok(Control::Next)
}

/// Dirty-only write-back from a cloned block env to its outer env.
/// Three channels, kept distinct on purpose:
/// - names the block actually wrote -> plain caller-visible writes;
/// - names a callee refreshed from the global store -> refresh (NOT writes,
///   or they would be re-published upward as this frame's own mutations);
/// - forwarded owner-qualified updates -> forwarded onward.
/// Copying every shared key instead (the old behavior) replays the clone's
/// stale snapshot over values a deeper call wrote after the clone was taken.
/// Strict-mem (plan M5 §3.2, "poison-on-free"/stale-state defect class):
/// regression lock on the `copy_back_block_writes` invariant — a dirty name
/// with no overlay entry means the write-back is about to replay a
/// stale/absent clone snapshot upward, exactly the bug this function was
/// written to fix (copying every shared key instead of only `dirty_names`
/// once replayed a cloned block env's stale snapshot over values a deeper
/// call had since written). Split out from `copy_back_block_writes` so it
/// can be exercised directly by a sabotage-style unit test without touching
/// the process-global `strict_mem_enabled()` gate (see
/// `value_tests_strict_mem.rs`).
pub(crate) fn assert_dirty_names_invariant(block_env: &Env) {
    if let Some(name) = block_env.check_dirty_names_invariant() {
        panic!(
            "strict-mem: dirty-names invariant violated in copy_back_block_writes: \
             '{name}' is marked dirty but has no overlay entry in the block env \
             (write-back would replay a stale clone snapshot upward)"
        );
    }
}

pub(crate) fn copy_back_block_writes(block_env: &Env, env: &mut Env) {
    // A subject/condition can leave an older owned-global aggregate in the
    // caller overlay. Repointing only the scope does not help because overlay
    // lookup wins; refresh bound overlay copies before applying block writes.
    // Every caller ran `publish_before_block_clone` before cloning, so no
    // unpublished write of this frame can be lost here.
    super::interpreter_call::refresh_live_bound_globals(env);
    // Off-path cost: one bool load (see `strict_mem_enabled()`); the check
    // itself is skipped entirely rather than called-and-short-circuited.
    if strict_mem_enabled() {
        assert_dirty_names_invariant(block_env);
    }
    let outer_use_bound_len = env.local_use_bound_values_len();
    let dirty: Vec<String> = block_env.dirty_names().cloned().collect();
    for key in dirty {
        if key == crate::interpreter::BLOCK_ENUMS {
            continue;
        }
        if block_env.is_refreshed_global(&key) {
            continue;
        }
        if block_env.is_local_use_bound_value_since(&key, outer_use_bound_len) {
            continue;
        }
        let block_binding = block_env.global_binding(&key);
        let outer_binding = env.global_binding(&key);
        if block_binding != outer_binding {
            if let (Some((owner, source_name)), Some(value)) = (block_binding, block_env.get(&key)) {
                crate::interpreter::set_owned_global(&owner, &source_name, value.clone(), false);
                env.forward_globals(owner, [(source_name, value.clone())]);
            }
            continue;
        }
        if env.contains_key(&key) {
            if let Some(value) = block_env.get(&key) {
                env.insert(key.clone(), value.clone());
            }
        }
    }
    let refreshed: Vec<(String, Value)> = block_env
        .refreshed_global_entries()
        .filter(|(name, _)| {
            env.contains_key(name.as_str())
                && !env.is_local(name)
                && block_env.global_binding(name) == env.global_binding(name)
        })
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect();
    env.refresh_globals(refreshed);
    for ((owner, name), value) in block_env.forwarded_globals() {
        env.forward_globals(std::sync::Arc::clone(owner), [(name.clone(), value.clone())]);
    }
}

pub(crate) fn exec_unsafe_block(
    nodes: &[Node],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Control, Option<Value>), CompileError> {
    super::interpreter_call::publish_before_block_clone(env);
    let mut block_env = env.clone();
    // Dirty-only write-back (see interpreter/expr/control.rs if-closure path):
    // copying every shared key replays stale cloned values over newer writes.
    block_env.clear_dirty();
    let block = Block {
        statements: nodes.to_vec(),
        ..Default::default()
    };
    let result = exec_block_fn(&block, &mut block_env, functions, classes, enums, impl_methods)?;
    copy_back_block_writes(&block_env, env);
    Ok(result)
}

/// Execute a block in a value-producing or branch context, forwarding the caller's
/// expected target type to its tail expression.
pub(crate) fn exec_block_fn(
    block: &Block,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Control, Option<Value>), CompileError> {
    exec_block_fn_with_target(
        block,
        env,
        functions,
        classes,
        enums,
        impl_methods,
        super::current_expected_target_type(),
    )
}

/// Execute a block in a function or value context, applying `tail_expected_target`
/// exclusively to its implicit-return tail statement while isolating non-tail statements.
pub(crate) fn exec_block_fn_with_target(
    block: &Block,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    tail_expected_target: Option<Type>,
) -> Result<(Control, Option<Value>), CompileError> {
    // Block-scoped names, block-scoped `use` bindings, and block-scoped enums end with the block on every exit, an error included.
    let _enum_scope = crate::interpreter::enter_block_enum_scope();
    let saved_enum_state = save_block_enum_state(env);
    let saved_use_scope = save_block_use_scope(env);
    let shadows = capture_block_scope_shadows(block, env);
    let result = exec_block_fn_statements(
        block,
        env,
        functions,
        classes,
        enums,
        impl_methods,
        tail_expected_target,
    );
    restore_block_use_scope(saved_use_scope, env);
    restore_block_scope_shadows(shadows, env);
    restore_block_enum_state(saved_enum_state, env);
    result
}

/// Execute a macro `emit` (or `const_eval`) block in the macro's private expansion env WITHOUT
/// block-scoping its declarations. An emit block's `val`/`var` bindings are the
/// values an `intro ... enclosing.module.let NAME` contract publishes; they must
/// still be in the expansion env when `extract_introduced_vars` reads them after
/// the body. Running the emit through `exec_block_fn` removed them on block exit,
/// so every introduced variable was registered as `nil`; likewise `const_eval`
/// consts vanished before the later `emit` that reads them. Keeping them is
/// harmless: the env is the macro's own `local_env`, discarded after expansion.
pub(crate) fn exec_macro_emit_block(
    block: &Block,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Control, Option<Value>), CompileError> {
    exec_block_fn_statements(
        block,
        env,
        functions,
        classes,
        enums,
        impl_methods,
        super::current_expected_target_type(),
    )
}

fn exec_block_fn_statements(
    block: &Block,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    tail_expected_target: Option<Type>,
) -> Result<(Control, Option<Value>), CompileError> {
    // Enter block scope for tail injection tracking
    let _scope_depth = enter_block_scope();

    let body_res = exec_block_fn_statements_body(
        block,
        env,
        functions,
        classes,
        enums,
        impl_methods,
        tail_expected_target,
    );
    let body_res = resume_loop_transfer(body_res, |flow| (flow, None));
    finish_block_scope_with_defers(body_res, env, functions, classes, enums, impl_methods)
}

fn exec_block_fn_statements_body(
    block: &Block,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    tail_expected_target: Option<Type>,
) -> Result<(Control, Option<Value>), CompileError> {
    let len = block.statements.len();
    let mut last_expr_value: Option<Value> = None;

    for (i, stmt) in block.statements.iter().enumerate() {
        super::interpreter_state::set_current_node_span(stmt.span().map(Into::into));
        // For the last statement, if it's an expression, capture its value
        let is_last = i == len - 1;
        if is_last {
            if let Some(target_ty) = tail_expected_target
                .as_ref()
                .filter(|t| crate::impl_duplicate_check::has_narrow_integer_payload(t))
            {
                if let Some(msg) = crate::impl_duplicate_check::stmt_tail_range_mismatch(target_ty, stmt) {
                    return Err(CompileError::semantic(msg));
                }
            }
            // COVERAGE: the tail `match`/`if` below run through
            // exec_match_core / exec_if_core, not exec_node, so the line hit
            // exec_node records was never taken for a function's last
            // statement. Recording here again for a tail that does fall
            // through to exec_node is harmless: line hits are a set.
            super::coverage_helpers::record_node_coverage(stmt);
            if let Node::Expression(Expr::UnsafeBlock(nodes, _)) = stmt {
                let (flow, value) = {
                    let _expected_guard = super::push_expected_target_type(tail_expected_target.clone());
                    exec_unsafe_block(nodes, env, functions, classes, enums, impl_methods)?
                };
                match flow {
                    Control::Next => last_expr_value = value,
                    other @ (Control::Return(_) | Control::Break(..) | Control::Continue(_)) => {
                        return Ok((other, None));
                    }
                }
                continue;
            }
            if let simple_parser::ast::Node::Expression(expr) = stmt {
                // Evaluate and capture the value for implicit return
                // Use handle_method_call_with_self_update to properly track mutations
                let _expected_guard = super::push_expected_target_type(tail_expected_target.clone());
                let (val, update) =
                    handle_method_call_with_self_update(expr, env, functions, classes, enums, impl_methods)?;
                drop(_expected_guard);
                if let Some((name, new_self)) = update {
                    env.insert(name, new_self);
                }
                last_expr_value = Some(val);
                continue;
            }
            // Handle match as last statement - capture implicit return from match arm.
            // Use exec_match_core (not exec_match_expr) so that explicit `return` statements
            // inside the arm body propagate up instead of being collapsed into a value.
            if let simple_parser::ast::Node::Match(match_stmt) = stmt {
                let (flow, last_val) = {
                    let _expected_guard = super::push_expected_target_type(tail_expected_target.clone());
                    exec_match_core(match_stmt, env, functions, classes, enums, impl_methods)?
                };
                match flow {
                    Control::Next => {
                        last_expr_value = last_val;
                    }
                    other @ (Control::Return(_) | Control::Break(..) | Control::Continue(_)) => {
                        return Ok((other, None));
                    }
                }
                continue;
            }
            // Handle if as last statement - capture implicit return from if/else branches.
            // Use exec_if_core (not exec_if_expr) so that explicit `return` statements
            // inside if branches propagate up instead of being collapsed into a value.
            if let simple_parser::ast::Node::If(if_stmt) = stmt {
                let (flow, val) = {
                    let _expected_guard = super::push_expected_target_type(tail_expected_target.clone());
                    exec_if_core(if_stmt, env, functions, classes, enums, impl_methods)?
                };
                match flow {
                    Control::Next => {
                        last_expr_value = Some(val);
                    }
                    other @ (Control::Return(_) | Control::Break(..) | Control::Continue(_)) => {
                        return Ok((other, None));
                    }
                }
                continue;
            }
        }

        let node_ctrl = {
            let _non_tail_expected = super::push_expected_target_type(None);
            let tail_is_return = tail_expected_target
                .as_ref()
                .map(super::resolve_declared_type_alias)
                .as_ref()
                .is_some_and(crate::hir::lower::is_optional_ast_type);
            let tested_let = reject_empty_accessor_binding(
                stmt,
                &block.statements[..i],
                &block.statements[i + 1..],
                tail_is_return,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let ctrl = exec_node(stmt, env, functions, classes, enums, impl_methods)?;
            if let Some(name) = tested_let {
                env.set_declared_slot_type(
                    &name,
                    Some(Type::Optional(Box::new(Type::Simple("any".to_string())))),
                );
            }
            ctrl
        };
        match node_ctrl {
            Control::Next => {}
            flow @ (Control::Return(_) | Control::Break(..) | Control::Continue(_)) => {
                return Ok((flow, None));
            }
        }
    }

    Ok((Control::Next, last_expr_value))
}

#[cfg(test)]
mod defer_exit_tests {
    use crate::interpreter::evaluate_module;
    use simple_parser::Parser;

    fn run_interp_main(src: &str) -> i32 {
        let mut parser = Parser::new(src);
        let module = parser.parse().expect("parse failed");
        evaluate_module(&module.items).expect("interp failed")
    }

    #[test]
    fn defer_question_mark_runs_earlier_defers_once_and_overrides_exit() {
        let src = r#"
var LOG = ""
fn note(s: text) -> i64:
    LOG = LOG + s
    1
fn bad(i: i64) -> Result<i64, text>:
    note("g")
    if i == 1:
        return Err("e1")
    if i == 2:
        return Err("e2")
    Ok(i)
fn in_defer(i: i64) -> Result<i64, text>:
    defer note("a")
    defer:
        note("b")
        val z = bad(i)?
        note("c")
    Ok(5)
fn override_body_err() -> Result<i64, text>:
    defer note("a")
    defer:
        note("b")
        val z = bad(2)?
        note("c")
    val k = bad(1)?
    Ok(k)
fn main() -> i64:
    LOG = ""
    val r0 = in_defer(0)
    if not r0.is_ok() or LOG != "bgca":
        return 1
    LOG = ""
    val r1 = in_defer(1)
    if r1.is_ok() or LOG != "bga":
        return 2
    LOG = ""
    val r2 = override_body_err()
    if r2.is_ok() or LOG != "gbga":
        return 3
    match r2:
        case Err(msg):
            if msg != "e2":
                return 4
        case Ok(_):
            return 5
    0
"#;
        assert_eq!(run_interp_main(src), 0);
    }
}
