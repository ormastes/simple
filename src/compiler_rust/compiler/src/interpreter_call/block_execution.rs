// Block closure execution helpers for interpreter_call module

use super::super::interpreter_control::{assert_stmt_failure, is_condition_present, optional_let_binding_condition, LetBind};
use super::super::interpreter_helpers::{
    bind_for_pattern_value, bind_pattern_value, handle_method_call_with_self_update,
    range_object_values, restore_pattern_scope, save_pattern_scope,
};
use super::bdd::{BDD_AFTER_ALL, BDD_AFTER_EACH, BDD_BEFORE_EACH, BDD_CONTEXT_DEFS, BDD_INDENT};
use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::{
    evaluate_expr, exec_assignment, exec_augmented_assignment, lazy_assign_target, exec_with, get_type_name, pattern_matches,
    eval_decision_cond, record_decision_site, sub_elif, SUB_GUARD, SUB_STMT, BLOCK_SCOPED_ENUMS, CONST_NAMES,
    CONTEXT_OBJECT, CONTEXT_VAR_NAME, EXTERN_FUNCTIONS, GLOBAL_ENUMS, IMMUTABLE_VARS, MACRO_DEFINITION_ORDER, MIXINS,
    MODULE_GLOBALS, MODULE_GLOBAL_BINDINGS_BY_OWNER, MODULE_GLOBALS_BY_OWNER, CURRENT_EXEC_MODULE, TRAIT_IMPLS, TRAITS,
    USER_MACROS, visit_pattern_binding_names,
};
use crate::interpreter_unit::{register_standalone_unit_locals, register_unit_family_locals};
use crate::value::*;
use simple_parser::ast::{ClassDef, EnumDef, Expr, FunctionDef, ImportTarget, Node, WhileStmt};
use simple_runtime::value::diagram_sffi;
use std::collections::HashMap;
use std::sync::Arc;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

enum ModuleGlobalTarget {
    Owned { owner: Arc<str>, name: String },
    Legacy,
}

fn module_global_target(name: &str, env: &Env) -> Option<ModuleGlobalTarget> {
    // A frame local shadows any same-named module global (e.g. a module namespace).
    if env.is_local(name) {
        return None;
    }
    let current_owner = CURRENT_EXEC_MODULE.with(|cell| cell.borrow().clone());
    let Some(owner) = current_owner else {
        return MODULE_GLOBALS
            .with(|cell| cell.borrow().contains_key(name))
            .then_some(ModuleGlobalTarget::Legacy);
    };
    if crate::interpreter::owned_global_present(&owner, name) {
        return Some(ModuleGlobalTarget::Owned {
            owner,
            name: name.to_owned(),
        });
    }
    crate::interpreter::owner_bindings(&owner).and_then(|bindings| {
        bindings
            .get(name)
            .map(std::borrow::Cow::into_owned)
            .map(|(owner, name)| ModuleGlobalTarget::Owned { owner, name })
    })
}

fn seed_module_global(target: &ModuleGlobalTarget, local_name: &str, env: &mut Env) {
    let ModuleGlobalTarget::Owned { owner, name } = target else {
        return;
    };
    if env.get(local_name).is_some() {
        return;
    }
    if let Some(value) = crate::interpreter::owned_global(owner, name) {
        env.insert(local_name.to_owned(), value);
    }
}

fn sync_module_global(target: ModuleGlobalTarget, local_name: &str, env: &mut Env) {
    match target {
        ModuleGlobalTarget::Owned { owner, name } => {
            // Mirror the assignment into the live store immediately: callee
            // envs built on paths that do not publish the caller first
            // (builtin-invoked lambdas, `refresh_live_bound_globals` users)
            // read the store, and a one-element-stale arena array there was
            // `array index out of bounds: index is 742 but length is 742`
            // in stage-1. Release this frame's own snapshot around the write so
            // the store maps are uniquely owned and the insert is in place
            // (O(1)); with the snapshot held, `Arc::make_mut` would copy the
            // owner's whole global map per assignment
            // (tests/interpreter_call_env_o_args.rs).
            if let Some(value) = env.get(local_name).cloned() {
                let scoped = env.scope().is_some();
                if scoped {
                    env.release_scope();
                }
                crate::interpreter::set_owned_global(&owner, &name, value, false);
                if scoped {
                    env.refresh_scope(crate::interpreter::owned_globals_snapshot());
                }
            }
        }
        ModuleGlobalTarget::Legacy => {
            if let Some(value) = env.remove(local_name) {
                // No executing module owner means entry-script top-level code
                // (e.g. a spec's `it` body). Entry-script functions are tagged
                // `<entry>` and read their globals from that owned store, so a
                // write landing only in the flat map was invisible to them:
                // `COUNTER = 0` in an `it` body, then a helper fn doing
                // `COUNTER = COUNTER + 1`, resumed from the stale owned value.
                let entry: Arc<str> = Arc::from("<entry>");
                if crate::interpreter::owned_global_present(&entry, local_name) {
                    crate::interpreter::set_owned_global(&entry, local_name, value.clone(), false);
                }
                MODULE_GLOBALS.with(|cell| {
                    cell.borrow_mut().insert(local_name.to_owned(), value);
                });
            }
        }
    }
}

/// Inject mixin fields and methods into a ClassDef.
/// Returns a new ClassDef with mixin fields prepended and mixin methods appended.
fn inject_mixins(class_def: &ClassDef) -> ClassDef {
    if class_def.mixins.is_empty() {
        return class_def.clone();
    }
    let mut updated = class_def.clone();
    let existing_method_names: std::collections::HashSet<_> =
        class_def.methods.iter().map(|m| m.name.clone()).collect();
    let mut mixin_fields = Vec::new();
    let mut mixin_methods = Vec::new();
    let mut seen_field_names: std::collections::HashSet<String> =
        class_def.fields.iter().map(|f| f.name.clone()).collect();
    let mut seen_method_names = existing_method_names;
    MIXINS.with(|cell| {
        let registry = cell.borrow();
        // Transitive resolution: BFS through mixin dependencies
        let mut seen_mixins = std::collections::HashSet::new();
        let mut queue: std::collections::VecDeque<String> = class_def.mixins.iter().map(|m| m.name.clone()).collect();
        while let Some(mixin_name) = queue.pop_front() {
            if !seen_mixins.insert(mixin_name.clone()) {
                continue; // Diamond dedup
            }
            if let Some(mixin_def) = registry.get(&mixin_name) {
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
                // Collect methods (skip if class or earlier mixin defines same name)
                for method in &mixin_def.methods {
                    if seen_method_names.insert(method.name.clone()) {
                        mixin_methods.push(method.clone());
                    }
                }
            }
        }
    });
    if !mixin_fields.is_empty() {
        updated.fields.splice(0..0, mixin_fields);
    }
    updated.methods.extend(mixin_methods);
    updated
}

fn get_iterator_values(iterable: &Value) -> Result<Vec<Value>, CompileError> {
    // `List<T>` is a plain class whose payload is the `items` array.
    if iterable.aggregate_class() == Some("List") {
        if let Some(items @ (Value::Array(_) | Value::FrozenArray(_))) = iterable.aggregate_field("items") {
            return get_iterator_values(&items);
        }
    }
    match iterable {
        Value::Array(arr) => Ok(arr.to_vec()),
        Value::FrozenArray(arr) => Ok(arr.to_vec()),
        Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Ok(Value::byte_array_values(bytes)),
        Value::FixedSizeArray { data, .. } => Ok(data.clone()),
        Value::Tuple(t) => Ok(t.clone()),
        Value::Str(s) => Ok(s.chars().map(|c| Value::text(c.to_string())).collect()),
        Value::Generator(gen) => Ok(gen.collect_remaining()),
        // Sorted-by-key canonical order, matching `keys()`/`values()`/`entries()`
        // and `interpreter_helpers::collections` -- module-scope and
        // function-body for-loops must agree on dict iteration order.
        Value::FrozenDict(map) => {
            let entries: Vec<Value> = crate::value::dict_entries_ordered(map)
                .into_iter()
                .map(|(k, v)| {
                    Value::Tuple(vec![
                        Value::dict_entry_key_for_iteration(v, k),
                        Value::dict_entry_value_for_iteration(v),
                    ])
                })
                .collect();
            Ok(entries)
        }
        Value::Dict(map) => {
            // Iterate over dict returns (key, value) tuples; a layered module
            // value iterates its whole visible surface.
            let is_namespace = crate::interpreter::is_module_namespace_dict(map);
            let flat = crate::interpreter::module_dict_flat(map);
            let map = flat.as_ref().unwrap_or(map);
            if is_namespace {
                super::gate_namespace_private_entries(map)?;
            }
            let entries: Vec<Value> = crate::value::dict_entries_ordered(map)
                .into_iter()
                .map(|(k, v)| {
                    Value::Tuple(vec![
                        Value::dict_entry_key_for_iteration(v, k),
                        Value::dict_entry_value_for_iteration(v),
                    ])
                })
                .collect();
            Ok(entries)
        }
        Value::Object { class, fields } => {
            if class == "Range" || class == BUILTIN_RANGE {
                let start = fields.get("start").and_then(|v| v.as_int().ok()).unwrap_or(0);
                let end = fields.get("end").and_then(|v| v.as_int().ok()).unwrap_or(0);
                let inclusive = fields.get("inclusive").map(|v| v.truthy()).unwrap_or(false);
                let step = fields.get("step").and_then(|v| v.as_int().ok()).unwrap_or(1);
                return Ok(range_object_values(start, end, inclusive, step));
            }
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("only arrays, tuples, strings, dicts, generators, and Range objects are iterable");
            Err(CompileError::semantic_with_context(
                format!("object of class '{}' is not iterable", class),
                ctx,
            ))
        }
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("only arrays, tuples, strings, dicts, generators, and Range objects are iterable");
            Err(CompileError::semantic_with_context(
                format!("value of type '{}' is not iterable", iterable.type_name()),
                ctx,
            ))
        }
    }
}

enum WhileConditionDecision {
    Stop,
    Run,
    RunWithBindings(HashMap<String, Value>),
}

/// Evaluate one block-closure `while` condition exactly once and preserve the
/// pattern-binding semantics of the canonical statement executor.
fn evaluate_block_while_condition(
    while_stmt: &WhileStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<WhileConditionDecision, CompileError> {
    let (line, column) = (while_stmt.span.line, while_stmt.span.column);
    let Some(pattern) = &while_stmt.let_pattern else {
        let value = eval_decision_cond(
            &while_stmt.condition,
            line,
            column,
            SUB_STMT,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )?;
        let run = is_condition_present(&while_stmt.condition, &value);
        record_decision_site(line, column, SUB_STMT, run);
        return Ok(if run {
            WhileConditionDecision::Run
        } else {
            WhileConditionDecision::Stop
        });
    };
    let value = evaluate_expr(&while_stmt.condition, env, functions, classes, enums, impl_methods)?;

    let decision: WhileConditionDecision = match optional_let_binding_condition(pattern, &value, &while_stmt.condition)? {
        LetBind::Skip => WhileConditionDecision::Stop,
        LetBind::Bind(name, inner) => {
            let mut bindings = HashMap::with_capacity(1);
            bindings.insert(name, inner);
            WhileConditionDecision::RunWithBindings(bindings)
        }
        LetBind::NotApplicable => {
            let mut bindings = HashMap::new();
            if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                WhileConditionDecision::RunWithBindings(bindings)
            } else {
                WhileConditionDecision::Stop
            }
        }
    };
    record_decision_site(
        line,
        column,
        SUB_STMT,
        !matches!(decision, WhileConditionDecision::Stop),
    );
    Ok(decision)
}

/// Execute a `while` in a BDD/lambda block. Pattern names are block-local for
/// the lifetime of the loop and are restored on every exit, including errors.
fn exec_block_while(
    while_stmt: &WhileStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    let mut last_value = None;
    loop {
        if crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }

        // Ordinary boolean loops take the `None` arm and allocate nothing.
        // Pattern loops snapshot only the source-sized set of names actually
        // bound by this successful match.
        let iteration_scope =
            match evaluate_block_while_condition(while_stmt, env, functions, classes, enums, impl_methods)? {
                WhileConditionDecision::Stop => break,
                WhileConditionDecision::Run => None,
                WhileConditionDecision::RunWithBindings(bindings) => {
                    let mut saved = Vec::with_capacity(bindings.len());
                    for (name, value) in bindings {
                        saved.push((name.clone(), env.get(&name).cloned()));
                        env.enter_block_local(name.clone());
                        env.insert(name, value);
                    }
                    Some(saved)
                }
            };

        let body_result = exec_block_closure_mut(
            &while_stmt.body.statements,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        );
        if let Some(saved) = iteration_scope {
            // The pattern is scoped to this iteration's body. Restore before
            // deciding continue/break/error so the next condition and every
            // outward exit observe the pre-binding environment.
            crate::interpreter::restore_block_scope_shadows(saved, env);
        }

        match body_result {
            Ok(value) => last_value = Some(value),
            Err(CompileError::LoopBreak(value)) => {
                last_value = Some(value.unwrap_or(Value::Nil));
                break;
            }
            Err(CompileError::LoopContinue) => continue,
            Err(error) => return Err(error),
        }
    }
    Ok(last_value)
}

/// Execute a block closure (BDD DSL colon-block) against a fresh scope.
/// Executes each statement in sequence and returns the last expression's value (or Nil).
/// This is the clone-isolated wrapper most callers want; it never leaks the
/// block's local bindings back to the caller.
pub(super) fn exec_block_closure(
    nodes: &[Node],
    captured_env: &Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let mut throwaway = captured_env.clone();
    match exec_block_closure_into(nodes, &mut throwaway, functions, classes, enums, impl_methods) {
        // A `return` inside this block/BDD-it-block body (bug #188b) exits THIS
        // call, yielding the returned value as the block's own result — it must
        // not escape further as an error. See `CompileError::BlockReturn`.
        Err(CompileError::BlockReturn(value)) => Ok(value),
        other => other,
    }
}

/// Like `exec_block_closure`, but runs directly against `out_env`. Lambda
/// execution uses this so mutations remain observable on every control-flow
/// exit. The wrapper above supplies a throwaway clone when isolation is needed.
pub(super) fn exec_block_closure_into(
    nodes: &[Node],
    out_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    use super::bdd::exec_block_value;

    // Save current CONST_NAMES and IMMUTABLE_VARS, clear for block closure scope
    // This prevents const/immutable names from caller leaking into the block
    let saved_const_names = CONST_NAMES.with(|cell| cell.borrow().clone());
    CONST_NAMES.with(|cell| cell.borrow_mut().clear());
    let saved_immutable_vars = IMMUTABLE_VARS.with(|cell| cell.borrow().clone());
    IMMUTABLE_VARS.with(|cell| cell.borrow_mut().clear());

    // Diagram tracing for block closure execution
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_call("<block>");
    }

    let _enum_scope = crate::interpreter::enter_block_enum_scope();
    let mut local_env = out_env;
    // A block's enums are bound before its first statement runs, as in
    // `exec_block`, so a nested `fn` declared earlier sees them.
    for node in nodes {
        if let Node::Enum(e) = node {
            crate::interpreter::bind_block_enum_statics(e, local_env);
        }
    }
    // Advice declared by an `on pc{...}` statement in this block is scoped to
    // the block, like the const/immutable name sets this executor restores.
    let _aop_scope = super::core::aop_runtime::AdviceScope::enter();
    let _closure_fn_return_guard = crate::interpreter::push_current_fn_return_type(None);
    let _closure_expected_guard = crate::interpreter::push_expected_target_type(None);
    let mut last_value = Value::Nil;

    for (idx, node) in nodes.iter().enumerate() {
        let is_last = idx + 1 == nodes.len();
        crate::interpreter::set_current_node_span(node.span().map(Into::into));
        // COVERAGE: this executor interprets every statement kind itself and
        // never reaches exec_node, the only other place a line is recorded.
        crate::interpreter::coverage_helpers::record_node_coverage_lexical(node);
        match node {
            Node::Expression(expr) => {
                let _non_tail_expected_guard = if !is_last {
                    Some(crate::interpreter::push_expected_target_type(None))
                } else {
                    None
                };
                // Handle functional update (e.g., list->append(3))
                if let Expr::FunctionalUpdate { target, method, args } = expr {
                    if let Some((name, new_value)) = super::super::interpreter_helpers::handle_functional_update(
                        target,
                        method,
                        args,
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )? {
                        local_env.insert(name, new_value);
                        last_value = Value::Nil;
                        continue;
                    }
                }
                // Handle self-updating method calls (e.g., arr.append(3))
                let (result, update) =
                    handle_method_call_with_self_update(expr, &mut local_env, functions, classes, enums, impl_methods)?;
                if let Some((name, new_self)) = update {
                    local_env.insert(name, new_self);
                }
                last_value = result;
            }
            Node::Let(let_stmt) => {
                if let Some(ref value_expr) = let_stmt.value {
                    // Handle method calls with self-update (e.g., m.call("method", []))
                    let _expected_target_guard =
                        crate::interpreter::push_expected_target_type(declared_let_type(let_stmt).cloned());
                    let (val, update) = handle_method_call_with_self_update(
                        value_expr,
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    drop(_expected_target_guard);
                    if let Some((obj_name, new_self)) = update {
                        local_env.insert(obj_name, new_self);
                    }
                    // A `val`/`var` in a block body is a LOCAL of this frame. Mark it
                    // before binding: `Env::insert` alone leaves `is_local` false, and
                    // the identifier read (interpreter/expr/literals.rs) prefers
                    // MODULE_GLOBALS over any non-local binding, so a body local named
                    // like an imported module (`types`, `spec`) read back as the module
                    // namespace. Same class as the `if val` fix below.
                    visit_pattern_binding_names(&let_stmt.pattern, &mut |name| local_env.mark_local(name.to_owned()));
                    // Use bind_pattern_value to handle all pattern types including tuples
                    let is_mutable = let_stmt.mutability.is_mutable();
                    if let Some(message) = crate::impl_duplicate_check::let_literal_mismatch(let_stmt) {
                        return Err(CompileError::semantic(message));
                    }
                    let val = crate::interpreter::coerce_let_value(val, declared_let_type(let_stmt), let_stmt.value.as_ref());
                    crate::interpreter::record_let_declared_width(let_stmt, &mut local_env);
                    bind_pattern_value(&let_stmt.pattern, val, is_mutable, &mut local_env);
                } else {
                    crate::interpreter::record_let_declared_width(let_stmt, &mut local_env);
                }
                last_value = Value::Nil;
            }
            Node::Assignment(assign_stmt) => {
                lazy_assign_target(&assign_stmt.target, &mut local_env, functions, classes)?;
                let global_target = match &assign_stmt.target {
                    simple_parser::ast::Expr::Identifier(name) => {
                        module_global_target(name, &local_env).map(|target| (name.clone(), target))
                    }
                    _ => None,
                };
                if let Some((name, target)) = &global_target {
                    seed_module_global(target, name, &mut local_env);
                }
                let control = if assign_stmt.op != simple_parser::ast::AssignOp::Assign {
                    exec_augmented_assignment(assign_stmt, &mut local_env, functions, classes, enums, impl_methods)
                } else {
                    exec_assignment(assign_stmt, &mut local_env, functions, classes, enums, impl_methods)
                }?;
                match control {
                    crate::interpreter::Control::Next => {
                        if let Some((name, target)) = global_target {
                            sync_module_global(target, &name, &mut local_env);
                        }
                        last_value = Value::Nil;
                    }
                    crate::interpreter::Control::Return(value) => return Ok(value),
                    crate::interpreter::Control::Break(value, _) => {
                        return Err(CompileError::LoopBreak(value));
                    }
                    crate::interpreter::Control::Continue(_) => {
                        return Err(CompileError::LoopContinue);
                    }
                }
                continue;
            }
            Node::Context(ctx_stmt) => {
                let context_obj = evaluate_expr(
                    &ctx_stmt.context,
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;

                match &context_obj {
                    Value::Str(_) | Value::Symbol(_) => {
                        let name = match &context_obj {
                            Value::Str(name) => name.as_str(),
                            Value::Symbol(name) => name.as_str(),
                            _ => unreachable!(),
                        };
                        let name_str = if matches!(context_obj, Value::Symbol(_)) {
                            format!("with {}", name)
                        } else {
                            name.to_string()
                        };

                        let ctx_def_blocks = if matches!(context_obj, Value::Symbol(_)) {
                            BDD_CONTEXT_DEFS.with(|cell| cell.borrow().get(name).cloned())
                        } else {
                            None
                        };

                        let indent = BDD_INDENT.with(|cell| *cell.borrow());
                        let indent_str = "  ".repeat(indent);

                        println!("{}{}", indent_str, name_str);

                        BDD_INDENT.with(|cell| *cell.borrow_mut() += 1);

                        BDD_BEFORE_EACH.with(|cell| cell.borrow_mut().push(vec![]));
                        BDD_AFTER_EACH.with(|cell| cell.borrow_mut().push(vec![]));
                        BDD_AFTER_ALL.with(|cell| cell.borrow_mut().push(vec![]));

                        if let Some(ctx_blocks) = ctx_def_blocks {
                            for ctx_block in ctx_blocks {
                                exec_block_value(ctx_block, &mut local_env, functions, classes, enums, impl_methods)?;
                            }
                        }

                        last_value = exec_block_closure(
                            &ctx_stmt.body.statements,
                            &local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;

                        // Drain this group's `after_all` hooks now that its body
                        // (and every example in it) has finished, in
                        // registration order. Mirrors the same drain in the
                        // call-form `describe`/`context` handler in bdd.rs.
                        let after_all_hooks = BDD_AFTER_ALL.with(|cell| cell.borrow_mut().pop().unwrap_or_default());
                        for hook in after_all_hooks {
                            exec_block_value(hook, &mut local_env, functions, classes, enums, impl_methods)?;
                        }

                        BDD_BEFORE_EACH.with(|cell| {
                            cell.borrow_mut().pop();
                        });
                        BDD_AFTER_EACH.with(|cell| {
                            cell.borrow_mut().pop();
                        });

                        BDD_INDENT.with(|cell| *cell.borrow_mut() -= 1);
                    }
                    _ => {
                        // Non-BDD context: set context object for method dispatch
                        let var_name = if let Expr::Identifier(name) = &ctx_stmt.context {
                            Some(name.clone())
                        } else {
                            None
                        };

                        let prev_context = CONTEXT_OBJECT.with(|cell| cell.borrow().clone());
                        let prev_var_name = CONTEXT_VAR_NAME.with(|cell| cell.borrow().clone());

                        CONTEXT_OBJECT.with(|cell| *cell.borrow_mut() = Some(context_obj));
                        CONTEXT_VAR_NAME.with(|cell| *cell.borrow_mut() = var_name.clone());

                        // MUST run in the enclosing frame (mirror of the
                        // `Node::If` arm below). `exec_block_closure` executes
                        // in a COPY, so `res = double(21)` inside `context obj:`
                        // was discarded and `res` stayed at its prior value —
                        // test/feature/usage/classes_spec.spl "dispatches method
                        // to context object".
                        last_value = exec_block_closure_mut(
                            &ctx_stmt.body.statements,
                            &mut local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;

                        // Persist mutations back to local env
                        if let Some(name) = &var_name {
                            if let Some(updated_obj) = CONTEXT_OBJECT.with(|cell| cell.borrow().clone()) {
                                local_env.insert(name.clone(), updated_obj);
                            }
                        }

                        CONTEXT_OBJECT.with(|cell| *cell.borrow_mut() = prev_context);
                        CONTEXT_VAR_NAME.with(|cell| *cell.borrow_mut() = prev_var_name);
                    }
                }
            }
            Node::If(if_stmt) => {
                // `handled` tracks whether the main `if` (or its let-pattern) fired.
                // When it doesn't, we MUST walk `elif_branches` before the `else`
                // block — omitting them silently routed every `if/elif/else` chain
                // straight to `else` (mirror of the fix noted in `exec_if`).
                let mut handled = false;
                if let Some(pattern) = &if_stmt.let_pattern {
                    // `if val IDENT = expr:` is an optional-binding: only take the branch
                    // when the value is present, binding IDENT to the *unwrapped* value.
                    // Running a bare identifier pattern through `pattern_matches` always
                    // matches (even nil/None) and binds the Option wrapper itself — see
                    // `optional_let_binding`'s doc comment and bug #188a. Defer structural
                    // patterns (Some(x), enums, tuples, …) to `pattern_matches`.
                    let value = evaluate_expr(
                        &if_stmt.condition,
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    match optional_let_binding_condition(pattern, &value, &if_stmt.condition)? {
                        LetBind::Bind(name, inner) => {
                            // An `if val NAME = …` binding is a LOCAL of this frame. Marking it
                            // so is load-bearing, not cosmetic: `Env::insert` alone leaves
                            // `is_local(NAME)` false, and the identifier read in
                            // interpreter/expr/literals.rs prefers MODULE_GLOBALS over any
                            // NON-local binding. A bound name that also exists as a module
                            // global therefore read back as the GLOBAL — in the bootstrap
                            // closure `if val get_value = …` returned `<fn:get_value>`.
                            let saved = crate::interpreter::bind_block_scope_shadows(std::collections::HashMap::from([(name, inner)]), &mut local_env);
                            record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                            let branch = exec_block_closure_mut(
                                &if_stmt.then_block.statements,
                                &mut local_env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            );
                            crate::interpreter::restore_block_scope_shadows(saved, &mut local_env);
                            last_value = branch?;
                            handled = true;
                        }
                        LetBind::Skip => {}
                        LetBind::NotApplicable => {
                            let mut bindings = std::collections::HashMap::new();
                            if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                                let saved = crate::interpreter::bind_block_scope_shadows(bindings, &mut local_env);
                                record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                                let branch = exec_block_closure_mut(
                                    &if_stmt.then_block.statements,
                                    &mut local_env,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                );
                                crate::interpreter::restore_block_scope_shadows(saved, &mut local_env);
                                last_value = branch?;
                                handled = true;
                            }
                        }
                    }
                    if !handled {
                        record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, false);
                    }
                } else if {
                    let cond_val = eval_decision_cond(
                        &if_stmt.condition,
                        if_stmt.span.line,
                        if_stmt.span.column,
                        SUB_STMT,
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    // `is_condition_present` (not plain `.truthy()`): see its
                    // doc comment in `interpreter_control.rs`.
                    let decision_result = is_condition_present(&if_stmt.condition, &cond_val);
                    // COVERAGE: mirror `interpreter_control::exec_if`. This is a
                    // SEPARATE `Node::If` execution path — function-body / BDD
                    // block closures run through `exec_block_closure_mut`, not
                    // `exec_if` — so branch decisions inside a function body
                    // previously recorded NOTHING. See
                    // doc/08_tracking/bug/coverage_tooling_does_not_instrument_spl_2026-08-07.md.
                    record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, decision_result);
                    decision_result
                } {
                    last_value = exec_block_closure_mut(
                        &if_stmt.then_block.statements,
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    handled = true;
                }
                if !handled {
                    for (elif_idx, (pattern, cond, block)) in if_stmt.elif_branches.iter().enumerate() {
                        if let Some(pattern) = pattern {
                            let value = evaluate_expr(cond, &mut local_env, functions, classes, enums, impl_methods)?;
                            match optional_let_binding_condition(pattern, &value, cond)? {
                                LetBind::Bind(name, inner) => {
                                    // An `if val NAME = …` binding is a LOCAL of this frame. Marking it
                                    // so is load-bearing, not cosmetic: `Env::insert` alone leaves
                                    // `is_local(NAME)` false, and the identifier read in
                                    // interpreter/expr/literals.rs prefers MODULE_GLOBALS over any
                                    // NON-local binding. A bound name that also exists as a module
                                    // global therefore read back as the GLOBAL — in the bootstrap
                                    // closure `if val get_value = …` returned `<fn:get_value>`.
                                    let saved = crate::interpreter::bind_block_scope_shadows(std::collections::HashMap::from([(name, inner)]), &mut local_env);
                                    record_decision_site(
                                        if_stmt.span.line,
                                        if_stmt.span.column,
                                        sub_elif(elif_idx),
                                        true,
                                    );
                                    let branch = exec_block_closure_mut(
                                        &block.statements,
                                        &mut local_env,
                                        functions,
                                        classes,
                                        enums,
                                        impl_methods,
                                    );
                                    crate::interpreter::restore_block_scope_shadows(saved, &mut local_env);
                                    last_value = branch?;
                                    handled = true;
                                    break;
                                }
                                LetBind::Skip => {}
                                LetBind::NotApplicable => {
                                    let mut bindings = std::collections::HashMap::new();
                                    if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                                        let saved = crate::interpreter::bind_block_scope_shadows(bindings, &mut local_env);
                                        record_decision_site(
                                            if_stmt.span.line,
                                            if_stmt.span.column,
                                            sub_elif(elif_idx),
                                            true,
                                        );
                                        let branch = exec_block_closure_mut(
                                            &block.statements,
                                            &mut local_env,
                                            functions,
                                            classes,
                                            enums,
                                            impl_methods,
                                        );
                                        crate::interpreter::restore_block_scope_shadows(saved, &mut local_env);
                                        last_value = branch?;
                                        handled = true;
                                        break;
                                    }
                                }
                            }
                            record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(elif_idx), false);
                        } else if {
                            let elif_val = eval_decision_cond(
                                cond,
                                if_stmt.span.line,
                                if_stmt.span.column,
                                sub_elif(elif_idx),
                                &mut local_env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?;
                            let elif_decision = is_condition_present(cond, &elif_val);
                            // COVERAGE: mirror `interpreter_control::exec_if`'s elif
                            // site (parent `if` span + `sub_elif(elif_idx)`).
                            record_decision_site(
                                if_stmt.span.line,
                                if_stmt.span.column,
                                sub_elif(elif_idx),
                                elif_decision,
                            );
                            elif_decision
                        } {
                            last_value = exec_block_closure_mut(
                                &block.statements,
                                &mut local_env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?;
                            handled = true;
                            break;
                        }
                    }
                }
                if !handled {
                    if let Some(ref else_block) = if_stmt.else_block {
                        last_value = exec_block_closure_mut(
                            &else_block.statements,
                            &mut local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                    } else {
                        last_value = Value::Nil;
                    }
                }
            }
            Node::For(for_stmt) => {
                let iterable = evaluate_expr(
                    &for_stmt.iterable,
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                let iter_values = get_iterator_values(&iterable)?;
                // Loop variable is SCOPED TO THE LOOP — see the sibling site
                // below and `exec_for` in interpreter_control.rs. This is the
                // closure/block executor, which is the path an `it` block body
                // takes; fixing only `exec_for` left the leak alive here, which
                // is why control_flow_spec's "creates new scope for loop
                // variable" stayed red while a top-level repro passed.
                // doc/08_tracking/bug/for_loop_variable_leaks_into_enclosing_scope_2026-08-04.md
                let for_saved_scope = save_pattern_scope(&for_stmt.pattern, &mut local_env);
                'for_loop_own: for val in iter_values.into_iter() {
                    // A comma loop pattern is ALWAYS a tuple destructure,
                    // whatever the iterable is; there is no enumerate
                    // shorthand. See `bind_for_pattern_value` and
                    // doc/08_tracking/bug/
                    // seed_for_loop_enumerate_shorthand_diverges_from_pure_simple_2026-09-12.md.
                    bind_for_pattern_value(&for_stmt.pattern, val, &mut local_env);
                    match exec_block_closure_mut(
                        &for_stmt.body.statements,
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        Ok(val) => last_value = val,
                        Err(CompileError::LoopBreak(val)) => {
                            last_value = val.unwrap_or(Value::Nil);
                            break 'for_loop_own;
                        }
                        Err(CompileError::LoopContinue) => continue 'for_loop_own,
                        Err(e) => {
                            // Restore before propagating too, so a caught error
                            // does not leave the loop variable bound. Cloned
                            // because this branch sits inside the loop and the
                            // normal exit below still needs the snapshot.
                            restore_pattern_scope(for_saved_scope.clone(), &mut local_env);
                            return Err(e);
                        }
                    }
                }
                restore_pattern_scope(for_saved_scope, &mut local_env);
            }
            Node::Match(match_stmt) => {
                // Read the subject through its place and remember it, so
                // arm payload-binding container mutations can merge back
                // into the caller's storage (two-hop place chain).
                let (subject, subject_place) =
                    crate::interpreter::interpreter_patterns::evaluate_match_subject(
                        &match_stmt.subject,
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                let mut matched = false;
                for arm in &match_stmt.arms {
                    let mut bindings = std::collections::HashMap::new();
                    if crate::interpreter::interpreter_patterns::match_arm_matches(&arm.pattern, &subject, &mut bindings, enums, classes)? {
                        if let Some(guard) = &arm.guard {
                            let mut guard_env = local_env.clone();
                            for (name, value) in &bindings {
                                guard_env.enter_block_local(name.clone());
                                guard_env.insert(name.clone(), value.clone());
                            }
                            let guard_val = eval_decision_cond(
                                guard,
                                arm.span.line,
                                arm.span.column,
                                SUB_GUARD,
                                &mut guard_env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?;
                            let guard_result = is_condition_present(guard, &guard_val);
                            record_decision_site(arm.span.line, arm.span.column, SUB_GUARD, guard_result);
                            if !guard_result {
                                continue;
                            }
                        }
                        // Scope arm bindings to the arm body; restore what
                        // they shadowed afterwards (match-arm binding leak fix).
                        let mut shadowed: Vec<(String, Option<Value>)> = Vec::with_capacity(bindings.len());
                        for (name, value) in bindings {
                            let prev = local_env.insert(name.clone(), value);
                            // Block-local, as in `exec_match_core`: otherwise the
                            // read prefers a same-named module global (e.g. the
                            // `sdn.value` namespace for `case Failure(value):`).
                            local_env.enter_block_local(name.clone());
                            shadowed.push((name, prev));
                        }
                        let arm_result = exec_block_closure_mut(
                            &arm.body.statements,
                            &mut local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        );
                        // Carry payload-binding container mutations back into
                        // the subject BEFORE the shadowed bindings are
                        // restored away.
                        crate::interpreter::interpreter_patterns::merge_arm_bindings_into_subject(
                            subject_place.as_ref(),
                            &subject,
                            &arm.pattern,
                            &mut local_env,
                            classes,
                        );
                        for (name, prev) in shadowed.into_iter().rev() {
                            local_env.exit_block_local(&name);
                            match prev {
                                Some(v) => {
                                    local_env.insert(name, v);
                                }
                                None => {
                                    local_env.remove(&name);
                                }
                            }
                        }
                        last_value = arm_result?;
                        matched = true;
                        break;
                    }
                }
                if !matched {
                    return Err(crate::interpreter::interpreter_control::match_no_arm_error(
                        "statement",
                        &subject,
                        &match_stmt.arms,
                    ));
                }
            }
            Node::Function(f) => {
                // Handle function definitions inside block closures (like in `it` blocks)
                // Register in both local_env and functions map for recursive calls to work

                // Add to functions map so recursive calls can find it
                let arc_f = Arc::new(f.clone());
                functions.insert(f.name.clone(), Arc::clone(&arc_f));

                // Also add to local_env as a Function value with captured environment
                let plain = Value::Function {
                    name: f.name.clone(),
                    def: arc_f,
                    // Capture current scope, stamped with its lexical origin.
                    captured_env: Arc::new(crate::interpreter::interpreter_module::capture_env_with_origin(
                        local_env,
                    )),
                };
                local_env.insert(f.name.clone(), plain.clone());
                // A user-defined (non-directive) decorator rebinds the name to
                // `dec(original)`.
                if let Some(decorated) = crate::decorator_apply::apply_runtime_decorators(
                    f,
                    plain,
                    false,
                    local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    // Keep the plain definition in `functions` so the original
                    // body can still recurse; the sentinel makes `evaluate_call`
                    // prefer the wrapper for calls from outside it.
                    crate::decorator_apply::mark_decorated_fn_bound();
                    local_env.insert(crate::decorator_apply::decorated_fn_key(&f.name), Value::Bool(true));
                    local_env.insert(f.name.clone(), decorated);
                }
                last_value = Value::Nil;
            }
            Node::Class(class_def) => {
                // Handle class definitions inside block closures (like in `it` blocks)
                // Inject mixin fields/methods before registration
                let final_class = inject_mixins(class_def);
                classes.insert(final_class.name.clone(), Arc::new(final_class.clone()));
                local_env.insert(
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
                        functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        local_env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }
                last_value = Value::Nil;
            }
            Node::Extern(ext) => {
                // Handle extern function declarations inside block closures (like in `it` blocks)
                // Register the extern function so it can be called within this block
                EXTERN_FUNCTIONS.with(|cell| cell.borrow_mut().insert(ext.name.clone()));
                last_value = Value::Nil;
            }
            Node::With(with_stmt) => {
                // Handle context manager (with statement) inside block closures
                // Delegates to the main interpreter's exec_with function
                use crate::interpreter::Control;
                match exec_with(with_stmt, &mut local_env, functions, classes, enums, impl_methods)? {
                    Control::Return(val) => {
                        // Restore CONST_NAMES and IMMUTABLE_VARS before returning
                        CONST_NAMES.with(|cell| *cell.borrow_mut() = saved_const_names);
                        IMMUTABLE_VARS.with(|cell| *cell.borrow_mut() = saved_immutable_vars);
                        return Ok(val);
                    }
                    _ => last_value = Value::Nil,
                }
            }
            Node::Macro(m) => {
                // Handle macro definitions inside block closures (e.g., in `it` blocks)
                // Register the macro in USER_MACROS so it can be invoked within this block
                USER_MACROS.with(|cell| cell.borrow_mut().insert(m.name.clone(), m.clone()));
                // Track macro definition order for validation
                MACRO_DEFINITION_ORDER.with(|cell| cell.borrow_mut().push(m.name.clone()));
                last_value = Value::Nil;
            }
            Node::Enum(e) => {
                // Handle enum definitions inside block closures (e.g., in `it` blocks)
                // Register the enum type in the local environment so EnumName.VariantName works
                local_env.insert(
                    e.name.clone(),
                    Value::EnumType {
                        enum_name: e.name.clone(),
                    },
                );
                // Also register in BLOCK_SCOPED_ENUMS / GLOBAL_ENUMS (restored on block exit)
                crate::interpreter::insert_block_scoped_enum(e.name.clone(), Arc::new(e.clone()));
                crate::interpreter::insert_block_global_enum(e.name.clone(), Arc::new(e.clone()));
                // Statics as lexical locals of this block (never the module-wide table).
                crate::interpreter::bind_block_enum_statics(e, local_env);
                last_value = Value::Nil;
            }
            Node::Struct(s) => {
                // Handle struct definitions inside block closures (e.g., in `it` blocks)
                local_env.insert(
                    s.name.clone(),
                    Value::Constructor {
                        class_name: s.name.clone(),
                    },
                );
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
                        functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        local_env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }
                last_value = Value::Nil;
            }
            Node::Class(c) => {
                let final_class = inject_mixins(c);
                classes.insert(final_class.name.clone(), Arc::new(final_class.clone()));
                local_env.insert(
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
                        functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        local_env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }
                last_value = Value::Nil;
            }
            Node::Trait(trait_def) => {
                // Handle trait definitions inside block closures (e.g., in `it` blocks)
                // Register the trait definition in TRAITS thread-local
                TRAITS.with(|cell| {
                    cell.borrow_mut().insert(trait_def.name.clone(), trait_def.clone());
                });
                last_value = Value::Nil;
            }
            Node::Mixin(mixin_def) => {
                MIXINS.with(|cell| {
                    cell.borrow_mut().insert(mixin_def.name.clone(), mixin_def.clone());
                });
                last_value = Value::Nil;
            }
            Node::Impl(impl_block) => {
                // Handle impl blocks inside block closures (e.g., in `it` blocks)
                // Register the impl methods so they can be found during method dispatch
                let type_name = get_type_name(&impl_block.target_type);

                // If this is a trait implementation, merge with default trait methods
                if let Some(ref trait_name) = impl_block.trait_name {
                    // Look up the trait definition
                    let trait_def_opt = TRAITS.with(|cell| cell.borrow().get(trait_name).cloned());

                    if let Some(trait_def) = trait_def_opt {
                        // Build combined methods: impl methods + default trait methods
                        let mut combined_methods_bare = impl_block.methods.clone();
                        let impl_method_names: std::collections::HashSet<_> =
                            impl_block.methods.iter().map(|m| m.name.clone()).collect();

                        for trait_method in &trait_def.methods {
                            // Add default implementations that weren't overridden
                            if !trait_method.is_abstract && !impl_method_names.contains(&trait_method.name) {
                                combined_methods_bare.push(trait_method.clone());
                            }
                        }

                        let combined_methods_arc: Vec<Arc<FunctionDef>> =
                            combined_methods_bare.iter().map(|m| Arc::new(m.clone())).collect();

                        // Register in TRAIT_IMPLS with combined methods
                        TRAIT_IMPLS.with(|cell| {
                            cell.borrow_mut()
                                .insert((trait_name.clone(), type_name.clone()), combined_methods_arc);
                        });

                        // Merge impl methods into ClassDef (mirrors interpreter_eval.rs:358-359)
                        if let Some(class_def) = classes.get_mut(&type_name) {
                            Arc::make_mut(class_def).methods.extend(combined_methods_bare);
                        }
                    } else {
                        // Trait not found - just register the impl methods
                        TRAIT_IMPLS.with(|cell| {
                            cell.borrow_mut().insert(
                                (trait_name.clone(), type_name.clone()),
                                impl_block.methods.iter().map(|m| Arc::new(m.clone())).collect(),
                            );
                        });

                        // Merge impl methods into ClassDef
                        if let Some(class_def) = classes.get_mut(&type_name) {
                            Arc::make_mut(class_def).methods.extend(impl_block.methods.clone());
                        }
                    }
                } else {
                    // Non-trait impl block - merge methods into ClassDef
                    if let Some(class_def) = classes.get_mut(&type_name) {
                        Arc::make_mut(class_def).methods.extend(impl_block.methods.clone());
                    }
                }

                // Register static methods from impl as mangled free functions (TypeName__method)
                for method in &impl_block.methods {
                    let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                    if is_static {
                        let mangled = format!("{}__{}", type_name, method.name);
                        let arc_method = Arc::new(method.clone());
                        functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        local_env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }

                last_value = Value::Nil;
            }
            // A `use` written inside a function body or block. Without this arm
            // the statement parses fine, matches nothing here, and is silently
            // dropped: the imported symbol never enters scope, and the call site
            // later fails with a "function not found" that names the CALLEE
            // rather than the import, which reads as a missing or unexported
            // function. Module-scope `use` was always handled (interpreter_eval);
            // only the block-scoped position was missing, which left real stdlib
            // code (e.g. std.crypto.sha1) unable to resolve its own imports.
            // See doc/08_tracking/bug/block_scoped_use_no_op_symbol_resolution_2026-08-18.md
            Node::UseStmt(use_stmt) => {
                let current_file = crate::interpreter::get_current_file();
                // `enums` is borrowed immutably in this signature, so the
                // loader gets a local clone to register the imported closure's
                // enums into -- and that clone used to be dropped on the floor.
                // The old comment here claimed those enums "reach the
                // interpreter through GLOBAL_ENUMS"; nothing on this path put
                // them there, so a block-scoped import of a module whose
                // closure defines an enum loaded the FUNCTIONS and lost the
                // ENUMS, and the first use failed at run time with
                // "enum `X` not found in this scope". Publish them below.
                // See doc/08_tracking/bug/function_local_use_loses_enum_scope_2026-09-12.md
                let mut merged_enums = enums.clone();
                let loaded = crate::interpreter::interpreter_module::load_and_merge_module(
                    use_stmt,
                    current_file.as_deref(),
                    functions,
                    classes,
                    &mut merged_enums,
                )?;
                // Publish enums the import brought in to the cross-module
                // registry every enum lookup already falls back to
                // (interpreter/expr/calls.rs, interpreter_call/mod.rs,
                // interpreter_method/mod.rs). Only names the local map does not
                // already carry are published, so a local definition is never
                // clobbered by an import.
                GLOBAL_ENUMS.with(|cell| {
                    let mut registry = cell.borrow_mut();
                    for (enum_name, enum_def) in merged_enums.iter() {
                        if !enums.contains_key(enum_name) {
                            registry.insert(enum_name.clone(), Arc::clone(enum_def));
                        }
                    }
                });
                if let Value::Dict(exports) = &loaded {
                    // Mirrors the module-scope unpack rules in interpreter_eval:
                    // Group imports bind only the named items, Glob binds all,
                    // Single/Aliased bind the module dict only and unpack nothing.
                    let mut bind_one = |name: &str, value: &Value| {
                        if let Value::Function { def, .. } = value {
                            functions.insert(name.to_string(), Arc::clone(def));
                        }
                        local_env.insert(name.to_string(), value.clone());
                        MODULE_GLOBALS.with(|cell| {
                            cell.borrow_mut().insert(name.to_string(), value.clone());
                        });
                    };
                    match &use_stmt.target {
                        ImportTarget::Group(items) => {
                            for item_target in items {
                                match item_target {
                                    ImportTarget::Single(name) => {
                                        if let Some(v) = crate::interpreter::module_dict_get(exports, name) {
                                            bind_one(name, &v);
                                        }
                                    }
                                    ImportTarget::Aliased { name, alias } => {
                                        if let Some(v) = crate::interpreter::module_dict_get(exports, name) {
                                            bind_one(alias, &v);
                                        }
                                    }
                                    // Nested groups are not supported at module
                                    // scope either; stay consistent.
                                    _ => {}
                                }
                            }
                        }
                        ImportTarget::Glob => {
                            crate::interpreter::module_dict_for_each_visible(exports, |name, value| {
                                // Never glob-import `main`: it would be picked up
                                // by the entry-point fallback and run instead of
                                // the script's own main. Same guard as module
                                // scope. A NAMED import of `main` is an explicit
                                // opt-in and is not filtered.
                                if matches!(value, Value::Function { .. }) && name == "main" {
                                    return;
                                }
                                bind_one(name, value);
                            });
                        }
                        ImportTarget::Single(_) | ImportTarget::Aliased { .. } => {}
                    }
                }
                last_value = Value::Nil;
            }
            Node::Const(const_stmt) => {
                // Evaluate const value
                let value = evaluate_expr(
                    &const_stmt.value,
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                // Insert into local environment
                local_env.insert(const_stmt.name.clone(), value);
                // Register as const name
                crate::interpreter::const_trace("blockexec:const-insert", &const_stmt.name);
                CONST_NAMES.with(|cell| cell.borrow_mut().insert(const_stmt.name.clone()));
                last_value = Value::Nil;
            }
            Node::Static(static_stmt) => {
                // Evaluate static value
                let value = evaluate_expr(
                    &static_stmt.value,
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                // Insert into local environment
                local_env.insert(static_stmt.name.clone(), value);
                // Register as const if immutable
                if !static_stmt.mutability.is_mutable() {
                    crate::interpreter::const_trace("blockexec:static-insert", &static_stmt.name);
                    CONST_NAMES.with(|cell| cell.borrow_mut().insert(static_stmt.name.clone()));
                }
                last_value = Value::Nil;
            }
            Node::While(while_stmt) => {
                match exec_block_while(while_stmt, &mut local_env, functions, classes, enums, impl_methods) {
                    Ok(Some(value)) => last_value = value,
                    Ok(None) => {}
                    Err(error) => {
                        CONST_NAMES.with(|cell| *cell.borrow_mut() = saved_const_names.clone());
                        IMMUTABLE_VARS.with(|cell| *cell.borrow_mut() = saved_immutable_vars.clone());
                        return Err(error);
                    }
                }
            }
            Node::Loop(loop_stmt) => loop {
                if crate::interpreter::is_timeout_exceeded() {
                    CONST_NAMES.with(|cell| *cell.borrow_mut() = saved_const_names.clone());
                    IMMUTABLE_VARS.with(|cell| *cell.borrow_mut() = saved_immutable_vars.clone());
                    return Err(CompileError::TimeoutExceeded {
                        timeout_secs: crate::interpreter::timeout_limit_secs(),
                    });
                }
                match exec_block_closure_mut(
                    &loop_stmt.body.statements,
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                ) {
                    // Retain this result across continue/error paths and release the
                    // previous result at the existing overwrite boundary.
                    Ok(val) => drop(std::mem::replace(&mut last_value, val)),
                    Err(CompileError::LoopBreak(val)) => {
                        last_value = val.unwrap_or(Value::Nil);
                        break;
                    }
                    Err(CompileError::LoopContinue) => continue,
                    Err(e) => return Err(e),
                }
            },
            Node::Break(b) => {
                let value = if let Some(expr) = &b.value {
                    Some(evaluate_expr(
                        expr,
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?)
                } else {
                    None
                };
                CONST_NAMES.with(|cell| *cell.borrow_mut() = saved_const_names);
                IMMUTABLE_VARS.with(|cell| *cell.borrow_mut() = saved_immutable_vars);
                return Err(CompileError::LoopBreak(value));
            }
            Node::Continue(_) => {
                CONST_NAMES.with(|cell| *cell.borrow_mut() = saved_const_names);
                IMMUTABLE_VARS.with(|cell| *cell.borrow_mut() = saved_immutable_vars);
                return Err(CompileError::LoopContinue);
            }
            Node::Return(ret) => {
                // `return` inside a lambda/block-closure body must exit THIS body,
                // yielding the value to the body's own call boundary — not become
                // just the "value" of whatever if/match/loop statement it's nested
                // in (bug #188b). Mirror `Node::Break`/`Node::Continue` above: raise
                // a sentinel that propagates via `?` through nested
                // `exec_block_closure_mut` calls and is caught at the lambda/
                // block-closure/BDD call boundary (see `CompileError::BlockReturn`).
                let value = if let Some(expr) = &ret.value {
                    let _expected_guard =
                        crate::interpreter::push_expected_target_type(crate::interpreter::current_fn_return_type());
                    evaluate_expr(expr, &mut local_env, functions, classes, enums, impl_methods)?
                } else {
                    Value::Nil
                };
                CONST_NAMES.with(|cell| *cell.borrow_mut() = saved_const_names);
                IMMUTABLE_VARS.with(|cell| *cell.borrow_mut() = saved_immutable_vars);
                return Err(CompileError::BlockReturn(value));
            }
            Node::Assert(assert_stmt) => {
                // A bare `assert <cond>` statement inside ANY block-closure body
                // (lambda, `fn` body, `it`/`describe` example) used to fall through
                // to the `_ =>` catch-all below and do nothing at all — silently
                // inert.  `assert 1 == 2` inside an `it` block reported PASS, so
                // every spec written with bare `assert` was vacuous and every
                // in-language contract check in a function body was disabled.
                // Only the top-level statement path (`interpreter_eval.rs`) ever
                // honoured it.
                //
                // Raise a hard error rather than merely flagging BDD state: the
                // BDD `it` handler already turns an `Err` from the example body
                // into a reported failure (see `interpreter_call/bdd.rs`), and a
                // non-BDD caller (plain `fn` body) must also fail loudly instead
                // of continuing past a violated contract.
                let condition_value = evaluate_expr(
                    &assert_stmt.condition,
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                if !is_condition_present(&assert_stmt.condition, &condition_value) {
                    CONST_NAMES.with(|cell| *cell.borrow_mut() = saved_const_names);
                    IMMUTABLE_VARS.with(|cell| *cell.borrow_mut() = saved_immutable_vars);
                    return Err(assert_stmt_failure(assert_stmt, &condition_value));
                }
                last_value = Value::Nil;
            }
            // A `unit` / `unit family` declared inside a block-closure body
            // (a lambda, an `fn` body, or a `describe`/`it` example) used to
            // fall through to the `_ =>` catch-all below and register nothing,
            // so its suffixes were invisible and unit literals silently fell
            // back to the preloaded on-disk unit tree — which is why
            // `5_km` after `unit length(base: f64): m = 1.0` never got the
            // kilo multiplier. Only the top-level statement path
            // (`interpreter_eval.rs`) ever registered them.
            Node::Unit(u) => {
                register_standalone_unit_locals(u);
                local_env.insert(u.name.clone(), Value::Nil);
                last_value = Value::Nil;
            }
            Node::UnitFamily(uf) => {
                register_unit_family_locals(uf);
                local_env.insert(uf.name.clone(), Value::Nil);
                last_value = Value::Nil;
            }
            // `on pc{...} use advice <kind>` inside a block (an `it`/`describe`
            // body, a function body). Registers the advice with the runtime
            // registry; without this the declaration was swallowed by the
            // catch-all below and no advice ever ran.
            Node::AopAdvice(advice) => {
                super::core::aop_runtime::register_advice(advice, functions)?;
                last_value = Value::Nil;
            }
            _ => {
                last_value = Value::Nil;
            }
        }
    }

    // Restore CONST_NAMES and IMMUTABLE_VARS before returning
    CONST_NAMES.with(|cell| *cell.borrow_mut() = saved_const_names);
    IMMUTABLE_VARS.with(|cell| *cell.borrow_mut() = saved_immutable_vars);
    Ok(last_value)
}

/// Execute statements in an already-existing mutable environment.
/// Used for if-let blocks and for loop bodies where assignments should propagate to the outer scope.
fn exec_block_closure_mut(
    nodes: &[Node],
    local_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let _enum_scope = crate::interpreter::enter_block_enum_scope();
    let had_block_enums = local_env.is_local(crate::interpreter::BLOCK_ENUMS);
    let saved_block_enums = if had_block_enums {
        local_env.get(crate::interpreter::BLOCK_ENUMS).cloned()
    } else {
        None
    };
    let shadows = crate::interpreter::capture_node_scope_shadows(nodes, local_env);
    let result = exec_block_closure_mut_inner(nodes, local_env, functions, classes, enums, impl_methods);
    crate::interpreter::restore_block_scope_shadows(shadows, local_env);
    crate::interpreter::restore_block_enums_entry(had_block_enums, saved_block_enums, local_env);
    result
}

fn exec_block_closure_mut_inner(
    nodes: &[Node],
    local_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    // Advice declared by an `on pc{...}` statement in this block is scoped to
    // the block, like the const/immutable name sets this executor restores.
    let _aop_scope = super::core::aop_runtime::AdviceScope::enter();
    let _closure_fn_return_guard = crate::interpreter::push_current_fn_return_type(None);
    let _closure_expected_guard = crate::interpreter::push_expected_target_type(None);
    let mut last_value = Value::Nil;

    for (idx, node) in nodes.iter().enumerate() {
        let is_last = idx + 1 == nodes.len();
        crate::interpreter::set_current_node_span(node.span().map(Into::into));
        // COVERAGE: this executor interprets every statement kind itself and
        // never reaches exec_node, the only other place a line is recorded.
        crate::interpreter::coverage_helpers::record_node_coverage_lexical(node);
        match node {
            Node::Expression(expr) => {
                let _non_tail_expected_guard = if !is_last {
                    Some(crate::interpreter::push_expected_target_type(None))
                } else {
                    None
                };
                // Handle self-updating method calls (e.g., arr.append(3))
                let (result, update) =
                    handle_method_call_with_self_update(expr, local_env, functions, classes, enums, impl_methods)?;
                if let Some((name, new_self)) = update {
                    local_env.insert(name, new_self);
                }
                last_value = result;
            }
            Node::Let(let_stmt) => {
                if let Some(ref value_expr) = let_stmt.value {
                    // Handle method calls with self-update (e.g., m.call("method", []))
                    let _expected_target_guard =
                        crate::interpreter::push_expected_target_type(declared_let_type(let_stmt).cloned());
                    let (val, update) = handle_method_call_with_self_update(
                        value_expr,
                        local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    drop(_expected_target_guard);
                    if let Some((obj_name, new_self)) = update {
                        local_env.insert(obj_name, new_self);
                    }
                    // Use bind_pattern_value so typed (val x: T = ...), tuple, and
                    // array patterns bind here too — hand-rolling only the identifier
                    // forms silently dropped annotated bindings in nested closure blocks.
                    // Mark the names local first; see the `exec_block_closure_into` twin.
                    visit_pattern_binding_names(&let_stmt.pattern, &mut |name| local_env.mark_local(name.to_owned()));
                    let is_mutable = let_stmt.mutability.is_mutable();
                    if let Some(message) = crate::impl_duplicate_check::let_literal_mismatch(let_stmt) {
                        return Err(CompileError::semantic(message));
                    }
                    let val = crate::interpreter::coerce_let_value(val, declared_let_type(let_stmt), let_stmt.value.as_ref());
                    crate::interpreter::record_let_declared_width(let_stmt, local_env);
                    bind_pattern_value(&let_stmt.pattern, val, is_mutable, local_env);
                } else {
                    crate::interpreter::record_let_declared_width(let_stmt, local_env);
                }
                last_value = Value::Nil;
            }
            Node::Assignment(assign_stmt) => {
                lazy_assign_target(&assign_stmt.target, local_env, functions, classes)?;
                let global_target = match &assign_stmt.target {
                    simple_parser::ast::Expr::Identifier(name) => {
                        module_global_target(name, local_env).map(|target| (name.clone(), target))
                    }
                    _ => None,
                };
                if let Some((name, target)) = &global_target {
                    seed_module_global(target, name, local_env);
                }
                let control = if assign_stmt.op != simple_parser::ast::AssignOp::Assign {
                    exec_augmented_assignment(assign_stmt, local_env, functions, classes, enums, impl_methods)
                } else {
                    exec_assignment(assign_stmt, local_env, functions, classes, enums, impl_methods)
                }?;
                match control {
                    crate::interpreter::Control::Next => {
                        if let Some((name, target)) = global_target {
                            sync_module_global(target, &name, local_env);
                        }
                        last_value = Value::Nil;
                    }
                    crate::interpreter::Control::Return(value) => return Ok(value),
                    crate::interpreter::Control::Break(value, _) => {
                        return Err(CompileError::LoopBreak(value));
                    }
                    crate::interpreter::Control::Continue(_) => {
                        return Err(CompileError::LoopContinue);
                    }
                }
                continue;
            }
            Node::If(if_stmt) => {
                // `handled` gates the `elif_branches` walk: when neither the main
                // `if` nor its let-pattern fires, every `elif` must be tried before
                // the `else` block (previously they were silently skipped).
                let mut handled = false;
                if let Some(pattern) = &if_stmt.let_pattern {
                    // See the `optional_let_binding` fix in the sibling `exec_block_closure_into`
                    // above (bug #188a) — `pattern_matches` alone always matches a bare
                    // identifier pattern, even against nil/None, so it must be tried first.
                    let value = evaluate_expr(&if_stmt.condition, local_env, functions, classes, enums, impl_methods)?;
                    match optional_let_binding_condition(pattern, &value, &if_stmt.condition)? {
                        LetBind::Bind(name, inner) => {
                            // An `if val NAME = …` binding is a LOCAL of this frame. Marking it
                            // so is load-bearing, not cosmetic: `Env::insert` alone leaves
                            // `is_local(NAME)` false, and the identifier read in
                            // interpreter/expr/literals.rs prefers MODULE_GLOBALS over any
                            // NON-local binding. A bound name that also exists as a module
                            // global therefore read back as the GLOBAL — in the bootstrap
                            // closure `if val get_value = …` returned `<fn:get_value>`.
                            let saved = crate::interpreter::bind_block_scope_shadows(std::collections::HashMap::from([(name, inner)]), local_env);
                            record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                            let branch = exec_block_closure_mut(
                                &if_stmt.then_block.statements,
                                local_env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            );
                            crate::interpreter::restore_block_scope_shadows(saved, local_env);
                            last_value = branch?;
                            handled = true;
                        }
                        LetBind::Skip => {}
                        LetBind::NotApplicable => {
                            let mut bindings = std::collections::HashMap::new();
                            if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                                let saved = crate::interpreter::bind_block_scope_shadows(bindings, local_env);
                                record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                                let branch = exec_block_closure_mut(
                                    &if_stmt.then_block.statements,
                                    local_env,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                );
                                crate::interpreter::restore_block_scope_shadows(saved, local_env);
                                last_value = branch?;
                                handled = true;
                            }
                        }
                    }
                    if !handled {
                        record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, false);
                    }
                } else if {
                    let cond_val = eval_decision_cond(
                        &if_stmt.condition,
                        if_stmt.span.line,
                        if_stmt.span.column,
                        SUB_STMT,
                        local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    // `is_condition_present` (not plain `.truthy()`): see its
                    // doc comment in `interpreter_control.rs`.
                    let decision_result = is_condition_present(&if_stmt.condition, &cond_val);
                    // COVERAGE: mirror `interpreter_control::exec_if`. This is the
                    // `exec_block_closure_into` twin of the `exec_block_closure_mut`
                    // `Node::If` handling above — same previously-missing wiring.
                    record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, decision_result);
                    decision_result
                } {
                    last_value = exec_block_closure_mut(
                        &if_stmt.then_block.statements,
                        local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    handled = true;
                }
                if !handled {
                    for (elif_idx, (pattern, cond, block)) in if_stmt.elif_branches.iter().enumerate() {
                        if let Some(pattern) = pattern {
                            let value = evaluate_expr(cond, local_env, functions, classes, enums, impl_methods)?;
                            match optional_let_binding_condition(pattern, &value, cond)? {
                                LetBind::Bind(name, inner) => {
                                    // An `if val NAME = …` binding is a LOCAL of this frame. Marking it
                                    // so is load-bearing, not cosmetic: `Env::insert` alone leaves
                                    // `is_local(NAME)` false, and the identifier read in
                                    // interpreter/expr/literals.rs prefers MODULE_GLOBALS over any
                                    // NON-local binding. A bound name that also exists as a module
                                    // global therefore read back as the GLOBAL — in the bootstrap
                                    // closure `if val get_value = …` returned `<fn:get_value>`.
                                    let saved = crate::interpreter::bind_block_scope_shadows(std::collections::HashMap::from([(name, inner)]), local_env);
                                    record_decision_site(
                                        if_stmt.span.line,
                                        if_stmt.span.column,
                                        sub_elif(elif_idx),
                                        true,
                                    );
                                    let branch = exec_block_closure_mut(
                                        &block.statements,
                                        local_env,
                                        functions,
                                        classes,
                                        enums,
                                        impl_methods,
                                    );
                                    crate::interpreter::restore_block_scope_shadows(saved, local_env);
                                    last_value = branch?;
                                    handled = true;
                                    break;
                                }
                                LetBind::Skip => {}
                                LetBind::NotApplicable => {
                                    let mut bindings = std::collections::HashMap::new();
                                    if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                                        let saved = crate::interpreter::bind_block_scope_shadows(bindings, local_env);
                                        record_decision_site(
                                            if_stmt.span.line,
                                            if_stmt.span.column,
                                            sub_elif(elif_idx),
                                            true,
                                        );
                                        let branch = exec_block_closure_mut(
                                            &block.statements,
                                            local_env,
                                            functions,
                                            classes,
                                            enums,
                                            impl_methods,
                                        );
                                        crate::interpreter::restore_block_scope_shadows(saved, local_env);
                                        last_value = branch?;
                                        handled = true;
                                        break;
                                    }
                                }
                            }
                            record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(elif_idx), false);
                        } else if {
                            let elif_val = eval_decision_cond(
                                cond,
                                if_stmt.span.line,
                                if_stmt.span.column,
                                sub_elif(elif_idx),
                                local_env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?;
                            let elif_decision = is_condition_present(cond, &elif_val);
                            record_decision_site(
                                if_stmt.span.line,
                                if_stmt.span.column,
                                sub_elif(elif_idx),
                                elif_decision,
                            );
                            elif_decision
                        } {
                            last_value = exec_block_closure_mut(
                                &block.statements,
                                local_env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?;
                            handled = true;
                            break;
                        }
                    }
                }
                if !handled {
                    if let Some(ref else_block) = if_stmt.else_block {
                        last_value = exec_block_closure_mut(
                            &else_block.statements,
                            local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                    } else {
                        last_value = Value::Nil;
                    }
                }
            }
            Node::For(for_stmt) => {
                let iterable = evaluate_expr(&for_stmt.iterable, local_env, functions, classes, enums, impl_methods)?;
                let iter_values = get_iterator_values(&iterable)?;
                // Loop variable is SCOPED TO THE LOOP — sibling of the
                // `'for_loop_own` site above; both are closure/block executors.
                // doc/08_tracking/bug/for_loop_variable_leaks_into_enclosing_scope_2026-08-04.md
                let for_saved_scope = save_pattern_scope(&for_stmt.pattern, local_env);
                'for_loop: for val in iter_values.into_iter() {
                    // A comma loop pattern is ALWAYS a tuple destructure,
                    // whatever the iterable is; there is no enumerate
                    // shorthand. See `bind_for_pattern_value` and
                    // doc/08_tracking/bug/
                    // seed_for_loop_enumerate_shorthand_diverges_from_pure_simple_2026-09-12.md.
                    bind_for_pattern_value(&for_stmt.pattern, val, local_env);
                    match exec_block_closure_mut(
                        &for_stmt.body.statements,
                        local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        Ok(val) => last_value = val,
                        Err(CompileError::LoopBreak(val)) => {
                            last_value = val.unwrap_or(Value::Nil);
                            break 'for_loop;
                        }
                        Err(CompileError::LoopContinue) => continue 'for_loop,
                        Err(e) => {
                            restore_pattern_scope(for_saved_scope.clone(), local_env);
                            return Err(e);
                        }
                    }
                }
                restore_pattern_scope(for_saved_scope, local_env);
            }
            Node::Match(match_stmt) => {
                let (subject, subject_place) =
                    crate::interpreter::interpreter_patterns::evaluate_match_subject(
                        &match_stmt.subject,
                        &mut *local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                let mut matched = false;
                for arm in &match_stmt.arms {
                    let mut bindings = std::collections::HashMap::new();
                    if crate::interpreter::interpreter_patterns::match_arm_matches(&arm.pattern, &subject, &mut bindings, enums, classes)? {
                        if let Some(guard) = &arm.guard {
                            let mut guard_env = local_env.clone();
                            for (name, value) in &bindings {
                                guard_env.enter_block_local(name.clone());
                                guard_env.insert(name.clone(), value.clone());
                            }
                            let guard_val = eval_decision_cond(
                                guard,
                                arm.span.line,
                                arm.span.column,
                                SUB_GUARD,
                                &mut guard_env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?;
                            let guard_result = is_condition_present(guard, &guard_val);
                            record_decision_site(arm.span.line, arm.span.column, SUB_GUARD, guard_result);
                            if !guard_result {
                                continue;
                            }
                        }
                        // Scope arm bindings to the arm body; restore what
                        // they shadowed afterwards (match-arm binding leak fix).
                        let mut shadowed: Vec<(String, Option<Value>)> = Vec::with_capacity(bindings.len());
                        for (name, value) in bindings {
                            let prev = local_env.insert(name.clone(), value);
                            // Block-local, as in `exec_match_core`: otherwise the
                            // read prefers a same-named module global (e.g. the
                            // `sdn.value` namespace for `case Failure(value):`).
                            local_env.enter_block_local(name.clone());
                            shadowed.push((name, prev));
                        }
                        let arm_result = exec_block_closure_mut(
                            &arm.body.statements,
                            local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        );
                        // Carry payload-binding container mutations back into
                        // the subject BEFORE the shadowed bindings are
                        // restored away.
                        crate::interpreter::interpreter_patterns::merge_arm_bindings_into_subject(
                            subject_place.as_ref(),
                            &subject,
                            &arm.pattern,
                            local_env,
                            classes,
                        );
                        for (name, prev) in shadowed.into_iter().rev() {
                            local_env.exit_block_local(&name);
                            match prev {
                                Some(v) => {
                                    local_env.insert(name, v);
                                }
                                None => {
                                    local_env.remove(&name);
                                }
                            }
                        }
                        last_value = arm_result?;
                        matched = true;
                        break;
                    }
                }
                if !matched {
                    return Err(crate::interpreter::interpreter_control::match_no_arm_error(
                        "statement",
                        &subject,
                        &match_stmt.arms,
                    ));
                }
            }
            Node::With(with_stmt) => {
                // Handle context manager (with statement) inside block closures
                // Delegates to the main interpreter's exec_with function
                use crate::interpreter::Control;
                match exec_with(with_stmt, local_env, functions, classes, enums, impl_methods)? {
                    Control::Return(val) => return Ok(val),
                    _ => last_value = Value::Nil,
                }
            }
            Node::Macro(m) => {
                // Handle macro definitions inside block closures (e.g., in `it` blocks)
                // Register the macro in USER_MACROS so it can be invoked within this block
                USER_MACROS.with(|cell| cell.borrow_mut().insert(m.name.clone(), m.clone()));
                // Track macro definition order for validation
                MACRO_DEFINITION_ORDER.with(|cell| cell.borrow_mut().push(m.name.clone()));
                last_value = Value::Nil;
            }
            Node::Enum(e) => {
                // Handle enum definitions inside block closures (e.g., in `it` blocks)
                // Register the enum type in the local environment so EnumName.VariantName works
                local_env.insert(
                    e.name.clone(),
                    Value::EnumType {
                        enum_name: e.name.clone(),
                    },
                );
                // Also register in BLOCK_SCOPED_ENUMS / GLOBAL_ENUMS (restored on block exit)
                crate::interpreter::insert_block_scoped_enum(e.name.clone(), Arc::new(e.clone()));
                crate::interpreter::insert_block_global_enum(e.name.clone(), Arc::new(e.clone()));
                // Statics as lexical locals of this block (never the module-wide table).
                crate::interpreter::bind_block_enum_statics(e, local_env);
                last_value = Value::Nil;
            }
            Node::Struct(s) => {
                local_env.insert(
                    s.name.clone(),
                    Value::Constructor {
                        class_name: s.name.clone(),
                    },
                );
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
                        functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        local_env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }
                last_value = Value::Nil;
            }
            Node::Class(c) => {
                let final_class = inject_mixins(c);
                classes.insert(final_class.name.clone(), Arc::new(final_class.clone()));
                local_env.insert(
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
                        functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        local_env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }
                last_value = Value::Nil;
            }
            Node::Trait(trait_def) => {
                // Handle trait definitions inside block closures (e.g., in `it` blocks)
                // Register the trait definition in TRAITS thread-local
                TRAITS.with(|cell| {
                    cell.borrow_mut().insert(trait_def.name.clone(), trait_def.clone());
                });
                last_value = Value::Nil;
            }
            Node::Mixin(mixin_def) => {
                MIXINS.with(|cell| {
                    cell.borrow_mut().insert(mixin_def.name.clone(), mixin_def.clone());
                });
                last_value = Value::Nil;
            }
            Node::Impl(impl_block) => {
                // Handle impl blocks inside block closures (e.g., in `it` blocks)
                // Register the impl methods so they can be found during method dispatch
                let type_name = get_type_name(&impl_block.target_type);

                // If this is a trait implementation, merge with default trait methods
                if let Some(ref trait_name) = impl_block.trait_name {
                    // Look up the trait definition
                    let trait_def_opt = TRAITS.with(|cell| cell.borrow().get(trait_name).cloned());

                    if let Some(trait_def) = trait_def_opt {
                        // Build combined methods: impl methods + default trait methods
                        let mut combined_methods_bare = impl_block.methods.clone();
                        let impl_method_names: std::collections::HashSet<_> =
                            impl_block.methods.iter().map(|m| m.name.clone()).collect();

                        for trait_method in &trait_def.methods {
                            // Add default implementations that weren't overridden
                            if !trait_method.is_abstract && !impl_method_names.contains(&trait_method.name) {
                                combined_methods_bare.push(trait_method.clone());
                            }
                        }

                        let combined_methods_arc: Vec<Arc<FunctionDef>> =
                            combined_methods_bare.iter().map(|m| Arc::new(m.clone())).collect();

                        // Register in TRAIT_IMPLS with combined methods
                        TRAIT_IMPLS.with(|cell| {
                            cell.borrow_mut()
                                .insert((trait_name.clone(), type_name.clone()), combined_methods_arc);
                        });

                        // Merge impl methods into ClassDef (mirrors interpreter_eval.rs:358-359)
                        if let Some(class_def) = classes.get_mut(&type_name) {
                            Arc::make_mut(class_def).methods.extend(combined_methods_bare);
                        }
                    } else {
                        // Trait not found - just register the impl methods
                        TRAIT_IMPLS.with(|cell| {
                            cell.borrow_mut().insert(
                                (trait_name.clone(), type_name.clone()),
                                impl_block.methods.iter().map(|m| Arc::new(m.clone())).collect(),
                            );
                        });

                        // Merge impl methods into ClassDef
                        if let Some(class_def) = classes.get_mut(&type_name) {
                            Arc::make_mut(class_def).methods.extend(impl_block.methods.clone());
                        }
                    }
                } else {
                    // Non-trait impl block - merge methods into ClassDef
                    if let Some(class_def) = classes.get_mut(&type_name) {
                        Arc::make_mut(class_def).methods.extend(impl_block.methods.clone());
                    }
                }

                // Register static methods from impl as mangled free functions (TypeName__method)
                for method in &impl_block.methods {
                    let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                    if is_static {
                        let mangled = format!("{}__{}", type_name, method.name);
                        let arc_method = Arc::new(method.clone());
                        functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        local_env.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Arc::new(Env::new()),
                            },
                        );
                    }
                }

                last_value = Value::Nil;
            }
            Node::Const(const_stmt) => {
                // Evaluate const value
                let value = evaluate_expr(&const_stmt.value, local_env, functions, classes, enums, impl_methods)?;
                // Insert into environment
                local_env.insert(const_stmt.name.clone(), value);
                // Register as const name
                crate::interpreter::const_trace("blockexec:const-insert", &const_stmt.name);
                CONST_NAMES.with(|cell| cell.borrow_mut().insert(const_stmt.name.clone()));
                last_value = Value::Nil;
            }
            Node::Static(static_stmt) => {
                // Evaluate static value
                let value = evaluate_expr(&static_stmt.value, local_env, functions, classes, enums, impl_methods)?;
                // Insert into environment
                local_env.insert(static_stmt.name.clone(), value);
                // Register as const if immutable
                if !static_stmt.mutability.is_mutable() {
                    crate::interpreter::const_trace("blockexec:static-insert", &static_stmt.name);
                    CONST_NAMES.with(|cell| cell.borrow_mut().insert(static_stmt.name.clone()));
                }
                last_value = Value::Nil;
            }
            Node::Function(f) => {
                // Handle function definitions inside mutable block closures
                // Register in both local_env and functions map for recursive calls to work

                // Add to functions map so recursive calls can find it
                let arc_f = Arc::new(f.clone());
                functions.insert(f.name.clone(), Arc::clone(&arc_f));

                // Also add to local_env as a Function value with captured environment
                let plain = Value::Function {
                    name: f.name.clone(),
                    def: arc_f,
                    // Capture current scope, stamped with its lexical origin.
                    captured_env: Arc::new(crate::interpreter::interpreter_module::capture_env_with_origin(
                        local_env,
                    )),
                };
                local_env.insert(f.name.clone(), plain.clone());
                // A user-defined (non-directive) decorator rebinds the name to
                // `dec(original)`.
                if let Some(decorated) = crate::decorator_apply::apply_runtime_decorators(
                    f,
                    plain,
                    false,
                    local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    // Keep the plain definition in `functions` so the original
                    // body can still recurse; the sentinel makes `evaluate_call`
                    // prefer the wrapper for calls from outside it.
                    crate::decorator_apply::mark_decorated_fn_bound();
                    local_env.insert(crate::decorator_apply::decorated_fn_key(&f.name), Value::Bool(true));
                    local_env.insert(f.name.clone(), decorated);
                }
                last_value = Value::Nil;
            }
            Node::While(while_stmt) => {
                if let Some(value) = exec_block_while(while_stmt, local_env, functions, classes, enums, impl_methods)? {
                    last_value = value;
                }
            }
            Node::Loop(loop_stmt) => loop {
                if crate::interpreter::is_timeout_exceeded() {
                    return Err(CompileError::TimeoutExceeded {
                        timeout_secs: crate::interpreter::timeout_limit_secs(),
                    });
                }
                match exec_block_closure_mut(
                    &loop_stmt.body.statements,
                    local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                ) {
                    // Retain this result across continue/error paths and release the
                    // previous result at the existing overwrite boundary.
                    Ok(val) => drop(std::mem::replace(&mut last_value, val)),
                    Err(CompileError::LoopBreak(val)) => {
                        last_value = val.unwrap_or(Value::Nil);
                        break;
                    }
                    Err(CompileError::LoopContinue) => continue,
                    Err(e) => return Err(e),
                }
            },
            Node::Break(b) => {
                let value = if let Some(expr) = &b.value {
                    Some(evaluate_expr(expr, local_env, functions, classes, enums, impl_methods)?)
                } else {
                    None
                };
                return Err(CompileError::LoopBreak(value));
            }
            Node::Continue(_) => {
                return Err(CompileError::LoopContinue);
            }
            Node::Return(ret) => {
                // See the matching `Node::Return` arm in `exec_block_closure_into`
                // above (bug #188b) — propagate via the `BlockReturn` sentinel so a
                // `return` nested inside an if/match/loop body still exits the
                // whole enclosing lambda/block-closure body, not just this nested
                // call.
                let value = if let Some(expr) = &ret.value {
                    let _expected_guard =
                        crate::interpreter::push_expected_target_type(crate::interpreter::current_fn_return_type());
                    evaluate_expr(expr, local_env, functions, classes, enums, impl_methods)?
                } else {
                    Value::Nil
                };
                return Err(CompileError::BlockReturn(value));
            }
            Node::Assert(assert_stmt) => {
                // Same fix as the `Node::Assert` arm in `exec_block_closure_mut`
                // above: without this arm a bare `assert <cond>` nested inside an
                // if/match/loop body was silently inert.
                let condition_value = evaluate_expr(
                    &assert_stmt.condition,
                    local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                if !is_condition_present(&assert_stmt.condition, &condition_value) {
                    return Err(assert_stmt_failure(assert_stmt, &condition_value));
                }
                last_value = Value::Nil;
            }
            // A `unit` / `unit family` declared inside a block-closure body
            // (a lambda, an `fn` body, or a `describe`/`it` example) used to
            // fall through to the `_ =>` catch-all below and register nothing,
            // so its suffixes were invisible and unit literals silently fell
            // back to the preloaded on-disk unit tree — which is why
            // `5_km` after `unit length(base: f64): m = 1.0` never got the
            // kilo multiplier. Only the top-level statement path
            // (`interpreter_eval.rs`) ever registered them.
            Node::Unit(u) => {
                register_standalone_unit_locals(u);
                local_env.insert(u.name.clone(), Value::Nil);
                last_value = Value::Nil;
            }
            Node::UnitFamily(uf) => {
                register_unit_family_locals(uf);
                local_env.insert(uf.name.clone(), Value::Nil);
                last_value = Value::Nil;
            }
            // `on pc{...} use advice <kind>` inside a block (an `it`/`describe`
            // body, a function body). Registers the advice with the runtime
            // registry; without this the declaration was swallowed by the
            // catch-all below and no advice ever ran.
            Node::AopAdvice(advice) => {
                super::core::aop_runtime::register_advice(advice, functions)?;
                last_value = Value::Nil;
            }
            _ => {
                last_value = Value::Nil;
            }
        }
    }

    Ok(last_value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use simple_parser::Parser;

    fn object_identity(env: &Env) -> (*const HashMap<String, Value>, *const u8, usize, i64) {
        let Value::Array(slot) = env.get("slot").expect("slot") else {
            panic!("slot must be an array");
        };
        let Value::Object { fields, .. } = &slot[0] else {
            panic!("slot[0] must be an object");
        };
        let Value::Str(source) = fields.get("source").expect("source") else {
            panic!("source must be text");
        };
        let pos = fields.get("pos").expect("pos").as_int().expect("pos must be i64");
        (Arc::as_ptr(fields), source.as_ptr(), source.len(), pos)
    }

    #[test]
    fn closure_object_field_write_shares_source_buffer() {
        let mut parser =
            Parser::new("fn probe():\n    var loaded = slot[0]\n    loaded.pos = 1\n    slot[0] = loaded\n");
        let module = parser.parse().expect("parse probe");
        let body = module
            .items
            .iter()
            .find_map(|node| match node {
                Node::Function(function) if function.name == "probe" => Some(&function.body.statements),
                _ => None,
            })
            .expect("probe function");

        for source_len in [8, 1024 * 1024] {
            let mut fields = HashMap::new();
            fields.insert("source".to_string(), Value::text("x".repeat(source_len)));
            fields.insert("pos".to_string(), Value::Int(0));
            let object = Value::Object {
                class: "CoreLexerProbe".to_string(),
                fields: Arc::new(fields),
            };
            let mut env = Env::new();
            env.insert("slot".to_string(), Value::array(vec![object]));
            let before = object_identity(&env);

            exec_block_closure_into(
                body,
                &mut env,
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            )
            .expect("execute probe");

            let after = object_identity(&env);
            assert_eq!((after.2, after.3), (source_len, 1));
            assert_ne!(before.0, after.0, "field map must currently COW");
            assert_eq!(
                before.1, after.1,
                "source buffer must remain shared across field-map COW"
            );
        }
    }

    /// Parse `src` (must define `fn probe(): ...`) and return its body statements —
    /// used to drive `exec_block_closure`/`exec_block_closure_into` the same way a
    /// lambda/block-closure/BDD `it`-block body would be driven.
    fn parse_probe_body(src: &str) -> Vec<Node> {
        let mut parser = Parser::new(src);
        let module = parser.parse().expect("parse probe");
        module
            .items
            .iter()
            .find_map(|node| match node {
                Node::Function(function) if function.name == "probe" => Some(function.body.statements.clone()),
                _ => None,
            })
            .expect("probe function")
    }

    /// Bug #188a: `if val v = x:` inside a lambda/block-closure/BDD `it`-block
    /// body must skip the branch when `x` is absent (nil/None). This executor
    /// (`exec_block_closure_into`'s `Node::If` handling) had its own copy of the
    /// pre-fix `pattern_matches`-only logic — a bare identifier pattern always
    /// matches, even against nil — and never received the `optional_let_binding`
    /// fix landed for the statement-level `exec_if`.
    #[test]
    fn if_val_skips_when_absent_in_block_closure() {
        let body =
            parse_probe_body("fn probe():\n    if val v = x:\n        \"TAKEN\"\n    else:\n        \"SKIPPED\"\n");
        let mut env = Env::new();
        env.insert("x".to_string(), Value::Nil);
        let result = exec_block_closure(
            &body,
            &env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_block_closure");
        assert_eq!(result.to_display_string(), "SKIPPED");
    }

    /// Companion case: a present value must still take the branch, bound to the
    /// (unwrapped) value.
    #[test]
    fn if_val_binds_when_present_in_block_closure() {
        let body = parse_probe_body("fn probe():\n    if val v = x:\n        v\n    else:\n        99\n");
        let mut env = Env::new();
        env.insert("x".to_string(), Value::Int(42));
        let result = exec_block_closure(
            &body,
            &env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_block_closure");
        assert_eq!(result.as_int().expect("int"), 42);
    }

    /// Bug #188b: `return` inside a match arm nested in a lambda/block-closure
    /// body must exit THIS body with the returned value — not just become the
    /// match statement's "value" (discarded to Nil, since `Node::Return` wasn't
    /// even handled) while execution falls through to the next statement.
    #[test]
    fn return_inside_match_arm_exits_block_closure() {
        let body = parse_probe_body("fn probe():\n    match 1:\n        1: return 100\n    return 999\n");
        let env = Env::new();
        let result = exec_block_closure(
            &body,
            &env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_block_closure");
        assert_eq!(result.as_int().expect("int"), 100);
    }

    /// Companion case: a bare top-level `return` (no match/if nesting) inside a
    /// block-closure body must also exit with its value, not fall through to
    /// `Value::Nil` via the generic wildcard arm.
    #[test]
    fn return_at_top_level_exits_block_closure() {
        let body = parse_probe_body("fn probe():\n    return 100\n");
        let env = Env::new();
        let result = exec_block_closure(
            &body,
            &env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_block_closure");
        assert_eq!(result.as_int().expect("int"), 100);
    }

    fn run_probe(src: &str) -> Result<Value, CompileError> {
        let body = parse_probe_body(src);
        let env = Env::new();
        exec_block_closure(
            &body,
            &env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
    }

    /// Bare-assert vacuity: `assert <false cond>` inside a lambda/block-closure/
    /// BDD `it`-block body used to fall through the generic wildcard arm and do
    /// nothing at all, so `assert 1 == 2` inside an `it` block reported PASS.
    #[test]
    fn false_bare_assert_fails_block_closure() {
        let err = run_probe("fn probe():\n    assert 1 == 2\n").expect_err("false assert must fail");
        assert!(
            err.to_string().contains("assertion failed"),
            "unexpected error text: {err}"
        );
    }

    /// The message form must fail too, and must carry the custom message.
    #[test]
    fn false_bare_assert_with_message_fails_block_closure() {
        let err =
            run_probe("fn probe():\n    assert 1 == 2, \"one is not two\"\n").expect_err("false assert must fail");
        let text = err.to_string();
        assert!(text.contains("assertion failed"), "unexpected error text: {text}");
        assert!(text.contains("one is not two"), "custom message dropped: {text}");
    }

    /// A false assert nested inside an `if` body goes through
    /// `exec_block_closure_into`; that executor needs the same arm.
    #[test]
    fn false_bare_assert_nested_in_if_fails_block_closure() {
        let err =
            run_probe("fn probe():\n    if true:\n        assert false\n").expect_err("false nested assert must fail");
        assert!(
            err.to_string().contains("assertion failed"),
            "unexpected error text: {err}"
        );
    }

    /// A false assert must stop the block: statements after it must not run.
    #[test]
    fn false_bare_assert_aborts_remaining_statements() {
        let err = run_probe("fn probe():\n    assert false\n    return 7\n")
            .expect_err("false assert must fail before the return");
        assert!(
            err.to_string().contains("assertion failed"),
            "assert must abort before `return 7`: {err}"
        );
    }

    /// Control: a TRUE assert must not fail, and must not swallow the block value.
    #[test]
    fn true_bare_assert_passes_block_closure() {
        let result = run_probe("fn probe():\n    assert 1 == 1\n    42\n").expect("true assert must pass");
        assert_eq!(result.as_int().expect("int"), 42);
    }
}

/// The declared type of a `val`/`var`: its annotation, or the type in a typed
/// pattern (`val x: T = ...`).
fn declared_let_type(let_stmt: &simple_parser::ast::LetStmt) -> Option<&simple_parser::ast::Type> {
    match (&let_stmt.ty, &let_stmt.pattern) {
        (Some(ty), _) => Some(ty),
        (None, simple_parser::ast::Pattern::Typed { ty, .. }) => Some(ty),
        _ => None,
    }
}
