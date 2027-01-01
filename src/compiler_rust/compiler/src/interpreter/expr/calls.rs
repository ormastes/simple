use std::collections::HashMap;
use std::sync::Arc;

use simple_parser::ast::{Argument, Expr, MoveMode};

use super::evaluate_expr;
use crate::error::{codes, typo, CompileError, ErrorContext};
use crate::value::Value;

use super::super::{
    evaluate_call, evaluate_call_args, evaluate_method_call, exec_function_with_values, exec_method_function,
    exec_resolved_method_with_self_owned_values, find_and_exec_method_with_self, resolve_object_method, ClassDef, Enums,
    set_owned_global, Env, FunctionDef, ImplMethods, BLOCK_SCOPED_ENUMS, GLOBAL_ENUMS, GLOBAL_IMPL_METHODS,
    MODULE_GLOBALS,
};

/// `Name.Variant` for an enum `Name` reached through a flat `Name` that is a
/// class constructor whose class declares no member `variant`. Scopes, in
/// order: the enum the calling module sees, the module-local `enums`,
/// `BLOCK_SCOPED_ENUMS`, then the cross-module `GLOBAL_ENUMS` registry.
/// `None` when no such enum declares `variant`.
fn enum_variant_of_name(name: &str, variant: &str, enums: &Enums) -> Option<Value> {
    let enum_def = crate::interpreter::owner_module_enum(name)
        .or_else(|| enums.get(name).cloned())
        .or_else(|| BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().get(name).cloned()))
        .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(name).cloned()))?;
    enum_variant_value(&enum_def, name, variant)
}

/// The value `Name.variant` denotes for `enum_def`: the unit variant, or the
/// constructor of a payload variant. `None` when it declares no `variant`.
fn enum_variant_value(enum_def: &simple_parser::ast::EnumDef, name: &str, variant: &str) -> Option<Value> {
    let declared = enum_def.variants.iter().find(|v| v.name == variant)?;
    if declared.fields.as_ref().is_some_and(|f| !f.is_empty()) {
        Some(Value::EnumVariantConstructor {
            enum_name: name.to_owned(),
            variant_name: variant.to_owned(),
        })
    } else {
        Some(Value::Enum {
            enum_name: name.to_owned(),
            variant: variant.to_owned(),
            payload: None,
        })
    }
}

/// The variable at the root of a receiver chain: `g` for `g`, `g.a`, `g[i]`,
/// `g.a[i].b`. Method calls on any of those shapes read and write back `g`.
pub(crate) fn receiver_root_identifier(receiver: &Expr) -> Option<&str> {
    match receiver {
        Expr::Identifier(name) => Some(name.as_str()),
        Expr::FieldAccess { receiver, .. } | Expr::Index { receiver, .. } | Expr::TupleIndex { receiver, .. } => {
            receiver_root_identifier(receiver)
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn try_eval_array_repeat_default(
    receiver: &Expr,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if method != "default" || !args.is_empty() {
        return Ok(None);
    }
    let receiver_base = match receiver {
        Expr::GenericInst { expr, .. } => expr.as_ref(),
        other => other,
    };
    if let Expr::Identifier(name) = receiver_base {
        if env.get(name).is_none() {
            if let Some(val) = crate::interpreter::interpreter_method::special::primitive_default_value(name) {
                return Ok(Some(val));
            }
            if let Some(bound_ty) =
                crate::interpreter::GENERIC_TYPE_BINDINGS.with(|cell| cell.borrow().get(name).cloned())
            {
                if let simple_parser::ast::Type::Simple(prim) = &bound_ty {
                    if let Some(val) = crate::interpreter::interpreter_method::special::primitive_default_value(prim) {
                        return Ok(Some(val));
                    }
                } else if let simple_parser::ast::Type::Array { element, size: Some(count) } = &bound_ty {
                    if let simple_parser::ast::Type::Simple(elem_name) = element.as_ref() {
                        let count_val = evaluate_expr(count, env, functions, classes, enums, impl_methods)?;
                        let n = count_val.as_int().unwrap_or(0).max(0) as usize;
                        let elem_call = Expr::MethodCall {
                            receiver: Box::new(Expr::Identifier(elem_name.clone())),
                            method: "default".to_string(),
                            args: Vec::new(),
                            generic_args: Vec::new(),
                        };
                        let elem_default = evaluate_expr(&elem_call, env, functions, classes, enums, impl_methods)?;
                        return Ok(Some(Value::array(vec![elem_default; n])));
                    }
                }
            }
        }
        return Ok(None);
    }
    let Expr::ArrayRepeat { value, count } = receiver_base else {
        return Ok(None);
    };
    let is_type_or_param = match value.as_ref() {
        Expr::Identifier(name) if env.get(name).is_none() => {
            classes.contains_key(name)
                || crate::interpreter::GENERIC_TYPE_BINDINGS.with(|cell| cell.borrow().contains_key(name))
                || crate::interpreter::interpreter_method::special::primitive_default_value(name).is_some()
        }
        _ => false,
    };
    if !is_type_or_param {
        return Ok(None);
    }
    let count_val = evaluate_expr(count, env, functions, classes, enums, impl_methods)?;
    let n = count_val.as_int().unwrap_or(0).max(0) as usize;
    let elem_call = Expr::MethodCall {
        receiver: value.clone(),
        method: "default".to_string(),
        args: Vec::new(),
        generic_args: Vec::new(),
    };
    let elem_default = evaluate_expr(&elem_call, env, functions, classes, enums, impl_methods)?;
    Ok(Some(Value::array(vec![elem_default; n])))
}

/// Refresh a stale same-file module `var` binding before a method call uses it
/// as its receiver.
///
/// `interpreter/expr/literals.rs` already prefers `MODULE_GLOBALS` when an
/// identifier is READ through a non-local binding, because a spec `it` body
/// runs in a COPY of the caller env (`interpreter_call/bdd.rs`) and a helper's
/// write to the module var lands only in `MODULE_GLOBALS`
/// (doc/08_tracking/bug/spec_it_block_reads_stale_module_var_2026-08-04.md).
/// The method-call receiver paths read `env` directly instead, so after a
/// helper reassigned `g`, `g.f` saw the new value while `g.m()` ran on the old
/// object and then wrote that stale object back over the live one
/// (doc/08_tracking/bug/spec_it_method_receiver_stale_module_var_2026-10-30.md).
/// Only bindings without owner provenance are refreshed; globals with owner
/// provenance are left to the frame/block-boundary refresh. The refresh is an
/// `env.insert`, so it is recorded as a frame write of the live value.
pub(crate) fn refresh_stale_module_global_receiver(env: &mut Env, name: &str) {
    if env.is_local(name) || env.live_owned_global(name).is_some() {
        return;
    }
    if env.get(name).is_none() {
        return;
    }
    if let Some(live) = MODULE_GLOBALS.with(|cell| cell.borrow().get(name).cloned()) {
        env.insert(name.to_owned(), live);
    }
}

fn write_back_identifier_receiver(env: &mut Env, name: &str, value: Value) {
    let owned_binding = if env.is_local(name) {
        None
    } else {
        env.global_binding(name)
    };
    env.insert(name.to_owned(), value.clone());
    if let Some((owner, source_name)) = owned_binding {
        set_owned_global(&owner, &source_name, value.clone(), false);
    }
    // An imported global's bare name in the flat map may belong to another module.
    if !env.is_local(name) && env.foreign_global_binding(name).is_none() && MODULE_GLOBALS.with(|cell| cell.borrow().contains_key(name)) {
        MODULE_GLOBALS.with(|cell| {
            cell.borrow_mut().insert(name.to_owned(), value);
        });
    }
}

/// Call a method whose receiver is a *place* — a variable followed by an
/// arbitrary chain of field/index projections (`a.b.c`, `a.b[i].c`, `self.w.s`)
/// — and persist any `me`-method mutation back to the rooted storage.
///
/// The hand-written receiver branches above cover exactly the one- and two-level
/// shapes (`a.m()`, `a.b.m()`, `a[i].m()`). Anything deeper used to fall through
/// to `evaluate_method_call`, which evaluates the receiver to a **copy**: the
/// method ran, mutated the copy, and the write was silently dropped. That is the
/// same place the assignment path rejected loudly as "deeply nested field
/// access requires intermediate variables" — one spelling erred, the other lost
/// data.
///
/// Returns `Ok(None)` when the receiver is not a place (a temporary, a call
/// result), leaving the caller on its previous copy-based path — a temporary has
/// no storage to write back to, so copying it is correct.
#[allow(clippy::too_many_arguments)]
fn try_place_receiver_method_call(
    receiver: &Expr,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // In-place kernel first (2026-09-12): `self.inner.xs.push(x)`,
    // `rows[i].push(x)`, `self.d.insert(k, v)` and `arr[i].inc()` mutate the leaf
    // where it lives instead of evaluating the receiver to a COPY, running the
    // functional builtin (which clones the whole container) and rebuilding the
    // root through `updated_root` — O(container) per call. Same kernel the
    // statement-position path in `interpreter_helpers/patterns.rs` uses, so the
    // two spellings of the same call cannot diverge.
    if let Some(result) = super::super::interpreter_helpers::patterns::try_place_mutation_in_place(
        receiver,
        method,
        args,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )? {
        return Ok(Some(result));
    }
    let place = match super::super::place::resolve_place(receiver, env, functions, classes, enums, impl_methods)? {
        Some(place) => place,
        None => return Ok(None),
    };
    // A bare identifier is handled by its own branch (which also syncs
    // MODULE_GLOBALS); don't duplicate it here.
    if place.projections.is_empty() {
        return Ok(None);
    }
    // The path must actually resolve to storage right now, otherwise this is
    // not a write-back-able receiver and the old behavior is the right one.
    if !super::super::place::place_is_live(env, &place) {
        return Ok(None);
    }

    let boxed = Box::new(receiver.clone());
    let (result, updated_self) = super::super::evaluate_method_call_with_self_update(
        &boxed,
        method,
        args,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )?;
    if let Some(new_self) = updated_self {
        super::super::place::write_place(env, &place, new_self);
    }
    Ok(Some(result))
}

pub(super) fn eval_call_expr(
    expr: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    match expr {
        Expr::Call { callee, args } => Ok(Some(evaluate_call(
            callee,
            args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )?)),
        // CUDA kernel launch: kernel<<<grid, block>>>(args)
        // Interpreter meaning (plan E3, 2026-08-25): desugar to the host
        // executor `gpu_launch_emulated(grid, block, \ -> kernel(args))` from
        // std.gc_async_mut.gpu_ops, which runs the body once per work-item with
        // the gpu_*_id builtins set. Without that import the launch is a hard
        // error — it used to return Nil silently, which hid every missing
        // launch behind a green test.
        Expr::KernelLaunch {
            kernel,
            grid,
            block,
            stream,
            shared,
            args,
        } => Ok(Some(eval_kernel_launch(
            kernel,
            grid,
            block,
            stream.as_deref(),
            shared.as_deref(),
            args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )?)),
        Expr::MethodCall {
            receiver,
            method,
            args,
            generic_args,
        } => {
            if let Some(default_arr) =
                try_eval_array_repeat_default(receiver, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(Some(default_arr));
            }
            let _pending_generics =
                crate::interpreter::push_method_call_generics_with_method(receiver, method, generic_args);
            let _clear_expected_target = crate::interpreter::push_expected_target_type(None);
            // BDD negation link: `expect(x).not.to_contain(y)`. The receiver is
            // `FieldAccess { expect(x), "not" }`, which otherwise evaluates
            // `.not` as a field of the subject ("unknown property or method
            // 'not' on String") and never runs the matcher.
            if method.starts_with("to") {
                if let Some((expect_call, true)) = super::super::peel_bdd_matcher_receiver(receiver) {
                    return Ok(Some(super::super::evaluate_negated_bdd_matcher(
                        expect_call,
                        method,
                        args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?));
                }
            }
            // Check if receiver is an identifier - if so, we may need to update it
            // after calling a mutating (me) method
            if let Some(root_name) = receiver_root_identifier(receiver) {
                crate::interpreter::interpreter_module::force_all_lazy_imports_for_private_global(
                    root_name, env, functions, classes,
                )?;
                crate::interpreter::check_ambiguous_private_global(root_name, env)?;
                refresh_stale_module_global_receiver(env, root_name);
            }
            if let Some((call, temps)) =
                super::super::place::rewrite_unwrap_receiver(expr, env, functions, classes, enums, impl_methods)?
            {
                // A hop that stays a call (nil, a class with its own `unwrap`)
                // has no place behind it.
                let still_a_call = matches!(&call, Expr::MethodCall { receiver, .. }
                    if super::super::place::has_unwrap_hop(receiver));
                let result = if still_a_call {
                    let Expr::MethodCall { receiver, method, args, .. } = &call else { unreachable!() };
                    evaluate_method_call(receiver, method, args, env, functions, classes, enums, impl_methods).map(Some)
                } else {
                    eval_call_expr(&call, env, functions, classes, enums, impl_methods)
                };
                super::super::place::drop_unwrap_temps(env, &temps);
                return result;
            }
            // Note: globals publication for builtin higher-order methods
            // (`xs.map(f)`, `xs.filter(h.f)`, `xs.map(fs[0])`, etc.) happens
            // in `interpreter_helpers::args::eval_arg` only when the evaluated
            // argument is actually a callable Value, avoiding unnecessary
            // global-table writes for non-callable field/index arguments like
            // `xs.contains(row.key)`.
            if let Some(presence) = crate::interpreter::interpreter_method::try_declared_optional_presence(
                receiver,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(Some(presence));
            }
            if matches!(receiver.as_ref(), Expr::MethodCall { .. })
                && crate::interpreter::interpreter_helpers::patterns::ARRAY_MUTATING_METHODS
                    .contains(&method.as_str())
            {
                if let Some(place_base) =
                    crate::interpreter::interpreter_helpers::patterns::chained_array_mutator_place(receiver)
                {
                    let mut root = place_base;
                    while let Expr::FieldAccess { receiver: inner, .. } = root {
                        root = inner.as_ref();
                    }
                    if let Expr::Identifier(root_name) = root {
                        let root_val = env.get(root_name).cloned().or_else(|| {
                            crate::interpreter::MODULE_GLOBALS
                                .with(|cell| cell.borrow().get(root_name).cloned())
                        });
                        let is_target = if matches!(place_base, Expr::FieldAccess { .. }) {
                            matches!(root_val, Some(Value::Object { .. } | Value::ClassInstance(_)))
                        } else {
                            matches!(root_val, Some(Value::Array(_) | Value::ByteArray(_)))
                        };
                        if is_target {
                            let (result, updated_self) =
                                crate::interpreter::interpreter_helpers::patterns::handle_method_call_with_self_update(
                                    expr,
                                    env,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                )?;
                            if let Some((name, new_val)) = updated_self {
                                env.insert(name, new_val);
                            }
                            return Ok(Some(result));
                        }
                    }
                }
            }
            if let Expr::Identifier(var_name) = receiver.as_ref() {
                // MECALL-OWNED (2026-08-22): expression-context twin of the
                // statement fast path in interpreter_helpers::patterns. When the
                // variable holds an Object whose class has the method, evaluate
                // the args with the receiver still bound, then MOVE the receiver
                // into the callee so `self.dict[k] = v` mutates in place instead
                // of deep-copying the dict on every call (value semantics are
                // kept: a second owner still forces the copy-on-write clone).
                let owned_call = match env.get(var_name) {
                    Some(Value::Object { class, fields }) => resolve_object_method(classes, impl_methods, class, fields, method),
                    _ => None,
                };
                if let Some(resolved) = owned_call {
                    let arg_vals = evaluate_call_args(&resolved, args, env, functions, classes, enums, impl_methods)?;
                    if let Some(Value::Object { class, fields }) = env.remove(var_name) {
                        let (result, new_self) = exec_resolved_method_with_self_owned_values(
                            &resolved,
                            &arg_vals,
                            args,
                            &class,
                            fields,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        crate::interpreter::interpreter_call::forward_receiver_replacements(env, var_name, &[]);
                        write_back_identifier_receiver(env, var_name, new_self);
                        return Ok(Some(result));
                    }
                }
                // ARRAY-MUT-EXPR (2026-09-12): expression-context twin of the
                // statement fast path in interpreter_helpers::patterns (the
                // Array identifier branch there, gated the same way on
                // ARRAY_MUTATING_METHODS). `evaluate_method_call_with_self_update`
                // just below evaluates the receiver to a COPY, so
                // `handle_array_methods`'s pop/remove/insert arm clones the
                // whole backing Vec on every call when the mutator is nested
                // in a larger expression (`acc = acc + arr.pop()`,
                // `f(arr.pop())`, `if arr.pop() % 2 == 0:`) — O(n) per call,
                // O(n^2) per loop. The statement path doesn't have this
                // defect because it mutates the SAME env slot's Arc in place
                // via `Arc::make_mut`; route through that identical kernel
                // instead of hand-writing a second copy of it. Gated on the
                // mutator set (not just "is an Array"): a non-mutator
                // (`arr.len()`) must fall through unchanged, since the
                // patterns.rs Array branch itself recurses back into THIS
                // function for any method outside that set, and an
                // unconditional route here would loop forever. Dict is
                // deliberately NOT included — patterns.rs's Dict branch has
                // no in-place kernel of its own; it delegates to
                // `evaluate_expr`, which lands back here, so routing Dict
                // through the same call would recurse forever too.
                // doc/08_tracking/bug/interpreter_identifier_array_mutator_in_expression_clones_2026-09-12.md
                if matches!(env.get(var_name), Some(Value::Array(_) | Value::ByteArray(_)))
                    && crate::interpreter::interpreter_helpers::patterns::ARRAY_MUTATING_METHODS
                        .contains(&method.as_str())
                {
                    let (result, updated_self) =
                        crate::interpreter::interpreter_helpers::patterns::handle_method_call_with_self_update(
                            expr,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                    if let Some((name, new_val)) = updated_self {
                        env.insert(name, new_val);
                    }
                    return Ok(Some(result));
                }
                // Use the self-update variant to get both result and updated self
                let (result, updated_self) = super::super::evaluate_method_call_with_self_update(
                    receiver,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                // If self was updated (from a me method), update the variable in env
                if let Some(new_self) = updated_self {
                    // Keep both the compatibility map and the owner-indexed
                    // store current. A cloned control-flow frame refreshes from
                    // the owner store before dirty write-back; updating only the
                    // flat map restores the pre-call object at match-arm exit.
                    write_back_identifier_receiver(env, var_name, new_self);
                }
                Ok(Some(result))
            } else if let Expr::FieldAccess {
                receiver: outer_receiver,
                field,
            } = receiver.as_ref()
            {
                // `obj.floats.concat(ys)` must see the declared element type, which
                // the temporary binding below does not have.
                if method == "concat"
                    && crate::interpreter::numeric_array::static_kind(receiver, env, functions, classes)
                        .is_some_and(|kind| kind.float_element().is_some())
                {
                    return Ok(Some(evaluate_method_call(
                        receiver,
                        method,
                        args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?));
                }
                // Handle nested field access like self.instructions.push()
                // where self.instructions needs to be updated after a mutating method call
                if let Expr::Identifier(var_name) = outer_receiver.as_ref() {
                    // Ownership-gated in-place fast path for `obj.field.push(x)` &c.
                    // The generic path below copies the field into a temp binding,
                    // which aliases the array Arc and makes every mutator clone the
                    // whole backing Vec — O(N^2) accumulation into any object field.
                    if let Some(result) =
                        crate::interpreter::interpreter_helpers::patterns::try_field_array_mutation_in_place(
                            var_name,
                            field,
                            method,
                            args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?
                    {
                        return Ok(Some(result));
                    }
                    // MECALL-OWNED (2026-08-22): `self.symbols.define(..)` in expression
                    // context. Move the field Object out of the parent, run the method
                    // on the owned Arc, store the updated self back. The generic path
                    // below copies the field into a temp binding, so every dict write
                    // inside the callee deep-copied that dict (linear in the table).
                    let owned_field_call = match env.get(var_name) {
                        Some(Value::Object {
                            fields: parent_fields, ..
                        }) => match parent_fields.get(field) {
                            Some(Value::Object { class: field_class, fields: field_fields }) => {
                                resolve_object_method(classes, impl_methods, field_class, field_fields, method)
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(resolved) = owned_field_call {
                        let arg_vals = evaluate_call_args(&resolved, args, env, functions, classes, enums, impl_methods)?;
                        let taken = match env.get_mut(var_name) {
                            Some(Value::Object {
                                fields: parent_fields, ..
                            }) => Arc::make_mut(parent_fields).remove(field),
                            _ => None,
                        };
                        if let Some(Value::Object {
                            class: field_class,
                            fields: field_fields,
                        }) = taken
                        {
                            let (result, updated_field) = exec_resolved_method_with_self_owned_values(
                                &resolved,
                                &arg_vals,
                                args,
                                &field_class,
                                field_fields,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?;
                            // A `me` method's replacements of its receiver's
                            // containers replace `var_name.field` here.
                            let forwards = crate::interpreter::interpreter_call::take_param_forwards(None, "self");
                            if !forwards.is_empty() {
                                crate::interpreter::interpreter_call::note_forwarded_replacements(
                                    env,
                                    var_name,
                                    std::slice::from_ref(field),
                                    forwards,
                                );
                            }
                            if let Some(Value::Object {
                                fields: parent_fields, ..
                            }) = env.get_mut(var_name)
                            {
                                Arc::make_mut(parent_fields).insert(field.clone(), updated_field);
                            }
                            return Ok(Some(result));
                        }
                    }
                    // Evaluate the outer receiver to get its current value
                    let outer_val = evaluate_expr(outer_receiver, env, functions, classes, enums, impl_methods)?;
                    // Reference `class` receiver: the field lives behind the
                    // instance's shared lock, so a mutating method on it
                    // (`self.parts.push(x)`) must be written back in place.
                    if let Value::ClassInstance(ref instance) = outer_val {
                        // The field is CLONED out of the shared cell (an Arc
                        // handle), never moved: another handle — or another
                        // thread (`Barrier.wait` on an isolated worker) — may
                        // read the field while this call runs, and a moved-out
                        // `Nil` is a silent wrong answer there. In-place array
                        // mutators never reach here (handled above under the
                        // instance lock); a method that returns an updated
                        // receiver is written back through `set_field`.
                        if let Some(field_val) = instance.field(field) {
                            let temp_var = format!("__nested_field_{}__", field);
                            env.insert(temp_var.clone(), field_val);
                            let temp_receiver = Box::new(Expr::Identifier(temp_var.clone()));
                            let call = super::super::evaluate_method_call_with_self_update(
                                &temp_receiver,
                                method,
                                args,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            );
                            // An in-place mutator on the temp binding leaves its
                            // result in the binding, not in `updated_field`.
                            let after = env.remove(&temp_var);
                            let (result, updated_field) = call?;
                            if let Some(new_field_val) = updated_field.or(after) {
                                instance.set_field(field.clone(), new_field_val);
                            }
                            return Ok(Some(result));
                        }
                    }
                    if let Value::Object { class, fields } = outer_val {
                        let mut fields = fields;
                        // Get the field value (can be Object, Array, Dict, String, etc.)
                        if let Some(field_val) = fields.get(field).cloned() {
                            // Store field value in a temporary variable so we can call method on it
                            let temp_var = format!("__nested_field_{}__", field);
                            env.insert(temp_var.clone(), field_val.clone());

                            // Call method with self-update tracking
                            let temp_receiver = Box::new(Expr::Identifier(temp_var.clone()));
                            let (result, updated_field) = super::super::evaluate_method_call_with_self_update(
                                &temp_receiver,
                                method,
                                args,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?;

                            // Clean up temporary variable
                            env.remove(&temp_var);

                            // If the field was updated by a mutating method, update it in the outer object
                            if let Some(new_field_val) = updated_field {
                                let forwards =
                                    crate::interpreter::interpreter_call::take_param_forwards(None, "self");
                                if !forwards.is_empty() {
                                    crate::interpreter::interpreter_call::note_forwarded_replacements(
                                        env,
                                        var_name,
                                        std::slice::from_ref(field),
                                        forwards,
                                    );
                                }
                                Arc::make_mut(&mut fields).insert(field.clone(), new_field_val);
                                env.insert(var_name.clone(), Value::Object { class, fields });
                            }

                            return Ok(Some(result));
                        }
                    }
                }
                // Deeper than two levels (`a.b.c.m()`, `a[i].b.m()`): resolve the
                // receiver as a general place and write the mutation back.
                if let Some(result) = try_place_receiver_method_call(
                    receiver,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(Some(result));
                }
                // Fall through to regular method call if nested update doesn't apply
                Ok(Some(evaluate_method_call(
                    receiver,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?))
            } else if let Expr::Index {
                receiver: arr_expr,
                index: idx_expr,
            } = receiver.as_ref()
            {
                // Handle `arr[i].method()` in expression context — write-back (bug #28).
                if let Expr::Identifier(arr_name) = arr_expr.as_ref() {
                    let idx_val = super::evaluate_expr(idx_expr, env, functions, classes, enums, impl_methods)?;
                    let idx = match &idx_val {
                        Value::Int(i) => *i,
                        Value::UInt { value, .. } => *value as i64,
                        _ => {
                            return Ok(Some(evaluate_method_call(
                                receiver,
                                method,
                                args,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?));
                        }
                    };
                    let arr_val = env
                        .get(arr_name)
                        .cloned()
                        .or_else(|| super::super::MODULE_GLOBALS.with(|cell| cell.borrow().get(arr_name).cloned()));
                    if let Some(Value::Array(arr)) = arr_val {
                        let len = arr.len() as i64;
                        let real_idx = if idx < 0 { len + idx } else { idx };
                        if real_idx >= 0 && real_idx < len {
                            let elem = arr.get_value(real_idx as usize).expect("index checked against len");
                            if let Value::Object { class, fields } = elem {
                                if let Some((result, updated_elem)) = super::super::find_and_exec_method_with_self(
                                    method,
                                    args,
                                    &class,
                                    &fields,
                                    env,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                )? {
                                    let mut new_arr = (*arr).clone();
                                    new_arr[real_idx as usize] = updated_elem;
                                    let new_arr_val = Value::array(new_arr);
                                    env.insert(arr_name.clone(), new_arr_val.clone());
                                    if !env.is_local(arr_name)
                                        && super::super::MODULE_GLOBALS
                                            .with(|cell| cell.borrow().contains_key(arr_name))
                                    {
                                        super::super::MODULE_GLOBALS.with(|cell| {
                                            cell.borrow_mut().insert(arr_name.clone(), new_arr_val);
                                        });
                                    }
                                    return Ok(Some(result));
                                }
                            }
                        }
                    }
                }
                // Indexed receiver that the array fast path above did not cover
                // (nested container, dict, non-object element): try the general
                // place model before giving up on write-back.
                if let Some(result) = try_place_receiver_method_call(
                    receiver,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(Some(result));
                }
                // Fall through to regular method call
                Ok(Some(evaluate_method_call(
                    receiver,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?))
            } else {
                // For other expressions (like temporaries), use regular method call.
                // `try_place_receiver_method_call` returns None for anything that
                // is not a place, so a genuine temporary keeps the copy behavior.
                if let Some(result) = try_place_receiver_method_call(
                    receiver,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(Some(result));
                }
                Ok(Some(evaluate_method_call(
                    receiver,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?))
            }
        }
        Expr::FieldAccess { receiver, field } => {
            // `ns.Class` through a whole-module import: the owner-exact class
            // of that module (same-named classes of several flattened modules).
            if let Expr::Identifier(namespace) = receiver.as_ref() {
                if crate::interpreter::owner_qualified_classes_enabled() && !env.is_local(namespace) {
                    if let Some(class_name) = crate::interpreter::owner_qualified_namespace_class_symbol(namespace, field) {
                        return Ok(Some(Value::Constructor { class_name }));
                    }
                }
            }
            // Paren-less arg-less BDD matcher: `expect(x).to_be_nil` (or
            // `expect(x).not.to_be_nil`) parses as a FieldAccess, not a call.
            if super::super::is_argless_bdd_matcher(field) {
                if let Some((expect_call, negated)) = super::super::peel_bdd_matcher_receiver(receiver) {
                    let result = if negated {
                        super::super::evaluate_negated_bdd_matcher(
                            expect_call,
                            field,
                            &[],
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?
                    } else {
                        evaluate_method_call(expect_call, field, &[], env, functions, classes, enums, impl_methods)?
                    };
                    return Ok(Some(result));
                }
            }
            // Support module-style access (lib.foo) by resolving directly to functions/classes
            let receiver_base = match receiver.as_ref() {
                Expr::GenericInst { expr, .. } => expr.as_ref(),
                other => other,
            };
            if let Expr::Identifier(module_name) = receiver_base {
                if env.get(module_name).is_none() {
                    if field == "new" {
                        let class_name = module_name.clone();
                        return Ok(Some(Value::NativeFunction(crate::value::NativeFunction {
                            name: format!("{}.new", class_name),
                            func: Arc::new(move |args| super::super::instantiate_bitfield(&class_name, args)),
                        })));
                    }
                    // Special handling for built-in Option and Result enum variants
                    if module_name == "Option" && (field == "Some" || field == "None") {
                        // Return a constructor function for the variant
                        // When called, it will create the enum value
                        // For None, just return the enum value directly since it has no payload
                        if field == "None" {
                            return Ok(Some(Value::Enum {
                                enum_name: "Option".to_string(),
                                variant: "None".to_string(),
                                payload: None,
                            }));
                        }
                        // For Some, we can't return a constructor here because field access
                        // doesn't create functions. The user should use Option.Some(x) with parens.
                        // But to match Rust/Scala style, let's return a special marker.
                        // Actually, this won't work well. Let me reconsider.
                    }
                    if module_name == "Result" && (field == "Ok" || field == "Err") {
                        // Similar issue - Result variants need arguments, so field access doesn't work
                    }

                    let shortcut_func =
                        crate::interpreter::interpreter_call::module_functions(module_name, field, functions)
                            .map(|found| Arc::clone(&found[0]))
                            .or_else(|| functions.get(field).cloned());
                    if shortcut_func.is_some() || classes.contains_key(field) {
                        // `Enum.Variant` is never a module path: when the
                        // receiver names an enum that declares `field` as a
                        // variant, build that variant here (same rules as the
                        // Value::EnumType arm below). Without this, a variant
                        // whose name is also a loaded class or function
                        // (`MirTypeKind.Vec4f` vs the std SIMD `struct Vec4f`)
                        // evaluated to `<constructor:Vec4f>` inside fn bodies,
                        // and a `match` on it took the first arm. Only paid when
                        // the shortcut would otherwise fire.
                        let receiver_enum = crate::interpreter::owner_module_enum(module_name)
                            .or_else(|| enums.get(module_name).cloned())
                            .or_else(|| BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().get(module_name).cloned()))
                            .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(module_name).cloned()));
                        if let Some(enum_def) = receiver_enum {
                            if let Some(variant) = enum_def.variants.iter().find(|v| v.name == *field) {
                                let has_fields = variant.fields.as_ref().is_some_and(|f| !f.is_empty());
                                return Ok(Some(if has_fields {
                                    Value::EnumVariantConstructor {
                                        enum_name: module_name.clone(),
                                        variant_name: field.clone(),
                                    }
                                } else {
                                    Value::Enum {
                                        enum_name: module_name.clone(),
                                        variant: field.clone(),
                                        payload: None,
                                    }
                                }));
                            }
                        }
                        if let Some(func) = shortcut_func {
                            // `m.f` read as a value where `m` is not bound
                            // (inside `fn main`): a use of `f` by this caller.
                            crate::interpreter::interpreter_call::gate_private_call(&func.name, &func)?;
                            return Ok(Some(Value::Function {
                                name: field.clone(),
                                def: func,
                                captured_env: Arc::new(Env::new()),
                            }));
                        }
                        return Ok(Some(Value::Constructor {
                            class_name: field.clone(),
                        }));
                    }
                }
            }

            let recv_val = evaluate_expr(receiver, env, functions, classes, enums, impl_methods)?.deref_pointer();
            let result = match recv_val {
                // Reference-identity class values (`class`, i.e.
                // ClassDef::is_value_type == false) are stored as
                // Value::ClassInstance, NOT Value::Object. This arm used to be
                // missing, so every field read on a `class` fell through to the
                // catch-all below and reported "undefined field '<f>': cannot
                // access field on value of type 'object'" (type_name() renders
                // ClassInstance as "object", which is why the receiver printed
                // correctly while its static identity looked erased). Mirror
                // the Object arm: direct field, '_'-prefixed auto-zero, then
                // get_/is_/no-paren getter forwarding through the method
                // dispatcher (which already has a ClassInstance arm).
                Value::ClassInstance(ref instance) => {
                    if let Some(val) = instance.field(field) {
                        return Ok(Some(val));
                    }
                    if field.starts_with('_') {
                        return Ok(Some(Value::Int(0)));
                    }
                    let empty_args: Vec<Argument> = vec![];
                    let class_name = instance.class().to_string();
                    for candidate in [format!("get_{field}"), format!("is_{field}"), field.clone()] {
                        let has_method = classes
                            .get(class_name.as_str())
                            .is_some_and(|c| c.methods.iter().any(|m| m.name == candidate))
                            || impl_methods
                                .get(class_name.as_str())
                                .is_some_and(|ms| ms.iter().any(|m| m.name == candidate));
                        if has_method {
                            return Ok(Some(evaluate_method_call(
                                receiver,
                                &candidate,
                                &empty_args,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?));
                        }
                    }
                    let ctx = ErrorContext::new().with_code(codes::UNDEFINED_FIELD).with_help(format!(
                        "check that field or method '{field}' exists on class {class_name}"
                    ));
                    Err(CompileError::semantic_with_context(
                        format!("undefined field '{field}': class {class_name} has no such field or getter"),
                        ctx,
                    ))
                }
                Value::Object {
                    ref fields, ref class, ..
                } => {
                    // First, try direct field access
                    if let Some(val) = fields.get(field) {
                        return Ok(Some(val.clone()));
                    }
                    // Auto-initializing internal fields: fields starting with '_' default to 0
                    if field.starts_with('_') {
                        return Ok(Some(Value::Int(0)));
                    }
                    // Auto-forwarding: try get_<field>() or is_<field>() methods
                    let getter_name = format!("get_{}", field);
                    let is_getter_name = format!("is_{}", field);

                    if let Some(class_def) = classes.get(class).cloned() {
                        // Try get_<field>
                        if let Some(method) = class_def.methods.iter().find(|m| m.name == getter_name) {
                            // Call the getter method with self
                            let self_val = Value::Object {
                                class: class.clone(),
                                fields: fields.clone(),
                            };
                            return Ok(Some(exec_method_function(
                                method,
                                &[],
                                &self_val,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?));
                        }
                        // Try is_<field>
                        if let Some(method) = class_def.methods.iter().find(|m| m.name == is_getter_name) {
                            let self_val = Value::Object {
                                class: class.clone(),
                                fields: fields.clone(),
                            };
                            return Ok(Some(exec_method_function(
                                method,
                                &[],
                                &self_val,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?));
                        }
                        // Try no-paren method call: field() with zero arguments
                        // This enables Ruby-style method calls like list.len instead of list.len()
                        if let Some(method) = class_def.methods.iter().find(|m| m.name == *field) {
                            let self_val = Value::Object {
                                class: class.clone(),
                                fields: fields.clone(),
                            };
                            return Ok(Some(exec_method_function(
                                method,
                                &[],
                                &self_val,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?));
                        }
                    }

                    // Also try calling as method via impl blocks (for trait implementations)
                    let empty_args: Vec<Argument> = vec![];
                    if let Ok(result) = evaluate_method_call(
                        receiver,
                        field,
                        &empty_args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        return Ok(Some(result));
                    }

                    // E1012 - Undefined Field
                    let available_fields: Vec<&str> = fields.keys().map(|s| s.as_str()).collect();
                    let suggestion = if !available_fields.is_empty() {
                        typo::suggest_name(field, available_fields.clone())
                    } else {
                        None
                    };

                    let mut ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_FIELD)
                        .with_help("check the field name and class definition");

                    if let Some(best_match) = suggestion {
                        ctx = ctx.with_help(format!("did you mean `{}`?", best_match));
                    }

                    if !available_fields.is_empty() && available_fields.len() <= 5 {
                        let fields_list = available_fields.join(", ");
                        ctx = ctx.with_note(format!("available fields: {}", fields_list));
                    }

                    // Discriminate stale-construction vs bare-name class collision: compare the
                    // instance against the registry's CURRENT definition. Gated by the same
                    // field-access debug switch as the value_impl.rs conversion hook
                    // (SIMPLE_DEBUG_FIELD_ACCESS / SIMPLE_BOOTSTRAP_DIAG), so default E1012
                    // output is unchanged.
                    // bug: native_build_class_surface_misses_newly_added_field_2026-08-17
                    if crate::interpreter::field_access_debug_enabled() {
                        let registry_verdict = match classes.get(class.as_str()) {
                            None => "registry has no class of this name".to_string(),
                            Some(def) => {
                                let def_has_field = def.fields.iter().any(|f| f.name == *field);
                                let shared = def
                                    .fields
                                    .iter()
                                    .filter(|f| fields.contains_key(f.name.as_str()))
                                    .count();
                                let kind = if def_has_field && shared + 1 >= def.fields.len() {
                                    "stale-construction (registry def has the field; instance built from an older def)"
                                } else if def_has_field {
                                    "collision (registry def has the field but a different field set)"
                                } else {
                                    "registry def also lacks the field"
                                };
                                format!(
                                    "{}: instance_fields={} registry_fields={} shared={}",
                                    kind,
                                    fields.len(),
                                    def.fields.len(),
                                    shared
                                )
                            }
                        };
                        ctx = ctx.with_note(format!("class registry: {}", registry_verdict));
                    }

                    static DBG_COLLISION: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
                    if *DBG_COLLISION.get_or_init(|| std::env::var("SIMPLE_DBG_COLLISION").is_ok()) {
                        let recv_desc = match receiver.as_ref() {
                            Expr::Identifier(n) => format!("Ident({})", n),
                            other => format!("{:?}", std::mem::discriminant(other)),
                        };
                        eprintln!(
                            "[DBG PROP-ACCESS-ERR] class={} missing_field={} recv={} actual_fields=[{}]",
                            class,
                            field,
                            recv_desc,
                            available_fields.join(",")
                        );
                    }
                    Err(CompileError::semantic_with_context(
                        format!("class `{}` has no field named `{}`", class, field),
                        ctx,
                    ))
                }
                Value::Constructor { ref class_name } => {
                    // Look up static method on class - check both class_def.methods and impl_methods
                    // (module-qualified: the class this source module declares or imports).
                    if let Some(class_def) = crate::interpreter::resolve_class_in_scope(classes, class_name)? {
                        // First check methods defined in class body
                        if let Some(method) = class_def.methods.iter().find(|m| &m.name == field) {
                            // Warn if using deprecated .new() pattern
                            if field == "new" {
                                eprintln!("[WARN] Deprecated: {}.new() should be replaced with {}(). Use direct construction instead.", class_name, class_name);
                            }
                            // Return as a function value for call
                            return Ok(Some(Value::Function {
                                name: method.name.clone(),
                                def: Arc::new(method.clone()),
                                captured_env: Arc::new(Env::new()),
                            }));
                        }
                        // Then check methods defined in impl blocks
                        if let Some(methods) = impl_methods.get(class_name) {
                            if let Some(method) = methods.iter().find(|m| &m.name == field) {
                                // Warn if using deprecated .new() pattern
                                if field == "new" {
                                    eprintln!("[WARN] Deprecated: {}.new() should be replaced with {}(). Use direct construction instead.", class_name, class_name);
                                }
                                return Ok(Some(Value::Function {
                                    name: method.name.clone(),
                                    def: Arc::clone(method),
                                    captured_env: Arc::new(Env::new()),
                                }));
                            }
                        }
                        // Fallback: when a struct and an enum share the same name
                        // (e.g., `std.spec.arch.Architecture` struct shadowing
                        // `os.kernel.arch.arch_context.Architecture` enum), try the
                        // enum variant path before erroring. Class lookup wins first
                        // for normal static-method resolution; this fallback only
                        // kicks in when the class has no matching method.
                        //
                        // We probe three scopes in order so cross-module enums are
                        // reachable even when only the struct was imported into the
                        // caller's local namespace:
                        //   1. module-local `enums` (direct import)
                        //   2. `BLOCK_SCOPED_ENUMS` (block-local definitions)
                        //   3. `GLOBAL_ENUMS` (cross-module enum registry)
                        if let Some(variant) = enum_variant_of_name(class_name, field, enums) {
                            return Ok(Some(variant));
                        }
                        {
                            // E1013 - Unknown Method (static method on class)
                            // Collect methods from both class body and impl blocks
                            let mut available_methods: Vec<&str> =
                                class_def.methods.iter().map(|m| m.name.as_str()).collect();
                            if let Some(impl_meths) = impl_methods.get(class_name) {
                                available_methods.extend(impl_meths.iter().map(|m| m.name.as_str()));
                            }
                            let suggestion = if !available_methods.is_empty() {
                                typo::suggest_name(field, available_methods.clone())
                            } else {
                                None
                            };

                            let mut ctx = ErrorContext::new()
                                .with_code(codes::UNKNOWN_METHOD)
                                .with_help("check that the method is defined in the class");

                            if let Some(best_match) = suggestion {
                                ctx = ctx.with_help(format!("did you mean `{}`?", best_match));
                            }

                            if !available_methods.is_empty() && available_methods.len() <= 5 {
                                let methods_list = available_methods.join(", ");
                                ctx = ctx.with_note(format!("available methods: {}", methods_list));
                            }

                            Err(CompileError::semantic_with_context(
                                format!("method `{}` not found on type `{}`", field, class_name),
                                ctx,
                            ))
                        }
                    } else {
                        // No class in scope: the flat `Name` is another module's
                        // class while the caller sees an enum `Name`
                        // (`resolve_class_in_scope` answers `None` for exactly
                        // that), so `Name.Variant` is that enum's variant. Only the
                        // enum the caller sees answers: a bare-name registry hit
                        // could be any module's enum. A name it does not declare is
                        // an unknown variant of that enum; no such enum is E1014.
                        if let Some(scoped) = crate::interpreter::owner_module_enum(class_name) {
                            if let Some(variant) = enum_variant_value(&scoped, class_name, field) {
                                return Ok(Some(variant));
                            }
                            let ctx = ErrorContext::new()
                                .with_code(codes::METHOD_NOT_FOUND)
                                .with_help("check that this variant or method is defined on this enum");
                            return Err(CompileError::semantic_with_context(
                                format!("unknown variant or method '{}' on enum {}", field, class_name),
                                ctx,
                            ));
                        }
                        // E1014 - Unknown Class
                        let available_classes: Vec<&str> = classes.keys().map(|s| s.as_str()).collect();
                        let suggestion = if !available_classes.is_empty() {
                            typo::suggest_name(class_name, available_classes.clone())
                        } else {
                            None
                        };

                        let mut ctx = ErrorContext::new()
                            .with_code(codes::UNKNOWN_CLASS)
                            .with_help("check that the class is defined or imported in this scope");

                        if let Some(best_match) = suggestion {
                            ctx = ctx.with_help(format!("did you mean `{}`?", best_match));
                        }

                        Err(CompileError::semantic_with_context(
                            format!("class `{}` not found in this scope", class_name),
                            ctx,
                        ))
                    }
                }
                // Enum type field access - construct enum variants
                // EnumName.VariantName syntax
                Value::EnumType { ref enum_name } => {
                    if crate::interpreter::block_enum_uninitialized(env, enum_name) {
                        return Err(crate::interpreter::block_enum_uninitialized_error(enum_name));
                    }
                    // Check block-local (lexical), module-level, block-scoped, and the cross-module
                    // GLOBAL_ENUMS registry. Without the GLOBAL_ENUMS fallback an
                    // enum whose name is never imported into the local scope (e.g.
                    // `Architecture` from `os.kernel.arch.arch_context` when a spec
                    // only imports the `std.spec.arch.Architecture` struct) fails
                    // to resolve its variants.
                    let enum_def = crate::interpreter::block_enum_def_in_scope(env, enum_name)
                        .or_else(|| crate::interpreter::owner_module_enum(enum_name))
                        .or_else(|| enums.get(enum_name).cloned())
                        .or_else(|| BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()))
                        .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()));
                    if let Some(enum_def) = enum_def {
                        // Check if the field is a valid variant name
                        let variant_opt = enum_def.variants.iter().find(|v| v.name == *field);
                        if let Some(variant) = variant_opt {
                            // For unit variants (no fields), return the enum value directly
                            // For variants with data, we'd need to return a constructor function
                            let has_fields = variant.fields.as_ref().is_some_and(|f| !f.is_empty());
                            if !has_fields {
                                Ok(Value::Enum {
                                    enum_name: enum_name.clone(),
                                    variant: field.clone(),
                                    payload: None,
                                })
                            } else {
                                // Return a constructor-like callable for variants with data
                                Ok(Value::EnumVariantConstructor {
                                    enum_name: enum_name.clone(),
                                    variant_name: field.clone(),
                                })
                            }
                        } else {
                            // Check for enum methods (defined inline in the enum body)
                            if let Some(method) = enum_def.methods.iter().find(|m| m.name == *field) {
                                Ok(Value::Function {
                                    name: method.name.clone(),
                                    def: Arc::new(method.clone()),
                                    captured_env: Arc::new(Env::new()),
                                })
                            } else {
                                // Check impl_methods for static/associated functions on this enum
                                // (e.g., `impl SdnValue` factory methods like `SdnValue.int(42)`)
                                let impl_func = impl_methods
                                    .get(enum_name.as_str())
                                    .and_then(|methods| methods.iter().find(|m| m.name == *field).cloned())
                                    .or_else(|| {
                                        GLOBAL_IMPL_METHODS.with(|cell| {
                                            cell.borrow()
                                                .get(enum_name.as_str())
                                                .and_then(|methods| methods.iter().find(|m| m.name == *field).cloned())
                                        })
                                    });
                                if let Some(func) = impl_func {
                                    Ok(Value::Function {
                                        name: func.name.clone(),
                                        def: func,
                                        captured_env: Arc::new(Env::new()),
                                    })
                                } else {
                                    let ctx = ErrorContext::new()
                                        .with_code(codes::METHOD_NOT_FOUND)
                                        .with_help("check that this variant or method is defined on this enum");
                                    Err(CompileError::semantic_with_context(
                                        format!("unknown variant or method '{}' on enum {}", field, enum_name),
                                        ctx,
                                    ))
                                }
                            }
                        }
                    } else {
                        // E1015 - Unknown Enum
                        let available_enums: Vec<&str> = enums.keys().map(|s| s.as_str()).collect();
                        let suggestion = if !available_enums.is_empty() {
                            typo::suggest_name(enum_name, available_enums.clone())
                        } else {
                            None
                        };

                        let mut ctx = ErrorContext::new()
                            .with_code(codes::UNKNOWN_ENUM)
                            .with_help("check that the enum is defined or imported in this scope");

                        if let Some(best_match) = suggestion {
                            ctx = ctx.with_help(format!("did you mean `{}`?", best_match));
                        }

                        Err(CompileError::semantic_with_context(
                            format!("enum `{}` not found in this scope", enum_name),
                            ctx,
                        ))
                    }
                }
                // String property access (e.g., str.len, str.is_empty)
                // Also supports no-paren method calls (e.g., str.upper, str.trim)
                Value::Str(ref s) => match field.as_str() {
                    "len" => Ok(Value::Int(crate::interpreter::text_cp_len(s) as i64)),
                    "byte_len" => Ok(Value::Int(s.len() as i64)),
                    "char_count" => Ok(Value::Int(s.chars().count() as i64)),
                    "is_empty" => Ok(Value::Bool(s.is_empty())),
                    _ => {
                        // Try calling as a no-arg method (e.g., str.upper, str.trim)
                        let empty_args: Vec<Argument> = vec![];
                        match evaluate_method_call(
                            receiver,
                            field,
                            &empty_args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            Ok(result) => Ok(result),
                            Err(_) => {
                                let ctx = ErrorContext::new().with_code(codes::UNDEFINED_FIELD).with_help(
                                    "available properties: len, byte_len, char_count, is_empty; or use method() syntax",
                                );
                                Err(CompileError::semantic_with_context(
                                    format!("undefined field: unknown property or method '{field}' on String"),
                                    ctx,
                                ))
                            }
                        }
                    }
                },
                // Array property access (e.g., arr.len, arr.is_empty)
                // Also supports no-paren method calls (e.g., arr.first, arr.last, arr.reverse)
                Value::Array(ref arr) => match field.as_str() {
                    "len" => Ok(Value::Int(arr.len() as i64)),
                    "is_empty" => Ok(Value::Bool(arr.is_empty())),
                    _ => {
                        // Try calling as a no-arg method (e.g., arr.first, arr.last, arr.reverse)
                        let empty_args: Vec<Argument> = vec![];
                        match evaluate_method_call(
                            receiver,
                            field,
                            &empty_args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            Ok(result) => Ok(result),
                            Err(_) => {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::UNDEFINED_FIELD)
                                    .with_help("available properties: len, is_empty; or use method() syntax");
                                Err(CompileError::semantic_with_context(
                                    format!("undefined field: unknown property or method '{field}' on Array"),
                                    ctx,
                                ))
                            }
                        }
                    }
                },
                // Tuple property access (e.g., tup.len)
                // Also supports no-paren method calls
                Value::Tuple(ref _tup) => match field.as_str() {
                    "len" => Ok(Value::Int(_tup.len() as i64)),
                    _ => {
                        // Try calling as a no-arg method
                        let empty_args: Vec<Argument> = vec![];
                        match evaluate_method_call(
                            receiver,
                            field,
                            &empty_args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            Ok(result) => Ok(result),
                            Err(_) => {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::UNDEFINED_FIELD)
                                    .with_help("available properties: len; or use method() syntax");
                                Err(CompileError::semantic_with_context(
                                    format!("undefined field: unknown property or method '{field}' on Tuple"),
                                    ctx,
                                ))
                            }
                        }
                    }
                },
                Value::LabeledTuple { labels, values } => match field.as_str() {
                    "len" => Ok(Value::Int(values.len() as i64)),
                    _ => {
                        if let Some((idx, _)) = labels.iter().enumerate().find(|(_, label)| label.as_str() == field) {
                            return Ok(Some(values.get(idx).cloned().unwrap_or(Value::Nil)));
                        }

                        let empty_args: Vec<Argument> = vec![];
                        match evaluate_method_call(
                            receiver,
                            field,
                            &empty_args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            Ok(result) => Ok(result),
                            Err(_) => {
                                let ctx = ErrorContext::new().with_code(codes::UNDEFINED_FIELD).with_help(format!(
                                    "available tuple fields: {}; or use numeric tuple access",
                                    labels.join(", ")
                                ));
                                Err(CompileError::semantic_with_context(
                                    format!("undefined field: unknown tuple field '{field}'"),
                                    ctx,
                                ))
                            }
                        }
                    }
                },
                // Dict property access (e.g., dict.len, dict.is_empty)
                // Also supports module namespace access and no-paren method calls
                Value::Dict(ref map) => match field.as_str() {
                    "len" => Ok(Value::Int(crate::interpreter::module_dict_len(map) as i64)),
                    "is_empty" => Ok(Value::Bool(crate::interpreter::module_dict_len(map) == 0)),
                    _ => {
                        // Check if this is a key in the dict (module namespace access)
                        if let Some(value) = crate::interpreter::module_dict_get(map, field) {
                            if let Value::Function { def, .. } = &value {
                                crate::interpreter::interpreter_call::gate_private_call(&def.name, def)?;
                            }
                            Ok(value)
                        } else {
                            // Try calling as a no-arg method (e.g., dict.keys, dict.values)
                            let empty_args: Vec<Argument> = vec![];
                            match evaluate_method_call(
                                receiver,
                                field,
                                &empty_args,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            ) {
                                Ok(result) => Ok(result),
                                Err(_) => {
                                    if std::env::var("SIMPLE_DEBUG_DICT_FIELD").is_ok() {
                                        eprintln!(
                                            "[dict-field-debug] field={field} receiver={receiver:?} dict_keys={:?}",
                                            map.keys().take(8).collect::<Vec<_>>()
                                        );
                                    }
                                    let ctx = ErrorContext::new()
                                        .with_code(codes::UNDEFINED_FIELD)
                                        .with_help("available properties: len, is_empty; or use method() syntax");
                                    Err(CompileError::semantic_with_context(
                                        format!("undefined field: unknown property, key, or method '{field}' on Dict"),
                                        ctx,
                                    ))
                                }
                            }
                        }
                    }
                },
                // `u.value` on a unit value: the record field form of `u.value()`
                // (pure-Simple lowers a unit to a one-field `value` struct).
                Value::Unit { ref value, .. } if field == "value" => Ok((**value).clone()),
                // Enum property access (Option/Result properties)
                // Also supports no-paren method calls
                Value::Enum {
                    ref enum_name,
                    ref variant,
                    ref payload,
                } => {
                    if enum_name == "Option" {
                        match field.as_str() {
                            "is_some" => Ok(Value::Bool(variant == "Some")),
                            "is_none" => Ok(Value::Bool(variant == "None")),
                            _ if variant == "Some"
                                && matches!(
                                    payload.as_deref(),
                                    Some(Value::Object { fields, .. }) if fields.contains_key(field)
                                ) =>
                            {
                                // Some(x) field-access forwarding — mirrors the
                                // method-call Some-forwarding in interpreter_method.
                                // A `-> T?` value (Some-wrapped since 60fd804c)
                                // funneled into a non-Optional context still reads
                                // struct fields off the inner value. `None` falls
                                // through to the error below, so nil stays caught.
                                if let Some(Value::Object { fields, .. }) = payload.as_deref() {
                                    Ok(fields.get(field).cloned().unwrap_or(Value::Nil))
                                } else {
                                    Ok(Value::Nil)
                                }
                            }
                            // Same forwarding for a reference-semantics `class`
                            // payload (Value::ClassInstance).
                            _ if variant == "Some"
                                && matches!(
                                    payload.as_deref(),
                                    Some(Value::ClassInstance(instance)) if instance.field(field).is_some()
                                ) =>
                            {
                                if let Some(Value::ClassInstance(instance)) = payload.as_deref() {
                                    Ok(instance.field(field).unwrap_or(Value::Nil))
                                } else {
                                    Ok(Value::Nil)
                                }
                            }
                            _ => {
                                // Try calling as a no-arg method
                                let empty_args: Vec<Argument> = vec![];
                                match evaluate_method_call(
                                    receiver,
                                    field,
                                    &empty_args,
                                    env,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                ) {
                                    Ok(result) => Ok(result),
                                    Err(_) => {
                                        if crate::interpreter::field_access_debug_enabled() {
                                            let stack = crate::interpreter::debug_call_stack_snapshot();
                                            let stack_tail = stack
                                                .iter()
                                                .rev()
                                                .take(12)
                                                .rev()
                                                .cloned()
                                                .collect::<Vec<_>>()
                                                .join(" -> ");
                                            eprintln!(
                                                "[field-access-error] field={field} recv_type=Option recv={} expr={:?} stack={stack_tail}",
                                                recv_val.to_debug_string().chars().take(500).collect::<String>(),
                                                receiver
                                            );
                                        }
                                        let ctx = ErrorContext::new().with_code(codes::UNDEFINED_FIELD).with_help(
                                            "available properties: is_some, is_none; or use method() syntax",
                                        );
                                        Err(CompileError::semantic_with_context(
                                            format!("undefined field: unknown property or method '{field}' on Option"),
                                            ctx,
                                        ))
                                    }
                                }
                            }
                        }
                    } else if enum_name == "Result" {
                        match field.as_str() {
                            "is_ok" => Ok(Value::Bool(variant == "Ok")),
                            "is_err" => Ok(Value::Bool(variant == "Err")),
                            _ => {
                                // Try calling as a no-arg method
                                let empty_args: Vec<Argument> = vec![];
                                match evaluate_method_call(
                                    receiver,
                                    field,
                                    &empty_args,
                                    env,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                ) {
                                    Ok(result) => Ok(result),
                                    Err(_) => {
                                        if crate::interpreter::field_access_debug_enabled() {
                                            let stack = crate::interpreter::debug_call_stack_snapshot();
                                            let stack_tail = stack
                                                .iter()
                                                .rev()
                                                .take(12)
                                                .rev()
                                                .cloned()
                                                .collect::<Vec<_>>()
                                                .join(" -> ");
                                            eprintln!(
                                                "[field-access-error] field={field} recv_type=Result recv={} expr={:?} stack={stack_tail}",
                                                recv_val.to_debug_string().chars().take(500).collect::<String>(),
                                                receiver
                                            );
                                        }
                                        let ctx = ErrorContext::new()
                                            .with_code(codes::UNDEFINED_FIELD)
                                            .with_help("available properties: is_ok, is_err; or use method() syntax");
                                        Err(CompileError::semantic_with_context(
                                            format!("undefined field: unknown property or method '{field}' on Result"),
                                            ctx,
                                        ))
                                    }
                                }
                            }
                        }
                    } else {
                        // Try calling as a no-arg method for other enums
                        let empty_args: Vec<Argument> = vec![];
                        match evaluate_method_call(
                            receiver,
                            field,
                            &empty_args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            Ok(result) => Ok(result),
                            Err(_) => {
                                if crate::interpreter::field_access_debug_enabled() {
                                    let stack = crate::interpreter::debug_call_stack_snapshot();
                                    let stack_tail = stack
                                        .iter()
                                        .rev()
                                        .take(12)
                                        .rev()
                                        .cloned()
                                        .collect::<Vec<_>>()
                                        .join(" -> ");
                                    eprintln!(
                                        "[field-access-error] field={field} recv_type=enum {enum_name} recv={} expr={:?} stack={stack_tail}",
                                        recv_val.to_debug_string().chars().take(500).collect::<String>(),
                                        receiver
                                    );
                                }
                                let ctx = ErrorContext::new().with_code(codes::UNDEFINED_FIELD).with_help(format!(
                                    "check that the property or method '{field}' exists on enum {enum_name}"
                                ));
                                Err(CompileError::semantic_with_context(
                                    format!(
                                        "undefined field: unknown property or method '{field}' on enum {enum_name}"
                                    ),
                                    ctx,
                                ))
                            }
                        }
                    }
                }
                _ => {
                    if crate::interpreter::field_access_debug_enabled() {
                        let receiver_expr = format!("{receiver:?}");
                        let receiver_value = recv_val.to_debug_string();
                        // `Expr::FieldAccess` carries no span, so the failing
                        // frame cannot be named by file:line. The local
                        // environment's key set names it instead: parameter
                        // names are unique per method in practice.
                        let mut local_keys: Vec<&str> = env.overlay_entries().map(|(k, _)| k.as_str()).collect();
                        local_keys.sort_unstable();
                        let mut all_keys: Vec<&str> = env.keys().map(|k| k.as_str()).collect();
                        all_keys.sort_unstable();
                        let stack = crate::interpreter::debug_call_stack_snapshot();
                        let stack_tail = stack
                            .iter()
                            .rev()
                            .take(12)
                            .rev()
                            .cloned()
                            .collect::<Vec<_>>()
                            .join(" -> ");
                        eprintln!(
                            "[field-access-error] field={field} recv_type={} recv={} expr={} stack={} locals={} env_keys={} hint=set SIMPLE_BOOTSTRAP_DIAG=1 or SIMPLE_DEBUG_FIELD_ACCESS=1 before process start",
                            recv_val.type_name(),
                            receiver_value.chars().take(500).collect::<String>(),
                            receiver_expr.chars().take(500).collect::<String>(),
                            stack_tail,
                            local_keys.join(","),
                            all_keys.join(",").chars().take(2000).collect::<String>()
                        );
                    }
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_FIELD)
                        .with_help("field access requires an object, array, dict, or enum value");
                    Err(CompileError::semantic_with_context(
                        format!(
                            "undefined field '{}': cannot access field on value of type '{}'",
                            field,
                            recv_val.type_name()
                        ),
                        ctx,
                    ))
                }
            };
            Ok(Some(result?))
        }
        Expr::FunctionalUpdate { target, method, args } => {
            let method_call = Expr::MethodCall {
                receiver: target.clone(),
                method: method.clone(),
                args: args.clone(),
                generic_args: vec![],
            };
            Ok(Some(evaluate_expr(
                &method_call,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?))
        }
        _ => Ok(None),
    }
}

/// Normalise a `<<<>>>` grid/block operand: an integer `n` means `(n, 1, 1)`;
/// a 3-tuple of integers passes through; anything else is an error.
fn kernel_launch_dim(value: Value, which: &str) -> Result<Value, CompileError> {
    match value {
        Value::Int(n) => Ok(Value::Tuple(vec![Value::Int(n), Value::Int(1), Value::Int(1)])),
        Value::Tuple(items) if items.len() == 3 && items.iter().all(|v| matches!(v, Value::Int(_))) => {
            Ok(Value::Tuple(items))
        }
        other => Err(CompileError::semantic_with_context(
            format!("kernel launch `<<<>>>` {which} must be an int or a 3-tuple of ints, got {other:?}"),
            ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("write `grid: 4` for (4, 1, 1) or `grid: (4, 2, 1)`".to_string()),
        )),
    }
}

/// Interpreter meaning of `kernel<<<grid: g, block: b>>>(args)`: call the
/// user-visible host executor `gpu_launch_emulated(g, b, \ -> kernel(args))`
/// exported by std.gc_async_mut.gpu_ops. The zero-arg closure is synthesised
/// as an `Expr::Lambda` and evaluated through the normal lambda path so its
/// capture keeps global-binding metadata (module-var writes inside the kernel
/// must land on the module var, not on a demoted local copy).
#[allow(clippy::too_many_arguments)]
fn eval_kernel_launch(
    kernel: &Expr,
    grid: &Expr,
    block: &Expr,
    stream: Option<&Expr>,
    shared: Option<&Expr>,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    const LAUNCHER: &str = "gpu_launch_emulated";
    let Some(launcher) = functions.get(LAUNCHER).cloned() else {
        return Err(CompileError::semantic_with_context(
            "kernel launch `<<<>>>` requires `use std.gc_async_mut.gpu_ops.*` in interpreter mode".to_string(),
            ErrorContext::new()
                .with_code(codes::UNDEFINED_FUNCTION)
                .with_help(format!(
                    "import `{LAUNCHER}` from std.gc_async_mut.gpu_ops (the host executor for `<<<>>>`)"
                )),
        ));
    };
    let grid_v = kernel_launch_dim(
        evaluate_expr(grid, env, functions, classes, enums, impl_methods)?,
        "grid",
    )?;
    let block_v = kernel_launch_dim(
        evaluate_expr(block, env, functions, classes, enums, impl_methods)?,
        "block",
    )?;
    if let Some(shared_expr) = shared {
        let shared_v = evaluate_expr(shared_expr, env, functions, classes, enums, impl_methods)?;
        match shared_v {
            Value::Int(n) if n >= 0 => {}
            other => {
                return Err(CompileError::semantic_with_context(
                    format!(
                        "kernel launch `<<<>>>` shared slot must be a non-negative int byte count, got {other:?}"
                    ),
                    ErrorContext::new().with_code(codes::TYPE_MISMATCH),
                ));
            }
        }
    }
    if let Some(stream_expr) = stream {
        let stream_v = evaluate_expr(stream_expr, env, functions, classes, enums, impl_methods)?;
        let valid_stream = match &stream_v {
            Value::Int(n) => *n >= 0,
            Value::Object { fields, .. } => matches!(fields.get("handle"), Some(Value::Int(n)) if *n >= 0),
            _ => false,
        };
        if !valid_stream {
            return Err(CompileError::semantic_with_context(
                format!(
                    "kernel launch `<<<>>>` stream slot must be a non-negative int handle or CudaStream, got {stream_v:?}"
                ),
                ErrorContext::new().with_code(codes::TYPE_MISMATCH),
            ));
        }
    }
    let closure_expr = Expr::Lambda {
        params: Vec::new(),
        body: Box::new(Expr::Call {
            callee: Box::new(kernel.clone()),
            args: args.to_vec(),
        }),
        move_mode: MoveMode::default(),
        capture_all: false,
        return_type: None,
    };
    let closure = evaluate_expr(&closure_expr, env, functions, classes, enums, impl_methods)?;
    exec_function_with_values(
        &launcher,
        &[grid_v, block_v, closure],
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )
}
