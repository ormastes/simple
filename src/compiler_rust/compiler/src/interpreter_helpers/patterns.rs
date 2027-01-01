//! Pattern matching and binding

use crate::error::{codes, CompileError, ErrorContext};
use crate::value::{DictMap, Env, Value};
use simple_parser::ast::{ClassDef, EnumDef, Expr, FunctionDef, Pattern};
use std::collections::HashMap;
use std::sync::Arc;

use super::super::{
    evaluate_call_args, evaluate_expr, evaluate_method_call_with_self_update, find_and_exec_method_with_self,
    exec_resolved_method_with_self_owned_values, lookup_class_method_index, lookup_impl_method_index,
    resolve_object_method, ResolvedMethod, Enums, ImplMethods, CONST_NAMES, MODULE_GLOBALS,
};

use super::args::{eval_arg, eval_arg_int, index_out_of_bounds};
use super::collections::bind_sequence_pattern;
use super::method_dispatch::call_method_on_value_with_args;
use crate::value::{OptionVariant, ResultVariant};

/// Snapshot the current value of every name a pattern binds, so a scoped
/// construct can restore them afterwards. Pair with [`restore_pattern_scope`].
///
/// Used to scope `for` loop variables to their loop. The interpreter's `Env`
/// (`CowEnv`) has no scope stack, so save/restore around the loop is how a
/// scoped binding is expressed — the same shape the match-arm binding leak fix
/// already uses for arm bindings.
///
/// Covers the shapes `bind_pattern`/`bind_pattern_value` actually bind: the
/// three identifier forms and the two sequence forms, recursively. Anything else
/// binds no names and so contributes nothing.
///
/// See doc/08_tracking/bug/for_loop_variable_leaks_into_enclosing_scope_2026-08-04.md
pub(crate) fn save_pattern_scope(pattern: &Pattern, env: &mut Env) -> Vec<(String, Option<Value>)> {
    let mut names = Vec::new();
    collect_pattern_binding_names(pattern, &mut names);
    names
        .into_iter()
        .map(|name| {
            let prior = env.get(&name).cloned();
            // A loop variable is a fresh binding: it must not inherit the
            // declared narrow width of an outer `val y: i32` it shadows (see
            // `CowEnv::declared_int_widths` INVARIANT). Stashed once per
            // loop here; `restore_pattern_scope` puts it back.
            // Block-local for the whole loop (twin of `exec_for`): without it a
            // same-named imported fn (`error`) reachable as a module global
            // wins over the loop variable inside an `it`/block body. This
            // also stashes the outer declared int width.
            env.enter_block_local(name.clone());
            (name, prior)
        })
        .collect()
}

/// Restore the bindings captured by [`save_pattern_scope`]: names that existed
/// go back to their previous value, names that did not are removed.
pub(crate) fn restore_pattern_scope(saved: Vec<(String, Option<Value>)>, env: &mut Env) {
    for (name, prior) in saved {
        // Twin of the stash in `bind_for_pattern_value`.
        env.exit_block_local(&name);
        match prior {
            Some(value) => {
                env.insert(name, value);
            }
            None => {
                env.remove(&name);
            }
        }
    }
}

pub(crate) fn collect_pattern_binding_names(pattern: &Pattern, out: &mut Vec<String>) {
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) | Pattern::MoveIdentifier(name) => {
            out.push(name.clone())
        }
        Pattern::Tuple(patterns) | Pattern::Array(patterns) => {
            for p in patterns {
                collect_pattern_binding_names(p, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn bind_pattern(pattern: &Pattern, value: &Value, env: &mut Env) -> bool {
    match pattern {
        Pattern::Wildcard => true,
        Pattern::Identifier(name) => {
            env.insert(name.clone(), value.clone());
            true
        }
        Pattern::MutIdentifier(name) => {
            env.insert(name.clone(), value.clone());
            true
        }
        Pattern::MoveIdentifier(name) => {
            // Move pattern - transfers ownership during pattern matching
            env.insert(name.clone(), value.clone());
            true
        }
        Pattern::Tuple(patterns) => bind_sequence_pattern(value, patterns, env, true),
        Pattern::Array(patterns) => bind_sequence_pattern(value, patterns, env, false),
        _ => {
            // For other patterns, just try identifier binding
            false
        }
    }
}

// === Helper functions to reduce duplication in interpreter.rs ===

fn arrow_update_result_replaces(recv: &Value, result: &Value) -> bool {
    match (recv, result) {
        (_, Value::Nil) => false,
        (Value::Object { .. } | Value::ClassInstance(_), Value::Object { .. } | Value::ClassInstance(_)) => true,
        _ => std::mem::discriminant(recv) == std::mem::discriminant(result),
    }
}

/// Handle functional update expression: target.&method(args)
/// Returns Ok(Some(new_value)) if successfully processed, Ok(None) if not applicable
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn handle_functional_update(
    target: &Expr,
    method: &str,
    args: &[simple_parser::ast::Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<(String, Value)>, CompileError> {
    if let Expr::Identifier(name) = target {
        let is_const = CONST_NAMES.with(|cell| cell.borrow().contains(name));
        if is_const {
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_ASSIGNMENT)
                .with_help(format!("consider using '{name}_' for a mutable variable"));
            return Err(CompileError::semantic_with_context(
                format!("cannot use functional update on const '{name}'"),
                ctx,
            ));
        }
        let recv_val = env.get(name).cloned().ok_or_else(|| {
            let known_names: Vec<&str> = env
                .keys()
                .map(|s| s.as_str())
                .chain(functions.keys().map(|s| s.as_str()))
                .chain(classes.keys().map(|s| s.as_str()))
                .collect();
            let mut ctx = ErrorContext::new()
                .with_code(codes::UNDEFINED_VARIABLE)
                .with_help("ensure the variable is defined before use");

            if let Some(suggestion) = crate::error::typo::suggest_name(name, known_names.clone()) {
                ctx = ctx.with_help(format!("did you mean `{suggestion}`?"));
            }

            if !known_names.is_empty() && known_names.len() <= 5 {
                let names_list = known_names.join(", ");
                ctx = ctx.with_note(format!("available names: {}", names_list));
            }

            CompileError::semantic_with_context(format!("undefined variable: {name}"), ctx)
        })?;
        let method_call = Expr::MethodCall {
            receiver: Box::new(Expr::Identifier(name.clone())),
            method: method.to_string(),
            args: args.to_vec(),
            generic_args: vec![],
        };
        let result = evaluate_expr(&method_call, env, functions, classes, enums, impl_methods)?;
        // `x->m(a)` is `x = x.m(a)`. A source `class` value is a
        // `Value::ClassInstance`, which the old allowlist missed, so the
        // result was silently dropped (bug arrow_update_seed_silent_noop_2026_12_01).
        // A Nil result (in-place mutator such as `arr->push(v)`) keeps the
        // binding the mutating call already updated.
        let new_value = if arrow_update_result_replaces(&recv_val, &result) {
            result
        } else {
            env.get(name).cloned().unwrap_or(recv_val)
        };
        Ok(Some((name.clone(), new_value)))
    } else if let Expr::FieldAccess { .. } = target {
        // Field place `h.acc->m(a)`: assign `h.acc = h.acc.m(a)` through the
        // ordinary assignment path, then report the root binding.
        let mut root = target;
        while let Expr::FieldAccess { receiver, .. } = root {
            root = receiver.as_ref();
        }
        let Expr::Identifier(root_name) = root else {
            return Err(CompileError::semantic_with_context(
                "functional update target must be an identifier or a field of one".to_string(),
                ErrorContext::new().with_code(codes::INVALID_PATTERN),
            ));
        };
        // const/val rules for the place are the ordinary assignment path's.
        let old_field = evaluate_expr(target, env, functions, classes, enums, impl_methods)?;
        let method_call = Expr::MethodCall {
            receiver: Box::new(target.clone()),
            method: method.to_string(),
            args: args.to_vec(),
            generic_args: vec![],
        };
        // Persists in-place mutation of the field (e.g. `h.items->push(v)`).
        let (result, update) =
            handle_method_call_with_self_update(&method_call, env, functions, classes, enums, impl_methods)?;
        if let Some((n, v)) = update {
            env.insert(n, v);
        }
        if arrow_update_result_replaces(&old_field, &result) {
            // Assign through the ordinary path; the value is bound to a
            // private temp so the method is not evaluated a second time.
            const TMP: &str = "__arrow_update_result";
            env.insert(TMP.to_string(), result);
            let assign = simple_parser::ast::AssignmentStmt {
                span: simple_parser::token::Span { start: 0, end: 0, line: 0, column: 0 },
                target: target.clone(),
                op: simple_parser::ast::AssignOp::Assign,
                value: Expr::Identifier(TMP.to_string()),
            };
            let assigned = crate::interpreter::exec_assignment(&assign, env, functions, classes, enums, impl_methods);
            env.remove(TMP);
            assigned?;
        }
        let root_value = env.get(root_name).cloned().unwrap_or(Value::Nil);
        Ok(Some((root_name.clone(), root_value)))
    } else {
        let ctx = ErrorContext::new()
            .with_code(codes::INVALID_PATTERN)
            .with_help("functional update target must be a simple identifier");
        Err(CompileError::semantic_with_context(
            "functional update target must be an identifier".to_string(),
            ctx,
        ))
    }
}

/// Array methods that mutate and should update the binding
/// Note: sort, sorted, reverse, reversed, concat all return NEW arrays and are NOT mutating
///
/// `pub(crate)` (was private) so `interpreter/expr/calls.rs`'s identifier
/// branch can gate its own dispatch to `handle_method_call_with_self_update`
/// on the same mutator set this module already uses, instead of routing
/// every `Value::Array` identifier receiver through it — which would recurse
/// forever for a non-mutator (`arr.len()`): this module's own Array branch
/// falls through to `evaluate_expr(value_expr)` for anything not in this
/// list, and `evaluate_expr` on a `MethodCall` dispatches straight back to
/// `eval_call_expr` in calls.rs.
/// doc/08_tracking/bug/interpreter_identifier_array_mutator_in_expression_clones_2026-09-12.md
pub(crate) const ARRAY_MUTATING_METHODS: &[&str] = &[
    "append",
    "push",
    "pop",
    "insert",
    "remove",
    "extend",
    "merge",
    "clear",
    "write_span",
    "fill_span",
    "set",
];

/// Array mutating methods whose expression value is the receiver list itself
/// (so chaining `a.push(2).push(3)` applies the second call to `a`).
fn array_mutator_returns_receiver(method: &str) -> bool {
    matches!(method, "push" | "append" | "insert" | "extend" | "merge" | "clear")
}

/// If `expr` is a chain of one or more receiver-returning array mutators
/// rooted at a side-effect-free place (`a` or `r.items`), return that root
/// place. Chains rooted at temporaries (`source(a).push(2).push(3)`) return
/// `None` so they keep mutating the temporary copy.
pub(crate) fn chained_array_mutator_place(expr: &Expr) -> Option<&Expr> {
    let mut cur = expr;
    let mut peeled = false;
    while let Expr::MethodCall { receiver, method, .. } = cur {
        if !array_mutator_returns_receiver(method.as_str()) {
            break;
        }
        peeled = true;
        cur = receiver.as_ref();
    }
    if !peeled {
        return None;
    }
    let mut base = cur;
    while let Expr::FieldAccess { receiver, .. } = base {
        base = receiver.as_ref();
    }
    matches!(base, Expr::Identifier(_)).then_some(cur)
}

/// The span mutators take their own operand lists (`write_span` four,
/// `fill_span` three) and have dedicated paths everywhere below; the generic
/// item/idx/second plumbing must never see them.
fn is_span_mutator(method: &str) -> bool {
    matches!(method, "write_span" | "fill_span")
}

/// Apply an array mutating method to a `&mut Vec<Value>` in place.
///
/// This is the single mutation kernel shared by BOTH the ownership-gated in-place
/// fast path (uniquely-owned array — `Arc::get_mut`) and the clone-then-mutate slow
/// path (aliased array — `arr.to_vec()`), so the two paths are provably byte-for-byte
/// identical in semantics; only *where* the `Vec` lives differs. The behaviour of each
/// arm mirrors `interpreter_method/collections.rs::handle_array_methods` exactly.
///
/// Returns `Ok(Some(elem))` for the two methods whose expression result is an ELEMENT
/// rather than the receiver — `pop` (the popped element) and `remove` (the removed
/// element, per the 2026-08-08 contract fix) — and `Ok(None)` for every other method
/// (whose expression result is the array itself). `extend` with a non-array argument
/// returns the same `TYPE_MISMATCH` error `handle_array_methods` does.
fn apply_array_mutation_in_place(
    method: &str,
    vec: &mut Vec<Value>,
    item: Option<Value>,
    idx: Option<usize>,
    second: Option<Value>,
) -> Result<Option<Value>, CompileError> {
    apply_array_mutation_with_float_kind(method, vec, None, item, idx, second)
}

fn apply_array_mutation_on_data(
    method: &str,
    arr: &mut crate::value::ArrayData,
    item: Option<Value>,
    idx: Option<usize>,
    second: Option<Value>,
) -> Result<Option<Value>, CompileError> {
    let float_kind = arr.float_kind();
    let check_float = |v: Value| -> Result<Value, CompileError> {
        match float_kind {
            Some(kind) => kind.check_runtime_float_value(v),
            None => Ok(v),
        }
    };
    match method {
        "push" | "append" => {
            let val = check_float(item.unwrap_or(Value::Nil))?;
            arr.push_value(val);
            Ok(None)
        }
        "pop" => Ok(Some(arr.pop_value().unwrap_or(Value::Nil))),
        "set" => {
            let val = check_float(second.unwrap_or(Value::Nil))?;
            let raw = idx.unwrap_or(0) as i64;
            let len = arr.len() as i64;
            let i = if raw < 0 { len + raw } else { raw };
            if i < 0 || i >= len {
                return Ok(Some(Value::Bool(false)));
            }
            arr.set_value(i as usize, val);
            Ok(Some(Value::Bool(true)))
        }
        "insert" => {
            let val = check_float(second.unwrap_or(Value::Nil))?;
            let i = idx.unwrap_or(0);
            if i > arr.len() {
                return Err(index_out_of_bounds(i as i64, arr.len()));
            }
            arr.insert_value(i, val);
            Ok(None)
        }
        "remove" => {
            let i = idx.unwrap_or(0);
            if i >= arr.len() {
                return Err(index_out_of_bounds(i as i64, arr.len()));
            }
            Ok(Some(arr.remove_value(i)))
        }
        "extend" | "merge" => {
            match item {
                Some(Value::Array(other)) => {
                    if let Some(kind) = float_kind {
                        let checked = other
                            .iter()
                            .cloned()
                            .map(|v| kind.check_runtime_float_value(v))
                            .collect::<Result<Vec<_>, _>>()?;
                        arr.extend_from_values(checked);
                    } else {
                        arr.extend_from_array_data(&other);
                    }
                }
                Some(Value::ByteArray(other)) | Some(Value::FrozenByteArray(other)) => {
                    if let Some(kind) = float_kind {
                        let vals = Value::byte_array_values(&other);
                        if let Some(first) = vals.into_iter().next() {
                            kind.check_runtime_float_value(first)?;
                        }
                    } else {
                        arr.extend_from_values(Value::byte_array_values(&other));
                    }
                }
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("concat/extend/merge expects an array argument");
                    return Err(CompileError::semantic_with_context(
                        "concat/extend/merge expects array argument",
                        ctx,
                    ));
                }
            }
            Ok(None)
        }
        "clear" => {
            arr.clear_values();
            Ok(None)
        }
        _ => Ok(None),
    }
}

fn apply_array_mutation_with_float_kind(
    method: &str,
    vec: &mut Vec<Value>,
    float_kind: Option<crate::value::FloatArrayKind>,
    item: Option<Value>,
    idx: Option<usize>,
    second: Option<Value>,
) -> Result<Option<Value>, CompileError> {
    let check_float = |v: Value| -> Result<Value, CompileError> {
        match float_kind {
            Some(kind) => kind.check_runtime_float_value(v),
            None => Ok(v),
        }
    };
    match method {
        "push" | "append" => {
            vec.push(check_float(item.unwrap_or(Value::Nil))?);
            Ok(None)
        }
        "pop" => Ok(Some(vec.pop().unwrap_or(Value::Nil))),
        // `[T].set(i, v)`: same semantics as codegen `rt_array_set` (negative `i`
        // counts from the end). `idx` carries the i64 bits (see
        // `eval_array_mutator_args`). Returns `true` on success and `false`
        // (no mutation) when out of range, exactly like the native `bool` result.
        "set" => {
            let val = check_float(second.unwrap_or(Value::Nil))?;
            let raw = idx.unwrap_or(0) as i64;
            let len = vec.len() as i64;
            let i = if raw < 0 { len + raw } else { raw };
            if i < 0 || i >= len {
                return Ok(Some(Value::Bool(false)));
            }
            vec[i as usize] = val;
            Ok(Some(Value::Bool(true)))
        }
        "insert" => {
            let val = check_float(second.unwrap_or(Value::Nil))?;
            let i = idx.unwrap_or(0);
            if i > vec.len() {
                return Err(index_out_of_bounds(i as i64, vec.len()));
            }
            vec.insert(i, val);
            Ok(None)
        }
        // Returns the REMOVED ELEMENT, like `pop` above — not the array. Both
        // this in-place fast path and the clone-then-mutate slow path go through
        // this one kernel, so the two lanes stay provably identical. An index
        // out of range, a negative one too, is an error.
        // doc/08_tracking/bug/array_remove_returns_mutated_array_not_removed_element_2026-07-20.md
        "remove" => {
            let i = idx.unwrap_or(0);
            if i >= vec.len() {
                return Err(index_out_of_bounds(i as i64, vec.len()));
            }
            Ok(Some(vec.remove(i)))
        }
        "extend" | "merge" => {
            match item {
                Some(Value::Array(other)) => {
                    if let Some(kind) = float_kind {
                        let checked = other
                            .iter()
                            .cloned()
                            .map(|v| kind.check_runtime_float_value(v))
                            .collect::<Result<Vec<_>, _>>()?;
                        vec.extend(checked);
                    } else {
                        vec.extend(other.iter().cloned());
                    }
                }
                // A `[u8]` that holds a wider integer is boxed; its operand arrives packed.
                Some(Value::ByteArray(other)) | Some(Value::FrozenByteArray(other)) => {
                    if let Some(kind) = float_kind {
                        let vals = Value::byte_array_values(&other);
                        if let Some(first) = vals.into_iter().next() {
                            kind.check_runtime_float_value(first)?;
                        }
                    } else {
                        vec.extend(Value::byte_array_values(&other));
                    }
                }
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("concat/extend/merge expects an array argument");
                    return Err(CompileError::semantic_with_context(
                        "concat/extend/merge expects array argument",
                        ctx,
                    ));
                }
            }
            Ok(None)
        }
        "clear" => {
            vec.clear();
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// Apply a non-span array mutating method to a packed `[u8]` (`&mut Vec<u8>`) in
/// place. Integer values truncate modulo 256 into `u8`, matching compiled `[u8]`
/// and `coerce_to_declared_unsigned` for `u8`; non-integer values widen to a
/// boxed `Value::Array` so legacy dynamic paths keep working.
///
/// Returns `(element_result, widened_array)`:
/// - `element_result`: `Some(v)` for `pop`/`remove`/`set`, `None` when the
///   expression result is the mutated receiver itself.
/// - `widened_array`: `Some(Value::Array(...))` only when a non-integer forced
///   widening out of packed byte storage.
fn apply_byte_array_mutation_in_place(
    method: &str,
    bytes: &mut Vec<u8>,
    item: Option<Value>,
    idx: Option<usize>,
    second: Option<Value>,
) -> Result<(Option<Value>, Option<Value>), CompileError> {
    let byte_value = |value: &Value| match value {
        Value::UInt { value, .. } => Some(*value as u8),
        Value::Int(value) => Some(*value as u8),
        _ => None,
    };
    let mut element_result = None;
    let mut widened = None;
    match method {
        "push" | "append" => {
            let value = item.unwrap_or(Value::Nil);
            if let Some(byte) = byte_value(&value) {
                bytes.push(byte);
            } else {
                let mut values = Value::byte_array_values(bytes);
                values.push(value);
                widened = Some(Value::array(values));
            }
        }
        "pop" => {
            element_result = Some(
                bytes
                    .pop()
                    .map(|byte| Value::UInt {
                        value: u64::from(byte),
                        width: 8,
                    })
                    .unwrap_or(Value::Nil),
            );
        }
        "insert" => {
            let index = idx.unwrap_or(0);
            let value = second.unwrap_or(Value::Nil);
            if index > bytes.len() {
                return Err(index_out_of_bounds(index as i64, bytes.len()));
            }
            if let Some(byte) = byte_value(&value) {
                bytes.insert(index, byte);
            } else {
                let mut values = Value::byte_array_values(bytes);
                values.insert(index, value);
                widened = Some(Value::array(values));
            }
        }
        "remove" => {
            let index = idx.unwrap_or(0);
            if index >= bytes.len() {
                return Err(index_out_of_bounds(index as i64, bytes.len()));
            }
            element_result = Some(Value::UInt {
                value: u64::from(bytes.remove(index)),
                width: 8,
            });
        }
        "set" => {
            let raw = idx.unwrap_or(0) as i64;
            let len = bytes.len() as i64;
            let index = if raw < 0 { len + raw } else { raw };
            let in_range = (0..len).contains(&index);
            if in_range {
                let value = second.unwrap_or(Value::Nil);
                if let Some(byte) = byte_value(&value) {
                    bytes[index as usize] = byte;
                } else {
                    let mut values = Value::byte_array_values(bytes);
                    values[index as usize] = value;
                    widened = Some(Value::array(values));
                }
            }
            element_result = Some(Value::Bool(in_range));
        }
        "extend" | "merge" => {
            widened = super::super::interpreter_method::collections::byte_array_extend(
                bytes,
                &item.unwrap_or(Value::Nil),
            )?
            .map(Value::array);
        }
        "clear" => bytes.clear(),
        _ => {}
    }
    Ok((element_result, widened))
}

/// Dict methods that mutate the receiver and update its binding.
///
/// Deliberately the same list the identifier-receiver Dict branch further down
/// this file uses: a method that does not write back today must not start doing
/// so merely because it gained an in-place implementation. (`update` appears in
/// the frozen-dict rejection list but is not implemented by
/// `handle_dict_methods`, so it is not here either.)
const DICT_MUTATING_METHODS: &[&str] = &["set", "insert", "remove", "delete", "merge", "extend", "clear"];

/// Evaluate an array mutator's item / index / second operands exactly ONCE, up
/// front — before the receiver array is re-read for mutation, so an argument
/// that itself retains a reference to that array bumps its refcount and
/// correctly forces the copy branch.
///
/// Shared by `try_field_array_mutation_in_place` and the general place kernel so
/// both evaluate the same operands in the same order under the same rules.
#[allow(clippy::too_many_arguments)]
fn eval_array_mutator_args(
    method: &str,
    args: &[simple_parser::ast::Argument],
    element: Option<crate::interpreter::numeric_array::NumericKind>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Option<Value>, Option<usize>, Option<Value>), CompileError> {
    let item = match method {
        "push" | "append" => Some(eval_arg(
            args,
            0,
            Value::Nil,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )?),
        "extend" | "merge" => {
            use crate::interpreter::numeric_array::NumericKind;
            let other = eval_arg(args, 0, Value::array(vec![]), env, functions, classes, enums, impl_methods)?;
            Some(match (super::super::interpreter_method::collections::generic_array_values(&other), other.byte_array_view()) {
                // A byte in a list of wider integers is a plain integer there,
                // as in compiled code; as a `u8` it would wrap at 256.
                (_, Some(bytes)) if element == Some(NumericKind::INTEGER) => {
                    Value::array(bytes.iter().map(|byte| Value::Int(i64::from(*byte))).collect::<Vec<_>>())
                }
                (Some(values), _) if !matches!(other, Value::Array(_)) => Value::array(values),
                _ => other,
            })
        }
        _ => None,
    };
    let (idx, second) = match method {
        "set" => (
            // i64 bits carried in a usize so a negative index survives to the kernel.
            Some(eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)? as usize),
            Some(eval_arg(
                args,
                1,
                Value::Nil,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?),
        ),
        "insert" => (
            Some(eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)? as usize),
            Some(eval_arg(
                args,
                1,
                Value::Nil,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?),
        ),
        "remove" => (
            Some(eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)? as usize),
            None,
        ),
        _ => (None, None),
    };
    if let Some(kind) = element {
        use crate::interpreter::numeric_array::{static_kind, NumericKind};
        let is_bulk = matches!(method, "extend" | "merge");
        let allow_item_int_widen = args.first().is_some_and(|arg| {
            if is_bulk {
                static_kind(&arg.value, env, functions, classes).and_then(|k| k.element())
                    == Some(NumericKind::INTEGER)
                    || crate::interpreter::numeric_array::is_byte_list_field(&arg.value, env, functions, classes)
                    || matches!(
                        crate::interpreter::resolve_assign_slot_type(&arg.value, env, classes),
                        Some(ref ty) if crate::interpreter::numeric_array::is_byte_list(ty)
                    )
            } else {
                matches!(
                    &arg.value,
                    simple_parser::ast::Expr::Integer(_) | simple_parser::ast::Expr::TypedInteger(_, _)
                ) || static_kind(&arg.value, env, functions, classes) == Some(NumericKind::INTEGER)
            }
        });
        let allow_second_int_widen = args.get(1).is_some_and(|arg| {
            matches!(
                &arg.value,
                simple_parser::ast::Expr::Integer(_) | simple_parser::ast::Expr::TypedInteger(_, _)
            ) || static_kind(&arg.value, env, functions, classes) == Some(NumericKind::INTEGER)
        });
        let item = match item {
            Some(Value::Array(values)) if is_bulk => {
                let converted = values
                    .iter()
                    .cloned()
                    .map(|value| kind.checked_element(value, allow_item_int_widen))
                    .collect::<Result<Vec<_>, _>>()?;
                Some(Value::array(converted))
            }
            Some(value) if !is_bulk => Some(kind.checked_element(value, allow_item_int_widen)?),
            other => other,
        };
        let second = second
            .map(|value| kind.checked_element(value, allow_second_int_widen))
            .transpose()?;
        return Ok((item, idx, second));
    }
    Ok((item, idx, second))
}

/// `extend`/`merge` of a boxed `[u8]` field: the same refusal as a packed `[u8]`.
fn check_byte_list_extend(method: &str, item: &Option<Value>) -> Result<(), CompileError> {
    match item {
        Some(Value::Array(items)) if matches!(method, "extend" | "merge") => {
            super::super::interpreter_method::collections::check_integer_items(&items.to_vec())
        }
        _ => Ok(()),
    }
}

/// Mutate a copy of a floating array expression that has no writable place.
/// Both dispatch paths validate and evaluate operands in the same order.
#[allow(clippy::too_many_arguments)]
pub(crate) fn checked_array_copy_mutation(
    source: &[Value],
    method: &str,
    args: &[simple_parser::ast::Argument],
    element: crate::interpreter::numeric_array::NumericKind,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let (item, index, second) =
        eval_array_mutator_args(method, args, Some(element), env, functions, classes, enums, impl_methods)?;
    let mut values = source.to_vec();
    let float_kind = element.float_array_kind();
    Ok(match apply_array_mutation_with_float_kind(method, &mut values, float_kind, item, index, second)? {
        Some(result) => result,
        None => Value::array(crate::value::ArrayData::from(values).with_float_kind(float_kind)),
    })
}

/// Evaluate mutator args for an unannotated receiver holding a runtime float
/// array (no static integer-widening permission).
#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_unannotated_float_array_mutator_args(
    method: &str,
    args: &[simple_parser::ast::Argument],
    _float_kind: crate::value::FloatArrayKind,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Option<Value>, Option<usize>, Option<Value>), CompileError> {
    eval_array_mutator_args(method, args, None, env, functions, classes, enums, impl_methods)
}

pub(crate) fn apply_checked_float_copy_mutation(
    method: &str,
    vec: &mut Vec<Value>,
    float_kind: crate::value::FloatArrayKind,
    item: Option<Value>,
    idx: Option<usize>,
    second: Option<Value>,
) -> Result<Option<Value>, CompileError> {
    apply_array_mutation_with_float_kind(method, vec, Some(float_kind), item, idx, second)
}

/// Evaluate (and validate) the operands of a `DICT_MUTATING_METHODS` call
/// BEFORE the leaf is touched, so a rejected `merge` argument leaves the dict
/// untouched exactly as the functional path did. Shared by the place-mutation
/// kernel and the class-instance field fast path.
#[allow(clippy::type_complexity)]
#[allow(clippy::too_many_arguments)]
/// True when `map.method(..)` is not the built-in dict mutator: the dict stores
/// a FUNCTION under `method`, or `map` is a module, whose member (or whose lack
/// of one) the functional path in `interpreter_method` judges. The in-place
/// fast paths below must not pre-empt it.
fn dict_member_is_callable(map: &Arc<DictMap>, method: &str) -> bool {
    matches!(map.get(method), Some(Value::Function { .. })) || crate::interpreter::is_module_namespace_dict(map)
}

fn eval_dict_mutator_args(
    method: &str,
    args: &[simple_parser::ast::Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Option<Value>, Option<Value>, Option<Arc<DictMap>>), CompileError> {
    let out = match method {
        "set" | "insert" => (
            Some(eval_arg(
                args,
                0,
                Value::Nil,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?),
            Some(eval_arg(
                args,
                1,
                Value::Nil,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?),
            None,
        ),
        "remove" | "delete" => (
            Some(eval_arg(
                args,
                0,
                Value::Nil,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?),
            None,
            None,
        ),
        "merge" | "extend" => {
            let arg0 = eval_arg(
                args,
                0,
                Value::Dict(Arc::new(crate::value::DictMap::new())),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            match arg0 {
                Value::Dict(map) => {
                    // Merging a module namespace copies its fns into a plain dict.
                    crate::interpreter::interpreter_call::gate_module_namespace_handout(&map)?;
                    (None, None, Some(crate::interpreter::module_dict_flat(&map).unwrap_or(map)))
                }
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("merge expects a dict argument");
                    return Err(CompileError::semantic_with_context("merge expects dict argument", ctx));
                }
            }
        }
        // "clear" takes no operands.
        _ => (None, None, None),
    };
    Ok(out)
}

/// Apply a `DICT_MUTATING_METHODS` call to an owned map. Mirrors
/// `interpreter_method/collections.rs::handle_dict_methods` arm for arm,
/// including `wrap_dict_entry` on the stored value.
fn apply_dict_mutation_in_place(
    method: &str,
    map: &mut DictMap,
    key_val: Option<Value>,
    value: Option<Value>,
    other: Option<Arc<DictMap>>,
) {
    match method {
        "set" | "insert" => {
            let key_val = key_val.expect("set/insert evaluated its key above");
            let stored = Value::wrap_dict_entry(&key_val, value.unwrap_or(Value::Nil));
            map.insert(key_val.to_key_string(), stored);
        }
        "remove" | "delete" => {
            map.shift_remove(&key_val.expect("remove/delete evaluated its key above").to_key_string());
        }
        "merge" | "extend" => {
            if let Some(other) = other {
                map.extend(other.iter().map(|(k, v)| (k.clone(), v.clone())));
            }
        }
        "clear" => map.clear(),
        _ => unreachable!("DICT_MUTATING_METHODS is exhaustive here"),
    }
}

/// Ownership-gated in-place mutation for the `obj.field.push(x)` shape.
///
/// The bare-identifier receiver (`arr.push(x)`) already gets in-place mutation via
/// `Arc::make_mut` further down this file, which is why local list building is O(N).
/// The FIELD receiver did NOT: `interpreter/expr/calls.rs` copied the field value into
/// a `__nested_field_*__` temp, so the array Arc was aliased (object + temp) and every
/// single `push` cloned the whole backing `Vec` — O(N^2) list building on any object
/// field. That is the cost the font loader pays (`self.glyphs = self.glyphs.push(..)`
/// style accumulation), and it is why an unrelated large live object appeared to make
/// font loading explode.
///
/// Same discipline as the identifier path: arguments are evaluated FIRST (so an
/// argument that retains a reference to this array forces the clone branch), then the
/// array is re-read through `env.get_mut` and mutated via `Arc::make_mut` — uniquely
/// owned mutates in place, aliased clones-then-mutates, so value semantics are
/// preserved exactly. `Arc::make_mut` on the field map likewise isolates an aliased
/// object before its field is touched.
///
/// Returns `Ok(None)` when the shape does not apply, leaving the caller on its
/// previous path.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_field_array_mutation_in_place(
    obj_name: &str,
    field: &str,
    method: &str,
    args: &[simple_parser::ast::Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // The span mutators take their own operands and are handled by their own
    // paths; keep this helper to the generic item/idx/second mutators.
    if is_span_mutator(method) {
        return Ok(None);
    }
    let is_array_method = ARRAY_MUTATING_METHODS.contains(&method);
    let is_dict_method = DICT_MUTATING_METHODS.contains(&method);
    if !is_array_method && !is_dict_method {
        return Ok(None);
    }
    // Only fire for a local object binding whose field is currently a plain array.
    // A reference-semantics `class` binding (`Value::ClassInstance`) takes the
    // same shape for an array OR a dict field: the field lives behind the
    // instance's lock, so the mutation happens in place there and is visible
    // through every handle (the generic path clones the handle and pays a full
    // copy-on-write per call — O(n^2) accumulation into any class field).
    let class_instance = match env.get(obj_name) {
        Some(Value::Object { fields, .. }) => match fields.get(field) {
            Some(Value::Array(_) | Value::ByteArray(_)) if is_array_method => None,
            _ => return Ok(None),
        },
        Some(Value::ClassInstance(instance)) => {
            let shape_ok = instance.field_mut(field, |v| match v {
                Value::Array(_) | Value::ByteArray(_) => is_array_method,
                Value::Dict(entries) => is_dict_method && !crate::interpreter::is_module_namespace_dict(entries),
                _ => false,
            });
            match shape_ok {
                Some(true) => Some(Arc::clone(instance)),
                _ => return Ok(None),
            }
        }
        _ => return Ok(None),
    };

    if let Some(instance) = &class_instance {
        if is_dict_method && instance.field_mut(field, |v| matches!(v, Value::Dict(_))) == Some(true) {
            // Operands are evaluated and validated before the lock is taken.
            let (key_val, value, other) =
                eval_dict_mutator_args(method, args, env, functions, classes, enums, impl_methods)?;
            // Mutating a module namespace copies its fns into a plain dict.
            let receiver = instance.field_mut(field, |v| match v {
                Value::Dict(entries) => Some(Arc::clone(entries)),
                _ => None,
            });
            if let Some(Some(receiver)) = receiver {
                crate::interpreter::interpreter_call::gate_module_namespace_handout(&receiver)?;
            }
            let mutated = instance.field_mut(field, |v| match v {
                Value::Dict(entries) => {
                    apply_dict_mutation_in_place(method, Arc::make_mut(entries), key_val, value, other);
                    Some(Value::Dict(Arc::clone(entries)))
                }
                _ => None,
            });
            return Ok(mutated.flatten());
        }
        if !is_array_method {
            return Ok(None);
        }
    }

    let field_ty: Option<simple_parser::ast::Type> = env
        .declared_binding_class(obj_name)
        .and_then(|owner| owner.fields.iter().find(|f| f.name == field))
        .map(|f| f.ty.clone())
        .or_else(|| {
            let class_name = match env.get(obj_name) {
                Some(Value::Object { class, .. }) => Some(class.as_str()),
                Some(Value::ClassInstance(inst)) => Some(inst.class()),
                _ => None,
            }?;
            classes
                .get(class_name)
                .and_then(|owner| owner.fields.iter().find(|f| f.name == field))
                .map(|f| f.ty.clone())
        });
    let bytes = field_ty.as_ref().is_some_and(crate::interpreter::numeric_array::is_byte_list);
    let element = field_ty
        .as_ref()
        .filter(|_| !bytes)
        .and_then(crate::interpreter::numeric_array::NumericKind::from_type)
        .and_then(|kind| kind.scalar_element());
    let (item, idx, second) = eval_array_mutator_args(method, args, element, env, functions, classes, enums, impl_methods)?;
    if bytes {
        check_byte_list_extend(method, &item)?;
    }
    let to_element = |value| {
        crate::interpreter::coerce_to_array_element_type(
            field_ty.as_ref(),
            matches!(method, "extend" | "merge"),
            value,
        )
    };
    let (item, second) = (item.map(&to_element), second.map(&to_element));

    if let Some(instance) = class_instance {
        // Re-read after argument evaluation (an argument may have replaced the
        // field); the instance handle itself cannot be rebound out from under us.
        let mutated = instance.field_mut(field, |v| match v {
            Value::Array(arc) => {
                crate::perf_counters::bump(&crate::perf_counters::SELF_FIELD_ARR_MUT_CALLS, 1);
                if Arc::strong_count(arc) > 1 {
                    crate::perf_counters::bump(&crate::perf_counters::SELF_FIELD_ARR_COW_CLONES, 1);
                    crate::perf_counters::bump(&crate::perf_counters::SELF_FIELD_ARR_COW_ELEMS_CLONED, arc.len() as u64);
                }
                let vec = Arc::make_mut(arc);
                Some(
                    apply_array_mutation_on_data(method, vec, item, idx, second)
                        .map(|popped| popped.unwrap_or_else(|| Value::Array(Arc::clone(arc)))),
                )
            }
            slot @ Value::ByteArray(_) => {
                let Value::ByteArray(arc) = slot else { unreachable!() };
                match apply_byte_array_mutation_in_place(method, Arc::make_mut(arc), item, idx, second) {
                    Ok((elem_res, Some(widened))) => {
                        *slot = widened;
                        Some(Ok(elem_res.unwrap_or_else(|| slot.clone())))
                    }
                    Ok((elem_res, None)) => {
                        let new_val = Value::ByteArray(Arc::clone(arc));
                        Some(Ok(elem_res.unwrap_or(new_val)))
                    }
                    Err(e) => Some(Err(e)),
                }
            }
            _ => None,
        });
        return match mutated {
            Some(Some(result)) => result.map(Some),
            _ => Ok(None),
        };
    }

    // Re-read after argument evaluation: an argument may have rebound `obj_name`
    // or replaced the field, in which case the shape no longer applies.
    let Some(Value::Object { fields, .. }) = env.get_mut(obj_name) else {
        return Ok(None);
    };
    match Arc::make_mut(fields).get_mut(field) {
        Some(Value::Array(arc)) => {
            let popped = {
                crate::perf_counters::bump(&crate::perf_counters::SELF_FIELD_ARR_MUT_CALLS, 1);
                if Arc::strong_count(arc) > 1 {
                    crate::perf_counters::bump(&crate::perf_counters::SELF_FIELD_ARR_COW_CLONES, 1);
                    crate::perf_counters::bump(&crate::perf_counters::SELF_FIELD_ARR_COW_ELEMS_CLONED, arc.len() as u64);
                }
                let vec = Arc::make_mut(arc);
                apply_array_mutation_on_data(method, vec, item, idx, second)?
            };
            let new_array_val = Value::Array(Arc::clone(arc));
            Ok(Some(popped.unwrap_or(new_array_val)))
        }
        Some(slot @ Value::ByteArray(_)) => {
            let Value::ByteArray(arc) = slot else { unreachable!() };
            let (elem_res, widened) = apply_byte_array_mutation_in_place(method, Arc::make_mut(arc), item, idx, second)?;
            if let Some(widened) = widened {
                *slot = widened;
                return Ok(Some(elem_res.unwrap_or_else(|| slot.clone())));
            }
            let new_val = Value::ByteArray(Arc::clone(arc));
            Ok(Some(elem_res.unwrap_or(new_val)))
        }
        _ => Ok(None),
    }
}

/// Which in-place leaf mutation a place receiver resolves to.
enum PlaceMutation {
    /// `[T]` leaf reached by an `ARRAY_MUTATING_METHODS` method.
    Array,
    /// `[T]` leaf reached by `write_span(src, dst_off, src_off, count)`, the
    /// four-operand bulk span copy whose expression result is the COUNT.
    WriteSpan,
    /// `[T]` leaf reached by `fill_span(dst_off, count, value)`, the
    /// three-operand bulk volatile fill whose expression result is the COUNT.
    FillSpan,
    /// Packed `[u8]` leaf reached by a non-span `ARRAY_MUTATING_METHODS` method
    /// (`self.buf.push(b)`, `rows[0].push(b)`, `rows[0].extend(...)`).
    ByteArray,
    /// `{K: V}` leaf reached by a `DICT_MUTATING_METHODS` method.
    Dict,
    /// Object leaf whose class (carried here) defines the method, together
    /// with the method itself, resolved once while the slot was still borrowed.
    Object(String, ResolvedMethod),
}

/// Resolve a field/unwrap chain whose every holder is a `ClassInstance` to the
/// innermost holder and the leaf field name. `None` for any other shape (index
/// steps, struct/dict holders), which keeps those on their existing paths.
fn class_hop_leaf(env: &Env, target: &super::super::place::Place) -> Option<(Arc<crate::value::ClassInstance>, String)> {
    use super::super::place::Projection;
    let mut cur = env.get(&target.root)?.clone();
    let last = target.projections.len().checked_sub(1)?;
    for (i, projection) in target.projections.iter().enumerate() {
        if matches!(projection, Projection::Unwrap) {
            cur = super::super::expr::try_unwrap_option_or_result(&cur)?;
            continue;
        }
        let Projection::Field(name) = projection else {
            return None;
        };
        let Value::ClassInstance(instance) = &cur else {
            return None;
        };
        if i == last {
            return Some((Arc::clone(instance), name.clone()));
        }
        let next = instance.field(name)?;
        cur = next;
    }
    None
}

/// In-place mutation through an arbitrary PLACE receiver — the single kernel for
/// every mutating call whose receiver is neither a bare identifier nor the
/// one-hop `obj.field` array shape that `try_field_array_mutation_in_place` owns.
///
/// The defect this closes. The general PLACE branch and the Index-receiver
/// branch in `handle_method_call_with_self_update_inner` both mutate a COPY and
/// rebuild the root. `evaluate_method_call_with_self_update` evaluates the
/// receiver EXPRESSION to a Value — an `Arc` clone of the leaf — so the mutator
/// runs through the purely functional `handle_array_methods` /
/// `handle_dict_methods`, which clone the whole container because they never see
/// an owner to mutate; `place::updated_root` then clones the root value and walks
/// it with `Arc::make_mut`, copying every container on the path a second time.
/// The Index-receiver branch is the same defect spelled differently: it binds the
/// element to a `__indexed_elem_` temp (aliasing the inner Arc) and rebuilds the
/// OUTER array with `(*arr).clone()` on every call.
///
/// Measured on the interpreter lane at n = 5,000, elements copied:
///   * `self.inner.xs.push(x)`  12,497,500  (= n(n-1)/2)
///   * `self.rows[r].push(x)`    3,122,500
///   * `self.d.insert(k, v)`    12,497,500
///   * `arr[i].inc()`           25,000,000  (= n^2, the outer array per call)
/// i.e. exactly quadratic on shapes that are O(1) amortized for a bare
/// identifier. An `SIMPLE_PLACE_TRACE` walk showed `Arc::strong_count == 1` at
/// EVERY hop including the leaf before the call, so nothing in `env` aliased the
/// container — the call path manufactured the alias itself.
///
/// The fix is to stop copying: walk `env.get_mut(root)` -> `place::project_mut`,
/// which is `Arc::make_mut` per hop (O(depth), in place whenever the path is
/// uniquely owned), and mutate the leaf where it lives. Value semantics are
/// unchanged — `Arc::make_mut` still deep-copies a genuinely aliased container
/// before touching it, so a second live binding never observes the write.
///
/// Same argument discipline as the identifier and `obj.field` paths
/// (MECALL-OWNED): arguments are evaluated FIRST, while the receiver is still in
/// place, and only then is the leaf re-read for mutation.
///
/// Returns `Ok(None)` when the shape does not apply — a bare-identifier receiver,
/// a root that lives only in MODULE_GLOBALS (not a place), a frozen or packed-byte
/// leaf, a non-mutating method — leaving the caller on its previous path.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_place_mutation_in_place(
    receiver: &Expr,
    method: &str,
    args: &[simple_parser::ast::Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    use super::super::place;

    // Cheap discriminant guard first: only a projection chain can be a place with
    // a non-empty projection list, and `resolve_place` allocates a `Vec` and
    // evaluates index expressions. Everything else (identifiers, call results,
    // literals) is rejected without touching `env`.
    if !matches!(
        receiver,
        Expr::FieldAccess { .. } | Expr::Index { .. } | Expr::TupleIndex { .. } | Expr::ForceUnwrap(_)
    ) {
        return Ok(None);
    }
    // NB: for a receiver this kernel DECLINES, the caller's own `resolve_place`
    // runs again, so a side-effecting index expression is evaluated once more
    // than before. The branches below already re-evaluate the index on each of
    // their own fallthrough paths (the Index branch re-enters `evaluate_expr` on
    // the whole call for a scalar element), so this is the same pre-existing
    // class, and every in-tree index expression is pure.
    let Some(target) = place::resolve_place(receiver, env, functions, classes, enums, impl_methods)? else {
        return Ok(None);
    };
    // A bare identifier keeps its own fast paths: they additionally re-seed a
    // module-global receiver, reject `const` bindings and handle packed bytes.
    if target.projections.is_empty() {
        return Ok(None);
    }
    // Field hops through reference-semantics `class` instances
    // (`self.store.items.push(x)`): the place walk cannot step through a
    // `ClassInstance` lock, so this shape used to fall to the copy path
    // (read the array, mutate a copy, `write_place` it back) -- O(len) per push.
    // Mutate the array where it lives, under the owning instance's lock, as the
    // single-hop `try_field_array_mutation_in_place` does.
    if !is_span_mutator(method) && ARRAY_MUTATING_METHODS.contains(&method) {
        if let Some((instance, field)) = class_hop_leaf(env, &target) {
            let is_array = instance.field_mut(&field, |v| matches!(v, Value::Array(_) | Value::ByteArray(_)));
            if is_array == Some(true) {
                let field_ty = classes
                    .get(instance.class())
                    .and_then(|owner| owner.fields.iter().find(|f| f.name == field))
                    .map(|f| f.ty.clone());
                let (item, idx, second) =
                    eval_array_mutator_args(method, args,
                        crate::interpreter::numeric_array::static_kind(receiver, env, functions, classes)
                            .and_then(|kind| kind.scalar_element()),
                        env, functions, classes, enums, impl_methods)?;
                let to_element = |value| {
                    crate::interpreter::coerce_to_array_element_type(
                        field_ty.as_ref(),
                        matches!(method, "extend" | "merge"),
                        value,
                    )
                };
                let (item, second) = (item.map(&to_element), second.map(&to_element));
                let mutated = instance.field_mut(&field, |v| match v {
                    Value::Array(arc) => {
                        let vec = Arc::make_mut(arc);
                        Some(
                            apply_array_mutation_on_data(method, vec, item, idx, second)
                                .map(|popped| popped.unwrap_or_else(|| Value::Array(Arc::clone(arc)))),
                        )
                    }
                    slot @ Value::ByteArray(_) => {
                        let Value::ByteArray(arc) = slot else { unreachable!() };
                        match apply_byte_array_mutation_in_place(method, Arc::make_mut(arc), item, idx, second) {
                            Ok((elem_res, Some(widened))) => {
                                *slot = widened;
                                Some(Ok(elem_res.unwrap_or_else(|| slot.clone())))
                            }
                            Ok((elem_res, None)) => {
                                let new_val = Value::ByteArray(Arc::clone(arc));
                                Some(Ok(elem_res.unwrap_or(new_val)))
                            }
                            Err(e) => Some(Err(e)),
                        }
                    }
                    _ => None,
                });
                return match mutated {
                    Some(Some(result)) => result.map(Some),
                    _ => Ok(None),
                };
            }
        }
    }
    // Decide the arm from a READ-ONLY peek: a peek that bails must not have paid
    // a copy-on-write isolation on the way in.
    let kind = match place::place_slot_ref(env, &target) {
        // `write_span` takes four operands and has its own path.
        Some(Value::Array(_) | Value::ByteArray(_)) if method == "write_span" => PlaceMutation::WriteSpan,
        // `fill_span` takes three operands and has its own path.
        Some(Value::Array(_) | Value::ByteArray(_)) if method == "fill_span" => PlaceMutation::FillSpan,
        Some(Value::Array(_)) if ARRAY_MUTATING_METHODS.contains(&method) => PlaceMutation::Array,
        Some(Value::ByteArray(_)) if ARRAY_MUTATING_METHODS.contains(&method) => PlaceMutation::ByteArray,
        Some(Value::Dict(_)) if DICT_MUTATING_METHODS.contains(&method) => PlaceMutation::Dict,
        // The class name IS needed past the borrow here — the slot is re-read
        // after argument evaluation and must still hold an object of the same
        // class — so this one keeps its `clone()`. The resolution rides along so
        // the executor does not probe the method table a second time.
        Some(Value::Object { class, fields }) => match resolve_object_method(classes, impl_methods, class, fields, method) {
            Some(resolved) => PlaceMutation::Object(class.clone(), resolved),
            None => return Ok(None),
        },
        other => {
            if let Some(v) = other {
                crate::interpreter::place::classinstance_tripwire("patterns::place_method_mutation", v);
            }
            return Ok(None);
        }
    };

    let result = match kind {
        PlaceMutation::Array => {
            let list_ty = crate::interpreter::resolve_assign_slot_type(receiver, env, classes);
            let bytes = crate::interpreter::numeric_array::is_byte_list_field(receiver, env, functions, classes);
            let element = if bytes {
                None
            } else {
                crate::interpreter::numeric_array::static_kind(receiver, env, functions, classes)
                    .and_then(|kind| kind.scalar_element())
            };
            let (item, idx, second) =
                eval_array_mutator_args(method, args, element, env, functions, classes, enums, impl_methods)?;
            if bytes {
                check_byte_list_extend(method, &item)?;
            }
            let to_element = |value| {
                crate::interpreter::coerce_to_array_element_type(
                    list_ty.as_ref(),
                    matches!(method, "extend" | "merge"),
                    value,
                )
            };
            let (item, second) = (item.map(&to_element), second.map(&to_element));
            // Re-read after argument evaluation: an argument may have replaced the
            // leaf or the root, in which case the shape no longer applies and the
            // caller's previous path re-evaluates the arguments — the same
            // accepted re-evaluation `try_field_array_mutation_in_place` has.
            let Some(Value::Array(arc)) = place::place_slot_mut(env, &target) else {
                return Ok(None);
            };
            note_place_mutation(arc.len(), Arc::strong_count(arc));
            let popped = {
                let vec = Arc::make_mut(arc);
                apply_array_mutation_on_data(method, vec, item, idx, second)?
            };
            // Hand the (already-mutated) Arc back as the expression result — an
            // O(1) refcount bump — except for `pop`/`remove`, whose result is the
            // ELEMENT.
            let new_array_val = Value::Array(Arc::clone(arc));
            popped.unwrap_or(new_array_val)
        }
        PlaceMutation::WriteSpan => {
            // Operands are evaluated once, in order, before the leaf is re-read
            // -- the same discipline as the local-identifier `write_span` path
            // (`handle_method_call_with_self_update`). The functional fallback
            // this replaces deep-copied the WHOLE destination twice per call
            // (`arr.to_vec()` in the collections arm, then `arr.clone()` in the
            // self-update tail): 2 x 506 MB per scanline for a 3840x2160
            // framebuffer. `Arc::make_mut` mutates in place when the leaf is
            // uniquely owned and clones otherwise -- including a same-array
            // `xs.write_span(xs, ...)`, whose src operand holds a second strong
            // ref -- so the memmove-style overlap semantics are unchanged.
            // `array_write_span` validates every operand before it writes, so a
            // rejected call leaves the destination's contents untouched.
            let src = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mut ints = [-1i64, -1, 0];
            for (slot, (arg_i, dflt)) in ints.iter_mut().zip([(1usize, -1i64), (2, -1), (3, 0)]) {
                *slot = match args.get(arg_i) {
                    Some(a) => evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)?
                        .as_int()
                        .unwrap_or(dflt),
                    None => dflt,
                };
            }
            match place::place_slot_mut(env, &target) {
                Some(Value::Array(arc)) => {
                    note_place_mutation(arc.len(), Arc::strong_count(arc));
                    let written = super::super::interpreter_method::collections::array_write_span(
                        Arc::make_mut(arc),
                        &src,
                        ints[0],
                        ints[1],
                        ints[2],
                    )?;
                    Value::Int(written)
                }
                // Packed `[u8]` leaf (`self.scratch.write_span(...)`): written in
                // place, or widened to boxed values when the source span holds a
                // non-`u8` element -- the same elements a boxed leaf would hold.
                Some(slot @ Value::ByteArray(_)) => {
                    let Value::ByteArray(arc) = slot else { unreachable!("matched ByteArray") };
                    note_place_mutation(arc.len(), Arc::strong_count(arc));
                    let written = super::super::interpreter_method::collections::byte_array_write_span(
                        Arc::make_mut(arc),
                        &src,
                        ints[0],
                        ints[1],
                        ints[2],
                    )?;
                    match written {
                        super::super::interpreter_method::collections::ByteSpanWrite::InPlace(count) => Value::Int(count),
                        super::super::interpreter_method::collections::ByteSpanWrite::Widened(values, count) => {
                            *slot = Value::array(values);
                            Value::Int(count)
                        }
                    }
                }
                _ => return Ok(None),
            }
        }
        PlaceMutation::FillSpan => {
            // Same discipline as `WriteSpan`: operands evaluated once, in order,
            // then the leaf is re-read and filled through `Arc::make_mut`, so a
            // secret buffer held in a field (`self.key.fill_span(0, n, 0u8)`) is
            // wiped on the caller's exclusive storage and never through a raw
            // pointer into a shared allocation.
            let list_ty = crate::interpreter::resolve_assign_slot_type(receiver, env, classes);
            let (dst_off, count, value) = super::super::interpreter_method::collections::eval_fill_span_args(
                args, env, functions, classes, enums, impl_methods,
            )?;
            let value = crate::interpreter::coerce_to_array_element_type(list_ty.as_ref(), false, value);
            match place::place_slot_mut(env, &target) {
                Some(Value::Array(arc)) => {
                    note_place_mutation(arc.len(), Arc::strong_count(arc));
                    let written = super::super::interpreter_method::collections::array_fill_span(
                        Arc::make_mut(arc),
                        dst_off,
                        count,
                        &value,
                    )?;
                    Value::Int(written)
                }
                Some(slot @ Value::ByteArray(_)) => {
                    let Value::ByteArray(arc) = slot else { unreachable!("matched ByteArray") };
                    note_place_mutation(arc.len(), Arc::strong_count(arc));
                    let written = super::super::interpreter_method::collections::byte_array_fill_span(
                        Arc::make_mut(arc),
                        dst_off,
                        count,
                        &value,
                    )?;
                    match written {
                        super::super::interpreter_method::collections::ByteSpanWrite::InPlace(count) => Value::Int(count),
                        super::super::interpreter_method::collections::ByteSpanWrite::Widened(values, count) => {
                            *slot = Value::array(values);
                            Value::Int(count)
                        }
                    }
                }
                _ => return Ok(None),
            }
        }
        PlaceMutation::ByteArray => {
            // `[u8]`-typed bindings, fields and nested lists (`[[u8]]`) are
            // packed. Mutate in place (copy-on-write when shared) and truncate
            // integer operands modulo 256 into `u8`, matching compiled `[u8]`.
            let (item, idx, second) =
                eval_array_mutator_args(method, args, None, env, functions, classes, enums, impl_methods)?;
            let Some(slot @ Value::ByteArray(_)) = place::place_slot_mut(env, &target) else {
                return Ok(None);
            };
            let Value::ByteArray(arc) = slot else { unreachable!("matched ByteArray") };
            note_place_mutation(arc.len(), Arc::strong_count(arc));
            let (elem_res, widened) =
                apply_byte_array_mutation_in_place(method, Arc::make_mut(arc), item, idx, second)?;
            if let Some(widened) = widened {
                *slot = widened;
                elem_res.unwrap_or_else(|| slot.clone())
            } else {
                let new_val = Value::ByteArray(Arc::clone(arc));
                elem_res.unwrap_or(new_val)
            }
        }
        PlaceMutation::Dict => {
            if let Some(Value::Dict(entries)) = place::place_slot_ref(env, &target) {
                if dict_member_is_callable(entries, method) {
                    return Ok(None);
                }
            }
            // Every operand is evaluated AND validated before the leaf is re-read,
            // so a rejected `merge` argument leaves the dict untouched exactly as
            // the functional path did. Behaviour mirrors
            // `interpreter_method/collections.rs::handle_dict_methods` arm for arm,
            // including `wrap_dict_entry` on the stored value and the fact that
            // `remove` yields the DICT (unlike `[T].remove`, which yields the
            // element).
            let (key_val, value, other) =
                eval_dict_mutator_args(method, args, env, functions, classes, enums, impl_methods)?;
            if let Some(Value::Dict(entries)) = place::place_slot_ref(env, &target) {
                // Mutating a module namespace copies its fns into a plain dict.
                crate::interpreter::interpreter_call::gate_module_namespace_handout(entries)?;
            }
            let Some(Value::Dict(entries)) = place::place_slot_mut(env, &target) else {
                return Ok(None);
            };
            note_place_mutation(entries.len(), Arc::strong_count(entries));
            apply_dict_mutation_in_place(method, Arc::make_mut(entries), key_val, value, other);
            Value::Dict(Arc::clone(entries))
        }
        PlaceMutation::Object(class, resolved) => {
            // MECALL-OWNED: arguments first (so `f(self.x)`-style operands still
            // see the receiver in place), then the object is MOVED out of its slot
            // so the callee owns it at refcount 1 and `self.f = v` inside the
            // method mutates without copying the field map.
            let arg_vals = evaluate_call_args(&resolved, args, env, functions, classes, enums, impl_methods)?;
            let Some(slot) = place::place_slot_mut(env, &target) else {
                return Ok(None);
            };
            if !matches!(slot, Value::Object { class: c, .. } if *c == class) {
                // An argument replaced the element; the shape no longer applies.
                return Ok(None);
            }
            let Value::Object { fields, .. } = std::mem::replace(slot, Value::Nil) else {
                unreachable!("matched as an Object immediately above")
            };
            note_place_mutation(0, 1);
            // Leaving `Value::Nil` behind on an `Err` is unobservable for the same
            // reason the identifier fast path gives: TryError unwinds to the
            // enclosing function boundary and every other CompileError aborts.
            let (call_result, updated_self) = exec_resolved_method_with_self_owned_values(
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
            let field_prefix: Option<Vec<String>> = target
                .projections
                .iter()
                .map(|p| match p {
                    place::Projection::Field(name) => Some(name.clone()),
                    _ => None,
                })
                .collect();
            if let Some(prefix) = field_prefix {
                crate::interpreter::interpreter_call::forward_receiver_replacements(env, target.root.as_ref(), &prefix);
            }
            let mut pending = Some(updated_self);
            if let Some(slot) = place::place_slot_mut(env, &target) {
                *slot = pending.take().expect("set immediately above");
            }
            if let Some(value) = pending {
                // The callee structurally changed the container the element lived
                // in, so the emptied slot is gone. Fall back to the generic
                // write-through, which can also CREATE a missing final projection.
                place::write_place(env, &target, value);
            }
            call_result
        }
    };

    // Keep MODULE_GLOBALS in step, exactly as the sibling paths do. `write_place`
    // does this itself; the arms above write through `place_slot_mut`, which
    // deliberately does not (it is also used on frame-local roots in hot loops).
    if !env.is_local(target.root.as_str()) {
        if let Some(updated) = env.get(target.root.as_str()).cloned() {
            sync_flat_global(target.root.as_str(), &updated);
        }
    }
    Ok(Some(result))
}

/// Record one place-receiver mutation, and the copy it cost when the leaf turned
/// out to be genuinely aliased (`Arc::make_mut` deep-copies that case, which is
/// the value semantics contract, not a defect).
fn note_place_mutation(len: usize, strong_count: usize) {
    crate::perf_counters::bump(&crate::perf_counters::PLACE_MUT_CALLS, 1);
    if crate::perf_counters::enabled() && strong_count > 1 {
        crate::perf_counters::bump(&crate::perf_counters::PLACE_MUT_COW_CLONES, 1);
        crate::perf_counters::bump(&crate::perf_counters::PLACE_MUT_COW_ELEMS_CLONED, len as u64);
    }
}

/// Handle method call on object with self-update tracking
/// Returns (result, optional_updated_self) where updated_self is the object with mutations
pub(crate) fn handle_method_call_with_self_update(
    value_expr: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Value, Option<(String, Value)>), CompileError> {
    // Statement-position `x->m(a)` reaches here from every block executor
    // (loop bodies, tail statements, closures); without this arm they fell
    // through to a plain method call and dropped the result.
    if let Expr::FunctionalUpdate { target, method, args } = value_expr {
        let update = handle_functional_update(target, method, args, env, functions, classes, enums, impl_methods)?;
        // Value position (`let y = x->m(a)`, tail, argument) yields the
        // updated place, matching `x = x.m(a)` followed by reading `x`.
        let value = match (&update, target.as_ref()) {
            (Some((_, v)), Expr::Identifier(_)) => v.clone(),
            _ => evaluate_expr(target, env, functions, classes, enums, impl_methods)?,
        };
        return Ok((value, update));
    }
    if let Expr::MethodCall { receiver, .. } = value_expr {
        if let Some(name) = crate::interpreter::expr::receiver_root_identifier(receiver) {
            crate::interpreter::interpreter_module::force_all_lazy_imports_for_private_global(
                name, env, functions, classes,
            )?;
            crate::interpreter::check_ambiguous_private_global(name, env)?;
            // A receiver named by a pending `use lazy` of this module loads
            // first, so `items.push(x)` writes the owner's storage.
            crate::interpreter::interpreter_module::force_lazy_import_bound_here(name, env, functions, classes)?;
            crate::interpreter::expr::refresh_stale_module_global_receiver(env, name);
        }
    }
    let out = handle_method_call_with_self_update_inner(value_expr, env, functions, classes, enums, impl_methods)?;
    // A bare `expect <subject>` statement (no matcher chained, so it is a plain
    // Call, not a MethodCall): outside any `it` there is no example end to judge
    // its provisional failure, so a falsy subject is fatal here.
    if let Expr::Call { callee, .. } = value_expr {
        if matches!(callee.as_ref(), Expr::Identifier(n) if n == "expect") {
            crate::interpreter::interpreter_call::finish_bare_expect_statement()?;
        }
    }
    // A mutating method call on a MODULE-GLOBAL receiver (`g.push(x)`) only ever
    // produced a `(name, new_value)` update for the caller to write into `env`.
    // But identifier READS of a non-local name prefer MODULE_GLOBALS over `env`
    // (interpreter/expr/literals.rs), so the mutation was invisible to every
    // later read — notably a `while g.len() < n:` condition, which then never
    // terminated and grew the vec by doubling until the allocator aborted.
    // Assignment (`g = v`) and indexed store (`g[i] = x`) never had this
    // problem because they sync through `place.rs::sync_module_global`; this
    // gives the method-call path the same write-through, at one thread-local
    // `contains_key` per actual mutation (no cost on the read path).
    // doc/08_tracking/bug/native_build_worker_oom_global_array_len_stale_in_while_2026-08-18.md
    // A frame-LOCAL that merely shares its name with a module global must not
    // be written through: `var arm_body_flat: [i64]` in parser_stmts.spl
    // shadowed the `[text]` global of the same name in decl_nodes.spl, and the
    // write-through turned the global into ints -> `method split not found on
    // type i64` while parsing driver.spl (2026-08-21 stage-1 build).
    if let (_, Some((ref name, ref new_value))) = out {
        if env.is_local(name.as_str()) {
            return Ok(out);
        }
        sync_flat_global(name.as_str(), new_value);
        if env.scope_released() {
            env.refresh_scope(crate::interpreter::owned_globals_snapshot());
        }
    }
    Ok(out)
}

/// Write a module global the caller has already identified by name, WITHOUT
/// invalidating every cached call-env template.
///
/// A plain `borrow_mut()` on either generation-tracked store bumps the
/// module-globals generation, which drops every owned-env template and forces
/// a full rebuild (clone of the owner module env + re-resolution of every
/// import) on the next call. Interpreted parsing does these write-backs
/// constantly, so the bumps -- not the misses -- were the wall: 165k rebuilds
/// in a single `lint` of driver_types.spl. Since the (owner, name) pair is
/// known here, the write is recorded instead, and the cache patches just that
/// name. Both stores are kept in step so a later rebuild cannot resurrect the
/// pre-write value. An unknown executing module is the entry script, whose
/// store is `"<entry>"`.
pub(crate) fn sync_flat_global(name: &str, value: &Value) {
    // No executing module = the entry script's own top-level code (incl. a
    // spec `it` block), whose functions own the `"<entry>"` store. Follow an
    // explicit or glob import binding when the executing module does not own
    // `name` itself so top-level writes to listed/aliased imported globals
    // reach the defining module's store.
    let owner = crate::interpreter::CURRENT_EXEC_MODULE
        .with(|cell| cell.borrow().clone())
        .unwrap_or_else(|| std::sync::Arc::from("<entry>"));
    let (target_owner, target_name) = if crate::interpreter::owned_global(&owner, name).is_some() {
        (owner, name.to_string())
    } else if let Some((bound_owner, bound_name)) = crate::interpreter::owner_bindings(&owner)
        .and_then(|b| b.get(name).map(std::borrow::Cow::into_owned))
    {
        (bound_owner, bound_name)
    } else {
        (owner, name.to_string())
    };
    let owned_present = crate::interpreter::owned_global(&target_owner, &target_name).is_some();
    let flat_present = crate::interpreter::MODULE_GLOBALS.with(|cell| cell.borrow().contains_key(name));
    if !flat_present && !owned_present {
        return;
    }
    crate::interpreter::MODULE_GLOBALS.with(|cell| {
        let mut globals = cell.borrow_mut();
        globals.insert(name.to_string(), value.clone());
        if target_name != name && globals.contains_key(&target_name) {
            globals.insert(target_name.clone(), value.clone());
        }
    });
    // `create == false`: only a name already global in that store is written.
    crate::interpreter::set_owned_global(&target_owner, &target_name, value.clone(), false);
}

/// Park the global stores' copies of a module-global array and drop the frame's
/// store snapshot so the frame's Arc becomes uniquely owned before an in-place
/// mutation. Returns whether anything was parked; the caller MUST follow with
/// `sync_flat_global` + `refresh_scope` (normal path via
/// `handle_method_call_with_self_update`, error path explicitly).
pub(crate) fn release_global_aliases(name: &str, env: &mut Env) -> bool {
    if env.is_local(name) {
        return false;
    }
    let present = crate::interpreter::MODULE_GLOBALS.with(|cell| cell.borrow().contains_key(name));
    if !present {
        return false;
    }
    // Promote the binding into the frame overlay FIRST: once the snapshot is
    // gone the name is no longer resolvable through the scope.
    if env.get_mut(name).is_none() {
        return false;
    }
    env.release_scope();
    crate::interpreter::MODULE_GLOBALS.with(|cell| {
        cell.borrow_mut().insert(name.to_string(), Value::Nil);
    });
    // Same owner resolution as `sync_flat_global`, which re-publishes into
    // `"<entry>"` when no module is executing (the entry script's top-level
    // code, incl. a spec `it` block). Not parking that store left it pinning
    // the Arc, so every top-level `g.push(x)` deep-copied the whole array.
    let owner = current_exec_owner();
    crate::interpreter::set_owned_global(&owner, name, Value::Nil, false);
    true
}

/// The store owner of the executing code: the current module, or `"<entry>"`
/// for the entry script's own top-level code.
fn current_exec_owner() -> std::sync::Arc<str> {
    crate::interpreter::CURRENT_EXEC_MODULE
        .with(|cell| cell.borrow().clone())
        .unwrap_or_else(|| std::sync::Arc::from("<entry>"))
}

/// True when `name` is a non-local global that the executing module owns
/// under the same name — the only binding `release_global_aliases` +
/// `sync_flat_global` park and re-publish exactly.
pub(crate) fn owns_global_binding(name: &str, env: &Env) -> bool {
    if env.is_local(name) {
        return false;
    }
    match env.global_binding(name) {
        Some((owner, source_name)) => source_name == name && owner == current_exec_owner(),
        None => false,
    }
}

/// True when `method` on `class` is declared `me` (a mutating method).
/// Missing class or method resolves to false: an unknown method cannot
/// justify writing a chain result back into the receiver variable.
fn method_is_me(
    classes: &HashMap<String, Arc<ClassDef>>,
    impl_methods: &ImplMethods,
    class: &str,
    method: &str,
) -> bool {
    if let Some(class_def) = classes.get(class) {
        if let Some(idx) = lookup_class_method_index(class_def, class, method) {
            return class_def.methods[idx].is_me_method;
        }
    }
    if let Some(methods) = impl_methods.get(class) {
        if let Some(idx) = lookup_impl_method_index(methods, class, method) {
            return methods[idx].is_me_method;
        }
    }
    false
}

fn handle_method_call_with_self_update_inner(
    value_expr: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Value, Option<(String, Value)>), CompileError> {
    if let Expr::MethodCall {
        receiver,
        method,
        args,
        generic_args,
    } = value_expr
    {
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
            return Ok((presence, None));
        }
        if let Some(default_arr) = crate::interpreter::expr::try_eval_array_repeat_default(
            receiver,
            method,
            args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )? {
            return Ok((default_arr, None));
        }
        let _pending_generics =
            crate::interpreter::push_method_call_generics_with_method(receiver, method, generic_args);
        let _clear_expected_target = crate::interpreter::push_expected_target_type(None);
        // BDD negation link in STATEMENT position: `expect(x).not_().to_be_none()`.
        // The nested-call recursion below would otherwise evaluate
        // `expect(x).not_()` as an ordinary call (dispatching to a stdlib
        // `not_` on the bare subject) and never run the negated matcher.
        // Mirrors the expression-position check in interpreter/expr/calls.rs.
        if method.starts_with("to") {
            if let Some((expect_call, true)) = crate::interpreter::interpreter_method::peel_bdd_matcher_receiver(receiver) {
                let result = crate::interpreter::interpreter_method::evaluate_negated_bdd_matcher(
                    expect_call,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                return Ok((result, None));
            }
        }
        // Handle nested method calls like self.advance().unwrap()
        // The receiver itself might be a method call that mutates an object
        if let Expr::MethodCall {
            method: inner_method, ..
        } = receiver.as_ref()
        {
            // Recursively handle the inner method call first
            let (inner_result, inner_update) =
                handle_method_call_with_self_update(receiver, env, functions, classes, enums, impl_methods)?;

            // Make an inner self-mutation visible in the REAL env before
            // dispatching the outer call: both so the outer call's own
            // arguments can observe it, and so the write-back path just below
            // (for the outer call's OWN mutable arguments) lands in the
            // caller's actual scope rather than a throwaway clone.
            if let Some((ref obj_name, ref new_self)) = inner_update {
                env.insert(obj_name.clone(), new_self.clone());
            }

            // Receiver-returning array mutator chain (`a.push(2).push(3)`,
            // `r.items.push(2).push(3)`): the inner mutator already mutated the
            // root place and returned it, so apply the outer mutator directly
            // to that same place instead of a throwaway clone.
            if ARRAY_MUTATING_METHODS.contains(&method.as_str())
                && matches!(inner_result, Value::Array(_) | Value::ByteArray(_))
            {
                if let Some(place_base) = chained_array_mutator_place(receiver) {
                    let rewritten = Expr::MethodCall {
                        receiver: Box::new(place_base.clone()),
                        method: method.clone(),
                        args: args.clone(),
                        generic_args: generic_args.clone(),
                    };
                    return handle_method_call_with_self_update(
                        &rewritten,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    );
                }
            }

            // Object receiver whose class defines `method`: dispatch through
            // the owned-values path, which evaluates the outer call's
            // arguments in the REAL `env` and writes any mutated
            // Array/Dict/Object/Tuple identifier argument back into it —
            // exactly like a plain `x.method(buf)` call does. Without this,
            // a chained MethodCall receiver (`Type.of(x).store(buf)`) is a
            // temporary with no caller storage of its own, so the fallback
            // below (eval args to Values, `call_method_on_value` against a
            // CLONED env) silently drops any mutation the callee makes to a
            // non-self reference-typed argument such as `buf`. See
            // doc/08_tracking/bug/bytebuffer_struct_param_mutation_not_persisted_2026-09-01.md.
            if let Value::Object { class, fields } = &inner_result {
                if let Some(resolved) = resolve_object_method(classes, impl_methods, class, fields, method) {
                    let eval_args = evaluate_call_args(&resolved, args, env, functions, classes, enums, impl_methods)?;
                    // The chain threads one mutable identity only when the
                    // inner `me` returned its own self (same field storage) and
                    // the outer call is `me` too. A `me` that returns a NEW
                    // object of the same class is a pure result: the outer call
                    // acts on that temporary and must not reach the root. Both
                    // earlier gates got this wrong by comparing classes and
                    // writing the outer RESULT into the root binding.
                    // doc/08_tracking/bug/hir_register_imported_symbol_inner_self_bound_to_bool_2026-09-01.md
                    // doc/08_tracking/bug/chained_method_call_writes_result_back_into_receiver_variable_2026-08-31.md
                    // doc/08_tracking/bug/smux_native_provider_lane_blocked_on_windows_seed_2026-10-31.md
                    let threaded_root = inner_update.as_ref().and_then(|(obj_name, inner_self)| match inner_self {
                        Value::Object {
                            class: inner_class,
                            fields: self_fields,
                        } if Arc::ptr_eq(self_fields, fields)
                            && method_is_me(classes, impl_methods, inner_class, inner_method)
                            && method_is_me(classes, impl_methods, inner_class, method) =>
                        {
                            Some(obj_name.clone())
                        }
                        _ => None,
                    });
                    let (outer_result, updated_outer_self) = exec_resolved_method_with_self_owned_values(
                        &resolved,
                        &eval_args,
                        args,
                        class,
                        Arc::clone(fields),
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    if let Some(obj_name) = threaded_root {
                        return Ok((outer_result, Some((obj_name, updated_outer_self))));
                    }
                    return Ok((outer_result, inner_update));
                }
            }

            if let Value::ClassInstance(instance) = &inner_result {
                // Reference-semantics `class` returned by a method call
                // (`p.ring().fill(b)`): dispatch on the REAL `env` (not the
                // throwaway `working_env` clone below), so mutations written
                // into array/dict/struct arguments persist in the caller.
                let class_name = instance.class().to_string();
                let mut self_fields = HashMap::new();
                self_fields.insert("self".to_string(), inner_result.clone());
                let self_fields = Arc::new(self_fields);
                if let Some(outer_result) = crate::interpreter::find_and_exec_method(
                    method,
                    args,
                    &class_name,
                    &self_fields,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok((outer_result, inner_update));
                }
                let global_impl: Option<Arc<FunctionDef>> = crate::interpreter::GLOBAL_IMPL_METHODS.with(|cell| {
                    cell.borrow()
                        .get(class_name.as_str())
                        .and_then(|ms| ms.iter().find(|m| m.name == *method).cloned())
                });
                if let Some(method_def) = global_impl {
                    let outer_result = crate::interpreter::interpreter_call::exec_function(
                        method_def.as_ref(),
                        args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                        Some((class_name.as_str(), &self_fields)),
                    )?;
                    return Ok((outer_result, inner_update));
                }
            }

            // Fallback for non-Object receivers (e.g. a chain ending in a
            // string/array/dict method): evaluate into Values and call
            // through the plain (non-write-back) dispatcher. `working_env` is
            // a clone here on purpose — these receiver kinds have no
            // reference-typed caller storage to write back into.
            let mut working_env = if let Some((ref obj_name, ref new_self)) = inner_update {
                let mut temp_env = env.clone();
                temp_env.insert(obj_name.clone(), new_self.clone());
                temp_env
            } else {
                env.clone()
            };

            // Lazy `.unwrap_or(default)` on a chained receiver (`val a =
            // xs.first().unwrap_or(f())`): match `evaluate_method_call` by
            // skipping evaluation of `default` when `inner_result` is present.
            if method == "unwrap_or" && args.len() == 1 {
                let present = match &inner_result {
                    Value::Nil => None,
                    Value::Enum {
                        enum_name,
                        variant,
                        payload,
                    } if enum_name == "Option" => {
                        if variant == "Some" {
                            Some(payload.as_deref().cloned().unwrap_or(Value::Nil))
                        } else {
                            None
                        }
                    }
                    Value::Enum {
                        enum_name,
                        variant,
                        payload,
                    } if enum_name == "Result" => {
                        if variant == "Ok" {
                            Some(payload.as_deref().cloned().unwrap_or(Value::Nil))
                        } else {
                            None
                        }
                    }
                    other => Some(other.clone()),
                };
                let outer_result = match present {
                    Some(v) => v,
                    None => evaluate_expr(&args[0].value, &mut working_env, functions, classes, enums, impl_methods)?,
                };
                return Ok((outer_result, inner_update));
            }

            // Now call the outer method on the inner result
            // Evaluate the arguments first
            let mut eval_args = Vec::new();
            let mut has_callable = false;
            for arg in args {
                let val = evaluate_expr(&arg.value, &mut working_env, functions, classes, enums, impl_methods)?;
                if matches!(
                    val,
                    Value::Lambda { .. }
                        | Value::BlockClosure { .. }
                        | Value::Function { .. }
                        | Value::NativeFunction(_)
                ) {
                    has_callable = true;
                }
                eval_args.push(val);
            }
            if has_callable {
                if env.nonlocal_overlay_len() != 0 {
                    crate::interpreter::interpreter_call::publish_before_block_clone(env);
                }
                if working_env.nonlocal_overlay_len() != 0 {
                    crate::interpreter::interpreter_call::publish_before_block_clone(&mut working_env);
                }
            }

            // Call the method on the inner_result value
            let outer_result = call_method_on_value_with_args(
                inner_result.clone(),
                method,
                &eval_args,
                Some(args),
                &mut working_env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;

            // No user method was resolved, so only the inner update can apply.
            return Ok((outer_result, inner_update));
        }

        // Projection chain rooted at a call result (`k.held().r.bump()`,
        // `k.held().rs[0].bump()`, `k.held().xs.push(4)`): a class instance
        // returned by a call is a reference, so its fields and indexed elements
        // are live places. Evaluate the call root ONCE, bind it to a unique
        // hidden local, run the rewritten call through this dispatcher (which
        // writes back into the shared ClassInstance cell in place), and remove
        // the hidden local. For non-ClassInstance temporaries, the root is still
        // evaluated once and any temporary mutation is discarded with the local.
        if matches!(
            receiver.as_ref(),
            Expr::FieldAccess { .. } | Expr::Index { .. } | Expr::TupleIndex { .. } | Expr::ForceUnwrap(_)
        ) {
            fn call_root_of(expr: &Expr) -> &Expr {
                match expr {
                    Expr::FieldAccess { receiver, .. }
                    | Expr::Index { receiver, .. }
                    | Expr::TupleIndex { receiver, .. } => call_root_of(receiver),
                    Expr::ForceUnwrap(inner) => call_root_of(inner),
                    other => other,
                }
            }
            fn replace_call_root(expr: &Expr, name: &str) -> Expr {
                match expr {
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
            let root = call_root_of(receiver);
            if matches!(root, Expr::Call { .. } | Expr::MethodCall { .. }) {
                let (root_val, root_update) = if matches!(root, Expr::MethodCall { .. }) {
                    let (val, upd) =
                        handle_method_call_with_self_update(root, env, functions, classes, enums, impl_methods)?;
                    if let Some((ref obj_name, ref new_self)) = upd {
                        env.insert(obj_name.clone(), new_self.clone());
                        if !env.is_local(obj_name) {
                            crate::interpreter::place::sync_module_global(env, obj_name);
                        }
                    }
                    (val, upd)
                } else {
                    (
                        evaluate_expr(root, env, functions, classes, enums, impl_methods)?,
                        None,
                    )
                };
                thread_local! {
                    static CALL_ROOT_SEQ: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
                }
                let seq = CALL_ROOT_SEQ.with(|c| {
                    let id = c.get().wrapping_add(1);
                    c.set(id);
                    id
                });
                let tmp_name = format!("\u{0}call_root_{seq}");
                env.insert(tmp_name.clone(), root_val);
                let rewritten = Expr::MethodCall {
                    receiver: Box::new(replace_call_root(receiver, &tmp_name)),
                    method: method.clone(),
                    args: args.clone(),
                    generic_args: generic_args.clone(),
                };
                let call_res =
                    handle_method_call_with_self_update(&rewritten, env, functions, classes, enums, impl_methods);
                env.remove(&tmp_name);
                let (result, inner_upd) = call_res?;
                let final_upd = match inner_upd {
                    Some((name, _)) if name == tmp_name => root_update,
                    Some(other) => Some(other),
                    None => root_update,
                };
                return Ok((result, final_upd));
            }
        }

        // Ownership-gated in-place fast path for `obj.field.push(x)` &c.
        //
        // Without this, `self.xs.push(v)` fell through to the general PLACE
        // receiver path at the bottom of this function, which resolves the
        // place by COPYING the field value into a temp, mutating the copy, and
        // rebuilding the root — so the array Arc was aliased (object + temp)
        // and `Arc::make_mut` deep-copied the whole backing `Vec` on EVERY
        // push. Measured on a 2,000-push loop: 1,321 distinct backing buffers,
        // i.e. O(N^2) accumulation into any struct field. The identifier
        // receiver (`xs.push(v)`) never had this problem (3 buffers) because it
        // mutates through the single owner in the env slot.
        //
        // `interpreter/expr/calls.rs` already had exactly this fast path, but
        // it is downstream of here and was therefore unreachable for any
        // statement routed through `handle_method_call_with_self_update` (a
        // bare expression statement, a `val x = obj.f.pop()` initializer, a
        // loop body). This reuses that same helper, so there is one kernel and
        // no new semantics: the helper evaluates arguments first, re-reads the
        // receiver through `env.get_mut`, and mutates via `Arc::make_mut`, so a
        // genuinely aliased array still deep-copies exactly as before and value
        // semantics are preserved.
        //
        // The helper only fires when the receiver resolves through `env` to an
        // Object with an Array-valued field, so a receiver that lives only in
        // MODULE_GLOBALS falls through untouched. When the name lives in BOTH,
        // the module-global copy is written through here, exactly as
        // `handle_method_call_with_self_update` does for the identifier shape.
        if let Expr::FieldAccess {
            receiver: parent_receiver,
            field,
        } = receiver.as_ref()
        {
            if let Expr::Identifier(parent_name) = parent_receiver.as_ref() {
                if let Some(result) = try_field_array_mutation_in_place(
                    parent_name,
                    field,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    if !env.is_local(parent_name.as_str()) {
                        if let Some(updated) = env.get(parent_name.as_str()).cloned() {
                            sync_flat_global(parent_name.as_str(), &updated);
                        }
                    }
                    return Ok((result, None));
                }
            }
        }

        // Handle FieldAccess receivers: self.data.method()
        // When calling a mutating method on a nested object field, we need to:
        // 1. Get the parent object
        // 2. Get the field value
        // 3. Call the method on the field (with self-update tracking)
        // 4. Update the parent's field with the mutated value
        // 5. Update the parent in env
        if let Expr::FieldAccess {
            receiver: parent_receiver,
            field,
        } = receiver.as_ref()
        {
            if let Expr::Identifier(parent_name) = parent_receiver.as_ref() {
                // MECALL-OWNED (2026-08-22): `self.symbols.define(..)` shape. When the
                // field holds an Object whose class has the method, move the field
                // OUT of the parent (unique parent map => no clone at all; a shared
                // parent map is shallow-copied, which is the value-semantics rule),
                // run the method on the owned Arc, and store the updated self back.
                // The generic path below cloned the field, so every dict write inside
                // the callee deep-copied that dict (linear in the symbol table).
                let owned_field_call = match env.get(parent_name) {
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
                    let taken = match env.get_mut(parent_name) {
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
                        crate::interpreter::interpreter_call::forward_receiver_replacements(
                            env,
                            parent_name,
                            std::slice::from_ref(field),
                        );
                        if let Some(Value::Object {
                            fields: parent_fields, ..
                        }) = env.get_mut(parent_name)
                        {
                            Arc::make_mut(parent_fields).insert(field.clone(), updated_field);
                        }
                        if let Some(updated_parent) = env.get(parent_name).cloned() {
                            return Ok((result, Some((parent_name.clone(), updated_parent))));
                        }
                        return Ok((result, None));
                    }
                }
                // Get parent object
                if let Some(Value::Object {
                    class: parent_class,
                    mut fields,
                }) = env.get(parent_name).cloned()
                {
                    // Get the field value - for Object field values, use find_and_exec_method_with_self
                    // to properly execute the method and get the updated self.
                    // For non-Object field values, fall through to regular evaluation.
                    if let Some(Value::Object {
                        class: field_class,
                        fields: field_fields,
                    }) = fields.get(field).cloned().as_ref()
                    {
                        if let Some((result, updated_field)) = find_and_exec_method_with_self(
                            method,
                            args,
                            field_class,
                            field_fields,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )? {
                            // Update the field in parent with the mutated nested object
                            crate::interpreter::interpreter_call::forward_receiver_replacements(
                                env,
                                parent_name,
                                std::slice::from_ref(field),
                            );
                            Arc::make_mut(&mut fields).insert(field.clone(), updated_field);

                            // Create updated parent
                            let updated_parent = Value::Object {
                                class: parent_class.clone(),
                                fields,
                            };

                            // Return result and update instruction for parent
                            return Ok((result, Some((parent_name.clone(), updated_parent))));
                        }
                    }
                }
            }
        }

        // Single in-place kernel for every remaining place receiver:
        // `self.inner.xs.push(x)`, `rows[i].push(x)`, `self.rows[r].push(x)`,
        // `self.d.insert(k, v)`, `arr[i].inc()`. It mutates the leaf where it
        // lives instead of evaluating the receiver to a copy and rebuilding the
        // root, which was O(container) per call — quadratic list/dict building on
        // every shape deeper than one hop. The two branches below stay as the
        // fallback for everything it declines (a MODULE_GLOBALS-only root is not a
        // place; frozen and packed-byte leaves; non-mutating methods).
        if let Some(result) =
            try_place_mutation_in_place(receiver, method, args, env, functions, classes, enums, impl_methods)?
        {
            return Ok((result, None));
        }

        // Handle `arr[i].method()` — Index receiver write-back (bug #28).
        // When the receiver is `Expr::Index { receiver: arr_expr, index }` where
        // `arr_expr` is a plain identifier, evaluate the index, extract the element,
        // run the method with self-update tracking, then write the element back into
        // the array and update the binding (and MODULE_GLOBALS if present).
        if let Expr::Index {
            receiver: arr_expr,
            index: idx_expr,
        } = receiver.as_ref()
        {
            if let Expr::Identifier(arr_name) = arr_expr.as_ref() {
                // Evaluate the index expression to a concrete integer.
                let idx_val = evaluate_expr(idx_expr, env, functions, classes, enums, impl_methods)?;
                let idx = match &idx_val {
                    Value::Int(i) => *i,
                    Value::UInt { value, .. } => *value as i64,
                    _ => {
                        // Non-integer index — fall through to regular evaluation.
                        let result = evaluate_expr(value_expr, env, functions, classes, enums, impl_methods)?;
                        return Ok((result, None));
                    }
                };

                // Get the array from the environment (or MODULE_GLOBALS).
                let arr_val = env
                    .get(arr_name)
                    .cloned()
                    .or_else(|| MODULE_GLOBALS.with(|cell| cell.borrow().get(arr_name).cloned()));

                if let Some(Value::Array(arr)) = arr_val {
                    let len = arr.len() as i64;
                    let real_idx = if idx < 0 { len + idx } else { idx };
                    if real_idx >= 0 && real_idx < len {
                        let elem = arr.get_value(real_idx as usize).expect("index checked against len");
                        match elem {
                            Value::Object {
                                class: obj_class,
                                fields: obj_fields,
                            } => {
                                if let Some((result, updated_elem)) = find_and_exec_method_with_self(
                                    method,
                                    args,
                                    &obj_class,
                                    &obj_fields,
                                    env,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                )? {
                                    // Write updated element back into the array.
                                    let mut new_arr = (*arr).clone();
                                    new_arr[real_idx as usize] = updated_elem;
                                    let new_arr_val = Value::array(new_arr);
                                    // Update local env.
                                    env.insert(arr_name.clone(), new_arr_val.clone());
                                    // Sync to MODULE_GLOBALS if this variable lives there.
                                    sync_flat_global(arr_name.as_ref(), &new_arr_val);
                                    return Ok((result, Some((arr_name.clone(), new_arr_val))));
                                }
                            }
                            Value::Array(ref inner_arr) => {
                                // Inner array (e.g. outer[0].push(x)): use a temp variable so
                                // evaluate_method_call_with_self_update can track the mutation.
                                let temp_var = format!("__indexed_elem_{}__", arr_name);
                                env.insert(temp_var.clone(), Value::Array(inner_arr.clone()));
                                let temp_receiver = Box::new(Expr::Identifier(temp_var.clone()));
                                let temp_call = Expr::MethodCall {
                                    receiver: temp_receiver,
                                    method: method.clone(),
                                    args: args.clone(),
                                    generic_args: vec![],
                                };
                                let (result, updated_elem_opt) = handle_method_call_with_self_update(
                                    &temp_call,
                                    env,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                )?;
                                env.remove(&temp_var);
                                if let Some((_, updated_elem)) = updated_elem_opt {
                                    let mut new_arr = (*arr).clone();
                                    new_arr[real_idx as usize] = updated_elem;
                                    let new_arr_val = Value::array(new_arr);
                                    env.insert(arr_name.clone(), new_arr_val.clone());
                                    sync_flat_global(arr_name.as_ref(), &new_arr_val);
                                    return Ok((result, Some((arr_name.clone(), new_arr_val))));
                                }
                                return Ok((result, None));
                            }
                            _ => {
                                // Scalar element — fall through to regular evaluation.
                            }
                        }
                    }
                }
            }
        }

        // General PLACE receiver: a variable followed by an arbitrary chain of
        // field/index projections (`a.b.c.m()`, `self.world.store.insert(..)`).
        //
        // The hand-written branches above stop at two levels: a FieldAccess whose
        // parent is an identifier, or an Index on an identifier. Anything deeper
        // used to fall through to plain evaluation, which evaluates the receiver
        // to a COPY — the mutating method ran against the copy and the write was
        // silently dropped (the "two-hop mutation lost" defect). Assignment
        // rejected the very same place loudly; this path lost data quietly.
        //
        // Resolve the receiver as a place, run the method with self-update
        // tracking, then rebuild the ROOT value with the mutated receiver stored
        // back at its projection and hand that to the caller as the update.
        if let Some(place) = super::super::place::resolve_place(receiver, env, functions, classes, enums, impl_methods)?
        {
            if super::super::place::place_is_live(env, &place)
                && (!place.projections.is_empty() || matches!(env.get(&place.root), Some(Value::FrozenByteArray(_))))
            {
                if place.projections.is_empty()
                    && matches!(env.get(&place.root), Some(Value::FrozenByteArray(_)))
                    && ARRAY_MUTATING_METHODS.contains(&method.as_str())
                {
                    let ctx = ErrorContext::new().with_code(codes::INVALID_ASSIGNMENT);
                    return Err(CompileError::semantic_with_context(
                        format!(
                            "cannot call mutating method '{}' on frozen byte array '{}'",
                            method, place.root
                        ),
                        ctx,
                    ));
                }
                let (result, updated_self) = evaluate_method_call_with_self_update(
                    receiver,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                if let Some(new_self) = updated_self {
                    // A `me` method's replacements of its receiver's containers
                    // replace the caller's `root.a.b` here (field chains only).
                    let prefix: Option<Vec<String>> = place
                        .projections
                        .iter()
                        .map(|p| match p {
                            super::super::place::Projection::Field(name) => Some(name.clone()),
                            _ => None,
                        })
                        .collect();
                    if let Some(prefix) = prefix {
                        let forwards = crate::interpreter::interpreter_call::take_param_forwards(None, "self");
                        if !forwards.is_empty() {
                            crate::interpreter::interpreter_call::note_forwarded_replacements(
                                env,
                                place.root.as_ref(),
                                &prefix,
                                forwards,
                            );
                        }
                    }
                    if let Some(new_root) = super::super::place::updated_root(env, &place, new_self) {
                        // Keep MODULE_GLOBALS in step, as the sibling paths do.
                        sync_flat_global(place.root.as_ref(), &new_root);
                        return Ok((result, Some((place.root.clone(), new_root))));
                    }
                }
                return Ok((result, None));
            }
        }

        if let Expr::Identifier(obj_name) = receiver.as_ref() {
            // Handle Object mutations — fast path with zero-copy field mutations
            // Resolve the method UNDER the receiver borrow, so neither the class
            // name nor a second method-table probe has to survive the
            // `env.remove` below. The pre-change shape copied the class name
            // into an owned `String` purely to end the borrow, then re-resolved
            // the same name inside the executor: two probes and one allocation
            // per call on the hottest interpreted shape there is.
            // The outer `Option` is "the receiver is an Object" (which selects
            // this arm at all); the inner one is "its class defines `method`".
            let receiver_method = match env.get(obj_name) {
                Some(Value::Object { class, fields }) => Some(resolve_object_method(classes, impl_methods, class, fields, method)),
                _ => None,
            };
            if let Some(resolved) = receiver_method {
                if let Some(resolved) = resolved {
                    // Take ownership: Arc refcount drops to 1 -> zero-copy mutations.
                    // MECALL-OWNED (2026-08-22): the args are evaluated HERE, while
                    // the receiver is still in env (so `me.field` args resolve), and
                    // the receiver is then moved into the callee with NO clone left
                    // behind. The previous shape re-inserted a clone for the benefit
                    // of bind_args (bug 2026-06-11), which put the refcount back to 2
                    // and made the first `self.dict[k] = v` of every `me` call deep-copy
                    // the dict -- linear in the dict, per call. Losing the binding on
                    // an Err is unobservable: TryError unwinds to the enclosing
                    // function boundary and every other CompileError aborts.
                    let arg_vals = evaluate_call_args(&resolved, args, env, functions, classes, enums, impl_methods)?;
                    if let Some(Value::Object { class, fields }) = env.remove(obj_name) {
                        let (result, updated_self) = exec_resolved_method_with_self_owned_values(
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
                        crate::perf_counters::bump(&crate::perf_counters::MECALL_STRING_ALLOCS, 1);
                        let forwards = crate::interpreter::interpreter_call::take_param_forwards(None, "self");
                        if !forwards.is_empty() {
                            crate::interpreter::interpreter_call::note_forwarded_replacements(env, obj_name, &[], forwards);
                        }
                        return Ok((result, Some((obj_name.clone(), updated_self))));
                    }
                } else {
                    // Method not in class/impl — use full dispatch for method_missing/UFCS/lambdas
                    let (result, updated_self) = evaluate_method_call_with_self_update(
                        receiver,
                        method,
                        args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    if let Some(new_self) = updated_self {
                        return Ok((result, Some((obj_name.clone(), new_self))));
                    }
                    return Ok((result, None));
                }
            }
            // Handle Object mutations for MODULE_GLOBALS variables (not in local env)
            // Only an Object is used below. Cloning whatever the flat map holds
            // kept a second reference to a global ARRAY alive across the in-place
            // mutation branch, so `Arc::make_mut` deep-copied it on every push
            // (doc/08_tracking/bug/seed_global_array_push_cow_per_frame_2026-08-22.md).
            let global_obj = MODULE_GLOBALS.with(|cell| match cell.borrow().get(obj_name) {
                Some(obj @ Value::Object { .. }) => Some(obj.clone()),
                _ => None,
            });
            if let Some(Value::Object { class, fields }) = global_obj {
                if let Some((result, updated_self)) = find_and_exec_method_with_self(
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
                    // Write back to MODULE_GLOBALS directly
                    sync_flat_global(obj_name.as_str(), &updated_self);
                    return Ok((result, Some((obj_name.clone(), updated_self))));
                }
            }
            // Optional receiver holding `Some(payload)` (local or module global):
            // forward through `evaluate_method_call_with_self_update` so `me`
            // writes on `Some(struct)` (and mutating methods on `Some(array)` /
            // UFCS) return `(obj_name, Some(updated_payload))` to statement-
            // level callers and module-global sync.
            let is_some_option = match env.get(obj_name) {
                Some(Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(_),
                }) => enum_name == "Option" && variant == "Some",
                Some(_) => false,
                None => MODULE_GLOBALS.with(|cell| {
                    matches!(
                        cell.borrow().get(obj_name),
                        Some(Value::Enum { enum_name, variant, payload: Some(_) })
                            if enum_name == "Option" && variant == "Some"
                    )
                }),
            };
            if is_some_option {
                let (result, updated_self) = evaluate_method_call_with_self_update(
                    receiver,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                if let Some(new_self) = updated_self {
                    return Ok((result, Some((obj_name.clone(), new_self))));
                }
                return Ok((result, None));
            }
            // Handle Array mutations for mutating methods
            // A module-global array that is not yet visible through this frame's
            // env (first mutation from a helper fn: `expr_tag.push(..)` in
            // `expr_alloc`) used to fall through to the generic path, which
            // clones the receiver and therefore the whole Vec on EVERY call.
            // Promote the store's handle into the overlay (one Arc clone) so the
            // ownership-gated in-place path below applies; the generic path's own
            // write-back (`calls.rs`) ends in exactly this overlay state anyway.
            // The store -- not this frame -- is authoritative for a non-local
            // module-global name: identifier READS already prefer
            // MODULE_GLOBALS over `env` (interpreter/expr/literals.rs). The
            // frame's own copy can be an older generation (a `describe` body
            // env captured before a `before_all` hook in the same group
            // republished the global), and mutating THAT copy silently
            // discarded the intervening writes: the hook read `[before_all]`
            // through the store but pushed onto a stale `[]`, publishing
            // `[after_all]`. Re-seeding the receiver from the store first makes
            // the mutation path agree with the read path.
            // doc/08_tracking/bug/after_all_hook_module_global_write_lost_after_in_group_mutation_2026-08-31.md
            // A list this frame assigned itself (`rows = []` and then
            // `rows.push(x)`) is newer than the store and stays.
            // seed_module_variable_assignment_undone_by_next_change_2026-12-26
            if !env.is_local(obj_name)
                && ARRAY_MUTATING_METHODS.contains(&method.as_str())
                && !env.holds_unpublished_global(obj_name)
            {
                // The owner's store comes first: the flat map holds one entry per
                // bare name, so it can hold another module's list
                // (seed_same_named_module_lists_share_a_push_2026-12-24).
                let live = env
                    .live_owned_global(obj_name)
                    .flatten()
                    .or_else(|| {
                        if env.scope().is_none() {
                            let owner = current_exec_owner();
                            crate::interpreter::owned_global(&owner, obj_name)
                        } else {
                            None
                        }
                    })
                    .or_else(|| MODULE_GLOBALS.with(|cell| cell.borrow().get(obj_name).cloned()));
                if let Some(v @ Value::Array(_)) = live {
                    env.insert(obj_name.clone(), v);
                }
            }
            if let Some(Value::Array(_)) = env.get(obj_name) {
                if ARRAY_MUTATING_METHODS.contains(&method.as_str()) {
                    // `write_span(src, dst_off, src_off, count)` — bulk in-place span copy.
                    // Handled before the generic item/idx/second plumbing because it takes
                    // FOUR arguments. Same ownership-gated `Arc::make_mut` discipline as the
                    // generic path below: uniquely-owned → true in-place copy; aliased
                    // (including a same-array `a.write_span(a, ...)`, whose src argument
                    // holds a second strong ref) → clone-then-mutate, which is exactly what
                    // gives the documented memmove-style overlap semantics (the src Value is
                    // a pre-copy snapshot). Expression result is the COUNT WRITTEN.
                    //
                    // `fill_span(dst_off, count, value)` -- bulk in-place volatile fill --
                    // follows the same discipline with three operands.
                    if method.as_str() == "fill_span" {
                        let (dst_off, count, value) =
                            super::super::interpreter_method::collections::eval_fill_span_args(
                                args, env, functions, classes, enums, impl_methods,
                            )?;
                        let value = crate::interpreter::coerce_to_named_list_element(env, obj_name, false, value);
                        if let Some(Value::Array(arc)) = env.get_mut(obj_name) {
                            let written = super::super::interpreter_method::collections::array_fill_span(
                                Arc::make_mut(arc),
                                dst_off,
                                count,
                                &value,
                            )?;
                            let new_array_val = Value::Array(Arc::clone(arc));
                            return Ok((Value::Int(written), Some((obj_name.clone(), new_array_val))));
                        }
                    }
                    if method.as_str() == "write_span" {
                        let src = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
                        let mut ints = [-1i64, -1, 0];
                        for (slot, (arg_i, dflt)) in ints.iter_mut().zip([(1usize, -1i64), (2, -1), (3, 0)]) {
                            *slot = match args.get(arg_i) {
                                Some(a) => evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)?
                                    .as_int()
                                    .unwrap_or(dflt),
                                None => dflt,
                            };
                        }
                        if let Some(Value::Array(arc)) = env.get_mut(obj_name) {
                            let written = {
                                let vec = Arc::make_mut(arc);
                                super::super::interpreter_method::collections::array_write_span(
                                    vec, &src, ints[0], ints[1], ints[2],
                                )?
                            };
                            let new_array_val = Value::Array(Arc::clone(arc));
                            return Ok((Value::Int(written), Some((obj_name.clone(), new_array_val))));
                        }
                    }

                    // Evaluate the method's argument(s) exactly ONCE, up front. This mirrors the
                    // index-store fast path (interpreter/node_exec.rs:906-937), which evaluates its
                    // RHS/index operands before branching on ownership. The values are consumed by
                    // the single mutation call below, so an aliased array is never double-evaluated
                    // (no duplicated argument side effects) — the previous path re-entered
                    // `evaluate_expr`, which re-cloned the whole backing Vec on every call.
                    let m = method.as_str();
                    let element = env.numeric_kind(obj_name).and_then(|kind| kind.scalar_element());
                    let (item, idx, second) = eval_array_mutator_args(
                        m, args, element, env, functions, classes, enums, impl_methods,
                    )?;
                    let to_element = |value| crate::interpreter::coerce_to_named_list_element(env, obj_name, matches!(m, "extend" | "merge"), value);
                    let (item, second) = (item.map(&to_element), second.map(&to_element));

                    // Ownership-gated IN-PLACE mutation — the durable fix for the O(N)-per-call
                    // whole-array clone that made `arr.push(x)` list-building O(N^2). `Arc::make_mut`
                    // on the binding's Arc:
                    //   * uniquely owned (Arc strong_count == 1) → mutates the backing Vec IN PLACE,
                    //     O(1) amortized — this is the new fast path;
                    //   * aliased (strong_count > 1) → clones the Vec and mutates the copy, leaving
                    //     every other binding/alias untouched — value semantics preserved exactly,
                    //     identical to the index-store slow path at node_exec.rs:951.
                    // `Value::Array` Arcs are never `Arc::downgrade`d anywhere in the interpreter, so
                    // weak_count is always 0 and make_mut's `strong_count == 1` test coincides with
                    // the index-store fast path's `strong_count == 1 && weak_count == 0` gate.
                    // NB: the array is re-read via `env.get_mut` AFTER argument evaluation, so an
                    // argument that itself retained a reference to this array (e.g. `a.push(a)`)
                    // bumps the refcount and correctly forces the clone branch.
                    //
                    // Weak-count invariant (adversarial-review note): `Arc::make_mut` below mutates
                    // in place whenever `strong_count == 1`, *regardless* of `weak_count` — unlike
                    // the sibling index-store fast path, which explicitly gates on both
                    // `strong_count == 1 && weak_count == 0` (`node_exec.rs:917`, `Arc::get_mut`,
                    // gated by the check at `node_exec.rs:907`). The two paths coincide ONLY because
                    // no `Value::Array` Arc is ever `Arc::downgrade`d anywhere in the interpreter
                    // today (verified: zero call sites), so `weak_count` is always 0 here. If a
                    // `Weak<Vec<Value>>` on an array Arc is ever introduced (e.g. a future weak-ref
                    // language feature), this call MUST switch from `Arc::make_mut` to `Arc::get_mut`
                    // (falling through to the clone branch on `None`) to stay safe, exactly like
                    // index-store does.
                    //
                    // Eval-order edge case (accepted, unreachable in-tree): argument(s) are evaluated
                    // above, BEFORE the receiver array is re-read via `env.get_mut` here. A
                    // self-referential, trimming-mutating argument expression on the SAME array —
                    // e.g. `a.push(a.pop())`, where evaluating the argument mutates `a` as a side
                    // effect before the outer `push` re-reads it — would therefore observe a
                    // different intermediate state than re-entering `evaluate_expr` per call did
                    // pre-fix, i.e. this is a genuine ordering divergence from stock, not merely an
                    // aliasing one. It is accepted as-is because: (1) it is UNREACHABLE in-tree today
                    // (zero occurrences of the same-variable-receiver-equals-argument-receiver shape,
                    // grepped across src/ and test/); the real in-tree idiom, `args.push(self.pop())`
                    // (e.g. `src/lib/common/js/engine/vm.spl`), is cross-variable (`args` vs `self`)
                    // and does NOT hit this edge; (2) the case is ill-defined in stock semantics too
                    // — there is no independently "correct" answer for what a self-mutating argument
                    // to a self-mutating receiver method should observe, in this or most languages;
                    // and (3) it is consistent with the index-store fast path's own live-read
                    // semantics (index and RHS operands are likewise evaluated before the ownership
                    // check there). Not a regression to fix; documented so a future reader doesn't
                    // mistake it for an oversight.
                    // A MODULE-GLOBAL receiver is aliased by the two global stores
                    // (`MODULE_GLOBALS` and the owner's live store), so `Arc::make_mut`
                    // below deep-copied the whole Vec on EVERY `g.push(x)` from inside a
                    // function. Park the stores' copies (Nil) and drop the frame snapshot
                    // so the frame's Arc is unique; the caller's write-through
                    // (`sync_flat_global`) re-publishes the mutated Arc. On error the
                    // stores are restored from the frame value, so nothing is lost.
                    let released = release_global_aliases(obj_name, env);
                    if let Some(Value::Array(arc)) = env.get_mut(obj_name) {
                        crate::perf_counters::bump(&crate::perf_counters::ARR_MUT_CALLS, 1);
                        if crate::perf_counters::enabled() && Arc::strong_count(arc) > 1 {
                            crate::perf_counters::bump(&crate::perf_counters::ARR_MUT_COW_CLONES, 1);
                            crate::perf_counters::bump(
                                &crate::perf_counters::ARR_MUT_COW_ELEMS_CLONED,
                                arc.len() as u64,
                            );
                            crate::perf_counters::trace_array("arr_mut_cow", obj_name, arc.len());
                            if crate::perf_counters::trace_min_len() > 0 {
                                let mut where_ = Vec::new();
                                crate::interpreter::MODULE_GLOBALS.with(|c| {
                                    for (k, v) in c.borrow().iter() {
                                        if let Value::Array(o) = v {
                                            if Arc::ptr_eq(o, arc) {
                                                where_.push(format!("flat:{k}"));
                                            }
                                        }
                                    }
                                });
                                crate::interpreter::MODULE_GLOBALS_BY_OWNER.with(|c| {
                                    for (ow, g) in c.borrow().iter() {
                                        for (k, v) in g.iter() {
                                            if let Value::Array(o) = v {
                                                if Arc::ptr_eq(o, arc) {
                                                    where_.push(format!("owned:{ow}::{k}"));
                                                }
                                            }
                                        }
                                    }
                                });
                                eprintln!(
                                    "[perf-trace] arr_mut_cow_pins name={obj_name} rc={} store_pins={:?}",
                                    Arc::strong_count(arc),
                                    where_
                                );
                            }
                        }
                        let popped = {
                            let vec = Arc::make_mut(arc);
                            match apply_array_mutation_on_data(m, vec, item, idx, second) {
                                Ok(p) => p,
                                Err(e) => {
                                    if released {
                                        let cur = Value::Array(Arc::clone(arc));
                                        sync_flat_global(obj_name, &cur);
                                        env.refresh_scope(crate::interpreter::owned_globals_snapshot());
                                    }
                                    return Err(e);
                                }
                            }
                        };
                        // Hand the (already-mutated) Arc back as both the binding update and, for
                        // non-`pop` methods, the expression result — an O(1) refcount bump, not a copy.
                        let new_array_val = Value::Array(Arc::clone(arc));
                        let result_val = popped.unwrap_or_else(|| new_array_val.clone());
                        return Ok((result_val, Some((obj_name.clone(), new_array_val))));
                    }
                }
            }
            // Packed `[u8]` values use the same identifier-lvalue contract as
            // generic arrays.  Falling through to `evaluate_expr` computes the
            // mutator result, but loses the receiver write-back; consequently
            // `bytes.push(x)` returned the enlarged byte array while leaving
            // `bytes` unchanged.  Keep the packed Arc compact and use
            // `Arc::make_mut` so a uniquely-owned binding mutates in place while
            // an aliased binding gets an isolated COW copy.
            if let Some(Value::ByteArray(_)) = env.get(obj_name) {
                if ARRAY_MUTATING_METHODS.contains(&method.as_str()) {
                    // `fill_span` on a packed binding: the secure-memory owner's
                    // wipe of a `mut bytes: [u8]` parameter lands here. The fill
                    // runs on the binding's exclusive storage (`Arc::make_mut`)
                    // and the result is published to the binding, which the
                    // `mut`-parameter write-back then carries to the caller's
                    // place -- no raw pointer, no shared-allocation write.
                    if method.as_str() == "fill_span" {
                        let (dst_off, count, value) =
                            super::super::interpreter_method::collections::eval_fill_span_args(
                                args, env, functions, classes, enums, impl_methods,
                            )?;
                        let value = crate::interpreter::coerce_to_named_list_element(env, obj_name, false, value);
                        if let Some(Value::ByteArray(arc)) = env.get_mut(obj_name) {
                            let written = super::super::interpreter_method::collections::byte_array_fill_span(
                                Arc::make_mut(arc),
                                dst_off,
                                count,
                                &value,
                            )?;
                            let (new_value, count) = match written {
                                super::super::interpreter_method::collections::ByteSpanWrite::InPlace(count) => {
                                    (Value::ByteArray(Arc::clone(arc)), count)
                                }
                                super::super::interpreter_method::collections::ByteSpanWrite::Widened(values, count) => {
                                    (Value::array(values), count)
                                }
                            };
                            return Ok((Value::Int(count), Some((obj_name.clone(), new_value))));
                        }
                    }
                    // `write_span` on a packed binding: same operand order and
                    // ownership-gated `Arc::make_mut` discipline as the boxed
                    // identifier path above. It used to fall through to the
                    // generic arms below, which do not know `write_span`, so the
                    // call returned the unchanged array and wrote nothing.
                    if method.as_str() == "write_span" {
                        let src = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
                        let mut ints = [-1i64, -1, 0];
                        for (slot, (arg_i, dflt)) in ints.iter_mut().zip([(1usize, -1i64), (2, -1), (3, 0)]) {
                            *slot = match args.get(arg_i) {
                                Some(a) => evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)?
                                    .as_int()
                                    .unwrap_or(dflt),
                                None => dflt,
                            };
                        }
                        if let Some(Value::ByteArray(arc)) = env.get_mut(obj_name) {
                            let written = super::super::interpreter_method::collections::byte_array_write_span(
                                Arc::make_mut(arc),
                                &src,
                                ints[0],
                                ints[1],
                                ints[2],
                            )?;
                            let (new_value, count) = match written {
                                super::super::interpreter_method::collections::ByteSpanWrite::InPlace(count) => {
                                    (Value::ByteArray(Arc::clone(arc)), count)
                                }
                                super::super::interpreter_method::collections::ByteSpanWrite::Widened(values, count) => {
                                    (Value::array(values), count)
                                }
                            };
                            return Ok((Value::Int(count), Some((obj_name.clone(), new_value))));
                        }
                    }

                    let m = method.as_str();
                    let item = match m {
                        "push" | "append" => Some(eval_arg(
                            args,
                            0,
                            Value::Nil,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?),
                        "extend" | "merge" => Some(eval_arg(
                            args,
                            0,
                            Value::array(vec![]),
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?),
                        _ => None,
                    };
                    let (idx, second) = match m {
                        "set" => (
                            // i64 bits in a usize so a negative index reaches the kernel.
                            Some(eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)? as usize),
                            Some(eval_arg(
                                args,
                                1,
                                Value::Nil,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?),
                        ),
                        "insert" => (
                            Some(eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)? as usize),
                            Some(eval_arg(
                                args,
                                1,
                                Value::Nil,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?),
                        ),
                        "remove" => (
                            Some(eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)? as usize),
                            None,
                        ),
                        _ => (None, None),
                    };

                    let to_element = |value| crate::interpreter::coerce_to_named_list_element(env, obj_name, matches!(m, "extend" | "merge"), value);
                    let (item, second) = (item.map(&to_element), second.map(&to_element));
                    if let Some(Value::ByteArray(arc)) = env.get_mut(obj_name) {
                        let (element_result, widened) =
                            apply_byte_array_mutation_in_place(m, Arc::make_mut(arc), item, idx, second)?;
                        if let Some(new_value) = widened {
                            let result = element_result.unwrap_or_else(|| new_value.clone());
                            return Ok((result, Some((obj_name.clone(), new_value))));
                        }
                        let new_value = Value::ByteArray(Arc::clone(arc));
                        let result = element_result.unwrap_or_else(|| new_value.clone());
                        return Ok((result, Some((obj_name.clone(), new_value))));
                    }
                }
            }
            // Handle Dict mutations for mutating methods
            if let Some(Value::Dict(dict_recv)) = env.get(obj_name) {
                let member_call = dict_member_is_callable(dict_recv, method);
                let dict_mutating = ["set", "insert", "remove", "delete", "merge", "extend", "clear"];
                if !member_call && dict_mutating.contains(&method.as_str()) {
                    // Evaluate the method's argument(s) exactly ONCE, up front, exactly as
                    // the array fast path above does: the values are consumed by the single
                    // mutation call below, so an aliased dict is never double-evaluated.
                    // Re-entering `evaluate_expr` on the whole call -- which is what this
                    // branch used to do -- dispatched into the purely functional
                    // `handle_dict_methods`, whose every mutator arm opens with
                    // `let mut new_map = map.clone()`. That whole-HashMap copy ran on EVERY
                    // call, so `d.insert(k, v)` / `d.remove(k)` in a loop were O(N^2) while
                    // the bracket form `d[k] = v` (which mutates through `Arc::make_mut` in
                    // node_exec.rs) was O(N).
                    // doc/08_tracking/bug/interpreter_dict_mutator_methods_clone_map_2026-09-12.md
                    let m = method.as_str();
                    let (key, value) = match m {
                        "set" | "insert" => (
                            Some(eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?),
                            Some(eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?),
                        ),
                        "remove" | "delete" => (
                            Some(eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?),
                            None,
                        ),
                        "merge" | "extend" => (
                            None,
                            Some(eval_arg(
                                args,
                                0,
                                Value::Dict(Arc::new(crate::value::DictMap::new())),
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?),
                        ),
                        _ => (None, None),
                    };

                    // Ownership-gated IN-PLACE mutation, same discipline as the array path:
                    // uniquely owned (`strong_count == 1`) mutates the backing `HashMap` in
                    // place; a genuinely aliased dict (`val alias = d`) clones-then-mutates,
                    // so value semantics are preserved exactly. The dict is re-read via
                    // `env.get_mut` AFTER argument evaluation, so an argument that itself
                    // retained a reference (`d.merge(d)`) bumps the refcount and correctly
                    // forces the clone branch. A module-global receiver is aliased by the two
                    // global stores, so park them first exactly as the array path does; the
                    // caller's write-through (`sync_flat_global`) republishes the mutated Arc.
                    // A FrozenDict never reaches here -- `env.get` matched `Value::Dict` above
                    // -- so `handle_frozen_dict_methods`' rejection still fires for it.
                    if let Some(Value::Dict(arc)) = env.get(obj_name) {
                        // Mutating a module namespace copies its fns into a plain dict.
                        crate::interpreter::interpreter_call::gate_module_namespace_handout(arc)?;
                    }
                    let released = release_global_aliases(obj_name, env);
                    if let Some(Value::Dict(arc)) = env.get_mut(obj_name) {
                        crate::perf_counters::bump(&crate::perf_counters::DICT_MUT_CALLS, 1);
                        if crate::perf_counters::enabled() && Arc::strong_count(arc) > 1 {
                            crate::perf_counters::bump(&crate::perf_counters::DICT_MUT_COW_CLONES, 1);
                            crate::perf_counters::bump(
                                &crate::perf_counters::DICT_MUT_COW_ENTRIES_CLONED,
                                arc.len() as u64,
                            );
                        }
                        {
                            let map = Arc::make_mut(arc);
                            if let Err(e) = super::super::interpreter_method::collections::apply_dict_mutation_in_place(
                                m, map, key, value,
                            ) {
                                if released {
                                    let cur = Value::Dict(Arc::clone(arc));
                                    sync_flat_global(obj_name, &cur);
                                    env.refresh_scope(crate::interpreter::owned_globals_snapshot());
                                }
                                return Err(e);
                            }
                        }
                        // Hand the (already-mutated) Arc back as both the binding update and
                        // the expression result -- an O(1) refcount bump, not a copy. Every
                        // dict mutator's result is the dict itself.
                        let new_dict_val = Value::Dict(Arc::clone(arc));
                        return Ok((new_dict_val.clone(), Some((obj_name.clone(), new_dict_val))));
                    }
                }
            }
        }
    }
    let result = evaluate_expr(value_expr, env, functions, classes, enums, impl_methods)?;
    Ok((result, None))
}

/// Bind a single pattern element from a let statement
/// Updates const names set if the binding is immutable
fn bind_let_pattern_element(pat: &Pattern, val: Value, is_mutable: bool, env: &mut Env) {
    match pat {
        Pattern::Identifier(name) => {
            env.clear_local_use_override(name);
            env.insert(name.clone(), val);
            // A local `val` binding must not const-poison a name that is also a
            // mutable module-level global. CONST_NAMES is a process-global set
            // with no scope cleanup, so a local `val arm_body` would otherwise
            // permanently mark the module-global `var arm_body` as const and make
            // later `arm_body = []` reassignments fail "cannot assign to const".
            // Only track names that are not module globals (the collision case is
            // legitimately mutable and enforced by the compiler's semantic phase).
            if !is_mutable && !MODULE_GLOBALS.with(|cell| cell.borrow().contains_key(name)) {
                crate::interpreter::const_trace("patterns:val-insert", name);
                CONST_NAMES.with(|cell| cell.borrow_mut().insert(name.clone()));
            } else if is_mutable {
                // CONST_NAMES has function lifetime with no block scoping, so a
                // `val x` executed in one branch would leave `x` const-poisoned
                // for a later `var x` in a sibling scope of the same function
                // (e.g. layout()'s absolute-child `val child_styles` vs the flex
                // main loop's `var child_styles`). A mutable re-declaration must
                // clear the stale entry.
                crate::interpreter::const_trace("patterns:remove", name);
                CONST_NAMES.with(|cell| cell.borrow_mut().remove(name));
            }
        }
        Pattern::MutIdentifier(name) => {
            env.clear_local_use_override(name);
            env.insert(name.clone(), val);
            crate::interpreter::const_trace("patterns:remove", name);
            CONST_NAMES.with(|cell| cell.borrow_mut().remove(name));
        }
        Pattern::MoveIdentifier(name) => {
            // Move pattern - transfers ownership
            env.clear_local_use_override(name);
            env.insert(name.clone(), val);
        }
        Pattern::Typed { pattern, .. } => {
            bind_let_pattern_element(pattern, val, is_mutable, env);
        }
        _ => {}
    }
}

/// Split one for-loop iteration value into exactly `arity` element values
/// for a tuple loop pattern (`for a, b in e:` and the parenthesized
/// `for (a, b) in e:` are the SAME pattern — see `parse_for_pattern`).
///
/// Missing elements bind `Nil` rather than failing the match, because a
/// for-loop pattern is a DESTRUCTURE, not a test: there is no next arm to
/// fall through to. This mirrors the pure-Simple compiler, whose HIR
/// lowering emits one `let name = __for_tuple_elem[i]` per name
/// (src/compiler/20.hir/hir_lowering/statements.spl, `StmtKind.For`) and
/// therefore yields `nil` for an element a non-tuple does not have; the
/// seed's own JIT already answered `nil` here too. A strict match would
/// instead skip the iteration silently, which is what `bind_pattern`'s
/// `bind_sequence_pattern` does — correct for a `case` arm, wrong here.
fn for_loop_tuple_elements(value: Value, arity: usize) -> Vec<Value> {
    let mut values: Vec<Value> = match value {
        Value::Tuple(vals) => vals,
        Value::Array(vals) | Value::FrozenArray(vals) => vals.to_vec(),
        Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Value::byte_array_values(&bytes),
        _ => Vec::new(),
    };
    values.truncate(arity);
    values.resize(arity, Value::Nil);
    values
}

/// Bind one for-loop iteration value to the loop pattern (`exec_for_inner`
/// flavour, plain `env.insert` bindings). Returns false only for a pattern
/// `bind_pattern` itself cannot bind, in which case the caller skips the
/// iteration exactly as before.
pub(crate) fn bind_for_pattern(pattern: &Pattern, value: Value, env: &mut Env) -> bool {
    let Pattern::Tuple(patterns) = pattern else {
        return bind_pattern(pattern, &value, env);
    };
    for (pat, val) in patterns
        .iter()
        .zip(for_loop_tuple_elements(value, patterns.len()))
    {
        bind_for_pattern(pat, val, env);
    }
    true
}

/// Bind one for-loop iteration value to the loop pattern (block-executor
/// flavour). Uses `bind_pattern_value` so the loop variable keeps the
/// `val`-binding const bookkeeping that site has always applied.
pub(crate) fn bind_for_pattern_value(pattern: &Pattern, value: Value, env: &mut Env) {
    let Pattern::Tuple(patterns) = pattern else {
        bind_pattern_value(pattern, value, false, env);
        return;
    };
    for (pat, val) in patterns
        .iter()
        .zip(for_loop_tuple_elements(value, patterns.len()))
    {
        bind_for_pattern_value(pat, val, env);
    }
}


/// Bind any pattern from a let statement.
pub(crate) fn bind_pattern_value(pat: &Pattern, val: Value, is_mutable: bool, env: &mut Env) {
    match pat {
        Pattern::Tuple(patterns) => {
            // Allow tuple pattern to match both Tuple and Array (including packed [u8])
            let values: Vec<Value> = match val {
                Value::Tuple(v) => v,
                Value::Array(v) | Value::FrozenArray(v) => v.to_vec(),
                Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Value::byte_array_values(&bytes),
                _ => Vec::new(),
            };
            bind_collection_pattern(patterns, values, is_mutable, env);
        }
        Pattern::Array(patterns) => {
            let values: Vec<Value> = match val {
                Value::Array(v) | Value::FrozenArray(v) => v.to_vec(),
                Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Value::byte_array_values(&bytes),
                _ => Vec::new(),
            };
            if !values.is_empty() || patterns.is_empty() {
                bind_collection_pattern(patterns, values, is_mutable, env);
            }
        }
        _ => bind_let_pattern_element(pat, val, is_mutable, env),
    }
}

/// Bind a collection pattern (tuple or array) from a let statement.
fn bind_collection_pattern(patterns: &[Pattern], values: Vec<Value>, is_mutable: bool, env: &mut Env) {
    for (pat, val) in patterns.iter().zip(values.into_iter()) {
        bind_pattern_value(pat, val, is_mutable, env);
    }
}

/// Mechanism tests for the COW-alias performance class.
///
/// Simple has value semantics implemented as copy-on-write: a container is an
/// `Arc<Vec<..>>` and a mutation goes through `Arc::make_mut`, which deep-copies
/// the whole container whenever the Arc is ALIASED (strong_count > 1). That is
/// correct — two live bindings must not observe each other's writes — but it is
/// catastrophic when the only "alias" is the interpreter's own bookkeeping: the
/// env slot / struct field it is about to write back to. Then every single write
/// copies the whole container and list building is O(N^2).
///
/// These tests count DISTINCT BACKING BUFFERS across N mutations (pointer
/// identity, not time), so they are deterministic on a loaded box. A sole owner
/// must touch O(1) buffers (amortized `Vec` growth reallocates, but the buffer
/// is reused between growths, so the count is O(log N), bounded well below N).
/// A genuine alias must still copy exactly once and leave the alias untouched.
#[cfg(test)]
mod cow_alias_mechanism_tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn forceunwrap_class_array_holder_keeps_the_in_place_fast_path() {
        use crate::interpreter::place::{Place, Projection};
        use crate::value::ClassInstance;
        let instance = Arc::new(ClassInstance::new("Cell".into(),
            [("items".into(), Value::array(vec![]))].into_iter().collect()));
        let mut env = Env::new();
        for wrapped in [
            Value::ClassInstance(instance.clone()),
            Value::Enum { enum_name: "Option".into(), variant: "Some".into(),
                payload: Some(Box::new(Value::ClassInstance(instance.clone()))) },
        ] {
            env.insert("item".into(), wrapped);
            let place = Place { root: "item".into(), root_instance: None,
                projections: vec![Projection::Unwrap, Projection::Field("items".into())] };
            let (holder, field) = class_hop_leaf(&env, &place).expect("shared class field owner");
            assert!(Arc::ptr_eq(&holder, &instance));
            assert_eq!(field, "items");
        }
        env.insert("item".into(), Value::Nil);
        let absent = Place { root: "item".into(), root_instance: None,
            projections: vec![Projection::Unwrap, Projection::Field("items".into())] };
        assert!(class_hop_leaf(&env, &absent).is_none());
    }

    fn arr_ptr(v: &Value) -> usize {
        match v {
            Value::Array(a) => a.as_ptr() as usize,
            other => panic!("expected array, got {:?}", other),
        }
    }

    fn arr_len(v: &Value) -> usize {
        match v {
            Value::Array(a) => a.len(),
            other => panic!("expected array, got {:?}", other),
        }
    }

    fn box_with_empty_xs() -> Value {
        let mut fields: HashMap<String, Value> = HashMap::new();
        fields.insert("xs".to_string(), Value::array(vec![]));
        Value::Object {
            class: "Box".to_string(),
            fields: Arc::new(fields),
        }
    }

    fn field_of<'e>(env: &'e Env, obj: &str, field: &str) -> &'e Value {
        match env.get(obj).expect("object binding") {
            Value::Object { fields, .. } => fields.get(field).expect("field"),
            other => panic!("expected object, got {:?}", other),
        }
    }

    fn ident(name: &str) -> Expr {
        Expr::Identifier(name.to_string())
    }

    fn arg(e: Expr) -> simple_parser::ast::Argument {
        simple_parser::ast::Argument::new(None, e)
    }

    fn push_call(receiver: Expr) -> Expr {
        Expr::MethodCall {
            receiver: Box::new(receiver),
            method: "push".to_string(),
            args: vec![arg(Expr::Integer(1))],
            generic_args: vec![],
        }
    }

    fn run(expr: &Expr, env: &mut Env) -> (Value, Option<(String, Value)>) {
        handle_method_call_with_self_update(
            expr,
            env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("method call")
    }

    #[test]
    fn local_array_push_mutates_the_single_owner_in_place() {
        const N: usize = 2_000;
        let mut env = Env::new();
        env.insert("a".to_string(), Value::array(vec![]));
        let call = push_call(ident("a"));
        let mut seen: HashSet<usize> = HashSet::new();
        for _ in 0..N {
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
            seen.insert(arr_ptr(env.get("a").expect("a")));
        }
        assert_eq!(arr_len(env.get("a").expect("a")), N, "every push must land");
        assert!(
            seen.len() < 64,
            "sole-owner push must reallocate O(log N) times (amortized Vec growth), \
             got {} distinct buffers for {N} pushes; a value near {N} means the \
             array Arc is aliased and Arc::make_mut is deep-copying per write",
            seen.len()
        );
    }

    #[test]
    fn field_array_push_mutates_the_single_owner_in_place() {
        const N: usize = 2_000;
        let mut env = Env::new();
        env.insert("o".to_string(), box_with_empty_xs());
        let call = push_call(Expr::FieldAccess {
            receiver: Box::new(ident("o")),
            field: "xs".to_string(),
        });
        let mut seen: HashSet<usize> = HashSet::new();
        for _ in 0..N {
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
            seen.insert(arr_ptr(field_of(&env, "o", "xs")));
        }
        assert_eq!(arr_len(field_of(&env, "o", "xs")), N, "every push must land");
        // Pre-fix this was 1,321 distinct buffers for N = 2,000: the general
        // PLACE receiver path copied the field into a temp, aliasing the Arc,
        // so `Arc::make_mut` deep-copied the whole Vec on every push.
        assert!(
            seen.len() < 64,
            "`o.xs.push(v)` must mutate the field in place; got {} distinct \
             buffers for {N} pushes (pre-fix: ~1321) — the field array Arc is \
             aliased again and every write is an O(n) COW clone",
            seen.len()
        );
    }

    #[test]
    fn genuinely_aliased_array_still_copies_on_write() {
        // Value semantics must survive the optimization: a second LIVE binding
        // to the same Arc must not observe the mutation, and must cost exactly
        // one copy (not zero — that would be a semantic change — and not one
        // per write).
        let mut env = Env::new();
        env.insert("a".to_string(), Value::array(vec![Value::Int(0)]));
        let aliased = env.get("a").expect("a").clone();
        env.insert("b".to_string(), aliased);
        let call = push_call(ident("a"));
        for _ in 0..3 {
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
        }
        assert_eq!(arr_len(env.get("a").expect("a")), 4, "a must have grown");
        assert_eq!(arr_len(env.get("b").expect("b")), 1, "the alias must be unchanged");
        assert_ne!(
            arr_ptr(env.get("a").expect("a")),
            arr_ptr(env.get("b").expect("b")),
            "the aliased array must have been isolated by copy-on-write"
        );
    }

    fn box_with_xs(xs: Vec<Value>) -> Value {
        let mut fields: HashMap<String, Value> = HashMap::new();
        fields.insert("xs".to_string(), Value::array(xs));
        Value::Object {
            class: "Box".to_string(),
            fields: Arc::new(fields),
        }
    }

    fn write_span_call(receiver: Expr, src: &str, dst_off: i64, src_off: i64, count: i64) -> Expr {
        Expr::MethodCall {
            receiver: Box::new(receiver),
            method: "write_span".to_string(),
            args: vec![
                arg(ident(src)),
                arg(Expr::Integer(dst_off)),
                arg(Expr::Integer(src_off)),
                arg(Expr::Integer(count)),
            ],
            generic_args: vec![],
        }
    }

    fn ints(v: &Value) -> Vec<i64> {
        match v {
            Value::Array(a) => a.iter().map(|x| x.as_int().expect("int element")).collect(),
            other => panic!("expected array, got {:?}", other),
        }
    }

    fn o_xs() -> Expr {
        Expr::FieldAccess {
            receiver: Box::new(ident("o")),
            field: "xs".to_string(),
        }
    }

    #[test]
    fn field_array_write_span_mutates_the_single_owner_in_place() {
        // `self.buf.write_span(row, off, 0, n)` is the software framebuffer's
        // span fill. Pre-fix it deep-copied the whole destination TWICE per
        // call (506 MB each at 3840x2160).
        let mut env = Env::new();
        env.insert("o".to_string(), box_with_xs((0..8).map(|_| Value::Int(0)).collect()));
        env.insert("row".to_string(), Value::array(vec![Value::Int(7); 3]));
        let before = arr_ptr(field_of(&env, "o", "xs"));
        let (result, update) = run(&write_span_call(o_xs(), "row", 2, 0, 3), &mut env);
        if let Some((name, val)) = update {
            env.insert(name, val);
        }
        assert_eq!(result.as_int().expect("count"), 3, "write_span yields the count written");
        assert_eq!(ints(field_of(&env, "o", "xs")), vec![0, 0, 7, 7, 7, 0, 0, 0]);
        assert_eq!(
            arr_ptr(field_of(&env, "o", "xs")),
            before,
            "a uniquely-owned field array must be written in place, not copied"
        );
    }

    #[test]
    fn aliased_field_array_write_span_still_copies_on_write() {
        let mut env = Env::new();
        env.insert("o".to_string(), box_with_xs((0..5).map(Value::Int).collect()));
        let alias = field_of(&env, "o", "xs").clone();
        env.insert("alias".to_string(), alias);
        env.insert("row".to_string(), Value::array(vec![Value::Int(9); 2]));
        let (_, update) = run(&write_span_call(o_xs(), "row", 0, 0, 2), &mut env);
        if let Some((name, val)) = update {
            env.insert(name, val);
        }
        assert_eq!(ints(field_of(&env, "o", "xs")), vec![9, 9, 2, 3, 4]);
        assert_eq!(ints(env.get("alias").expect("alias")), vec![0, 1, 2, 3, 4], "the alias must be unchanged");
    }

    #[test]
    fn field_array_write_span_out_of_range_is_an_error_and_leaves_contents() {
        let mut env = Env::new();
        env.insert("o".to_string(), box_with_xs((0..3).map(Value::Int).collect()));
        env.insert("row".to_string(), Value::array(vec![Value::Int(9); 5]));
        let err = handle_method_call_with_self_update(
            &write_span_call(o_xs(), "row", 2, 0, 5),
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect_err("out-of-range write_span must fail");
        assert!(err.to_string().contains("write_span out of range"), "got: {err}");
        assert_eq!(ints(field_of(&env, "o", "xs")), vec![0, 1, 2]);
    }

    fn packed(v: &Value) -> Vec<u8> {
        match v {
            Value::ByteArray(b) => b.as_ref().clone(),
            other => panic!("expected packed bytes, got {:?}", other),
        }
    }

    fn packed_ptr(v: &Value) -> usize {
        match v {
            Value::ByteArray(b) => b.as_ptr() as usize,
            other => panic!("expected packed bytes, got {:?}", other),
        }
    }

    fn box_with_bytes(bytes: Vec<u8>) -> Value {
        let mut fields: HashMap<String, Value> = HashMap::new();
        fields.insert("xs".to_string(), Value::byte_array(bytes));
        Value::Object {
            class: "Box".to_string(),
            fields: Arc::new(fields),
        }
    }

    fn u8v(b: u8) -> Value {
        Value::UInt {
            value: u64::from(b),
            width: 8,
        }
    }

    fn run_update(call: &Expr, env: &mut Env) -> Value {
        let (result, update) = run(call, env);
        if let Some((name, val)) = update {
            env.insert(name, val);
        }
        result
    }

    #[test]
    fn packed_field_write_span_writes_in_place() {
        let mut env = Env::new();
        env.insert("o".to_string(), box_with_bytes(vec![0; 6]));
        env.insert("row".to_string(), Value::byte_array(vec![7, 8]));
        let before = packed_ptr(field_of(&env, "o", "xs"));
        let result = run_update(&write_span_call(o_xs(), "row", 3, 0, 2), &mut env);
        assert_eq!(result.as_int().expect("count"), 2);
        assert_eq!(packed(field_of(&env, "o", "xs")), vec![0, 0, 0, 7, 8, 0]);
        assert_eq!(packed_ptr(field_of(&env, "o", "xs")), before, "a uniquely-owned packed field is written in place");
    }

    #[test]
    fn packed_local_write_span_writes_and_returns_the_count() {
        let mut env = Env::new();
        env.insert("dst".to_string(), Value::byte_array(vec![1; 4]));
        env.insert("row".to_string(), Value::array(vec![u8v(5), u8v(6)]));
        let result = run_update(&write_span_call(ident("dst"), "row", 0, 0, 2), &mut env);
        assert_eq!(result.as_int().expect("count"), 2);
        assert_eq!(packed(env.get("dst").expect("dst")), vec![5, 6, 1, 1]);
    }

    #[test]
    fn aliased_packed_field_write_span_copies_on_write() {
        let mut env = Env::new();
        env.insert("o".to_string(), box_with_bytes(vec![0, 1, 2]));
        let alias = field_of(&env, "o", "xs").clone();
        env.insert("alias".to_string(), alias);
        env.insert("row".to_string(), Value::byte_array(vec![9]));
        run_update(&write_span_call(o_xs(), "row", 0, 0, 1), &mut env);
        assert_eq!(packed(field_of(&env, "o", "xs")), vec![9, 1, 2]);
        assert_eq!(packed(env.get("alias").expect("alias")), vec![0, 1, 2], "the alias must be unchanged");
    }

    #[test]
    fn packed_write_span_with_a_non_u8_source_element_widens_like_a_boxed_destination() {
        let mut env = Env::new();
        env.insert("o".to_string(), box_with_bytes(vec![0, 0, 0]));
        env.insert("row".to_string(), Value::array(vec![Value::Int(300), u8v(7)]));
        run_update(&write_span_call(o_xs(), "row", 1, 0, 2), &mut env);
        // Exactly the elements a boxed [u8] destination would now hold.
        let expected = vec![u8v(0), Value::Int(300), u8v(7)];
        match field_of(&env, "o", "xs") {
            Value::Array(values) => assert_eq!(values.as_slice(), expected.as_slice()),
            other => panic!("expected widened boxed array, got {:?}", other),
        }
    }

    #[test]
    fn packed_field_write_span_out_of_range_is_an_error_and_leaves_contents() {
        let mut env = Env::new();
        env.insert("o".to_string(), box_with_bytes(vec![0, 1, 2]));
        env.insert("row".to_string(), Value::byte_array(vec![9; 5]));
        let err = handle_method_call_with_self_update(
            &write_span_call(o_xs(), "row", 2, 0, 5),
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect_err("out-of-range write_span must fail");
        assert!(
            err.to_string()
                .contains("write_span out of range: dst_off=2 src_off=0 count=5 dst_len=3 src_len=5"),
            "got: {err}"
        );
        assert_eq!(packed(field_of(&env, "o", "xs")), vec![0, 1, 2]);
    }

    #[test]
    fn boxed_destination_accepts_a_packed_source() {
        let mut env = Env::new();
        env.insert("o".to_string(), box_with_xs((0..3).map(Value::Int).collect()));
        env.insert("row".to_string(), Value::byte_array(vec![4, 5]));
        run_update(&write_span_call(o_xs(), "row", 1, 0, 2), &mut env);
        match field_of(&env, "o", "xs") {
            Value::Array(values) => assert_eq!(values.as_slice(), &[Value::Int(0), u8v(4), u8v(5)]),
            other => panic!("expected boxed array, got {:?}", other),
        }
    }

    fn dict_len(v: &Value) -> usize {
        match v {
            Value::Dict(m) => m.len(),
            other => panic!("expected dict, got {:?}", other),
        }
    }

    /// Address of the `Arc`'s allocation, NOT of the `HashMap`'s internal table:
    /// it is invariant under rehashing but changes on every `Arc::new`, which is
    /// exactly the distinction these tests need.
    fn dict_ptr(v: &Value) -> usize {
        match v {
            Value::Dict(m) => Arc::as_ptr(m) as usize,
            other => panic!("expected dict, got {:?}", other),
        }
    }

    fn dict_call(receiver: Expr, method: &str, args: Vec<simple_parser::ast::Argument>) -> Expr {
        Expr::MethodCall {
            receiver: Box::new(receiver),
            method: method.to_string(),
            args,
            generic_args: vec![],
        }
    }

    fn insert_call(receiver: Expr, key: &str) -> Expr {
        dict_call(
            receiver,
            "insert",
            vec![arg(Expr::String(key.to_string())), arg(Expr::Integer(1))],
        )
    }

    #[test]
    fn local_dict_insert_mutates_the_single_owner_in_place() {
        // Pre-fix the identifier-Dict branch re-entered `evaluate_expr`, which
        // dispatched into the functional `handle_dict_methods` and rebuilt the whole
        // map behind a FRESH `Arc` on every call — O(n) per insert. A true in-place
        // mutation keeps ONE allocation for the whole loop, which is what this asserts.
        // The pre-fix count is necessarily greater than one (the old Arc is still bound
        // in `env` while the new one is allocated, so the two addresses cannot
        // coincide), but only the post-fix `== 1` was actually measured; the
        // authoritative scaling evidence is the ratio in
        // test/05_perf/interp/dict_mutator_scaling_spec.spl.
        const N: usize = 500;
        let mut env = Env::new();
        env.insert("d".to_string(), Value::Dict(Arc::new(crate::value::DictMap::new())));
        let mut seen: HashSet<usize> = HashSet::new();
        for i in 0..N {
            let call = insert_call(ident("d"), &format!("k{i}"));
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
            seen.insert(dict_ptr(env.get("d").expect("d")));
        }
        assert_eq!(dict_len(env.get("d").expect("d")), N, "every insert must land");
        assert_eq!(
            seen.len(),
            1,
            "`d.insert(k, v)` on a sole owner must mutate the map in place; got {} \
             distinct dict allocations for {N} inserts; pre-fix this path made one \
             fresh Arc, and one whole-map clone, per call",
            seen.len()
        );
    }

    #[test]
    fn genuinely_aliased_dict_still_copies_on_write() {
        // Value semantics must survive the optimization, exactly as for arrays: a
        // second LIVE binding to the same Arc must not observe the mutation.
        let mut env = Env::new();
        let mut seed = crate::value::DictMap::new();
        seed.insert("a".to_string(), Value::Int(0));
        env.insert("d".to_string(), Value::Dict(Arc::new(seed)));
        let aliased = env.get("d").expect("d").clone();
        env.insert("alias".to_string(), aliased);
        for i in 0..3 {
            let call = insert_call(ident("d"), &format!("k{i}"));
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
        }
        assert_eq!(dict_len(env.get("d").expect("d")), 4, "d must have grown");
        assert_eq!(dict_len(env.get("alias").expect("alias")), 1, "the alias must be unchanged");
        assert_ne!(
            dict_ptr(env.get("d").expect("d")),
            dict_ptr(env.get("alias").expect("alias")),
            "the aliased dict must have been isolated by copy-on-write"
        );
    }

    #[test]
    fn dict_mutators_return_the_dict_not_the_element() {
        // Contract as shipped, and deliberately UNLIKE `array.remove(i)`: every dict
        // mutator's expression result is the dict itself. The fast path routes through
        // `apply_dict_mutation_in_place`, the same kernel `handle_dict_methods` uses,
        // so pin that the RESULT is unchanged.
        let mut env = Env::new();
        let mut seed = crate::value::DictMap::new();
        seed.insert("a".to_string(), Value::Int(1));
        seed.insert("b".to_string(), Value::Int(2));
        env.insert("d".to_string(), Value::Dict(Arc::new(seed)));
        let remove = dict_call(ident("d"), "remove", vec![arg(Expr::String("a".to_string()))]);
        let (result, update) = run(&remove, &mut env);
        assert_eq!(dict_len(&result), 1, "remove must yield the updated DICT, not the value");
        assert!(matches!(result, Value::Dict(_)));
        if let Some((name, val)) = update {
            env.insert(name, val);
        }
        assert_eq!(dict_len(env.get("d").expect("d")), 1, "the removal must land on the binding");

        // `clear` empties the binding; `merge` with a non-dict keeps the TYPE_MISMATCH.
        let clear = dict_call(ident("d"), "clear", vec![]);
        let (_, update) = run(&clear, &mut env);
        if let Some((name, val)) = update {
            env.insert(name, val);
        }
        assert_eq!(dict_len(env.get("d").expect("d")), 0, "clear must empty the binding");
        let bad_merge = dict_call(ident("d"), "merge", vec![arg(Expr::Integer(7))]);
        assert!(
            handle_method_call_with_self_update(
                &bad_merge,
                &mut env,
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            )
            .is_err(),
            "merge with a non-dict argument must still be a TYPE_MISMATCH"
        );
    }

    #[test]
    fn genuinely_aliased_field_array_still_copies_on_write() {
        let mut env = Env::new();
        let mut fields: HashMap<String, Value> = HashMap::new();
        fields.insert("xs".to_string(), Value::array(vec![Value::Int(0)]));
        env.insert(
            "o".to_string(),
            Value::Object {
                class: "Box".to_string(),
                fields: Arc::new(fields),
            },
        );
        let alias = field_of(&env, "o", "xs").clone();
        env.insert("b".to_string(), alias);
        let call = push_call(Expr::FieldAccess {
            receiver: Box::new(ident("o")),
            field: "xs".to_string(),
        });
        for _ in 0..3 {
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
        }
        assert_eq!(arr_len(field_of(&env, "o", "xs")), 4, "o.xs must have grown");
        assert_eq!(arr_len(env.get("b").expect("b")), 1, "the alias must be unchanged");
    }

    // ---------------------------------------------------------------------
    // Place-receiver mutation (2026-09-12). A mutating call whose receiver is
    // anything other than a bare identifier or a one-hop `obj.field` used to
    // evaluate the receiver to a COPY, run the functional builtin
    // (`handle_array_methods` / `handle_dict_methods`, which clone the whole
    // container), and rebuild the ROOT from the result — O(container) per call.
    // Measured at n=5000 on the probes: 12,497,500 elements copied for
    // `self.inner.xs.push(x)` and for `self.d.insert(k, v)`, 25,000,000 for
    // `arr[i].inc()`. Site table: scratchpad B_sites.md.
    // These pin the MECHANISM (distinct backing buffers), not wall time.
    // ---------------------------------------------------------------------

    /// `(PLACE_MUT_CALLS, PLACE_MUT_COW_ELEMS_CLONED)` for the tests whose copy
    /// is invisible to pointer identity (a rebuilt `HashMap`/`Vec` allocation is
    /// routinely handed back at the address the dropped one just vacated).
    ///
    /// The counters are process-global and the test binary runs tests in
    /// parallel, so a delta can only be too HIGH, never too low — both
    /// assertions are written in the direction that stays sound under that.
    fn counter_snapshot() -> (u64, u64) {
        crate::perf_counters::set_enabled(true);
        (
            crate::perf_counters::PLACE_MUT_CALLS.load(std::sync::atomic::Ordering::Relaxed),
            crate::perf_counters::PLACE_MUT_COW_ELEMS_CLONED.load(std::sync::atomic::Ordering::Relaxed),
        )
    }

    fn counter_delta(before: (u64, u64)) -> (u64, u64) {
        let now = counter_snapshot();
        (now.0 - before.0, now.1 - before.1)
    }

    fn nested_box_with_empty_xs() -> Value {
        let mut inner: HashMap<String, Value> = HashMap::new();
        inner.insert("xs".to_string(), Value::array(vec![]));
        let mut outer: HashMap<String, Value> = HashMap::new();
        outer.insert(
            "inner".to_string(),
            Value::Object {
                class: "Inner".to_string(),
                fields: Arc::new(inner),
            },
        );
        Value::Object {
            class: "Outer".to_string(),
            fields: Arc::new(outer),
        }
    }

    fn nested_field_of<'e>(env: &'e Env, obj: &str, path: &[&str]) -> &'e Value {
        let mut current = env.get(obj).expect("root binding");
        for field in path {
            current = match current {
                Value::Object { fields, .. } => fields.get(*field).expect("field"),
                other => panic!("expected object, got {:?}", other),
            };
        }
        current
    }

    fn index_expr(receiver: Expr, idx: i64) -> Expr {
        Expr::Index {
            receiver: Box::new(receiver),
            index: Box::new(Expr::Integer(idx)),
        }
    }

    #[test]
    fn nested_field_array_push_mutates_the_single_owner_in_place() {
        const N: usize = 2_000;
        let mut env = Env::new();
        env.insert("o".to_string(), nested_box_with_empty_xs());
        let call = push_call(Expr::FieldAccess {
            receiver: Box::new(Expr::FieldAccess {
                receiver: Box::new(ident("o")),
                field: "inner".to_string(),
            }),
            field: "xs".to_string(),
        });
        let mut seen: HashSet<usize> = HashSet::new();
        for _ in 0..N {
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
            seen.insert(arr_ptr(nested_field_of(&env, "o", &["inner", "xs"])));
        }
        assert_eq!(
            arr_len(nested_field_of(&env, "o", &["inner", "xs"])),
            N,
            "every push must land"
        );
        assert!(
            seen.len() < 64,
            "`o.inner.xs.push(v)` must mutate the leaf array in place; got {} distinct \
             buffers for {N} pushes — the general PLACE receiver path is still evaluating \
             the receiver to a copy and cloning the whole Vec per call",
            seen.len()
        );
    }

    #[test]
    fn indexed_row_push_mutates_the_single_owner_in_place() {
        const N: usize = 2_000;
        let mut env = Env::new();
        env.insert(
            "rows".to_string(),
            Value::array(vec![Value::array(vec![]), Value::array(vec![])]),
        );
        let call = push_call(index_expr(ident("rows"), 0));
        let mut rows_seen: HashSet<usize> = HashSet::new();
        let mut row_seen: HashSet<usize> = HashSet::new();
        for _ in 0..N {
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
            let rows = env.get("rows").expect("rows");
            rows_seen.insert(arr_ptr(rows));
            row_seen.insert(arr_ptr(match rows {
                Value::Array(items) => &items[0],
                other => panic!("expected array, got {:?}", other),
            }));
        }
        let rows = env.get("rows").expect("rows");
        let row0 = match rows {
            Value::Array(items) => &items[0],
            other => panic!("expected array, got {:?}", other),
        };
        assert_eq!(arr_len(row0), N, "every push must land");
        assert!(
            row_seen.len() < 64,
            "`rows[0].push(v)` must mutate the row in place; got {} distinct row buffers \
             for {N} pushes — the `__indexed_elem_` temp still aliases the row Arc",
            row_seen.len()
        );
        assert!(
            rows_seen.len() < 64,
            "`rows[0].push(v)` must not rebuild the OUTER array; got {} distinct outer \
             buffers for {N} pushes",
            rows_seen.len()
        );
    }

    #[test]
    fn field_indexed_row_push_mutates_the_single_owner_in_place() {
        const N: usize = 2_000;
        let mut env = Env::new();
        let mut fields: HashMap<String, Value> = HashMap::new();
        fields.insert(
            "rows".to_string(),
            Value::array(vec![Value::array(vec![]), Value::array(vec![])]),
        );
        env.insert(
            "g".to_string(),
            Value::Object {
                class: "Grid".to_string(),
                fields: Arc::new(fields),
            },
        );
        let call = push_call(index_expr(
            Expr::FieldAccess {
                receiver: Box::new(ident("g")),
                field: "rows".to_string(),
            },
            1,
        ));
        let mut seen: HashSet<usize> = HashSet::new();
        for _ in 0..N {
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
            seen.insert(arr_ptr(match field_of(&env, "g", "rows") {
                Value::Array(items) => &items[1],
                other => panic!("expected array, got {:?}", other),
            }));
        }
        let row1 = match field_of(&env, "g", "rows") {
            Value::Array(items) => &items[1],
            other => panic!("expected array, got {:?}", other),
        };
        assert_eq!(arr_len(row1), N, "every push must land");
        assert!(
            seen.len() < 64,
            "`g.rows[1].push(v)` must mutate the row in place; got {} distinct buffers \
             for {N} pushes",
            seen.len()
        );
    }

    #[test]
    fn field_dict_insert_mutates_the_single_owner_in_place() {
        const N: usize = 2_000;
        let mut env = Env::new();
        let mut fields: HashMap<String, Value> = HashMap::new();
        fields.insert("d".to_string(), Value::Dict(Arc::new(crate::value::DictMap::new())));
        env.insert(
            "r".to_string(),
            Value::Object {
                class: "Reg".to_string(),
                fields: Arc::new(fields),
            },
        );
        let before = counter_snapshot();
        for i in 0..N {
            let call = Expr::MethodCall {
                receiver: Box::new(Expr::FieldAccess {
                    receiver: Box::new(ident("r")),
                    field: "d".to_string(),
                }),
                method: "insert".to_string(),
                args: vec![arg(Expr::String(format!("k{i}"))), arg(Expr::Integer(i as i64))],
                generic_args: vec![],
            };
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
        }
        assert_eq!(dict_len(field_of(&env, "r", "d")), N, "every insert must land");
        // A dict is `Arc<HashMap<..>>`: a rebuilt map is a fresh allocation the
        // allocator readily hands back at the SAME address, so pointer identity
        // (the metric the array tests use on `Vec::as_ptr`) cannot see the copy.
        // Pin the kernel's own counters instead.
        let (calls, elems) = counter_delta(before);
        assert!(
            calls >= N as u64,
            "`r.d.insert(k, v)` must go through the in-place place kernel; it fired {calls} \
             times for {N} inserts — the general PLACE path is still evaluating the receiver \
             to a copy and running the functional `handle_dict_methods`, which clones the \
             whole map per call"
        );
        assert!(
            elems < N as u64,
            "`r.d.insert(k, v)` must not copy the map per call; {elems} entries copied over \
             {N} inserts"
        );
    }

    #[test]
    fn indexed_object_method_does_not_rebuild_the_outer_array() {
        const N: usize = 400;
        let source = "class Counter:\n    v: i64\n    fn inc(mut self):\n        self.v = self.v + 1\n";
        let module = simple_parser::Parser::new(source).parse().expect("parse Counter");
        let class_def = module
            .items
            .iter()
            .find_map(|item| match item {
                simple_parser::ast::Node::Class(cd) if cd.name == "Counter" => Some(cd.clone()),
                _ => None,
            })
            .expect("Counter class in parsed module");
        let mut classes: HashMap<String, Arc<ClassDef>> = HashMap::new();
        classes.insert("Counter".to_string(), Arc::new(class_def));

        let mut env = Env::new();
        let counters: Vec<Value> = (0..N)
            .map(|_| {
                let mut fields: HashMap<String, Value> = HashMap::new();
                fields.insert("v".to_string(), Value::Int(0));
                Value::Object {
                    class: "Counter".to_string(),
                    fields: Arc::new(fields),
                }
            })
            .collect();
        env.insert("arr".to_string(), Value::array(counters));

        let call = Expr::MethodCall {
            receiver: Box::new(index_expr(ident("arr"), 0)),
            method: "inc".to_string(),
            args: vec![],
            generic_args: vec![],
        };
        let before = counter_snapshot();
        for _ in 0..N {
            let (_, update) = handle_method_call_with_self_update(
                &call,
                &mut env,
                &mut HashMap::new(),
                &mut classes,
                &HashMap::new(),
                &HashMap::new(),
            )
            .expect("method call");
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
        }
        let v = match env.get("arr").expect("arr") {
            Value::Array(items) => match &items[0] {
                Value::Object { fields, .. } => fields.get("v").expect("v").clone(),
                other => panic!("expected object, got {:?}", other),
            },
            other => panic!("expected array, got {:?}", other),
        };
        assert_eq!(v, Value::Int(N as i64), "every inc must land on arr[0]");
        // Same allocator-address-reuse caveat as the dict test: the rebuilt outer
        // `Vec` lands at the old address, so only the counters see the copy.
        let (calls, elems) = counter_delta(before);
        assert!(
            calls >= N as u64,
            "`arr[i].inc()` must go through the in-place place kernel; it fired {calls} times \
             for {N} calls — the Index-receiver Object arm is still rebuilding the array with \
             `(*arr).clone()`, which is O(arr.len()) per call"
        );
        assert!(
            elems < N as u64,
            "`arr[i].inc()` must not copy the outer array per call; {elems} elements copied \
             over {N} calls"
        );
    }

    #[test]
    fn genuinely_aliased_nested_field_array_still_copies_on_write() {
        let mut env = Env::new();
        let mut inner: HashMap<String, Value> = HashMap::new();
        inner.insert("xs".to_string(), Value::array(vec![Value::Int(0)]));
        let mut outer: HashMap<String, Value> = HashMap::new();
        outer.insert(
            "inner".to_string(),
            Value::Object {
                class: "Inner".to_string(),
                fields: Arc::new(inner),
            },
        );
        env.insert(
            "o".to_string(),
            Value::Object {
                class: "Outer".to_string(),
                fields: Arc::new(outer),
            },
        );
        let alias = nested_field_of(&env, "o", &["inner", "xs"]).clone();
        env.insert("b".to_string(), alias);
        let call = push_call(Expr::FieldAccess {
            receiver: Box::new(Expr::FieldAccess {
                receiver: Box::new(ident("o")),
                field: "inner".to_string(),
            }),
            field: "xs".to_string(),
        });
        for _ in 0..3 {
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
        }
        assert_eq!(
            arr_len(nested_field_of(&env, "o", &["inner", "xs"])),
            4,
            "o.inner.xs must have grown"
        );
        assert_eq!(arr_len(env.get("b").expect("b")), 1, "the alias must be unchanged");
    }

    #[test]
    fn genuinely_aliased_indexed_row_still_copies_on_write() {
        let mut env = Env::new();
        env.insert(
            "rows".to_string(),
            Value::array(vec![Value::array(vec![Value::Int(0)])]),
        );
        let alias = match env.get("rows").expect("rows") {
            Value::Array(items) => items[0].clone(),
            other => panic!("expected array, got {:?}", other),
        };
        env.insert("b".to_string(), alias);
        let call = push_call(index_expr(ident("rows"), 0));
        for _ in 0..3 {
            let (_, update) = run(&call, &mut env);
            if let Some((name, val)) = update {
                env.insert(name, val);
            }
        }
        let row0 = match env.get("rows").expect("rows") {
            Value::Array(items) => items[0].clone(),
            other => panic!("expected array, got {:?}", other),
        };
        assert_eq!(arr_len(&row0), 4, "rows[0] must have grown");
        assert_eq!(arr_len(env.get("b").expect("b")), 1, "the alias must be unchanged");
    }

    #[test]
    fn genuinely_aliased_field_dict_still_copies_on_write() {
        let mut env = Env::new();
        let mut entries = crate::value::DictMap::new();
        entries.insert("seed".to_string(), Value::Int(0));
        let mut fields: HashMap<String, Value> = HashMap::new();
        fields.insert("d".to_string(), Value::Dict(Arc::new(entries)));
        env.insert(
            "r".to_string(),
            Value::Object {
                class: "Reg".to_string(),
                fields: Arc::new(fields),
            },
        );
        let alias = field_of(&env, "r", "d").clone();
        env.insert("b".to_string(), alias);
        let call = Expr::MethodCall {
            receiver: Box::new(Expr::FieldAccess {
                receiver: Box::new(ident("r")),
                field: "d".to_string(),
            }),
            method: "insert".to_string(),
            args: vec![arg(Expr::String("k".to_string())), arg(Expr::Integer(1))],
            generic_args: vec![],
        };
        let (_, update) = run(&call, &mut env);
        if let Some((name, val)) = update {
            env.insert(name, val);
        }
        assert_eq!(dict_len(field_of(&env, "r", "d")), 2, "r.d must have grown");
        assert_eq!(dict_len(env.get("b").expect("b")), 1, "the alias must be unchanged");
    }

    #[test]
    fn field_array_pop_and_remove_return_the_element_not_the_array() {
        // The fast path routes through `apply_array_mutation_in_place`, the same
        // kernel the slow path uses; pin that the RESULT contract is unchanged.
        let mut env = Env::new();
        let mut fields: HashMap<String, Value> = HashMap::new();
        fields.insert(
            "xs".to_string(),
            Value::array(vec![Value::Int(7), Value::Int(8), Value::Int(9)]),
        );
        env.insert(
            "o".to_string(),
            Value::Object {
                class: "Box".to_string(),
                fields: Arc::new(fields),
            },
        );
        let pop = Expr::MethodCall {
            receiver: Box::new(Expr::FieldAccess {
                receiver: Box::new(ident("o")),
                field: "xs".to_string(),
            }),
            method: "pop".to_string(),
            args: vec![],
            generic_args: vec![],
        };
        let (result, _) = run(&pop, &mut env);
        assert!(
            matches!(result, Value::Int(9)),
            "pop must return the element, got {:?}",
            result
        );
        assert_eq!(arr_len(field_of(&env, "o", "xs")), 2, "pop must shrink the field array");
    }
}

#[cfg(test)]
mod array_set_kernel_tests {
    use super::*;

    fn ints(xs: &[i64]) -> Vec<Value> {
        xs.iter().map(|x| Value::Int(*x)).collect()
    }

    #[test]
    fn set_in_range_and_negative_index_mutate_in_place() {
        let mut v = ints(&[1, 2, 3]);
        apply_array_mutation_in_place("set", &mut v, None, Some(1usize), Some(Value::Int(9))).unwrap();
        apply_array_mutation_in_place("set", &mut v, None, Some((-1i64) as usize), Some(Value::Int(7))).unwrap();
        assert_eq!(v, ints(&[1, 9, 7]));
    }

    #[test]
    fn extend_of_a_boxed_byte_list_takes_packed_bytes() {
        let mut v = ints(&[1, 300]);
        let packed = Value::ByteArray(Arc::new(vec![3, 4]));
        apply_array_mutation_in_place("extend", &mut v, Some(packed), None, None).unwrap();
        let mut want = ints(&[1, 300]);
        want.extend(Value::byte_array_values(&[3, 4]));
        assert_eq!(v, want);
    }

    #[test]
    fn set_out_of_range_returns_false_without_mutating() {
        for raw in [3i64, 100, -4] {
            let mut v = ints(&[1, 2, 3]);
            let r = apply_array_mutation_in_place("set", &mut v, None, Some(raw as usize), Some(Value::Int(9)));
            assert_eq!(r.unwrap(), Some(Value::Bool(false)), "index {raw} must report false");
            assert_eq!(v, ints(&[1, 2, 3]));
        }
    }

    #[test]
    fn byte_array_set_and_fill_span_truncate_wide_integers_in_place() {
        let mut bytes = vec![3u8, 1, 2];
        let (res, widened) =
            apply_byte_array_mutation_in_place("set", &mut bytes, None, Some(0usize), Some(Value::Int(300))).unwrap();
        assert_eq!(res, Some(Value::Bool(true)));
        assert!(widened.is_none());
        assert_eq!(bytes, vec![44u8, 1, 2]);

        let filled = crate::interpreter::interpreter_method::collections::byte_array_fill_span(
            &mut bytes,
            1,
            2,
            &Value::Int(300),
        )
        .unwrap();
        assert!(matches!(
            filled,
            crate::interpreter::interpreter_method::collections::ByteSpanWrite::InPlace(2)
        ));
        assert_eq!(bytes, vec![44u8, 44, 44]);
    }

    #[test]
    fn field_byte_array_push_after_function_call_mutates_in_place() {
        // Bug: interpreter_push_copies_a_field_array_once_passed_to_a_function_2026-12-26.
        // Passing a `[u8]` field to a function coerces it to `Value::ByteArray`.
        // Subsequent `obj.data.push(b)` must still take the in-place fast path
        // (zero full-buffer copies when uniquely owned) while preserving COW
        // isolation when genuinely aliased.
        let mut env = Env::new();
        let mut backing = Vec::with_capacity(64);
        backing.push(1u8);
        let initial_ptr = backing.as_ptr();
        let mut fields: HashMap<String, Value> = HashMap::new();
        fields.insert("data".to_string(), Value::ByteArray(Arc::new(backing)));
        env.insert(
            "acc".to_string(),
            Value::Object {
                class: "Acc".to_string(),
                fields: Arc::new(fields),
            },
        );
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        for b in 2..=32i64 {
            let args = vec![simple_parser::ast::Argument::new(None, Expr::Integer(b))];
            let res = try_field_array_mutation_in_place(
                "acc",
                "data",
                "push",
                &args,
                &mut env,
                &mut functions,
                &mut classes,
                &enums,
                &impl_methods,
            )
            .expect("push succeeds");
            assert!(res.is_some(), "Value::ByteArray field must hit in-place fast path");
        }
        let Value::Object { fields, .. } = env.get("acc").expect("acc present") else {
            panic!("expected Object");
        };
        let Value::ByteArray(arc) = fields.get("data").expect("data present") else {
            panic!("expected ByteArray");
        };
        assert_eq!(arc.len(), 32);
        assert_eq!(
            arc.as_ptr(),
            initial_ptr,
            "uniquely owned Value::ByteArray must mutate in place without reallocating/copying"
        );

        // Now alias `data` and verify COW isolation preserves the alias.
        let alias = Value::ByteArray(Arc::clone(arc));
        env.insert("saved".to_string(), alias);
        let args = vec![simple_parser::ast::Argument::new(None, Expr::Integer(99))];
        let res = try_field_array_mutation_in_place(
            "acc",
            "data",
            "push",
            &args,
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("aliased push succeeds");
        assert!(res.is_some());
        let Value::ByteArray(saved_arc) = env.get("saved").expect("saved") else {
            panic!("expected saved ByteArray");
        };
        assert_eq!(saved_arc.len(), 32, "aliased copy must remain untouched");
        let Value::Object { fields, .. } = env.get("acc").expect("acc") else {
            panic!("expected Object");
        };
        let Value::ByteArray(updated_arc) = fields.get("data").expect("data") else {
            panic!("expected ByteArray");
        };
        assert_eq!(updated_arc.len(), 33);
        assert_eq!(updated_arc[32], 99);
    }
}
