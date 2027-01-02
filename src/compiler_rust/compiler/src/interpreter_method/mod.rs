// Method call dispatcher - delegates to type-specific handlers

pub(crate) mod collections;
pub(crate) mod primitives;
pub(crate) mod special;

use super::{
    eval_arg, eval_arg_int, eval_arg_usize, evaluate_expr, exec_function, exec_function_with_captured_env,
    find_and_exec_method, instantiate_class, instantiate_class_with_def,
    interpreter_call::{evaluate_arguments_with_places, exec_function_with_values_and_writeback, select_named_static_overload},
    try_method_missing, Enums, ImplMethods,
    BITFIELDS, BLANKET_IMPL_METHODS, BLOCK_SCOPED_ENUMS, GLOBAL_ENUMS, GLOBAL_IMPL_METHODS, TRAIT_IMPLS,
};
use crate::error::{codes, typo, CompileError, ErrorContext};
use crate::value::{format_f32_display, Env, Value};
use simple_parser::ast::{Argument, ClassDef, Expr, FunctionDef, Type};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::Arc;

/// `obj.name(args)` where `name` is a callable FIELD (lambda, function, block
/// closure, native function, constructor, or `__call__` object) rather than a
/// method. Shared by the `Value::Object` and `Value::ClassInstance` receiver
/// arms of `call_method` so `self.callback(x)` behaves the same on a struct
/// and a class. `Ok(None)` when the field holds no callable shape.
#[allow(clippy::too_many_arguments)] // reason: mirrors the dispatcher it is split out of
pub(crate) fn call_callable_field(
    field_value: &Value,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    match field_value {
        Value::Lambda {
            params,
            body,
            env: captured_env,
        } => {
            if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("pass arguments positionally to function values");
                return Err(CompileError::semantic_with_context(
                    crate::hir::named_arg_function_value_message("the field", named),
                    ctx,
                ));
            }
            // Route through `exec_lambda` so field-stored lambda calls share the
            // exact parameter local-marking, DoBlock execution, and write-back
            // semantics of direct lambda calls (`val f = obj.cb; f(...)`).
            crate::interpreter::interpreter_call::exec_lambda(
                params,
                body,
                args,
                env,
                &mut Env::clone(captured_env),
                functions,
                classes,
                enums,
                impl_methods,
            )
            .map(Some)
        }
        Value::Function { def, captured_env, .. } => {
            if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("pass arguments positionally to function values");
                return Err(CompileError::semantic_with_context(
                    crate::hir::named_arg_function_value_message("the field", named),
                    ctx,
                ));
            }
            // Call the function stored in the field
            exec_function_with_captured_env(
                def,
                args,
                env,
                &mut Env::clone(captured_env),
                functions,
                classes,
                enums,
                impl_methods,
            )
            .map(Some)
        }
        // Any OTHER callable field shape (block closure, native
        // function, constructor, or an object implementing the
        // `__call__` protocol) routes through the single place that
        // knows which `Value` variants are invocable, so
        // `obj.handler(x)` agrees with `(obj.handler)(x)`.
        other => {
            let candidate = other.clone();
            if matches!(
                candidate,
                Value::BlockClosure { .. }
                    | Value::NativeFunction(_)
                    | Value::Constructor { .. }
                    | Value::Object { .. }
                    | Value::ClassInstance(_)
            ) {
                return crate::interpreter::interpreter_call::call_value_as_callable(
                    candidate,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                );
            }
            Ok(None)
        }
    }
}

/// Byte offset of the first byte >= 0x80, or `bytes.len()` when all-ASCII.
/// Word-at-a-time so an all-ASCII document costs ~len/8 iterations.
fn first_non_ascii(bytes: &[u8]) -> usize {
    let mut i = 0usize;
    while i + 8 <= bytes.len() {
        let w = u64::from_ne_bytes(bytes[i..i + 8].try_into().unwrap());
        if w & 0x8080_8080_8080_8080 != 0 {
            break;
        }
        i += 8;
    }
    while i < bytes.len() && bytes[i] < 0x80 {
        i += 1;
    }
    i
}

// Memo for `char_code_at`'s ASCII fast path. The interpreter's strings are
// `Arc<String>` with no spare header bits (unlike the two native runtimes, which
// cache the same fact in the string header), so the answer is memoized here,
// keyed on Arc identity.
//
// Soundness: each slot holds its own `Arc` clone, which keeps that allocation
// alive, so a pointer can never be recycled under a live entry -- `Arc::ptr_eq`
// therefore cannot alias two different strings. Strings are immutable, so a hit
// stays valid. 4 slots (round-robin) rather than 1 so that alternating between a
// couple of documents does not thrash back to a rescan on every call.
const ASCII_MEMO_SLOTS: usize = 4;

thread_local! {
    static ASCII_MEMO: RefCell<(Vec<(Arc<String>, bool)>, usize)> =
        const { RefCell::new((Vec::new(), 0)) };
}

/// True when `s` contains no byte >= 0x80. Memoized per string allocation.
///
/// `pub(crate)` (not just module-private) so `interpreter::expr::collections`'s
/// `indexed_string_char` (the `s[i]` path) can share this memo instead of
/// re-running its own `s.is_ascii()` scan per call -- see that file.
pub(crate) fn shared_text_is_ascii(s: &Arc<String>) -> bool {
    ASCII_MEMO.with(|cell| {
        let mut m = cell.borrow_mut();
        let (slots, next) = &mut *m;
        for (cached, is_ascii) in slots.iter() {
            if Arc::ptr_eq(cached, s) {
                return *is_ascii;
            }
        }
        let is_ascii = first_non_ascii(s.as_bytes()) == s.len();
        if slots.len() < ASCII_MEMO_SLOTS {
            slots.push((Arc::clone(s), is_ascii));
        } else {
            slots[*next] = (Arc::clone(s), is_ascii);
            *next = (*next + 1) % ASCII_MEMO_SLOTS;
        }
        is_ascii
    })
}

/// Drop the `char_code_at` ASCII memo, releasing the `Arc` clones it holds.
pub fn clear_ascii_memo() {
    ASCII_MEMO.with(|cell| {
        let mut m = cell.borrow_mut();
        m.0.clear();
        m.1 = 0;
    });
}

/// Code-point length of `s` (ADR-005 item 5: user-facing `len()` counts code
/// points). ASCII text (memoized) answers in O(1) from the byte length.
pub(crate) fn text_cp_len(s: &Arc<String>) -> usize {
    if shared_text_is_ascii(s) {
        s.len()
    } else {
        s.chars().count()
    }
}

/// Text `to_i64` / `to_i32` / `to_i16` / `to_i8`: the ONE conversion shared by
/// the direct string arm (`string.rs`) and the nested-call dispatcher
/// (`interpreter_helpers/method_dispatch.rs`), so a chained receiver
/// (`"a".trim().to_i64()`) and a bound one (`t.to_i64()`) always agree.
/// Trimmed integer parse; on failure a single character answers its
/// codepoint (there is no runtime `char` value — `for ch in text` yields a
/// one-character text, so `ch.to_i32()` in a char-code hash loop must be
/// input-dependent), anything else 0. Never nil: the call is i64-typed.
pub(crate) fn text_to_fixed_width_int(s: &str) -> i64 {
    match s.trim().parse::<i64>() {
        Ok(n) => n,
        Err(_) => {
            let mut chars = s.chars();
            match (chars.next(), chars.next()) {
                (Some(only), None) => only as i64,
                _ => 0,
            }
        }
    }
}

// Thread-local storage for pinned strings used by the "ptr" method on strings.
// Strings are kept alive here so that raw pointers returned to SFFI/codegen remain valid.
// Call `clear_pinned_strings()` between test runs or when the interpreter resets to reclaim memory.
thread_local! {
    static PINNED_STRINGS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

/// Clear the thread-local pinned-string cache to free memory.
pub fn clear_pinned_strings() {
    PINNED_STRINGS.with(|cell| {
        cell.borrow_mut().clear();
    });
}

pub(crate) fn is_bdd_matcher_name(method: &str) -> bool {
    matches!(
        method,
        "to_equal"
            | "to_be"
            | "to_contain"
            | "to_include"
            | "to_be_truthy"
            | "to_be_falsy"
            | "to_be_true"
            | "to_be_false"
            | "to_be_nil"
            | "to_be_none"
            | "to_be_some"
            | "to_be_greater_than"
            | "to_be_less_than"
            | "to_be_greater_than_or_equal"
            | "to_be_gte"
            | "to_be_at_least"
            | "to_be_less_than_or_equal"
            | "to_be_lte"
            | "to_be_at_most"
            | "to_start_with"
            | "to_end_with"
            | "to_not_equal"
            | "to_not_contain"
            | "not_to_contain"
            | "not_to_include"
            | "to_not_include"
            | "to_not_be_nil"
            | "to"
            | "not_to"
            | "to_not"
    )
}

/// Evaluate a postfix BDD matcher against an already-evaluated receiver and
/// optional first argument value. Shared by top-level `evaluate_method_call`
/// (`expect(x).to_*`) and nested/chained `call_method_on_value`
/// (`xs.len().to_*`). Returns `Ok(None)` when `method` is not a BDD matcher.
#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_bdd_matcher_on_values(
    recv_val: &Value,
    method: &str,
    arg0: Option<&Value>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if !is_bdd_matcher_name(method) {
        return Ok(None);
    }

    use crate::interpreter::interpreter_call::{
        eval_cmp_on_values, finish_bdd_matcher, push_bdd_failure, BDD_EXPECT_FAILED, BDD_EXPECT_PROVISIONAL,
        BDD_EXPECT_SEQ, BDD_MATCHER_COUNT, BDD_MATCHER_RAN, BDD_PROVISIONAL_SEQ,
    };

    // TARGETED retraction: clear the provisional only when it was raised by
    // the expect this matcher is chained to. Clearing unconditionally
    // destroyed a genuine bare `expect <cond>` failure raised by a
    // different expect in the same example — see
    // doc/08_tracking/bug/bare_expect_statement_vacuous_2026-08-18.md.
    let owns_provisional = BDD_PROVISIONAL_SEQ.with(|cell: &RefCell<usize>| *cell.borrow())
        == BDD_EXPECT_SEQ.with(|cell: &RefCell<usize>| *cell.borrow());
    if owns_provisional {
        BDD_EXPECT_PROVISIONAL.with(|cell: &RefCell<bool>| *cell.borrow_mut() = false);
        BDD_PROVISIONAL_SEQ.with(|cell: &RefCell<usize>| *cell.borrow_mut() = 0);
    }
    // Monotonic within an example: records that a matcher checked the expect
    // receiver, so a re-set provisional flag can't false-fail the example.
    BDD_MATCHER_RAN.with(|cell: &RefCell<bool>| *cell.borrow_mut() = true);
    // Counted form, paired with BDD_EXPECT_NEEDS_MATCHER, so a vacuous
    // `expect(<non-bool>)` is caught even when a sibling expect in the same
    // example did chain a matcher. See bdd.rs for the contract.
    BDD_MATCHER_COUNT.with(|cell: &RefCell<usize>| *cell.borrow_mut() += 1);

    let record_failure = |failure_msg: String| {
        BDD_EXPECT_FAILED.with(|cell: &RefCell<bool>| *cell.borrow_mut() = true);
        push_bdd_failure(failure_msg);
    };

    let matched = match method {
        "to_equal" | "to_be" => {
            let expected = arg0.cloned().unwrap_or(Value::Nil);
            // Route through `eval_cmp_on_values(BinOp::Eq, ...)` so `to_equal` /
            // `to_be` match `==` semantics (nullable bridging + user `__eq__`
            // on classes and Option-wrapped classes + Decision 38 identity).
            let ok = eval_cmp_on_values(
                simple_parser::ast::BinOp::Eq,
                recv_val.clone(),
                expected.clone(),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?
            .truthy();
            if !ok {
                record_failure(format!(
                    "expected {} to equal {}",
                    recv_val.to_display_string(),
                    expected.to_display_string()
                ));
            }
            ok
        }
        "to_contain" | "to_include" => {
            let needle = arg0.cloned().unwrap_or(Value::Nil);
            let ok = match recv_val {
                Value::Str(s) => matches!(&needle, Value::Str(n) if s.contains(n.as_str())),
                Value::Array(arr) => arr.contains(&needle),
                _ => false,
            };
            if !ok {
                record_failure(format!(
                    "expected {} to contain {}",
                    recv_val.to_display_string(),
                    needle.to_display_string()
                ));
            }
            ok
        }
        "to_be_truthy" => {
            let ok = recv_val.truthy();
            if !ok {
                record_failure(format!("expected {} to be truthy", recv_val.to_display_string()));
            }
            ok
        }
        "to_be_falsy" => {
            let ok = !recv_val.truthy();
            if !ok {
                record_failure(format!("expected {} to be falsy", recv_val.to_display_string()));
            }
            ok
        }
        "to_be_true" => {
            // Strict equality (not just truthy) — mirrors ExpectHelper.to_be_true.
            let ok = *recv_val == Value::Bool(true);
            if !ok {
                record_failure(format!("expected true, got {}", recv_val.to_display_string()));
            }
            ok
        }
        "to_be_false" => {
            // Strict equality (not just falsy) — mirrors ExpectHelper.to_be_false.
            let ok = *recv_val == Value::Bool(false);
            if !ok {
                record_failure(format!("expected false, got {}", recv_val.to_display_string()));
            }
            ok
        }
        "to_be_nil" => {
            let ok = recv_val.is_nil_like();
            if !ok {
                record_failure(format!("expected {} to be nil", recv_val.to_display_string()));
            }
            ok
        }
        // Optional presence, the same predicate as `.is_none()` / `.is_some()`
        // on an Option (`Option::None` and a flat nil are both absent).
        "to_be_none" => {
            let ok = recv_val.is_nil_like();
            if !ok {
                record_failure(format!("expected None, got {}", recv_val.to_display_string()));
            }
            ok
        }
        "to_be_some" => {
            let ok = !recv_val.is_nil_like();
            if !ok {
                record_failure(format!("expected Some(_), got {}", recv_val.to_display_string()));
            }
            ok
        }
        "to_be_greater_than" => {
            let expected = arg0.cloned().unwrap_or(Value::Int(0));
            let ok = numeric_ordering(recv_val, &expected).is_some_and(|ordering| ordering.is_gt());
            if !ok {
                record_failure(format!(
                    "expected {} to be greater than {}",
                    recv_val.to_display_string(),
                    expected.to_display_string()
                ));
            }
            ok
        }
        "to_be_less_than" => {
            let expected = arg0.cloned().unwrap_or(Value::Int(0));
            let ok = numeric_ordering(recv_val, &expected).is_some_and(|ordering| ordering.is_lt());
            if !ok {
                record_failure(format!(
                    "expected {} to be less than {}",
                    recv_val.to_display_string(),
                    expected.to_display_string()
                ));
            }
            ok
        }
        "to_be_greater_than_or_equal" | "to_be_gte" | "to_be_at_least" => {
            let expected = arg0.cloned().unwrap_or(Value::Int(0));
            let ok = numeric_ordering(recv_val, &expected).is_some_and(|ordering| ordering.is_gt() || ordering.is_eq());
            if !ok {
                record_failure(format!(
                    "expected {} to be greater than or equal to {}",
                    recv_val.to_display_string(),
                    expected.to_display_string()
                ));
            }
            ok
        }
        "to_be_less_than_or_equal" | "to_be_lte" | "to_be_at_most" => {
            let expected = arg0.cloned().unwrap_or(Value::Int(0));
            let ok = numeric_ordering(recv_val, &expected).is_some_and(|ordering| ordering.is_lt() || ordering.is_eq());
            if !ok {
                record_failure(format!(
                    "expected {} to be less than or equal to {}",
                    recv_val.to_display_string(),
                    expected.to_display_string()
                ));
            }
            ok
        }
        "to_start_with" => {
            let prefix = arg0.cloned().unwrap_or_else(|| Value::text(String::new()));
            let ok = matches!((recv_val, &prefix), (Value::Str(s), Value::Str(p)) if s.starts_with(p.as_str()));
            if !ok {
                record_failure(format!(
                    "expected {} to start with {}",
                    recv_val.to_display_string(),
                    prefix.to_display_string()
                ));
            }
            ok
        }
        "to_end_with" => {
            let suffix = arg0.cloned().unwrap_or_else(|| Value::text(String::new()));
            let ok = matches!((recv_val, &suffix), (Value::Str(s), Value::Str(p)) if s.ends_with(p.as_str()));
            if !ok {
                record_failure(format!(
                    "expected {} to end with {}",
                    recv_val.to_display_string(),
                    suffix.to_display_string()
                ));
            }
            ok
        }
        "to_not_equal" => {
            let expected = arg0.cloned().unwrap_or(Value::Nil);
            let ok = eval_cmp_on_values(
                simple_parser::ast::BinOp::NotEq,
                recv_val.clone(),
                expected.clone(),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?
            .truthy();
            if !ok {
                record_failure(format!(
                    "expected {} to not equal {}",
                    recv_val.to_display_string(),
                    expected.to_display_string()
                ));
            }
            ok
        }
        "to_not_contain" | "to_not_include" | "not_to_contain" | "not_to_include" => {
            let needle = arg0.cloned().unwrap_or(Value::Nil);
            let contains = match recv_val {
                Value::Str(s) => matches!(&needle, Value::Str(n) if s.contains(n.as_str())),
                Value::Array(arr) => arr.contains(&needle),
                _ => false,
            };
            let ok = !contains;
            if !ok {
                record_failure(format!(
                    "expected {} to not contain {}",
                    recv_val.to_display_string(),
                    needle.to_display_string()
                ));
            }
            ok
        }
        "to_not_be_nil" => {
            let ok = !recv_val.is_nil_like();
            if !ok {
                record_failure("expected value to not be nil, got nil".to_string());
            }
            ok
        }
        "to" | "not_to" | "to_not" => {
            let matcher = arg0.cloned().unwrap_or(Value::Nil);
            let inner = match &matcher {
                Value::Matcher(m) => m.matches(recv_val),
                other => *recv_val == *other,
            };
            let is_negated = method == "not_to" || method == "to_not";
            let ok = if is_negated { !inner } else { inner };
            if !ok {
                record_failure(format!(
                    "expected {:?} {} {:?}",
                    recv_val,
                    if is_negated { "not to match" } else { "to match" },
                    matcher
                ));
            }
            ok
        }
        _ => return Ok(None),
    };

    finish_bdd_matcher(Value::Bool(matched)).map(Some)
}

#[allow(clippy::too_many_arguments)]
fn eval_bdd_matcher_method(
    recv_val: &Value,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if !is_bdd_matcher_name(method) {
        return Ok(None);
    }
    let arg0 = if args.is_empty() {
        None
    } else {
        let mut evaluated = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
        if matches!(method, "to_equal" | "to_be" | "to_not_equal")
            && crate::interpreter::is_high_bit_unsuffixed_int_literal(&args[0].value)
            && matches!(recv_val.unwrap_option_payload(), Value::UInt { width: 64, .. })
        {
            if let Value::Int(i) = evaluated {
                if i < 0 {
                    evaluated = Value::UInt {
                        value: i as u64,
                        width: 64,
                    };
                }
            }
        }
        Some(evaluated)
    };
    eval_bdd_matcher_on_values(
        recv_val,
        method,
        arg0.as_ref(),
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )
}

#[allow(clippy::too_many_arguments)]
fn try_exec_ufcs_method(
    recv_val: &Value,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<(Value, Option<Value>)>, CompileError> {
    let Some(func) = crate::interpreter::interpreter_call::caller_bound_function(method, functions) else {
        return Ok(None);
    };
    if !crate::interpreter::interpreter_call::ufcs_receiver_accepted(&func, recv_val, classes, enums) {
        return Ok(None);
    }
    if matches!(
        method,
        "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "is_some" | "is_none"
    ) && !func.params.iter().any(|p| p.variadic)
        && 1 + args.len() > func.params.len()
    {
        return Ok(None);
    }
    crate::interpreter::interpreter_call::gate_private_call(&func.name, &func)?;
    if let Some(rest) = func.params.get(1..) {
        crate::interpreter::interpreter_call::reject_accessor_args(&func.name, rest, args, env, functions, classes, enums)?;
        crate::interpreter::interpreter_call::reject_typed_literal_args_for_slice(rest, args)
            .map_err(|e| crate::interpreter::interpreter_call::name_callee(e, &func))?;
    }
    let mut arg_values = vec![recv_val.clone()]; // Receiver becomes first argument
    for arg in args {
        let val = evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?;
        arg_values.push(val);
    }
    // `recv.f(args)` is `f(recv, args)`: a receiver parameter that writes back
    // (free `me`, or `mut`) hands its final value to the caller to publish.
    crate::interpreter::interpreter_call::exec_ufcs_function_with_values(
        &func,
        &arg_values,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )
    .map(Some)
}

fn numeric_ordering(left: &Value, right: &Value) -> Option<Ordering> {
    match (left, right) {
        (Value::Int(a), Value::Int(b)) => Some(a.cmp(b)),
        (Value::UInt { value: a, .. }, Value::UInt { value: b, .. }) => Some(a.cmp(b)),
        (Value::Int(a), Value::UInt { value: b, .. }) => {
            if *a < 0 {
                Some(Ordering::Less)
            } else {
                Some((*a as u64).cmp(b))
            }
        }
        (Value::UInt { value: a, .. }, Value::Int(b)) => {
            if *b < 0 {
                Some(Ordering::Greater)
            } else {
                Some(a.cmp(&(*b as u64)))
            }
        }
        (Value::Float(a), Value::Float(b)) => a.partial_cmp(b),
        (Value::Float32(a), Value::Float32(b)) => a.partial_cmp(b),
        (Value::Float(a), Value::Float32(b)) => a.partial_cmp(&(*b as f64)),
        (Value::Float32(a), Value::Float(b)) => (*a as f64).partial_cmp(b),
        (Value::Float(a), b) => a.partial_cmp(&numeric_as_f64(b)?),
        (a, Value::Float(b)) => numeric_as_f64(a)?.partial_cmp(b),
        (Value::Float32(a), b) => (*a as f64).partial_cmp(&numeric_as_f64(b)?),
        (a, Value::Float32(b)) => numeric_as_f64(a)?.partial_cmp(&(*b as f64)),
        _ => None,
    }
}

fn numeric_as_f64(value: &Value) -> Option<f64> {
    match value {
        Value::Int(i) => Some(*i as f64),
        Value::UInt { value, .. } => Some(*value as f64),
        Value::Float(f) => Some(*f),
        Value::Float32(f) => Some(*f as f64),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)] // reason: mirrors the method dispatcher ABI.
fn try_bare_some_option_method(
    recv_val: &Value,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    let payload = Some(Box::new(recv_val.clone()));
    let option_val = Value::Enum {
        enum_name: "Option".to_string(),
        variant: "Some".to_string(),
        payload: payload.clone(),
    };
    special::handle_option_methods(
        &option_val,
        "Option",
        "Some",
        &payload,
        method,
        args,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )
}

// Re-export the with-self-update functions
pub(crate) use collections::dict_read_method_on_values;
pub(crate) use special::{
    evaluate_call_args, exec_function_with_self_return, find_and_exec_method_with_self,
    find_and_exec_method_with_self_owned, exec_resolved_method_with_self_owned_values, lookup_class_method_index,
    lookup_impl_method_index, resolve_object_method, ResolvedMethod,
};

/// `expect(<subject>)` with exactly one positional argument — the only
/// receiver the BDD matcher sugar below may rewrite, so a user struct with a
/// `not` field (or a differently-shaped user `expect`) is never captured.
fn is_bare_expect_call(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Call { callee, args }
            if matches!(callee.as_ref(), Expr::Identifier(n) if n == "expect")
                && args.len() == 1
                && args[0].name.is_none()
    )
}

/// Peel the BDD negation link off a matcher receiver:
/// `expect(x)` -> (expect(x), false); `expect(x).not` / `expect(x).not_()`
/// -> (expect(x), true). `None` for anything else. Mirrors
/// `peel_expect_matcher_receiver` in `hir/lower/stmt_lowering.rs`, so the
/// interpreter and native lowering accept the same chain shapes.
#[allow(clippy::borrowed_box)] // reason: evaluate_method_call takes &Box<Expr>
pub(crate) fn peel_bdd_matcher_receiver(receiver: &Box<Expr>) -> Option<(&Box<Expr>, bool)> {
    if is_bare_expect_call(receiver) {
        return Some((receiver, false));
    }
    match receiver.as_ref() {
        Expr::FieldAccess { receiver: inner, field } if (field == "not" || field == "not_") && is_bare_expect_call(inner) => {
            Some((inner, true))
        }
        Expr::MethodCall {
            receiver: inner,
            method,
            args,
            ..
        } if (method == "not" || method == "not_") && args.is_empty() && is_bare_expect_call(inner) => Some((inner, true)),
        _ => None,
    }
}

/// Arg-less matchers that may be written paren-less (`expect(x).to_be_nil`),
/// which the parser produces as a FieldAccess rather than a MethodCall.
pub(crate) fn is_argless_bdd_matcher(name: &str) -> bool {
    matches!(
        name,
        "to_be_nil" | "to_be_none" | "to_be_some" | "to_be_truthy" | "to_be_falsy" | "to_be_true" | "to_be_false" | "to_not_be_nil"
    )
}

/// Evaluate a matcher reached through the negation link,
/// `expect(x).not.<matcher>(args)`. Matchers with a dedicated negated arm map
/// onto it (so the failure message stays specific); any other `to_*` matcher
/// is run in its positive form with its failure state suppressed, and the
/// example fails iff the positive form MATCHED.
#[allow(clippy::borrowed_box, clippy::too_many_arguments)] // reason: mirrors evaluate_method_call
pub(crate) fn evaluate_negated_bdd_matcher(
    expect_call: &Box<Expr>,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    // `.not.to_not_x` is a double negation: the positive `to_x`.
    if let Some(rest) = method.strip_prefix("to_not_") {
        let positive = format!("to_{rest}");
        return evaluate_method_call(expect_call, &positive, args, env, functions, classes, enums, impl_methods);
    }
    let direct = match method {
        "to_equal" | "to_be" => Some("to_not_equal"),
        "to_contain" => Some("to_not_contain"),
        "to_include" => Some("to_not_include"),
        "to_be_nil" => Some("to_not_be_nil"),
        "to_be_none" => Some("to_be_some"),
        "to_be_some" => Some("to_be_none"),
        "to" => Some("not_to"),
        _ => None,
    };
    if let Some(negated) = direct {
        return evaluate_method_call(expect_call, negated, args, env, functions, classes, enums, impl_methods);
    }
    use crate::interpreter::interpreter_call::{
        finish_bdd_matcher, BDD_EXPECT_FAILED, BDD_EXPECT_PROVISIONAL, BDD_FAILURE_MSG, push_bdd_failure, BDD_INSIDE_IT,
        BDD_PROVISIONAL_MSG, BDD_PROVISIONAL_SEQ,
    };
    // The positive form's failure state is suppressed wholesale: the hard
    // flag AND the provisional (hollow-expect) flag the re-evaluated
    // `expect(x)` raises for a falsy subject. A positive matcher outside the
    // provisional-clearing list would otherwise leave that provisional
    // standing and false-fail the example at its end, even though the
    // negation passed.
    let saved_failed = BDD_EXPECT_FAILED.with(|cell| *cell.borrow());
    let saved_msg = BDD_FAILURE_MSG.with(|cell| cell.borrow().clone());
    let saved_provisional = BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow());
    let saved_provisional_msg = BDD_PROVISIONAL_MSG.with(|cell| cell.borrow().clone());
    let saved_provisional_seq = BDD_PROVISIONAL_SEQ.with(|cell| *cell.borrow());
    // No `?` here: the saved state is restored before an error propagates
    // too, so a failing positive matcher never leaks its flags.
    // The positive form runs as if inside an `it`, so its own mismatch is only
    // flagged (and suppressed below), never made fatal by `finish_bdd_matcher`
    // outside an example; the negation's verdict is finished at the end.
    let saved_inside_it = BDD_INSIDE_IT.with(|cell| cell.replace(true));
    let positive = evaluate_method_call(expect_call, method, args, env, functions, classes, enums, impl_methods);
    BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = saved_inside_it);
    BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = saved_failed);
    BDD_FAILURE_MSG.with(|cell| *cell.borrow_mut() = saved_msg);
    BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow_mut() = saved_provisional);
    BDD_PROVISIONAL_MSG.with(|cell| *cell.borrow_mut() = saved_provisional_msg);
    BDD_PROVISIONAL_SEQ.with(|cell| *cell.borrow_mut() = saved_provisional_seq);
    let positive = positive?;
    let Value::Bool(matched) = positive else {
        return Err(CompileError::semantic(format!(
            "`expect(..).not.{method}` is not a BDD matcher: the positive form returned {} instead of a match result",
            positive.to_display_string()
        )));
    };
    if matched {
        BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
        push_bdd_failure(format!("expected `{method}` not to match, but it did"));
    }
    finish_bdd_matcher(Value::Bool(!matched))
}

/// `recv.is_some()` / `recv.is_none()` on a receiver statically declared
/// `T?` / `Option<T>`: the presence test, never a user class method or
/// top-level fn of that name (the seed JIT's `receiver_is_source_optional`
/// rule; Fable decision 2026-12-05 Q1). `None` = not this case. Called
/// first by every method-call route (`Expr::MethodCall` evaluation runs its
/// field/identifier fast paths before `evaluate_method_call`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_declared_optional_presence(
    receiver: &Expr,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if !args.is_empty() || !matches!(method, "is_some" | "is_none") {
        return Ok(None);
    }
    let receiver_base = match receiver {
        Expr::GenericInst { expr, .. } => expr.as_ref(),
        other => other,
    };
    if !receiver_declared_optional(receiver_base, env, classes) {
        return Ok(None);
    }
    let recv_val = evaluate_expr(receiver, env, functions, classes, enums, impl_methods)?.deref_pointer();
    let present = match &recv_val {
        Value::Nil => false,
        Value::Enum { enum_name, variant, .. } if enum_name == "Option" => variant == "Some",
        _ => true,
    };
    Ok(Some(Value::Bool(if method == "is_some" { present } else { !present })))
}

/// True when `receiver` is statically declared `T?` / `Option<T>`: a frame
/// local or parameter so declared, or a field (`self.m`, `w.m`, `a.b.m`)
/// whose class declares it optional. Read without evaluating anything, so a
/// receiver with side effects is never run twice; other shapes (calls,
/// indexing, unannotated locals) have no declared type here and answer false.
fn receiver_declared_optional(receiver: &Expr, env: &Env, classes: &HashMap<String, Arc<ClassDef>>) -> bool {
    match receiver {
        Expr::Identifier(name) => env.is_declared_optional(name),
        Expr::FieldAccess { receiver: owner, field } => {
            receiver_declared_field_type(owner, field, env, classes)
                .is_some_and(|ty| Env::is_optional_type(Some(&ty)))
        }
        Expr::MethodCall {
            receiver: arr_expr,
            method,
            args,
            ..
        } if (args.is_empty() && matches!(method.as_str(), "last" | "first" | "pop"))
            || (args.len() == 1 && matches!(method.as_str(), "get" | "at")) =>
        {
            receiver_declared_array_of_optional(arr_expr, env, classes)
        }
        Expr::Index { receiver: arr_expr, .. } => receiver_declared_array_of_optional(arr_expr, env, classes),
        _ => false,
    }
}

fn receiver_declared_field_type(
    owner: &Expr,
    field: &str,
    env: &Env,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> Option<Type> {
    let class_def = match static_field_path_value(owner, env) {
        Some(Value::ClassInstance(inst)) => {
            let class_name = inst.class().to_string();
            inst.with_fields(|fields| {
                crate::interpreter::resolve_class_for_instance(classes, &class_name, fields)
            })
        }
        Some(Value::Object { class, fields }) => {
            crate::interpreter::resolve_class_for_instance(classes, &class, &fields)
        }
        _ => return None,
    }?;
    class_def
        .fields
        .iter()
        .find(|f| f.name == field)
        .map(|decl| decl.ty.clone())
}

fn receiver_declared_array_of_optional(
    receiver: &Expr,
    env: &Env,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> bool {
    let receiver_base = match receiver {
        Expr::GenericInst { expr, .. } => expr.as_ref(),
        other => other,
    };
    let declared = match receiver_base {
        Expr::Identifier(name) => env.declared_slot_type(name).cloned(),
        Expr::FieldAccess { receiver: owner, field } => {
            receiver_declared_field_type(owner, field, env, classes)
        }
        _ => None,
    };
    let Some(ty) = declared else {
        return false;
    };
    let mut resolved = crate::interpreter::resolve_declared_type_alias(&ty);
    while let Type::Capability { inner, .. } = resolved {
        resolved = crate::interpreter::resolve_declared_type_alias(&inner);
    }
    matches!(resolved, Type::Array { element, .. } if Env::is_optional_type(Some(&element)))
}

/// Value of an `ident(.field)*` path read from `env` without evaluation.
fn static_field_path_value(expr: &Expr, env: &Env) -> Option<Value> {
    let val = match expr {
        Expr::Identifier(name) => env.get(name).cloned()?,
        Expr::FieldAccess { receiver, field } => match static_field_path_value(receiver, env)? {
            Value::ClassInstance(inst) => inst.field(field)?,
            Value::Object { fields, .. } => fields.get(field).cloned()?,
            _ => return None,
        },
        _ => return None,
    };
    Some(val.deref_pointer())
}

fn use_bare_module_fallback(receiver_in_env: bool, receiver_is_class: bool, receiver_is_enum: bool) -> bool {
    !receiver_in_env && !receiver_is_class && !receiver_is_enum
}

/// Main entry point for method call evaluation
#[allow(clippy::borrowed_box, clippy::too_many_arguments)] // reason: Box<dyn Trait> dispatch with ABI-locked entry; refactoring deferred
/// ADR-005: `char.from_code(n)` inverts `.ord()`. A non-scalar code point
/// (surrogate, > U+10FFFF) is an error, never a silent NUL. The value is a
/// 1-char text until the char value type lands.
pub(crate) fn char_from_code(args: &[Value]) -> Result<Value, CompileError> {
    let code = match args.first() {
        Some(v) => v.as_int()?,
        None => return Err(CompileError::semantic("char.from_code expects one integer code point")),
    };
    match u32::try_from(code).ok().and_then(char::from_u32) {
        Some(ch) => Ok(Value::text(ch.to_string())),
        None => Err(CompileError::semantic(format!("char.from_code: {code} is not a Unicode scalar value"))),
    }
}

pub(crate) fn evaluate_method_call(
    receiver: &Box<Expr>,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    evaluate_method_call_inner(receiver, method, args, env, functions, classes, enums, impl_methods, None)
}

#[allow(clippy::borrowed_box, clippy::too_many_arguments)]
fn evaluate_method_call_inner(
    receiver: &Box<Expr>,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    ufcs_updated_recv: Option<&mut Option<Value>>,
) -> Result<Value, CompileError> {
    if std::env::var("SIMPLE_DEBUG_WBMA").is_ok() {
        eprintln!("[eval-method-call] method={} argc={}", method, args.len());
    }
    // Support module-style dot calls (lib.func()) by resolving directly to imported functions/classes.
    let receiver_base = match receiver.as_ref() {
        Expr::GenericInst { expr, .. } => expr.as_ref(),
        other => other,
    };
    // A receiver named by a pending `use lazy` of this module loads first
    // (`items.push(x)` never evaluates `items` as a plain identifier).
    if let Expr::Identifier(lazy_name) = receiver_base {
        crate::interpreter::interpreter_module::force_lazy_import_bound_here(lazy_name, env, functions, classes)?;
    }
    if let Expr::Identifier(module_name) = receiver_base {
        if method == "empty" {
            if let Ok(filter) = std::env::var("SIMPLE_INTERPRETER_CALL_TRACE") {
                if filter == "1" || filter == "all" || method.contains(&filter) {
                    eprintln!(
                        "[interp-call-route] route=method receiver={} name={} argc={} env={} class={}",
                        module_name,
                        method,
                        args.len(),
                        env.get(module_name).is_some(),
                        classes.contains_key(module_name)
                    );
                }
            }
        }
        // A `module_name` that isn't a local binding and isn't a class can
        // still be a genuine ENUM TYPE name (`EnumName.Variant(args)`) --
        // `env` here is the CURRENT (often function-local) environment, which
        // does not carry the module-level `Value::EnumType` binding that
        // `evaluate_module_impl`'s first pass inserts only into the
        // module-level `env` (see `interpreter/expr/literals.rs`'s
        // `Expr::Identifier` handling, which already falls back to
        // `enums`/`GLOBAL_ENUMS` for exactly this reason). Without this
        // check, `use_bare_module_fallback` mis-treats every enum-variant
        // constructor call made from inside a function/method body as a bare
        // global lookup on the VARIANT name alone, silently constructing an
        // unrelated global class/function that happens to share the
        // variant's bare name (e.g. `StmtKind.Expr(x)` inside a function
        // resolved to the unrelated `class Expr:` instead of the
        // `StmtKind::Expr` variant, because "Expr" is both a variant name
        // and a global struct name) instead of falling through to the
        // correct `Value::EnumType` construction path below. See bug doc
        // hir_stmt_expr_payload_extraction_nil_2026-07-17.md (Wall 2).
        let receiver_is_enum = enums.contains_key(module_name)
            || GLOBAL_ENUMS.with(|cell| cell.borrow().contains_key(module_name))
            || BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().contains_key(module_name));
        // `ns.Class(...)` through a whole-module import constructs the
        // owner-exact class of THAT module. The bare-name fallback below
        // re-resolves `Class` from the caller's scope and picks another
        // module's same-named class (the value form `ns.Class` already
        // resolves this way, see `interpreter/expr/calls.rs`).
        if crate::interpreter::owner_qualified_classes_enabled() && !env.is_local(module_name) {
            if let Some(class_name) = crate::interpreter::owner_qualified_namespace_class_symbol(module_name, method) {
                return instantiate_class(&class_name, args, env, functions, classes, enums, impl_methods);
            }
        }
        if use_bare_module_fallback(
            env.get(module_name).is_some(),
            classes.contains_key(module_name),
            receiver_is_enum,
        ) {
            if let Some(result) = crate::interpreter::interpreter_call::call_module_function(
                module_name, method, args, env, functions, classes, enums, impl_methods,
            )? {
                return Ok(result);
            }
            if let Some(func) = functions.get(method).cloned() {
                // A bare-name call spelled `m.f()`: same visibility rule.
                crate::interpreter::interpreter_call::gate_private_call(&func.name, &func)?;
                return crate::interpreter::interpreter_call::run_with_aop(
                    &func,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    |env, functions, classes| {
                        exec_function(&func, args, env, functions, classes, enums, impl_methods, None)
                    },
                );
            }
            if classes.contains_key(method) {
                return instantiate_class(method, args, env, functions, classes, enums, impl_methods);
            }
        }

        // Builtin text static methods
        // ADR-005: `char.from_code(n)`; errors on a non-scalar code point.
        if module_name == "char" && method == "from_code" {
            let evaluated_args: Vec<Value> = args
                .iter()
                .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                .collect::<Result<Vec<_>, _>>()?;
            return char_from_code(&evaluated_args);
        }
        // `text.from_bytes(b)`: native routes it to `rt_bytes_to_text`
        // (seed_interp_text_from_bytes_static_2026-11-06).
        if module_name == "text" && method == "from_bytes" {
            let evaluated_args: Vec<Value> = args
                .iter()
                .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                .collect::<Result<Vec<_>, _>>()?;
            return crate::interpreter::interpreter_extern::conversion::rt_bytes_to_text_fn(&evaluated_args);
        }
        if module_name == "text" && method == "from_char_code" {
            let evaluated_args: Vec<Value> = args
                .iter()
                .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                .collect::<Result<Vec<_>, _>>()?;
            let code = match evaluated_args.first() {
                Some(Value::Int(i)) => *i,
                _ => 0,
            };
            let ch = char::from_u32(code as u32).unwrap_or('\0');
            return Ok(Value::text(ch.to_string()));
        }
    }

    // On a receiver statically typed `T?` / `Option<T>`, `is_some()` /
    // `is_none()` test presence and never reach a user class method or
    // top-level fn of that name (the seed JIT's `receiver_is_source_optional`
    // rule). Fable decision 2026-12-05 Q1.
    if let Some(presence) =
        try_declared_optional_presence(receiver, method, args, env, functions, classes, enums, impl_methods)?
    {
        return Ok(presence);
    }

    // Read declaration metadata BEFORE executing the receiver: a getter may
    // mutate bindings, and evaluating it twice would duplicate its effects.
    let declared_receiver_width = match receiver.as_ref() {
        Expr::Call { callee, .. } => match callee.as_ref() {
            Expr::Identifier(name) =>
                super::interpreter_call::declared_signed_call_return_width(name, env, functions),
            _ => None,
        },
        _ => None,
    };
    let recv_val = evaluate_expr(receiver, env, functions, classes, enums, impl_methods)?.deref_pointer();

    // Handle module (Dict) method calls - look up function in module and use its captured_env
    if let Value::Dict(module_dict) = &recv_val {
        // At most one registry probe for this receiver, and only once an own
        // lookup misses (plain dicts answer `None`).
        let layers_cell: std::cell::OnceCell<Option<crate::value::TableView>> = std::cell::OnceCell::new();
        let layers = || layers_cell.get_or_init(|| crate::interpreter::module_dict_layers(module_dict));
        let lookup = |name: &str| -> Option<Value> {
            module_dict
                .get(name)
                .cloned()
                .or_else(|| layers().as_ref().and_then(|view| view.get(name).cloned()))
        };
        if let Some(func_val) = lookup(method) {
            if let Value::Function { def, captured_env, .. } = &func_val {
                // `m.f()` names `f` exactly like a bare call does; qualifying
                // it does not make a private fn visible.
                crate::interpreter::interpreter_call::gate_private_call(&def.name, def)?;
                let mut captured_env_clone = Env::clone(captured_env);
                return crate::interpreter::interpreter_call::run_with_aop(
                    def,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    |env, functions, classes| {
                        exec_function_with_captured_env(
                            def,
                            args,
                            env,
                            &mut captured_env_clone,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )
                    },
                );
            }
            if let Value::Constructor { class_name } = &func_val {
                let ns_name = match receiver_base {
                    Expr::Identifier(ns) => ns.as_str(),
                    _ => "",
                };
                if let Some(ns_class_def) =
                    crate::interpreter::resolve_namespace_class(ns_name, module_dict, method)
                {
                    return instantiate_class_with_def(
                        class_name,
                        ns_class_def,
                        args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    );
                }
                return instantiate_class(class_name, args, env, functions, classes, enums, impl_methods);
            }
            // `X.Pay(3)`: a payload variant of an enum declared in `mod X:`.
            if let Value::EnumVariantConstructor {
                enum_name,
                variant_name,
            } = func_val
            {
                return crate::interpreter::interpreter_call::construct_enum_variant(
                    enum_name,
                    variant_name,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                );
            }
        }
        // Self-named module: `use a.b.Foo` (or `use a.b.Foo as F`) binds the
        // *module* `Foo`, and `Foo.static_method(..)` / `F.static_method(..)`
        // means the class `Foo` inside it. Only the class with the module's
        // own name (the file stem, or the package directory name when the file
        // is `__init__.spl`) is taken — never the alias the module happens to
        // be bound to, so `use shapes3 as Counter; Counter.only()` is refused.
        {
            let owner = crate::interpreter::module_cache::module_exports_owner(&recv_val);
            let module_name = owner.as_deref().and_then(|path| {
                let p = std::path::Path::new(path);
                let stem = p.file_stem().and_then(|s| s.to_str())?;
                if stem == "__init__" {
                    p.parent().and_then(|dir| dir.file_name()).and_then(|s| s.to_str())
                } else {
                    Some(stem)
                }
            });
            if let Some(class_key) = module_name {
                if let Some(Value::Constructor { class_name }) = lookup(class_key) {
                    if let Some(Value::Function { def, captured_env, .. }) = lookup(&format!("{class_name}__{method}")) {
                        let mut captured_env_clone = Env::clone(&captured_env);
                        return crate::interpreter::interpreter_call::run_with_aop(
                            &def,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                            |env, functions, classes| {
                                exec_function_with_captured_env(
                                    &def,
                                    args,
                                    env,
                                    &mut captured_env_clone,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                )
                            },
                        );
                    }
                }
            }
        }
        // Handle typed dict objects (from ClassName.new()) - look up methods from impl/class
        if let Some(Value::Str(type_name)) = module_dict.get("__type__") {
            // Try impl_methods for this type
            if let Some(methods) = impl_methods.get(type_name.as_str()) {
                if let Some(func) = methods.iter().find(|m| m.name == method) {
                    // Build self_fields from the dict and pass via self_ctx so that args are
                    // evaluated in the CALLER's env (outer_env) before self is rebound.
                    // Previously this mutated outer_env with self= before calling exec_function,
                    // which caused me.field arg expressions to resolve against the callee's
                    // receiver rather than the caller's. (bug: self not found 2026-06-11)
                    let self_fields = Arc::new(
                        module_dict
                            .iter()
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect::<HashMap<_, _>>(),
                    );
                    let type_name_str = type_name.as_str();
                    return super::exec_function(
                        func,
                        args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                        Some((type_name_str, &self_fields)),
                    );
                }
            }
            // Try class methods
            if let Some(class_def) = crate::interpreter::resolve_class_in_scope(classes, type_name.as_str())
                .ok()
                .flatten()
                .or_else(|| classes.get(type_name.as_str()).cloned())
            {
                if let Some(func) = class_def.methods.iter().find(|m| m.name == method) {
                    // Same fix: build self_fields and pass via self_ctx instead of mutating outer_env.
                    let self_fields = Arc::new(
                        module_dict
                            .iter()
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect::<HashMap<_, _>>(),
                    );
                    let type_name_str = type_name.as_str();
                    return super::exec_function(
                        func,
                        args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                        Some((type_name_str, &self_fields)),
                    );
                }
            }
        }
    }

    // BDD assertion shortcut methods: to_equal, to_be, to_contain, etc.
    // Shared with nested/chained call dispatch in interpreter_helpers/method_dispatch.rs.
    if let Some(result) = eval_bdd_matcher_method(&recv_val, method, args, env, functions, classes, enums, impl_methods)? {
        return Ok(result);
    }

    // Dispatch to type-specific handlers
    match &recv_val {
        Value::Int(n) => {
            if let Some(result) =
                primitives::handle_int_methods(*n, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
        }
        // Keep unsigned receivers on an unsigned path for methods whose
        // observable result depends on the sign bit (for example `to_text()`
        // on `0xCAFEBABEDEADBEEFu64`). Fall back to the signed helper for the
        // legacy int API after preserving the common unsigned cases.
        Value::UInt { value, width } => {
            if let Some(result) = primitives::handle_uint_methods(
                *value,
                *width,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
        }
        Value::Float(f) => {
            if let Some(result) =
                primitives::handle_float_methods(*f, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
        }
        // Float32 dispatch: f32-precision-preserving methods, computed at f32
        // rather than widened to f64. `to_f32` and `to_f64` are handled directly
        // to emit the right Value variant.
        Value::Float32(f) => {
            match method {
                "to_f32" => return Ok(Value::Float32(*f)),
                "to_f64" | "to_float" => return Ok(Value::Float(*f as f64)),
                "to_string" | "to_text" => return Ok(Value::text(format_f32_display(*f))),
                _ => {}
            }
            if let Some(result) =
                primitives::handle_float32_methods(*f, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
        }
        Value::Bool(b) => {
            if let Some(result) =
                primitives::handle_bool_methods(*b, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
        }
        Value::Unit { value, suffix, family } => {
            if let Some(result) = special::handle_unit_methods(
                value,
                suffix,
                family,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
        }
        Value::Array(arr) => {
            if method == "concat"
                && args.len() == 1
                && (arr.float_kind().is_some()
                    || crate::interpreter::numeric_array::static_kind(receiver, env, functions, classes)
                        .is_some_and(|kind| kind.float_element().is_some()))
            {
                let other = evaluate_expr(&args[0].value, env, functions, classes, enums, impl_methods)?;
                let float_kind = arr.float_kind().or_else(|| {
                    crate::interpreter::numeric_array::static_kind(receiver, env, functions, classes)
                        .and_then(|kind| kind.float_element())
                        .and_then(|elem| elem.float_array_kind())
                });
                return collections::float_array_concat(arr, &other, float_kind);
            }
            if matches!((method, args.len()), ("insert" | "set", 2) | ("extend", 1)) {
                if let Some(element) = crate::interpreter::numeric_array::static_kind(receiver, env, functions, classes)
                    .and_then(|kind| kind.float_element())
                {
                    return crate::interpreter::interpreter_helpers::patterns::checked_array_copy_mutation(
                        arr, method, args, element, env, functions, classes, enums, impl_methods,
                    );
                } else if let Some(fk) = arr.float_kind() {
                    // Unannotated receiver holding a declared float array: validate
                    // runtime floats only (no implicit integer widening).
                    let (item, index, second) = crate::interpreter::interpreter_helpers::patterns::eval_unannotated_float_array_mutator_args(
                        method, args, fk, env, functions, classes, enums, impl_methods,
                    )?;
                    let mut values = arr.to_vec();
                    return Ok(match crate::interpreter::interpreter_helpers::patterns::apply_checked_float_copy_mutation(
                        method, &mut values, fk, item, index, second,
                    )? {
                        Some(result) => result,
                        None => Value::array(crate::value::ArrayData::from(values).with_float_kind(Some(fk))),
                    });
                }
            }
            if matches!(method, "contains" | "has" | "index_of" | "last_index_of" | "push" | "append")
                && args.len() == 1
            {
                use crate::interpreter::numeric_array::{float_integer_eq, static_kind, NumericKind};
                if let Some(elem) = static_kind(receiver, env, functions, classes).and_then(|kind| kind.float_element()) {
                    if matches!(method, "push" | "append") {
                        let allow_int_widen = matches!(
                            &args[0].value,
                            simple_parser::ast::Expr::Integer(_) | simple_parser::ast::Expr::TypedInteger(_, _)
                        ) || static_kind(&args[0].value, env, functions, classes) == Some(NumericKind::INTEGER);
                        let value = evaluate_expr(&args[0].value, env, functions, classes, enums, impl_methods)?;
                        return Ok(collections::array_push_value_with_float_kind(
                            arr,
                            elem.checked_element(value, allow_int_widen)?,
                            elem.float_array_kind(),
                        ));
                    }
                    if static_kind(&args[0].value, env, functions, classes) == Some(NumericKind::INTEGER) {
                        let needle = evaluate_expr(&args[0].value, env, functions, classes, enums, impl_methods)?;
                        return Ok(collections::array_lookup(method, arr.len(), |i| {
                            if arr.is_packed() {
                                arr.get_value(i).and_then(|item| float_integer_eq(&item, &needle)) == Some(true)
                            } else {
                                float_integer_eq(&arr[i], &needle) == Some(true)
                            }
                        }));
                    }
                } else if matches!(method, "push" | "append") && arr.float_kind().is_some() {
                    let fk = arr.float_kind().unwrap();
                    let value = evaluate_expr(&args[0].value, env, functions, classes, enums, impl_methods)?;
                    let checked = fk.check_runtime_float_value(value)?;
                    return Ok(collections::array_push_value_with_float_kind(arr, checked, Some(fk)));
                }
            }
            if let Some(result) = collections::handle_packed_array_methods(
                arr,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
            if let Some(result) =
                collections::handle_array_methods(arr, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
        }
        Value::ByteArray(bytes) => {
            if let Some(result) = collections::handle_byte_array_methods(
                bytes,
                false,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
        }
        Value::FrozenArray(arc_arr) => {
            if let Some(result) = collections::handle_frozen_array_methods(
                arc_arr,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
        }
        Value::FrozenByteArray(bytes) => {
            if let Some(result) = collections::handle_byte_array_methods(
                bytes,
                true,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
        }
        Value::FixedSizeArray { size, data } => {
            if let Some(result) = collections::handle_fixed_size_array_methods(
                *size,
                data,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
        }
        Value::Tuple(tup) => {
            if let Some(result) =
                collections::handle_tuple_methods(tup, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
        }
        // todo 1130: `t.f(args)` where `f` labels an element of a labeled
        // tuple calls that element (a tuple has no user methods), like a
        // callable field of an object -- once no builtin tuple method took
        // the name, the same order as HIR lowering.
        Value::LabeledTuple { labels, values } => {
            if let Some(result) =
                collections::handle_tuple_methods(values, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
            if let Some(index) = labels.iter().position(|label| label == method) {
                if let Some(element) = values.get(index) {
                    if let Some(result) =
                        call_callable_field(element, args, env, functions, classes, enums, impl_methods)?
                    {
                        return Ok(result);
                    }
                }
            }
        }
        // A module is no dictionary: its functions and constructors were called
        // above, so only a global holding another callable value is left.
        Value::Dict(map) if crate::interpreter::is_module_namespace_dict(map) => {
            if let Some(member) = crate::interpreter::module_dict_get(map, method) {
                if let Some(result) = call_callable_field(&member, args, env, functions, classes, enums, impl_methods)? {
                    return Ok(result);
                }
            }
            return Err(crate::interpreter::interpreter_call::missing_module_function(Some(receiver_base), map, method));
        }
        Value::Dict(map) => {
            if let Some(result) =
                collections::handle_dict_methods(map, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
        }
        Value::FrozenDict(arc_map) => {
            if let Some(result) = collections::handle_frozen_dict_methods(
                arc_map,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
        }
        Value::Str(_) => {
            // String methods are included from a separate file
            include!("string.rs");
        }
        Value::StrBytes(bytes) => {
            // `StrBytes` holds raw bytes that are NOT valid UTF-8 (a
            // mid-codepoint slice fragment; see `Value::text_from_bytes`).
            // It had NO method-dispatch arm at all, so every method call —
            // even `.len()` — fell through to the generic "method not
            // found" error, which rendered the receiver via
            // `to_display_string()`'s lossy path and produced the
            // self-contradictory `method 'len' not found on type 'str'`.
            //
            // Byte-transparent fast paths first: these methods' *results*
            // depend on the exact byte count, so they must read `bytes`
            // directly rather than through a lossy stand-in (U+FFFD
            // substitution changes the byte length).
            match method {
                "len" | "length" | "byte_len" => return Ok(Value::Int(bytes.len() as i64)),
                "is_empty" => return Ok(Value::Bool(bytes.is_empty())),
                "byte_at" => {
                    // Byte-transparent like the Str arm's `byte_at`
                    // (interpreter_method/string.rs): the raw byte at a byte
                    // index, 0 for a negative or out-of-range index. Through
                    // the lossy fallback below this would answer with the
                    // U+FFFD replacement's bytes instead of the fragment's
                    // own, defeating the point of keeping the fragment raw.
                    let raw_idx = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)?;
                    if raw_idx < 0 {
                        return Ok(Value::Int(0));
                    }
                    return Ok(Value::Int(bytes.get(raw_idx as usize).map_or(0, |b| *b as i64)));
                }
                "bytes" | "to_bytes" => {
                    let out: Vec<Value> = bytes.iter().map(|b| Value::Int(*b as i64)).collect();
                    return Ok(Value::array(out));
                }
                _ => {}
            }
            // Every other string method: StrBytes fragments exist to stay
            // byte-transparent through indexing/concatenation/join (see
            // `Value::text_from_bytes` / `text_bytes_view`); once a caller
            // asks for a string-shaped operation beyond raw length/bytes,
            // rendering lossily to `Str` and reusing the shared
            // string-method table is the SAME display-boundary rule already
            // applied by `to_display_string()` and the FFI value bridge
            // (`value_bridge.rs`'s `Value::StrBytes(bs) =>
            // BridgeValue::string(&String::from_utf8_lossy(bs)...)`), not a
            // new fidelity regression.
            let recv_val = Value::text(String::from_utf8_lossy(bytes).into_owned());
            include!("string.rs");
        }
        Value::Enum {
            enum_name,
            variant,
            payload,
        } => {
            // Try Option methods
            if let Some(result) = special::handle_option_methods(
                &recv_val,
                enum_name,
                variant,
                payload,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
            // Try Result methods
            if let Some(result) = special::handle_result_methods(
                &recv_val,
                enum_name,
                variant,
                payload,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }

            // User-defined methods on enums via impl blocks
            if let Some(methods) = impl_methods.get(enum_name) {
                for m in methods {
                    if m.name == method {
                        // For enum methods, we pass self as a special context
                        // Create a fields map with just "self" for the enum value
                        let mut enum_fields = HashMap::new();
                        enum_fields.insert("self".to_string(), recv_val.clone());
                        let enum_fields = Arc::new(enum_fields);
                        let result = exec_function(
                            m,
                            args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                            Some((enum_name, &enum_fields)),
                        )?;
                        return Ok(result);
                    }
                }
            }

            // Methods defined directly in the enum body (or merged from impl blocks).
            // Try the local `enums` map first, then fall back to GLOBAL_ENUMS so
            // that methods on cross-module enums stored as struct fields are found.
            let enum_def_opt = crate::interpreter::owner_module_enum(enum_name).or_else(|| enums.get(enum_name).cloned())
                .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()));
            if let Some(enum_def) = enum_def_opt {
                for m in &enum_def.methods {
                    if m.name == method {
                        // For enum methods, we pass self as a special context
                        let mut enum_fields = HashMap::new();
                        enum_fields.insert("self".to_string(), recv_val.clone());
                        let enum_fields = Arc::new(enum_fields);
                        return exec_function(
                            m,
                            args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                            Some((enum_name, &enum_fields)),
                        );
                    }
                }
            }

            // Built-in Display for payload-less enum variants: the variant name.
            // User-defined `to_string` (handled above) takes precedence.
            if matches!(method, "to_string" | "to_text") && args.is_empty() && payload.is_none() {
                return Ok(Value::text(variant.clone()));
            }

            // Some(x) member-call forwarding. Since 60fd804c, `-> T?` functions
            // Some-wrap their plain returns; such a value can then be funneled
            // into a non-Optional context the lib treats as a bare value — e.g.
            // an element of a `[WidgetNode]` built from `get_widget(...)` calls.
            // After every real Option/Result/enum method has missed, dispatch a
            // *user* method to the inner value so `Some(node).is_visible()` works
            // as `node.is_visible()` did before wrapping. `None` is left to the
            // error below, so nil-dereferences stay caught.
            if enum_name == "Option" && variant == "Some" {
                if let Some(inner) = payload {
                    let inner_val = (**inner).clone();
                    const FWD_RECV: &str = "__option_some_fwd_receiver__";
                    let prev = env.insert(FWD_RECV.to_string(), inner_val);
                    let fwd_expr: Box<Expr> = Box::new(Expr::Identifier(FWD_RECV.to_string()));
                    if let Some(slot) = ufcs_updated_recv {
                        let forwarded = evaluate_method_call_with_self_update(
                            &fwd_expr,
                            method,
                            args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        );
                        match prev {
                            Some(v) => {
                                env.insert(FWD_RECV.to_string(), v);
                            }
                            None => {
                                env.remove(FWD_RECV);
                            }
                        }
                        let (result, updated_inner) = forwarded?;
                        if let Some(new_inner) = updated_inner {
                            *slot = Some(Value::Enum {
                                enum_name: "Option".to_string(),
                                variant: "Some".to_string(),
                                payload: Some(Box::new(new_inner)),
                            });
                        }
                        return Ok(result);
                    }
                    let forwarded =
                        evaluate_method_call(&fwd_expr, method, args, env, functions, classes, enums, impl_methods);
                    match prev {
                        Some(v) => {
                            env.insert(FWD_RECV.to_string(), v);
                        }
                        None => {
                            env.remove(FWD_RECV);
                        }
                    }
                    return forwarded;
                }
            }
        }
        // EnumType method call = variant constructor call
        // EnumName.VariantName(args) -> create enum with payload
        Value::EnumType { enum_name } => {
            if crate::interpreter::block_enum_uninitialized(env, enum_name) {
                return Err(crate::interpreter::block_enum_uninitialized_error(enum_name));
            }
            // Check block-local (lexical), module-local, block-scoped, and imported enums.
            let enum_def = crate::interpreter::block_enum_def_in_scope(env, enum_name)
                .or_else(|| crate::interpreter::owner_module_enum(enum_name))
                .or_else(|| enums.get(enum_name).cloned())
                .or_else(|| BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()))
                .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()));
            if let Some(enum_def) = enum_def {
                // Check if the method name is a variant name
                let variant_opt = enum_def.variants.iter().find(|v| v.name == method);
                if let Some(variant) = variant_opt {
                    super::interpreter_call::validate_enum_variant_arity(&enum_def, method, args.len())?;
                    super::interpreter_call::reject_accessor_payload(&enum_def, method, args, env, functions, classes, enums)?;
                    // Construct enum variant with payload
                    let has_fields = variant.fields.as_ref().is_some_and(|f| !f.is_empty());
                    if !has_fields && args.is_empty() {
                        // Unit variant
                        return Ok(Value::Enum {
                            enum_name: enum_name.clone(),
                            variant: method.to_string(),
                            payload: None,
                        });
                    } else {
                        // Variant with payload
                        let payload = if args.is_empty() {
                            None
                        } else if args.len() == 1 {
                            let val = evaluate_expr(&args[0].value, env, functions, classes, enums, impl_methods)?;
                            Some(Box::new(val))
                        } else {
                            // Multiple args - wrap in tuple
                            let vals: Result<Vec<Value>, _> = args
                                .iter()
                                .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                                .collect();
                            let vals = super::interpreter_call::bind_enum_payload(&enum_def, method, args, vals?)?;
                            Some(Box::new(Value::Tuple(vals)))
                        };
                        // WRITE side of the enum-payload provenance diagnostic
                        // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1).
                        crate::interpreter::note_enum_payload_function_opt(
                            "variant-construction",
                            &(enum_name.clone()),
                            &(method.to_string()),
                            &payload,
                        );
                        return Ok(Value::Enum {
                            enum_name: enum_name.clone(),
                            variant: method.to_string(),
                            payload,
                        });
                    }
                }

                // A function- or block-local enum's statics shadow the module-wide
                // table (`bind_block_enum_statics`), and run in their declaring scope's frame.
                if let Some((def, mut frame)) = crate::interpreter::block_enum_static_frame(env, enum_name, method) {
                    return super::interpreter_call::exec_function_with_captured_env(
                        &def,
                        args,
                        env,
                        &mut frame,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    );
                }
                // The innermost block-local enum declares no such static: it
                // masks the module enum of the same name.
                if crate::interpreter::block_enum_visible(env, enum_name) {
                    return Err(crate::error::factory::unknown_enum_variant_or_method(method, enum_name));
                }
                let local = format!("{enum_name}__{method}");
                // A static of the enum is registered as `Enum__m`: dispatch it like
                // `Enum__m(..)` so every overload is scored, not the first by name.
                if let Some(mangled) = super::interpreter_call::mangled_static_name_from(local, enum_name, method, functions) {
                    return super::interpreter_call::evaluate_identifier_user_call(&mangled, args, env, functions, classes, enums, impl_methods);
                }

                // Check if it's a static method on the enum (declared inline in
                // the enum body, e.g. `enum E: ... static fn make() -> E: ...`).
                for m in &enum_def.methods {
                    if m.name == method && m.params.first().is_none_or(|p| p.name != "self") {
                        return exec_function(m, args, env, functions, classes, enums, impl_methods, None);
                    }
                }

                // Also check static methods declared via a separate `impl
                // EnumName:` block. These are registered into `impl_methods`
                // (module-local) / `GLOBAL_IMPL_METHODS` (cross-module
                // fallback) by evaluate_module_impl exactly like enum-body
                // methods are registered into `enum_def.methods` above --
                // without this check, a same-file `impl Enum:` static was
                // never found because the only enum-callee dispatch path that
                // consults impl_methods is the imported-module Dict-export
                // path (`Value::Dict` receiver in this same function), which
                // an entry-file enum never goes through since it has no
                // `use` statement rebinding its env entry away from
                // `Value::EnumType`. See bug doc
                // enum_impl_static_fn_scoping_2026-07-29.md.
                let impl_static = impl_methods
                    .get(enum_name.as_str())
                    .and_then(|methods| methods.iter().find(|m| m.name == method).cloned())
                    .or_else(|| {
                        GLOBAL_IMPL_METHODS.with(|cell| {
                            cell.borrow()
                                .get(enum_name.as_str())
                                .and_then(|methods| methods.iter().find(|m| m.name == method).cloned())
                        })
                    });
                if let Some(m) = impl_static {
                    if m.params.first().is_none_or(|p| p.name != "self") {
                        return exec_function(&m, args, env, functions, classes, enums, impl_methods, None);
                    }
                }

                return Err(crate::error::factory::unknown_enum_variant_or_method(method, enum_name));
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

                return Err(CompileError::semantic_with_context(
                    format!("enum `{}` not found in this scope", enum_name),
                    ctx,
                ));
            }
        }
        Value::TraitObject { trait_name, inner } => {
            if let Some(result) = special::handle_trait_object_methods(
                trait_name,
                inner,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            } else {
                // E1013 - Unknown Method (for dyn trait)
                let ctx = ErrorContext::new()
                    .with_code(codes::UNKNOWN_METHOD)
                    .with_help("check that the method is defined in the trait");

                return Err(CompileError::semantic_with_context(
                    format!("method `{}` not found on type `dyn {}`", method, trait_name),
                    ctx,
                ));
            }
        }
        // Reference-identity `class` values are Value::ClassInstance, not
        // Value::Object, and this primary dispatcher had no arm for them: every
        // instance-method call on a `class` fell through to the generic
        // "method `X` not found on type `object`" error (type_name() renders
        // ClassInstance as "object", so the receiver printed correctly while
        // its static identity looked erased). Bind `self` to the ClassInstance
        // value itself — that keeps reference semantics, since the instance's
        // fields live behind a shared RwLock.
        Value::ClassInstance(instance) => {
            let class_name = instance.class().to_string();
            // Bind `self` to the ClassInstance value itself through the
            // single-key `{"self": value}` convention `exec_function_inner`
            // already honours for enum receivers; that keeps reference
            // semantics (fields live behind a shared RwLock) while routing the
            // call through the SAME path as `Value::Object` — so `&mut` /
            // `mut` argument write-back, trait impls and blanket impls apply
            // to a class receiver exactly as they do to a struct receiver.
            let mut self_fields = HashMap::new();
            self_fields.insert("self".to_string(), recv_val.clone());
            let self_fields = Arc::new(self_fields);
            if let Some(result) = find_and_exec_method(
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
                return Ok(result);
            }
            let global_impl: Option<Arc<FunctionDef>> = GLOBAL_IMPL_METHODS.with(|cell| {
                cell.borrow()
                    .get(class_name.as_str())
                    .and_then(|ms| ms.iter().find(|m| m.name == method).cloned())
            });
            if let Some(method_def) = global_impl {
                return exec_function(
                    method_def.as_ref(),
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    Some((class_name.as_str(), &self_fields)),
                );
            }
            // `obj.handler(x)` where `handler` is a callable field — same
            // fallback as the `Value::Object` arm below.
            if let Some(field_value) = instance.field(method) {
                if let Some(result) =
                    call_callable_field(&field_value, args, env, functions, classes, enums, impl_methods)?
                {
                    return Ok(result);
                }
            }
            // Try method_missing hook before falling through to UFCS / unknown-method.
            if let Some(result) = try_method_missing(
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
                return Ok(result);
            }
            // Not found — fall through to the shared error/UFCS path below.
        }
        Value::Object { class, fields } => {
            if class == "__range__" {
                if let Some(result) = try_eval_range_method(
                    &recv_val,
                    fields,
                    method,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(result);
                }
            }
            // Try to find and execute the method
            if let Some(result) = find_and_exec_method(
                method,
                args,
                class,
                fields,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
            // Check if the method name corresponds to a callable field (Lambda/Function)
            // This allows patterns like: self.callback(arg) where callback is a lambda field
            if let Some(field_value) = fields.get(method) {
                if let Some(result) =
                    call_callable_field(field_value, args, env, functions, classes, enums, impl_methods)?
                {
                    return Ok(result);
                }
            }
            // Try method_missing hook
            if let Some(result) = try_method_missing(
                method,
                args,
                class,
                fields,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            }
            if let Some(result) =
                try_bare_some_option_method(&recv_val, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
            // Built-in value clone for a struct with no user `clone` (user
            // methods and method_missing ran above; this arm has no UFCS step).
            // `Object` fields are copy-on-write, so a Value clone is a value copy.
            if method == "clone" && args.is_empty() {
                return Ok(recv_val.clone());
            }
            // Collect available methods for typo suggestion
            let mut available_methods: Vec<&str> = Vec::new();
            if let Some(methods) = impl_methods.get(class) {
                available_methods.extend(methods.iter().map(|m| m.name.as_str()));
            }
            // Add built-in methods for common types
            available_methods.extend(["new", "to_string", "clone", "equals"].iter().copied());
            bail_unknown_method!(method, class, available_methods);
        }
        Value::Future(future) => {
            if let Some(result) = special::handle_future_methods(future, method)? {
                return Ok(result);
            } else {
                let available = ["join", "await", "get", "is_ready"];
                bail_unknown_method!(method, "Future", available);
            }
        }
        Value::Channel(channel) => {
            if let Some(result) =
                special::handle_channel_methods(channel, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            } else {
                let available = ["send", "recv", "try_recv"];
                bail_unknown_method!(method, "Channel", available);
            }
        }
        Value::ThreadPool(pool) => {
            if let Some(result) =
                special::handle_threadpool_methods(pool, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            } else {
                let available = ["submit"];
                bail_unknown_method!(method, "ThreadPool", available);
            }
        }
        Value::Generator(gen) => match method {
            "next" => {
                return Ok(gen.next().unwrap_or(Value::Nil));
            }
            "is_done" => {
                return Ok(Value::Bool(gen.is_done()));
            }
            "collect" => {
                return Ok(Value::array(gen.collect_remaining()));
            }
            _ => {
                return Err(CompileError::semantic(format!(
                    "method '{}' not found on generator",
                    method
                )));
            }
        },
        Value::Constructor { class_name } => {
            if let Some(result) = special::handle_constructor_methods(
                class_name,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(result);
            } else {
                return Err(crate::error::factory::class_not_found(class_name));
            }
        }
        Value::Symbol(class_name) if method == "default" && args.is_empty() => {
            if let Some(val) = special::primitive_default_value(class_name) {
                return Ok(val);
            }
        }
        Value::Mock(mock) => {
            if let Some(result) =
                special::handle_mock_methods(mock, method, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
            // Mock methods handler handles all cases including fallback
            unreachable!("Mock methods handler should have handled all cases");
        }
        Value::Nil => {
            // Treat nil as Option::None for Option-like methods
            match method {
                "map" | "and_then" | "flat_map" => {
                    // map/and_then on None returns None
                    return Ok(Value::Nil);
                }
                "or_else" => {
                    // or_else on None calls the closure
                    let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
                    if let Value::Lambda {
                        params,
                        body,
                        env: captured,
                    } = func
                    {
                        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                        let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                            &captured,
                            &params,
                            &[],
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        return crate::interpreter::interpreter_helpers::eval_lambda_body(
                            &body,
                            params.return_type(),
                            &mut local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        );
                    }
                    return Ok(Value::Nil);
                }
                "unwrap" => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::INVALID_OPERATION)
                        .with_help("use unwrap_or(default) or check with is_some() first");
                    return Err(CompileError::semantic_with_context(
                        "called unwrap() on None/nil value".to_string(),
                        ctx,
                    ));
                }
                "unwrap_or" => {
                    // Return the default value
                    return eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods);
                }
                "unwrap_or_else" => {
                    // Call the closure and return its result
                    let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
                    if let Value::Lambda {
                        params,
                        body,
                        env: captured,
                    } = func
                    {
                        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                        let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                            &captured,
                            &params,
                            &[],
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        return crate::interpreter::interpreter_helpers::eval_lambda_body(
                            &body,
                            params.return_type(),
                            &mut local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        );
                    }
                    return Ok(Value::Nil);
                }
                "is_some" | "is_present" => return Ok(Value::Bool(false)),
                "is_none" | "is_null" => return Ok(Value::Bool(true)),
                "ok_or" => {
                    // Convert None to Err(default)
                    let err_val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
                    return Ok(Value::err(err_val));
                }
                "expect" => {
                    let msg = eval_arg(
                        args,
                        0,
                        Value::text("expected Some value".to_string()),
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    let ctx = ErrorContext::new().with_code(codes::INVALID_OPERATION);
                    return Err(CompileError::semantic_with_context(
                        format!("expect() failed: {}", msg.to_display_string()),
                        ctx,
                    ));
                }
                _ => {} // Fall through to default error handling
            }
        }
        _ => {}
    }

    // Trait impl dispatch fallback for built-in types.
    // When a method isn't found by the type-specific handler above, check TRAIT_IMPLS
    // for user-defined trait implementations on built-in types (e.g., `impl MyTrait for text:`).
    {
        // Map Value type to the possible type names used in `impl Trait for TypeName:`
        // Runtime ints carry no width, so the receiver's STATIC type names the
        // impl — the same key the pure-Simple resolver uses
        // (`Int(bits, signed)`, 35.semantics/resolve_strategies.spl): an explicit
        // `(x as i32).m()` cast's target, or a bare identifier's declared width
        // (`val y: i32`, `val w = x as i32`, `fn f(x: i32)`) recorded in the frame
        // by `CowEnv::set_declared_int_width`. Use it first so `impl Trait for
        // i32` does not collapse onto i64. Unknown width (plain `val n = 5`,
        // i64) keeps the existing i64-first order.
        let cast_int_ty: Option<&str> = match (receiver.as_ref(), &recv_val) {
            (Expr::Cast { target_type: Type::Simple(t), .. }, Value::Int(_)) => {
                match t.as_str() {
                    "i8" | "i16" | "i32" | "i64" => Some(t.as_str()),
                    _ => None,
                }
            }
            (Expr::Identifier(name), Value::Int(_)) => match env.declared_int_width(name) {
                Some(8) => Some("i8"),
                Some(16) => Some("i16"),
                Some(32) => Some("i32"),
                _ => None,
            },
            (_, Value::Int(_)) => match declared_receiver_width {
                Some(8) => Some("i8"), Some(16) => Some("i16"),
                Some(32) => Some("i32"), Some(64) => Some("i64"),
                _ => None,
            },
            _ => None,
        };
        let cast_names: [&str; 4] = [cast_int_ty.unwrap_or(""), "i64", "i32", "int"];
        let type_names: &[&str] = match &recv_val {
            Value::Str(_) | Value::StrBytes(_) => &["text", "str", "String"],
            Value::Int(_) if cast_int_ty.is_some() => &cast_names,
            Value::Int(_) => &["i64", "i32", "int"],
            Value::UInt { width: 8, .. } => &["u8"],
            Value::UInt { width: 16, .. } => &["u16"],
            Value::UInt { width: 32, .. } => &["u32"],
            Value::UInt { width: 64, .. } => &["u64"],
            Value::Float(_) => &["f64", "float"],
            Value::Float32(_) => &["f32", "float"],
            Value::Bool(_) => &["bool"],
            Value::Array(_)
            | Value::ByteArray(_)
            | Value::FrozenArray(_)
            | Value::FrozenByteArray(_)
            | Value::FixedSizeArray { .. } => &["array", "Array"],
            Value::Dict(_) | Value::FrozenDict(_) => &["dict", "Dict"],
            Value::Tuple(_) | Value::LabeledTuple { .. } => &["tuple", "Tuple"],
            _ => &[],
        };

        if !type_names.is_empty() {
            // Search TRAIT_IMPLS for a method matching this type
            let trait_method: Option<(Arc<FunctionDef>, String)> = TRAIT_IMPLS.with(|cell| {
                let trait_impls = cell.borrow();
                for type_alias in type_names {
                    for ((_trait_name, impl_type), methods) in trait_impls.iter() {
                        if impl_type == type_alias {
                            if let Some(func) = methods.iter().find(|m| m.name == method) {
                                return Some((func.clone(), impl_type.clone()));
                            }
                        }
                    }
                }
                None
            });

            if let Some((func, impl_type)) = trait_method {
                // For built-in types, set self to the value directly (like enum methods)
                let mut self_fields = HashMap::new();
                self_fields.insert("self".to_string(), recv_val.clone());
                let self_fields = Arc::new(self_fields);
                return exec_function(
                    &func,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    // Fallback search may choose an i64 impl for a narrow
                    // receiver. Its self type is that actual impl owner.
                    Some((&impl_type, &self_fields)),
                );
            }

            // Also check blanket impls for built-in types
            let blanket_method: Option<Arc<FunctionDef>> = BLANKET_IMPL_METHODS.with(|cell| {
                let blanket_impls = cell.borrow();
                for (_trait_name, methods) in blanket_impls.iter() {
                    if let Some(func) = methods.iter().find(|m| m.name == method) {
                        return Some(func.clone());
                    }
                }
                None
            });

            if let Some(func) = blanket_method {
                let mut self_fields = HashMap::new();
                self_fields.insert("self".to_string(), recv_val.clone());
                let self_fields = Arc::new(self_fields);
                let type_name = type_names[0];
                return exec_function(
                    &func,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    Some((type_name, &self_fields)),
                );
            }
        }
    }

    // UFCS Fallback: Try to find a free function with the method name
    // This allows both len(x) and x.len() syntax to work.
    // When called from `evaluate_method_call_with_self_update`, hand back any
    // receiver update from a `&mut` / `mut` / `me` first parameter so UFCS on
    // non-object places (e.g. `n.inc()` for `fn inc(n: &mut i64)`) writes back.
    if let Some((result, updated_recv)) =
        try_exec_ufcs_method(&recv_val, method, args, env, functions, classes, enums, impl_methods)?
    {
        if let Some(slot) = ufcs_updated_recv {
            *slot = updated_recv;
        }
        return Ok(result);
    }

    // E1013 - Unknown Method (with helpful hints for common conversions)
    let mut ctx = ErrorContext::new().with_code(codes::UNKNOWN_METHOD);

    // Handle special case: method on function value (user probably forgot to call the function)
    if recv_val.type_name() == "function" {
        let func_name = match &recv_val {
            Value::Function { name, .. } => name.clone(),
            Value::Lambda { .. } => "<lambda>".to_string(),
            Value::BlockClosure { .. } => "<block>".to_string(),
            Value::NativeFunction(nf) => format!("<native:{}>", nf.name),
            _ => "<unknown>".to_string(),
        };
        ctx = ctx.with_help(format!(
            "you have a function value, not its result. Did you mean to call it? Try: {}().{}()",
            func_name, method
        ));
        return Err(CompileError::semantic_with_context(
            format!(
                "method `{}` not found on type `function` (function '{}' was not called)",
                method, func_name
            ),
            ctx,
        ));
    }

    // Last resort: a present optional is stored as its bare payload (`None` is
    // `Value::Nil`), so an Option method invoked on a present *primitive* optional
    // (e.g. `mj: i32? = 7; mj.unwrap_or(9)`) reaches this general "method not
    // found" point. Mirrors the Object-path fallback and the `Value::Nil => None`
    // arm so typed optionals get the full Option API regardless of payload type.
    if let Some(result) =
        try_bare_some_option_method(&recv_val, method, args, env, functions, classes, enums, impl_methods)?
    {
        return Ok(result);
    }

    let hint = match method {
        "to_f64" | "to_f32" | "to_float" => {
            Some("use implicit conversion (e.g., `float_val / int_val` auto-converts) or explicit cast: `val as f64`")
        }
        "to_i64" | "to_i32" | "to_int" => Some("use explicit cast: `val as i64` or `val as i32`"),
        "to_str" | "to_string" | "toString" => Some("use `str(val)` function or f-string: `f\"{val}\"`"),
        _ => None,
    };

    // Env-gated deep diagnostics for "method not found" on mis-typed receivers
    // (e.g. a struct field decoding as raw i64): the Rust backtrace pins the
    // interp dispatch path when the .spl-level location is unknown.
    if std::env::var("SIMPLE_INTERP_OOB_DEBUG").is_ok() {
        // The Rust backtrace names interpreter dispatch frames; the question
        // that actually matters is WHICH interpreted (.spl) function was
        // running. `debug_call_stack_snapshot()` answers that directly, and is
        // populated when SIMPLE_DEBUG_FIELD_ACCESS=1. Pinning a
        // "method not found" raised inside self-hosted compiler code took three
        // lanes without it and one 21s run with it -- see
        // doc/08_tracking/bug/interp_local_shadows_cross_module_global_arm_body_2026-08-24.md
        let spl_stack = crate::interpreter::debug_call_stack_snapshot();
        eprintln!(
            "[mnf-debug] method={} recv_type={} recv={}\n[mnf-debug-spl] {}\n[mnf-debug-bt] {}",
            method,
            recv_val.type_name(),
            recv_val.to_display_string().chars().take(80).collect::<String>(),
            spl_stack.join(" -> "),
            std::backtrace::Backtrace::force_capture()
        );
    }

    // DEBUG: Add receiver value info directly to error message to help diagnose type issues
    let receiver_debug = format!(
        " (receiver value: {})",
        recv_val.to_display_string().chars().take(200).collect::<String>()
    );

    if method == "is_nil" {
        let diag = crate::hir::lower::IS_NIL_BUILTIN_DIAGNOSTIC;
        ctx = ctx.with_help(diag);
        return Err(CompileError::semantic_with_context(
            format!(
                "method `{}` not found on type `{}`{} ({})",
                method,
                recv_val.type_name(),
                receiver_debug,
                diag
            ),
            ctx,
        ));
    }

    if let Some(hint_text) = hint {
        ctx = ctx.with_help(hint_text);
        Err(CompileError::semantic_with_context(
            format!(
                "method `{}` not found on type `{}`{}",
                method,
                recv_val.type_name(),
                receiver_debug
            ),
            ctx,
        ))
    } else {
        ctx = ctx.with_help("check that the method is defined for this type");
        Err(CompileError::semantic_with_context(
            format!(
                "method `{}` not found on type `{}`{}",
                method,
                recv_val.type_name(),
                receiver_debug
            ),
            ctx,
        ))
    }
}

#[cfg(test)]
mod module_fallback_tests {
    use super::*;
    use simple_parser::ast::Node;
    use simple_parser::Parser;

    #[test]
    fn class_missing_from_env_does_not_call_colliding_bare_function() {
        let module = Parser::new(
            r#"class CollisionSpan:
    static fn empty() -> i32: 17

fn empty(shape: i64) -> i32: shape as i32"#,
        )
        .parse()
        .expect("parse collision fixture");
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        for node in module.items {
            match node {
                Node::Class(def) => {
                    classes.insert(def.name.clone(), Arc::new(def));
                }
                Node::Function(def) => {
                    functions.insert(def.name.clone(), Arc::new(def));
                }
                _ => {}
            }
        }
        let mut env = Env::new();
        let receiver = Box::new(Expr::Identifier("CollisionSpan".to_string()));
        let result = evaluate_method_call(
            &receiver,
            "empty",
            &[],
            &mut env,
            &mut functions,
            &mut classes,
            &Enums::new(),
            &ImplMethods::new(),
        )
        .expect("resolve class static method");
        assert_eq!(result, Value::Int(17));
    }
}

/// Evaluate a method call and return both the result and the potentially modified self.
/// This is used when we need to persist mutations to self back to the calling environment.
#[allow(clippy::borrowed_box, clippy::too_many_arguments)] // reason: Box<dyn Trait> dispatch with ABI-locked entry; refactoring deferred
pub(crate) fn evaluate_method_call_with_self_update(
    receiver: &Box<Expr>,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Value, Option<Value>), CompileError> {
    if std::env::var("SIMPLE_DEBUG_WBMA").is_ok() {
        eprintln!("[eval-method-call-self-update] method={} argc={}", method, args.len());
    }
    if let Some(presence) =
        try_declared_optional_presence(receiver, method, args, env, functions, classes, enums, impl_methods)?
    {
        return Ok((presence, None));
    }
    // Builtin text static methods — intercept before evaluate_expr to avoid
    // "variable `text` not found" when the receiver is the builtin type name.
    let receiver_base = match receiver.as_ref() {
        Expr::GenericInst { expr, .. } => expr.as_ref(),
        other => other,
    };
    // A receiver named by a pending `use lazy` of this module loads first
    // (`items.push(x)` never evaluates `items` as a plain identifier).
    if let Expr::Identifier(lazy_name) = receiver_base {
        crate::interpreter::interpreter_module::force_lazy_import_bound_here(lazy_name, env, functions, classes)?;
    }
    if let Expr::Identifier(module_name) = receiver_base {
        // A user-defined class/struct registered under the same name (e.g.
        // `use std.nogc_async_mut.src.map.{Map}`) takes precedence, so the
        // imported Map's own statics run instead of the builtin alias
        // (doc/08_tracking/bug/map_insert_if_absent_missing_and_map_new_resolves_to_dict_2026-07-20.md).
        if method == "new"
            && matches!(module_name.as_str(), "Map" | "Dict" | "HashMap" | "BTreeMap")
            && !classes.contains_key(module_name.as_str())
        {
            let value = Value::Dict(Arc::new(crate::value::DictMap::new()));
            return Ok((value, None));
        }
        // User class shadowing the builtin alias: dispatch `Map.new()` to the
        // imported class's own static `new` (the generic path below would
        // evaluate the bare identifier `Map` and fail with "variable not found").
        if method == "new" && classes.contains_key(module_name.as_str()) {
            let (evaluated_args, arg_places) =
                evaluate_arguments_with_places(args, env, functions, classes, enums, impl_methods)?;
            if let Some(class_def) = crate::interpreter::resolve_class_in_scope(classes, module_name.as_str())? {
                if let Some(func) = select_named_static_overload(class_def.methods.iter(), "new", &evaluated_args) {
                    crate::interpreter::interpreter_call::reject_typed_literal_args_for_slice(&func.params, args)
                        .map_err(|e| crate::interpreter::interpreter_call::name_callee(e, &func))?;
                    let result = exec_function_with_values_and_writeback(
                        &func,
                        evaluated_args,
                        arg_places,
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
        }
        if method == "new" && BITFIELDS.with(|cell| cell.borrow().contains_key(module_name)) {
            let value = super::interpreter_call::instantiate_bitfield_from_args(
                module_name,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            return Ok((value, None));
        }
        // ADR-005: `char.from_code(n)`; errors on a non-scalar code point.
        if module_name == "char" && method == "from_code" {
            let evaluated_args: Vec<Value> = args
                .iter()
                .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok((char_from_code(&evaluated_args)?, None));
        }
        if module_name == "text" && method == "from_bytes" {
            let evaluated_args: Vec<Value> = args
                .iter()
                .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok((crate::interpreter::interpreter_extern::conversion::rt_bytes_to_text_fn(&evaluated_args)?, None));
        }
        if module_name == "text" && method == "from_char_code" {
            let evaluated_args: Vec<Value> = args
                .iter()
                .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                .collect::<Result<Vec<_>, _>>()?;
            let code = match evaluated_args.first() {
                Some(Value::Int(i)) => *i,
                _ => 0,
            };
            let ch = char::from_u32(code as u32).unwrap_or('\0');
            return Ok((Value::text(ch.to_string()), None));
        }
    }

    let recv_val = evaluate_expr(receiver, env, functions, classes, enums, impl_methods)?.deref_pointer();

    // Only handle Object methods with self mutation
    if let Value::Object { ref class, ref fields } = recv_val {
        if class == "__range__" {
            if let Some(result) = try_eval_range_method(
                &recv_val,
                fields,
                method,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok((result, None));
            }
        }
        // Try to find and execute the method
        if let Some((result, updated_self)) = special::find_and_exec_method_with_self(
            method,
            args,
            class.as_str(),
            fields,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )? {
            return Ok((result, Some(updated_self)));
        }
        if let Some(field_value) = fields.get(method) {
            match field_value {
                Value::Lambda {
                    params,
                    body,
                    env: captured_env,
                } => {
                    if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                        let ctx = ErrorContext::new()
                            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                            .with_help("pass arguments positionally to function values");
                        return Err(CompileError::semantic_with_context(
                            crate::hir::named_arg_function_value_message(&format!("the field `{method}`"), named),
                            ctx,
                        ));
                    }
                    let result = crate::interpreter::interpreter_call::exec_lambda(
                        params,
                        body,
                        args,
                        env,
                        &mut Env::clone(captured_env),
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    return Ok((result, None));
                }
                Value::Function { def, captured_env, .. } => {
                    if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                        let ctx = ErrorContext::new()
                            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                            .with_help("pass arguments positionally to function values");
                        return Err(CompileError::semantic_with_context(
                            crate::hir::named_arg_function_value_message(&format!("the field `{method}`"), named),
                            ctx,
                        ));
                    }
                    let result = exec_function_with_captured_env(
                        def,
                        args,
                        env,
                        &mut Env::clone(captured_env),
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    return Ok((result, None));
                }
                _ => {}
            }
        }
        // Try method_missing hook
        if let Some(result) = try_method_missing(
            method,
            args,
            class.as_str(),
            fields,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )? {
            // method_missing returns just a result, self is not mutated
            return Ok((result, None));
        }
        if let Some(result) =
            try_bare_some_option_method(&recv_val, method, args, env, functions, classes, enums, impl_methods)?
        {
            return Ok((result, None));
        }
        // UFCS Fallback: Try to find a free function with the method name
        // A free `me` (or `mut` first parameter) writes the receiver back, like
        // the direct call `f(recv, args)`; any other UFCS call leaves it alone.
        // Bug: doc/08_tracking/bug/seed_ufcs_free_me_receiver_write_dropped_2026-12-15.md
        if let Some((result, updated_recv)) =
            try_exec_ufcs_method(&recv_val, method, args, env, functions, classes, enums, impl_methods)?
        {
            return Ok((result, updated_recv));
        }
        // Built-in value clone (see the non-mutating path above); here it runs
        // after the UFCS fallback, so a free `fn clone` would still win.
        if method == "clone" && args.is_empty() {
            return Ok((recv_val.clone(), None));
        }
        // Collect available methods for typo suggestion
        let mut available_methods: Vec<&str> = Vec::new();
        if let Some(methods) = impl_methods.get(class.as_str()) {
            available_methods.extend(methods.iter().map(|m| m.name.as_str()));
        }
        available_methods.extend(["new", "to_string", "clone", "equals"].iter().copied());
        bail_unknown_method!(method, class.as_str(), available_methods);
    }

    // For non-objects (Array, Dict, String, i64, etc.), check if UFCS or a
    // builtin mutating method returned an updated receiver value.
    let mut ufcs_updated_recv = None;
    let result = evaluate_method_call_inner(
        receiver,
        method,
        args,
        env,
        functions,
        classes,
        enums,
        impl_methods,
        Some(&mut ufcs_updated_recv),
    )
    .map_err(|e| {
        // Env-gated: names the receiver EXPRESSION (not just its value) so a
        // "method not found on i64" can be traced to the .spl source site.
        if std::env::var("SIMPLE_INTERP_OOB_DEBUG").is_ok() {
            let recv_dbg = format!("{:?}", receiver);
            eprintln!(
                "[mnf-expr] method={} recv_expr={}",
                method,
                &recv_dbg[..recv_dbg.len().min(400)]
            );
        }
        e
    })?;
    if ufcs_updated_recv.is_some() {
        return Ok((result, ufcs_updated_recv));
    }

    // Only propagate self-update for an allow-list of known in-place mutating methods.
    // Previously this used a type-discriminant heuristic ("same type in/out = mutating"),
    // but that wrongly treated non-mutating methods that happen to return the same type
    // (e.g. `String.slice`, `String.trim`, `String.replace`, `Array.slice`,
    // `Array.filter`, `Array.map`) as mutations, clobbering the receiver variable with
    // the returned sub-value. Strings in Simple are value types with NO mutating
    // methods — every "mutating" string op returns a new string. Arrays and dicts have
    // a small fixed set of mutators, listed below.
    const MUTATING_METHODS: &[&str] = &[
        // Array / Vec / List in-place mutators
        "push",
        "push_back",
        "push_front",
        "pop",
        "pop_back",
        "pop_front",
        "append",
        "prepend",
        "insert",
        "remove",
        "remove_at",
        "remove_first",
        "remove_last",
        "clear",
        "extend",
        "sort",
        "sort_by",
        "sort_by_key",
        "reverse",
        "shuffle",
        "dedup",
        "retain",
        "resize",
        "fill",
        "swap",
        "rotate_left",
        "rotate_right",
        "truncate",
        "drain",
        // Bulk in-place span copy (returns the COUNT, receiver derived below like `pop`)
        "write_span",
        // Bulk in-place volatile fill (returns the COUNT, receiver derived below like `pop`)
        "fill_span",
        // Dict / Map in-place mutators
        "update",
        "set",
        "set_default",
        "merge",
        "delete",
    ];
    // `pop` is the ONE mutator in the list above whose expression result is not the
    // mutated receiver: it yields the popped ELEMENT (see the contract cited in
    // interpreter_method/collections.rs). The same-discriminant test below therefore
    // cannot recover the write-back value for it — `Int` vs `Array` never matches, so
    // it would compute `updated_self = None` and SILENTLY DROP the mutation for every
    // field/index/deep place (`self.gray_stack.pop()` in src/lib/nogc_sync_mut/gc.spl,
    // `self.connections.pop()` in src/lib/nogc_sync_mut/redis/pool.spl). Derive the
    // trimmed receiver from `recv_val` directly instead. Popping an empty array is a
    // no-op, so it needs no write-back.
    if method == "pop" {
        if let Value::Array(arr) = &recv_val {
            if arr.is_empty() {
                return Ok((result, None));
            }
            let mut trimmed = arr.as_ref().clone();
            trimmed.pop();
            return Ok((result, Some(Value::array(trimmed))));
        }
        if let Value::ByteArray(bytes) = &recv_val {
            if bytes.is_empty() {
                return Ok((result, None));
            }
            let mut trimmed = bytes.as_ref().clone();
            trimmed.pop();
            return Ok((result, Some(Value::byte_array(trimmed))));
        }
    }

    // `remove(index)` on an ARRAY is the second such mutator, for exactly the
    // same reason and with exactly the same hazard. As of the 2026-08-08 contract
    // fix its expression result is the REMOVED ELEMENT, not the mutated array, so
    // the same-discriminant test below computes `updated_self = None` (`Int` vs
    // `Array` never matches) and would SILENTLY DROP the removal for every
    // field/index/deep place — e.g. `self.queue.remove(0)` would return the right
    // element while leaving `self.queue` untouched. That is the identical failure
    // mode the `pop` block above exists to prevent, so derive the shortened
    // receiver from `recv_val` directly here too.
    //
    // Dict `remove(key)` is deliberately NOT handled here: its result is the
    // removed VALUE and its receiver is a Dict, so the discriminant test misses
    // it as well — but that is pre-existing behaviour this contract fix does not
    // touch, and changing it belongs to its own lane with its own evidence.
    // doc/08_tracking/bug/array_remove_returns_mutated_array_not_removed_element_2026-07-20.md
    if method == "remove" {
        if let Value::Array(arr) = &recv_val {
            // Re-evaluate the index argument. Cheap (an index expression) and it
            // keeps this block independent of the arm that produced `result`.
            let idx = match args.first() {
                Some(a) => evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)?
                    .as_int()
                    .unwrap_or(-1),
                None => -1,
            };
            // Out of range is a no-op, so there is nothing to write back. This
            // also covers the negative/non-integer cases via the -1 default.
            if idx < 0 || idx as usize >= arr.len() {
                return Ok((result, None));
            }
            let mut shortened = arr.as_ref().clone();
            shortened.remove(idx as usize);
            return Ok((result, Some(Value::array(shortened))));
        }
        if let Value::ByteArray(bytes) = &recv_val {
            let idx = match args.first() {
                Some(a) => evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)?
                    .as_int()
                    .unwrap_or(-1),
                None => -1,
            };
            if idx < 0 || idx as usize >= bytes.len() {
                return Ok((result, None));
            }
            let mut shortened = bytes.as_ref().clone();
            shortened.remove(idx as usize);
            return Ok((result, Some(Value::byte_array(shortened))));
        }
    }

    // `write_span(src, dst_off, src_off, count)` is the third mutator whose
    // expression result is not the mutated receiver: it yields the COUNT WRITTEN
    // (`Int` vs `Array` never matches the discriminant test below), so — exactly
    // like `pop` and `remove` above — the mutated receiver must be re-derived from
    // `recv_val` here or the mutation would be SILENTLY DROPPED for every
    // field/index/deep place. Re-evaluating the arguments is cheap (identifiers /
    // integer expressions) and keeps this block independent of the arm that
    // produced `result`. Bounds were already validated by the arm (shared kernel
    // `collections::array_write_span`), which errored before reaching here.
    if method == "write_span" {
        if let Value::Array(arr) = &recv_val {
            let src = match args.first() {
                Some(a) => evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)?,
                None => Value::Nil,
            };
            let mut ints = [-1i64, -1, 0];
            for (slot, (arg_i, dflt)) in ints.iter_mut().zip([(1usize, -1i64), (2, -1), (3, 0)]) {
                if let Some(a) = args.get(arg_i) {
                    *slot = evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)?
                        .as_int()
                        .unwrap_or(dflt);
                } else {
                    *slot = dflt;
                }
            }
            let (dst_off, src_off, count) = (ints[0], ints[1], ints[2]);
            if count <= 0 {
                return Ok((result, None));
            }
            let mut updated = arr.as_ref().clone();
            collections::array_write_span(&mut updated, &src, dst_off, src_off, count)?;
            return Ok((result, Some(Value::array(updated))));
        }
        // Packed `[u8]` receiver: same write-back, or the mutation is silently
        // dropped for every field/index/deep place exactly as described above.
        if let Value::ByteArray(bytes) = &recv_val {
            let src = match args.first() {
                Some(a) => evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)?,
                None => Value::Nil,
            };
            let mut ints = [-1i64, -1, 0];
            for (slot, (arg_i, dflt)) in ints.iter_mut().zip([(1usize, -1i64), (2, -1), (3, 0)]) {
                if let Some(a) = args.get(arg_i) {
                    *slot = evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)?
                        .as_int()
                        .unwrap_or(dflt);
                } else {
                    *slot = dflt;
                }
            }
            let (dst_off, src_off, count) = (ints[0], ints[1], ints[2]);
            if count <= 0 {
                return Ok((result, None));
            }
            let mut updated = bytes.as_ref().clone();
            let written = collections::byte_array_write_span(&mut updated, &src, dst_off, src_off, count)?;
            let new_value = match written {
                collections::ByteSpanWrite::InPlace(_) => Value::byte_array(updated),
                collections::ByteSpanWrite::Widened(values, _) => Value::array(values),
            };
            return Ok((result, Some(new_value)));
        }
    }

    // `fill_span(dst_off, count, value)` is the fourth such mutator: its result is
    // the COUNT WRITTEN, so the mutated receiver is re-derived from `recv_val`
    // here exactly like `write_span` above, for the same silent-drop hazard.
    if method == "fill_span" {
        if let Value::Array(arr) = &recv_val {
            let list_ty = crate::interpreter::resolve_assign_slot_type(receiver, env, classes);
            let (dst_off, count, value) =
                collections::eval_fill_span_args(args, env, functions, classes, enums, impl_methods)?;
            let value = crate::interpreter::coerce_to_array_element_type(list_ty.as_ref(), false, value);
            if count <= 0 {
                return Ok((result, None));
            }
            let mut updated = arr.as_ref().clone();
            collections::array_fill_span(&mut updated, dst_off, count, &value)?;
            return Ok((result, Some(Value::array(updated))));
        }
        if let Value::ByteArray(bytes) = &recv_val {
            let (dst_off, count, value) =
                collections::eval_fill_span_args(args, env, functions, classes, enums, impl_methods)?;
            if count <= 0 {
                return Ok((result, None));
            }
            let mut updated = bytes.as_ref().clone();
            let written = collections::byte_array_fill_span(&mut updated, dst_off, count, &value)?;
            let new_value = match written {
                collections::ByteSpanWrite::InPlace(_) => Value::byte_array(updated),
                collections::ByteSpanWrite::Widened(values, _) => Value::array(values),
            };
            return Ok((result, Some(new_value)));
        }
    }

    // TEXT IS A VALUE TYPE: never rebind a text receiver, for ANY method.
    //
    // The list above is an ARRAY/DICT mutator list. Four of its entries —
    // `push`, `pop`, `clear`, `reverse` — also name real methods on text, and
    // every one of those text arms in `interpreter_method/string.rs` already
    // returns a NEW text and documents that it does ("strings are immutable").
    // The same-discriminant test below could not tell the two apart: `Str` in,
    // `Str` out, so it wrote the new text back over the receiver binding and
    // turned three of them into in-place mutations. Measured before this guard,
    // on `var t = "abc"`:
    //
    // ```text
    // t.push("d")    # -> "abcd" AND t == "abcd"   (rebound)
    // t.clear()      # -> ""     AND t == ""       (rebound)
    // t.reverse()    # -> "cba"  AND t == "cba"    (rebound)
    // ```
    //
    // That contradicts this file's own rule, stated at the head of
    // MUTATING_METHODS: "Strings in Simple are value types with NO mutating
    // methods — every 'mutating' string op returns a new string." It also
    // diverged from every compiled lane, which leaves a text receiver alone.
    // `t.rev()` / `t.reversed()` were already correct, purely because those
    // spellings are absent from the list — the guard makes that an invariant
    // instead of an accident, so a future addition to MUTATING_METHODS cannot
    // silently re-break text.
    //
    // `StrBytes` is text too (a raw-byte text fragment; see `value.rs`), so it
    // is covered by the same rule.
    if matches!(recv_val, Value::Str(_) | Value::StrBytes(_)) {
        return Ok((result, None));
    }
    // A reference-semantics `class` receiver mutates its shared cell in place:
    // there is never anything to write back, and a method that RETURNS a new
    // instance of the same class (`list.prepend(x)` on a persistent list) must
    // not be mistaken for an in-place mutator by the same-discriminant test
    // below — that rebound the receiver binding to the fresh instance.
    if matches!(recv_val, Value::ClassInstance(_)) {
        return Ok((result, None));
    }

    // A packed byte mutator deliberately widens to the legacy generic array
    // when a pushed/inserted element is not representable as u8. That changes
    // the enum discriminant, so the generic same-discriminant write-back gate
    // below cannot observe it. Widening is nevertheless a receiver mutation.
    if matches!(recv_val, Value::ByteArray(_))
        && MUTATING_METHODS.contains(&method)
        && matches!(result, Value::ByteArray(_) | Value::Array(_))
    {
        return Ok((result.clone(), Some(result)));
    }

    let updated_self =
        if MUTATING_METHODS.contains(&method) && std::mem::discriminant(&result) == std::mem::discriminant(&recv_val) {
            Some(result.clone())
        } else {
            None
        };
    Ok((result, updated_self))
}

#[allow(clippy::too_many_arguments)]
fn try_eval_range_method(
    recv_val: &Value,
    fields: &HashMap<String, Value>,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // Bounded integer ranges (`0..3`, `0..=3`): preserve `__range__` on
    // `clone`/`copy`, answer O(1) queries (`len`, `is_empty`, `contains`)
    // without allocating, and materialize only for explicit collection/iterator
    // methods under a safety cap before falling through to
    // `try_bare_some_option_method`.
    if matches!(method, "clone" | "copy") && args.is_empty() {
        return Ok(Some(recv_val.clone()));
    }
    let bound_to_i128 = |v: Option<&Value>| -> Option<i128> {
        match v {
            Some(Value::Int(n)) => Some(i128::from(*n)),
            Some(Value::UInt { value, .. }) => Some(i128::from(*value)),
            _ => None,
        }
    };
    let (Some(start), Some(end)) = (bound_to_i128(fields.get("start")), bound_to_i128(fields.get("end"))) else {
        return Ok(None);
    };
    let inclusive = fields.get("inclusive").map(|v| v.truthy()).unwrap_or(false);
    let step = fields.get("step").and_then(|v| v.as_int().ok()).unwrap_or(1);
    let count = range_element_count(start, end, inclusive, step);
    if matches!(method, "len" | "length") && args.is_empty() {
        return Ok(Some(Value::Int(i64::try_from(count).unwrap_or(i64::MAX))));
    }
    if method == "is_empty" && args.is_empty() {
        return Ok(Some(Value::Bool(count == 0)));
    }
    if matches!(method, "contains" | "has") && args.len() == 1 {
        let needle = evaluate_expr(&args[0].value, env, functions, classes, enums, impl_methods)?;
        let found = match needle {
            Value::Int(n) => range_contains_int(start, end, inclusive, step, i128::from(n)),
            Value::UInt { value, .. } => range_contains_int(start, end, inclusive, step, i128::from(value)),
            _ => false,
        };
        return Ok(Some(Value::Bool(found)));
    }
    const RANGE_COLLECTION_METHODS: &[&str] = &[
        "to_list", "collect", "map", "filter", "fold", "reduce", "any", "all",
        "find", "for_each", "each", "enumerate", "zip", "take", "skip",
        "rev", "reverse", "first", "last", "sum", "join", "flat_map",
        "count", "slice", "chunks", "windows", "sort", "min", "max",
        "index_of", "last_index_of", "take_while", "drop_while", "partition",
    ];
    const MAX_RANGE_MATERIALIZE: u128 = 10_000_000;
    if RANGE_COLLECTION_METHODS.contains(&method) {
        if count > MAX_RANGE_MATERIALIZE {
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_OPERATION)
                .with_help("iterate with a `for` loop or slice to a smaller bound before materializing");
            return Err(CompileError::semantic_with_context(
                format!(
                    "range has {count} elements, exceeding materialization limit of {MAX_RANGE_MATERIALIZE} for `{method}()`"
                ),
                ctx,
            ));
        }
        let items = crate::interpreter::interpreter_helpers::range_fields_values(fields);
        if matches!(method, "to_list" | "collect") && args.is_empty() {
            return Ok(Some(Value::array(items)));
        }
        return collections::handle_array_methods(&items, method, args, env, functions, classes, enums, impl_methods);
    }
    Ok(None)
}

fn range_element_count(start: i128, end: i128, inclusive: bool, step: i64) -> u128 {
    if step == 0 {
        return 0;
    }
    let (s, e, st) = (start, end, i128::from(step));
    if st > 0 {
        if inclusive {
            if s > e {
                0
            } else {
                ((e - s) / st + 1) as u128
            }
        } else if s >= e {
            0
        } else {
            ((e - s - 1) / st + 1) as u128
        }
    } else {
        let abs_st = -st;
        if inclusive {
            if s < e {
                0
            } else {
                ((s - e) / abs_st + 1) as u128
            }
        } else if s <= e {
            0
        } else {
            ((s - e - 1) / abs_st + 1) as u128
        }
    }
}

fn range_contains_int(start: i128, end: i128, inclusive: bool, step: i64, needle: i128) -> bool {
    if step == 0 {
        return false;
    }
    let (s, e, st, n) = (start, end, i128::from(step), needle);
    if st > 0 {
        let in_bounds = if inclusive { n >= s && n <= e } else { n >= s && n < e };
        in_bounds && (n - s) % st == 0
    } else {
        let in_bounds = if inclusive { n <= s && n >= e } else { n <= s && n > e };
        in_bounds && (s - n) % (-st) == 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// ADR-005: user-facing text `len()` counts code points; `byte_len()` stays
    /// bytes. `text_cp_len` is the single helper every interpreter `len` arm
    /// (method dispatch, `len()` builtin, slice bounds) routes through, so it is
    /// pinned directly on the ASCII memo path and on 2/3/4-byte and combining
    /// sequences (a combining mark is its own code point, not folded into a
    /// grapheme). Before the switch it returned `s.len()` (bytes) for all rows.
    #[test]
    fn text_cp_len_counts_code_points_not_bytes() {
        let cases: &[(&str, usize, usize)] = &[
            ("", 0, 0),
            ("hello", 5, 5),
            ("h\u{e9}llo", 5, 6),         // 2-byte
            ("a\u{20ac}b", 3, 5),         // 3-byte
            ("a\u{1F600}b", 3, 6),        // 4-byte
            ("e\u{301}", 2, 3),           // combining sequence
            ("h\u{e9}llo\u{20ac}", 6, 9), // the bug's repro text
        ];
        for (s, cp, bytes) in cases {
            let arc = Arc::new((*s).to_string());
            assert_eq!(text_cp_len(&arc), *cp, "code points of {s:?}");
            assert_eq!(arc.len(), *bytes, "bytes of {s:?}");
            // Memoized ASCII path must agree with the non-memo path.
            assert_eq!(text_cp_len(&arc), arc.chars().count(), "memo path of {s:?}");
        }
    }

    /// End-to-end through the interpreter: `.len()` and `.byte_len()` on the
    /// bug's repro text disagree exactly by the multi-byte overhead.
    #[test]
    fn interpreter_text_len_is_code_points_and_byte_len_is_bytes() {
        use crate::interpreter::evaluate_module;
        use simple_parser::Parser;
        let source = "val s = \"h\u{e9}llo\u{20ac}\"\nmain = s.len() * 100 + s.byte_len()\n";
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("parse");
        let result = evaluate_module(&module.items).expect("len/byte_len must evaluate");
        assert_eq!(result, 609, "len()=6 code points, byte_len()=9 bytes");
    }

    // Regression test: me.field as a direct argument to a nested me fn call must
    // not produce "self not found". The bug was that the two typed-dict dispatch
    // paths in evaluate_method_call mutated outer_env with self=recv_val before
    // calling exec_function(..., None), causing arg expressions to evaluate in a
    // scope where self was already rebound to the callee's receiver.
    // Fix: pass self_fields via self_ctx instead of mutating outer_env.
    #[test]
    fn me_field_as_direct_arg_to_me_fn_does_not_error() {
        use simple_parser::Parser;
        use crate::interpreter::evaluate_module;
        let source = r#"
class Counter:
    var count: i64 = 0

    me fn add(n: i64) -> i64:
        return me.count + n

    me fn double_add() -> i64:
        return me.add(me.count)

var c = Counter { count: 5 }
main = c.double_add()
"#;
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("parse");
        let result = evaluate_module(&module.items).expect("me.field as direct arg must not error");
        assert_eq!(result, 10, "double_add() should return count + count = 10");
    }

    /// TEXT IS A VALUE TYPE: no method rebinds a text receiver, and each of the
    /// four array-mutator NAMES that also exist on text evaluates to the pure
    /// result its `interpreter_method/string.rs` arm always documented.
    ///
    /// Expectations are HAND-COMPUTED from this file's own rule (see the
    /// comment above `MUTATING_METHODS`) — never from agreement with another
    /// engine, which would have scored the old behaviour a PASS on `reverse`
    /// (both engines returned `"cba"`; they disagreed only on the receiver).
    ///
    /// Before the text guard in `evaluate_method_call_with_self_update`,
    /// `push`, `clear` and `reverse` each REBOUND `t`, so the `check(t, "abc")`
    /// half of every one of those three rows returned 0.
    #[test]
    fn text_receiver_is_never_rebound_by_an_array_mutator_name() {
        use crate::interpreter::evaluate_module;
        use simple_parser::Parser;

        // (method call on `var t = "abc"`, expected VALUE of the expression)
        let cases: &[(&str, &str)] = &[
            ("t.push(\"d\")", "abcd"),
            ("t.pop()", "c"),
            ("t.clear()", ""),
            ("t.reverse()", "cba"),
            ("t.rev()", "cba"),
            ("t.reversed()", "cba"),
        ];
        for (expr, expected) in cases {
            let source = format!(
                "fn check(a: text, b: text) -> i64:\n    \
                 if a == b:\n        return 1\n    return 0\n\n\
                 var t = \"abc\"\nval r = {expr}\n\
                 main = check(r, \"{expected}\") * 10 + check(t, \"abc\")\n"
            );
            let mut parser = Parser::new(&source);
            let module = parser.parse().unwrap_or_else(|e| panic!("parse {expr}: {e:?}"));
            let result = evaluate_module(&module.items).unwrap_or_else(|e| panic!("evaluate {expr}: {e:?}"));
            assert_eq!(
                result, 11,
                "{expr}: tens digit = expression value is {expected:?}, \
                 units digit = receiver `t` is still \"abc\""
            );
        }
    }

    #[test]
    fn numeric_ordering_compares_unsigned_matcher_values() {
        assert_eq!(
            numeric_ordering(
                &Value::UInt {
                    value: 117_440_512,
                    width: 64,
                },
                &Value::Int(0),
            ),
            Some(Ordering::Greater),
        );
        assert_eq!(
            numeric_ordering(
                &Value::UInt {
                    value: 2_264_924_160,
                    width: 64,
                },
                &Value::UInt {
                    value: 2_147_483_648,
                    width: 64,
                },
            ),
            Some(Ordering::Greater),
        );
        assert_eq!(
            numeric_ordering(
                &Value::Int(-1),
                &Value::UInt {
                    value: u64::MAX,
                    width: 64,
                },
            ),
            Some(Ordering::Less),
        );
    }
}

#[cfg(test)]
mod text_from_bytes_static_tests {
    //! seed_interp_text_from_bytes_static_2026-11-06: `text.from_bytes(b)` is
    //! a builtin static (native: `rt_bytes_to_text`), not a variable lookup.
    use crate::interpreter::evaluate_module;
    use simple_parser::Parser;

    #[test]
    fn text_from_bytes_builds_text_from_a_byte_array() {
        let src = "fn probe() -> i64:\n    val b: [u8] = [97u8, 98u8, 99u8]\n    val t = text.from_bytes(b)\n    if t == \"abc\":\n        return 1\n    0\nmain = probe()\n";
        assert_eq!(evaluate_module(&Parser::new(src).parse().expect("parse").items).expect("evaluate"), 1);
    }
}

#[cfg(test)]
mod text_byte_offset_method_tests {
    //! `substring`/`slice(a, b)`, `index_of`/`find`/`find_str` and
    //! `last_index_of`/`rfind` are the BYTE-offset family (bounded by
    //! `byte_len()`); `len()`, `s[i]` and `s[a:b]` are code points. Owner
    //! decision 2026-11-07, ADR-005 "Staging" and
    //! doc/05_design/language/text/text_len_counts_characters_2026-11-07.md.
    //! 04969955c75 flipped the direct-receiver method arms to code points, so a
    //! byte scanner (`byte_at` + `substring`) cut the wrong range on any
    //! non-ASCII input: the SDN parser re-encoded `{error: "日本", schema: x}`
    //! as `{cess: ..., ema: ...}`.

    use crate::interpreter::evaluate_module;
    use simple_parser::Parser;

    /// Run a snippet; `main` is a bitmask of the checks that FAILED (0 = pass).
    fn run(src: &str) -> i32 {
        let mut parser = Parser::new(src);
        let module = parser.parse().expect("parse");
        evaluate_module(&module.items).expect("evaluate")
    }

    #[test]
    fn substring_and_slice_methods_take_byte_offsets() {
        // "日本ab": 4 code points, 8 bytes (3 + 3 + 1 + 1).
        let src = r#"
fn check() -> i64:
    val s = "日本ab"
    var bad = 0
    if s.byte_len() != 8: bad = bad + 1
    if s.len() != 4: bad = bad + 2
    if s.substring(0, 3) != "日": bad = bad + 4
    if s.slice(3, 6) != "本": bad = bad + 8
    if s.substring(6, 8) != "ab": bad = bad + 16
    if s.substring(6) != "ab": bad = bad + 32
    if s.slice(0, s.byte_len()) != s: bad = bad + 64
    if s[0:2] != "日本": bad = bad + 128
    bad

main = check()
"#;
        assert_eq!(run(src), 0);
    }

    #[test]
    fn index_of_family_returns_byte_offsets_usable_with_substring() {
        let src = r#"
fn check() -> i64:
    val s = "日本ab日"
    var bad = 0
    if s.index_of("a") != 6: bad = bad + 1
    if s.find("b") != 7: bad = bad + 2
    if s.index_of("日", 1) != 8: bad = bad + 4
    if s.last_index_of("日") != 8: bad = bad + 8
    if s.rfind("本") != 3: bad = bad + 16
    if s.index_of("", 99) != 11: bad = bad + 32
    if s.substring(s.index_of("a"), s.byte_len()) != "ab日": bad = bad + 64
    if s.byte_at(6) != 97: bad = bad + 128
    bad

main = check()
"#;
        assert_eq!(run(src), 0);
    }

    #[test]
    fn mid_code_point_offset_keeps_the_raw_bytes() {
        // Same policy as `spl_str_slice` (C) and the nested-receiver arm in
        // interpreter_helpers/method_dispatch.rs: no snapping, no U+FFFD. The
        // byte length is the requested width and adjacent cuts reassemble.
        let src = r#"
fn check() -> i64:
    val s = "aé€z"
    var bad = 0
    if s.slice(0, 2).byte_len() != 2: bad = bad + 1
    if s.substring(2, 4).byte_len() != 2: bad = bad + 2
    if s.slice(0, 2) + s.slice(2, 7) != s: bad = bad + 4
    if s.slice(-3, 1) != "a": bad = bad + 8
    if s.slice(6, 99) != "z": bad = bad + 16
    if s.slice(4, 2) != "": bad = bad + 32
    bad

main = check()
"#;
        assert_eq!(run(src), 0);
    }
}

#[cfg(test)]
mod ufcs_receiver_type_gate_tests {
    //! ufcs_to_hex_resolves_color_free_fn_2026-12-03: `x.m()` falls back to a
    //! free `fn m(p0, ..)` by name; a primitive receiver must not bind to a
    //! `p0` declared as a class it is not (it used to fail later with
    //! "undefined field 'r'"), on both the direct and the chained path.
    use crate::interpreter::evaluate_module;
    use simple_parser::Parser;

    const PRELUDE: &str = "class Color:\n    r: i64\n\nfn tint(c: Color) -> i64:\n    c.r\n\nfn to_hex(c: Color) -> text:\n    \"#color\"\n\n";

    fn run(body: &str) -> Result<i32, String> {
        let src = format!("{PRELUDE}{body}");
        let module = Parser::new(&src).parse().expect("parse");
        evaluate_module(&module.items).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn int_receiver_does_not_bind_class_typed_free_fn() {
        let err = run("fn probe() -> i64:\n    val n: i64 = 5\n    n.tint()\nmain = probe()\n")
            .expect_err("an i64 receiver must not bind tint(c: Color)");
        assert!(!err.contains("undefined field"), "bound the int as Color: {err}");
    }

    #[test]
    fn chained_int_receiver_does_not_bind_class_typed_free_fn() {
        let err = run("fn probe() -> i64:\n    val n: i64 = -5\n    n.abs().tint()\nmain = probe()\n")
            .expect_err("a chained i64 receiver must not bind tint(c: Color)");
        assert!(!err.contains("undefined field"), "bound the int as Color: {err}");
    }

    #[test]
    fn class_receiver_still_binds_free_fn() {
        let got = run("fn probe() -> i64:\n    val c = Color(r: 9)\n    c.tint()\nmain = probe()\n");
        assert_eq!(got, Ok(9));
    }

    #[test]
    fn int_to_hex_reaches_builtin_direct_and_chained() {
        let got = run(
            "fn probe() -> i64:\n    val n: i64 = 255\n    val a = n.to_hex()\n    val b = (0 - n).abs().to_hex()\n    val c = n.abs().to_bin()\n    val d = n.abs().to_oct()\n    if a == \"ff\" and b == \"ff\" and c == \"11111111\" and d == \"377\":\n        return 1\n    0\nmain = probe()\n",
        );
        assert_eq!(got, Ok(1));
    }

    #[test]
    fn runtime_is_nil_rejected_while_is_none_preserved() {
        let diag = crate::hir::lower::IS_NIL_BUILTIN_DIAGNOSTIC;
        let module = Parser::new("fn main() -> i64:\n    val x: i64? = nil\n    if x.is_none(): 1 else: 0\n").parse().expect("parse");
        assert_eq!(evaluate_module(&module.items).ok(), Some(1));

        let module_bad = Parser::new("fn main() -> bool:\n    val x: i64? = nil\n    if false:\n        return x.is_nil()\n    false\n").parse().expect("parse");
        let err = evaluate_module(&module_bad.items).expect_err("dead-branch is_nil must fail");
        assert!(format!("{err:?}").contains(diag), "unexpected err: {err:?}");
    }

    #[test]
    fn range_o1_queries_and_materialization_cap_on_huge_ranges() {
        let src = "\
fn main() -> i64:
    val big = 0..1000000000
    val inc = 1..=1000000000
    val empty = 5..5
    if big.len() == 1000000000 and not big.is_empty() and big.contains(5) and not big.contains(1000000000) and inc.len() == 1000000000 and inc.contains(1000000000) and empty.is_empty() and empty.len() == 0 and not empty.contains(5):
        return 1
    0
";
        let module = Parser::new(src).parse().expect("parse");
        assert_eq!(evaluate_module(&module.items).expect("eval huge range queries"), 1);

        let cap_src = "fn main() -> i64:\n    val xs = (0..1000000000).to_list()\n    xs.len()\n";
        let cap_mod = Parser::new(cap_src).parse().expect("parse");
        let err = evaluate_module(&cap_mod.items).expect_err("huge range materialization must error instead of OOM");
        assert!(
            format!("{err:?}").contains("exceeding materialization limit"),
            "unexpected err: {err:?}"
        );
    }

    #[test]
    fn range_clone_preserves_range_object() {
        let src = "\
fn main() -> i64:
    val r = (0..5).clone()
    if r.start == 0 and r.end == 5 and r.len() == 5 and r.contains(4) and not r.contains(5):
        return 1
    0
";
        let module = Parser::new(src).parse().expect("parse");
        assert_eq!(evaluate_module(&module.items).expect("eval range clone"), 1);
    }
}
