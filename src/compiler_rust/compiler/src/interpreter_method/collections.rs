// Collection type methods: Array, Tuple, Dict

use std::sync::Arc;
use super::super::{
    eval_arg, eval_arg_int, eval_arg_usize, eval_array_all, eval_array_any, eval_array_filter, eval_array_find, eval_array_map,
    eval_array_reduce, eval_dict_filter, eval_dict_for_each, eval_dict_map_values, evaluate_expr, exec_function,
    instantiate_class, Enums, ImplMethods,
};
use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::interpreter_helpers::{index_out_of_bounds, normalize_index};
use crate::value::{Env, Value};
use simple_parser::ast::{Argument, ClassDef, Expr, FunctionDef};
use std::collections::HashMap;

#[cfg(test)]
thread_local! {
    static BYTE_ARRAY_WIDEN_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts how many times a `.keys()` / `.values()` call MATERIALIZED a fresh
/// array of every entry. Test-only, so the production dict path pays nothing.
///
/// This is the counter behind the KEYSINLOOP rule in
/// `scripts/check/check-cow-alias-hotpath.shs`: the cost that rule exists to
/// catch is one full materialization PER LOOP ITERATION, which is O(n) per
/// iteration and O(n^2) per loop. Counting materializations is deterministic
/// and size-independent, so it is stable on a loaded box where a wall-clock
/// threshold would be flaky.
#[cfg(test)]
thread_local! {
    static KEYS_MATERIALIZE_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn measure_keys_materializations<T>(f: impl FnOnce() -> T) -> (T, usize) {
    KEYS_MATERIALIZE_COUNT.with(|count| {
        count.set(0);
        let result = f();
        (result, count.get())
    })
}

#[cfg(test)]
fn note_keys_materialization() {
    KEYS_MATERIALIZE_COUNT.with(|count| count.set(count.get() + 1));
}

#[cfg(not(test))]
#[inline(always)]
fn note_keys_materialization() {}

#[cfg(test)]
fn measure_byte_array_widens<T>(f: impl FnOnce() -> T) -> (T, usize) {
    BYTE_ARRAY_WIDEN_COUNT.with(|count| {
        count.set(0);
        let result = f();
        (result, count.get())
    })
}

/// Trust `.?`'s own presence decision instead of re-testing the payload's
/// truthiness. `expr.?` (`Expr::ExistsCheck`) already evaluates to "the
/// unwrapped value if present, `Value::Nil` if absent" -- feeding that value
/// back through generic `Value::truthy()` re-decides presence a second time,
/// this time from the *payload's* truthiness, and wrongly rejects
/// `Some(0)`/`Some(false)`/etc. Mirrors N2's `is_condition_present`
/// (interpreter_control.rs, if/elif/while/match-guard sites; see
/// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md)
/// applied here to lambda-predicate bodies (take_while/skip_while/count/partition).
fn is_condition_present(condition_expr: &Expr, val: &Value) -> bool {
    if matches!(condition_expr, Expr::ExistsCheck(_)) {
        !matches!(val, Value::Nil)
    } else {
        val.truthy()
    }
}

/// Bulk in-place span copy: `dst[dst_off..dst_off+count] = src[src_off..src_off+count]`.
///
/// Shared validation + copy kernel for every `arr.write_span(src, dst_off, src_off,
/// count)` dispatch site (the identifier fast path in interpreter_helpers/patterns.rs,
/// the place write-back path in interpreter_method/mod.rs, and the borrowed-slice
/// handler below), so bounds semantics cannot drift between lanes.
///
/// Contract (doc/08_tracking/bug/engine2d_interpreter_span_kernel_marshalling_perf_gap_2026-08-14.md):
///   * `count <= 0` is a no-op returning 0 (mirrors the span kernels' guard);
///   * any out-of-range access is a LOUD error — no silent growth, no clamp;
///   * returns the number of elements written (== count);
///   * overlap semantics are memmove-style: `src` here is always a snapshot Value
///     taken at argument-evaluation time, so a same-array copy reads the PRE-copy
///     contents even when the destination is mutated in place (the in-place path's
///     `Arc::make_mut` sees the src argument holding a second strong ref and clones).
pub(crate) fn array_write_span(
    dst: &mut crate::value::ArrayData,
    src: &Value,
    dst_off: i64,
    src_off: i64,
    count: i64,
) -> Result<i64, CompileError> {
    if count <= 0 {
        return Ok(0);
    }
    // Validate against lengths only: a packed source is not materialized.
    let src_len = match src {
        Value::Array(values) => values.len(),
        _ => write_span_source(src)?.len(),
    };
    write_span_range_check(dst.len(), src_len, dst_off, src_off, count)?;
    let (d, s, n) = (dst_off as usize, src_off as usize, count as usize);
    if let Value::Array(values) = src {
        // Same elements as the slice copy below; keeps a packed destination
        // packed when the copied elements are packed-domain values.
        dst.write_span_from(values, d, s, n);
        return Ok(count);
    }
    let source = write_span_source(src)?;
    let dst: &mut Vec<Value> = dst;
    match source {
        WriteSpanSource::Boxed(values) => dst[d..d + n].clone_from_slice(&values[s..s + n]),
        // A packed `[u8]` source reads as `u8` values, exactly what indexing it
        // yields, so a boxed destination receives the same elements either way.
        WriteSpanSource::Packed(bytes) => {
            for (slot, byte) in dst[d..d + n].iter_mut().zip(&bytes[s..s + n]) {
                *slot = Value::UInt {
                    value: u64::from(*byte),
                    width: 8,
                };
            }
        }
    }
    Ok(count)
}

/// The elements a `write_span` source contributes: boxed values, or packed bytes.
pub(crate) enum WriteSpanSource<'a> {
    Boxed(&'a [Value]),
    Packed(&'a [u8]),
}

impl WriteSpanSource<'_> {
    fn len(&self) -> usize {
        match self {
            WriteSpanSource::Boxed(values) => values.len(),
            WriteSpanSource::Packed(bytes) => bytes.len(),
        }
    }
}

/// `write_span`'s source operand: a mutable array in either representation.
/// (A frozen boxed array was never accepted; that is unchanged.)
pub(crate) fn write_span_source(src: &Value) -> Result<WriteSpanSource<'_>, CompileError> {
    match src {
        Value::Array(values) => Ok(WriteSpanSource::Boxed(values.as_slice())),
        Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Ok(WriteSpanSource::Packed(bytes.as_slice())),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("write_span expects an array as its first argument");
            Err(CompileError::semantic_with_context(
                "write_span expects array source argument",
                ctx,
            ))
        }
    }
}

/// The one bounds rule (and message) for every `write_span` destination.
pub(crate) fn write_span_range_check(
    dst_len: usize,
    src_len: usize,
    dst_off: i64,
    src_off: i64,
    count: i64,
) -> Result<(), CompileError> {
    let dst_len = dst_len as i64;
    let src_len = src_len as i64;
    if dst_off < 0 || src_off < 0 || dst_off + count > dst_len || src_off + count > src_len {
        let ctx = ErrorContext::new().with_code(codes::INDEX_OUT_OF_BOUNDS).with_help(
            "write_span never grows the destination; ensure dst_off+count <= dst.len() and src_off+count <= src.len()",
        );
        return Err(CompileError::semantic_with_context(
            format!(
                "write_span out of range: dst_off={dst_off} src_off={src_off} count={count} dst_len={dst_len} src_len={src_len}"
            ),
            ctx,
        ));
    }
    Ok(())
}

/// Result of a `write_span` into a packed `[u8]` destination.
pub(crate) enum ByteSpanWrite {
    /// Written into the packed bytes; carries the count.
    InPlace(i64),
    /// The source span held an element that is not a `u8` value, so the
    /// destination is widened to boxed values (exactly what a boxed `[u8]`
    /// destination would now hold) -- the same rule packed `push`/`insert` use.
    Widened(Vec<Value>, i64),
}

/// `write_span` into packed `[u8]` storage, with boxed-destination semantics:
/// same bounds rule and message, same count, same resulting elements. Every
/// operand is validated before any byte is written.
pub(crate) fn byte_array_write_span(
    dst: &mut Vec<u8>,
    src: &Value,
    dst_off: i64,
    src_off: i64,
    count: i64,
) -> Result<ByteSpanWrite, CompileError> {
    if count <= 0 {
        return Ok(ByteSpanWrite::InPlace(0));
    }
    let source = write_span_source(src)?;
    write_span_range_check(dst.len(), source.len(), dst_off, src_off, count)?;
    let (d, s, n) = (dst_off as usize, src_off as usize, count as usize);
    match source {
        WriteSpanSource::Packed(bytes) => {
            dst[d..d + n].copy_from_slice(&bytes[s..s + n]);
            Ok(ByteSpanWrite::InPlace(count))
        }
        WriteSpanSource::Boxed(values) => {
            let span = &values[s..s + n];
            let packed: Option<Vec<u8>> = span.iter().map(packed_byte_of).collect();
            match packed {
                Some(bytes) => {
                    dst[d..d + n].copy_from_slice(&bytes);
                    Ok(ByteSpanWrite::InPlace(count))
                }
                None => {
                    let mut widened = Value::byte_array_values(dst);
                    widened[d..d + n].clone_from_slice(span);
                    Ok(ByteSpanWrite::Widened(widened, count))
                }
            }
        }
    }
}

/// The one bounds rule (and message) for every `fill_span` destination.
/// Mirrors `write_span_range_check`; the native twins print the same text.
pub(crate) fn fill_span_range_check(dst_len: usize, dst_off: i64, count: i64) -> Result<(), CompileError> {
    let dst_len = dst_len as i64;
    if dst_off < 0 || dst_off.checked_add(count).is_none_or(|end| end > dst_len) {
        let ctx = ErrorContext::new()
            .with_code(codes::INDEX_OUT_OF_BOUNDS)
            .with_help("fill_span never grows the destination; ensure dst_off+count <= dst.len()");
        return Err(CompileError::semantic_with_context(
            format!("fill_span out of range: dst_off={dst_off} count={count} dst_len={dst_len}"),
            ctx,
        ));
    }
    Ok(())
}

/// Volatile in-place fill of a boxed/packed-word array:
/// `dst[dst_off..dst_off+count] = value`. Returns the count written.
///
/// Compiler-owned twin of `rt_array_fill_span` (both runtimes). The write
/// happens on the caller's exclusive storage -- every owner reaches this
/// kernel through `Arc::make_mut` on the place it resolved -- so no raw
/// pointer ever leaves the runtime boundary and no per-element allocation
/// happens. `count <= 0` is a no-op returning 0; an out-of-range span never
/// writes. Bug: doc/08_tracking/bug/secure_memory_interpreter_raw_pointer_aliasing_2026-08-24.md
pub(crate) fn array_fill_span(
    dst: &mut crate::value::ArrayData,
    dst_off: i64,
    count: i64,
    value: &Value,
) -> Result<i64, CompileError> {
    if count <= 0 {
        return Ok(0);
    }
    fill_span_range_check(dst.len(), dst_off, count)?;
    let (d, n) = (dst_off as usize, count as usize);
    for k in 0..n {
        dst.assign_index(d + k, value.clone());
    }
    std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
    Ok(count)
}

/// Volatile in-place fill of packed `[u8]` storage. A byte-representable
/// value (`u8`, or an `Int` in `0..=255`, exactly what an index store accepts)
/// is written with `write_volatile` and sealed with a SeqCst fence, so a
/// secret wipe is never elided; any other value widens the destination to
/// boxed values exactly as `write_span` does.
pub(crate) fn byte_array_fill_span(
    dst: &mut Vec<u8>,
    dst_off: i64,
    count: i64,
    value: &Value,
) -> Result<ByteSpanWrite, CompileError> {
    if count <= 0 {
        return Ok(ByteSpanWrite::InPlace(0));
    }
    fill_span_range_check(dst.len(), dst_off, count)?;
    let (d, n) = (dst_off as usize, count as usize);
    let byte = match value {
        Value::UInt { value, .. } => Some(*value as u8),
        Value::Int(value) => Some(*value as u8),
        _ => None,
    };
    match byte {
        Some(byte) => {
            let base = dst[d..d + n].as_mut_ptr();
            for k in 0..n {
                // SAFETY: `d + k < dst.len()` was validated above and `base`
                // points into the uniquely borrowed `dst`.
                unsafe { base.add(k).write_volatile(byte) };
            }
            std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
            Ok(ByteSpanWrite::InPlace(count))
        }
        None => {
            let mut widened = Value::byte_array_values(dst);
            for slot in &mut widened[d..d + n] {
                *slot = value.clone();
            }
            Ok(ByteSpanWrite::Widened(widened, count))
        }
    }
}

/// Evaluate `fill_span(dst_off, count, value)`'s operands once, in order.
pub(crate) fn eval_fill_span_args(
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(i64, i64, Value), CompileError> {
    let dst_off = eval_arg(args, 0, Value::Int(-1), env, functions, classes, enums, impl_methods)?
        .as_int()
        .unwrap_or(-1);
    let count = eval_arg(args, 1, Value::Int(0), env, functions, classes, enums, impl_methods)?
        .as_int()
        .unwrap_or(0);
    let value = eval_arg(args, 2, Value::Int(0), env, functions, classes, enums, impl_methods)?;
    Ok((dst_off, count, value))
}

/// A value packed `[u8]` storage can hold without changing what reading it
/// back yields: exactly a `u8`-typed value.
fn packed_byte_of(value: &Value) -> Option<u8> {
    match value {
        Value::UInt { value, width: 8 } => u8::try_from(*value).ok(),
        _ => None,
    }
}

fn array_ndim(arr: &[Value]) -> i64 {
    if arr.is_empty() {
        return 1;
    }
    match &arr[0] {
        Value::Array(inner) => 1 + array_ndim(inner),
        _ => 1,
    }
}

/// Read any language-level array representation through the generic array
/// method kernel.  Packed `[u8]` is deliberately widened only at this
/// polymorphic boundary; callers that can retain byte semantics repack the
/// result afterwards.
pub(crate) fn generic_array_values(value: &Value) -> Option<Vec<Value>> {
    match value {
        Value::Array(values) | Value::FrozenArray(values) => Some(values.to_vec()),
        Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Some(Value::byte_array_values(bytes)),
        Value::FixedSizeArray { data, .. } => Some(data.clone()),
        _ => None,
    }
}

fn not_an_array_argument() -> CompileError {
    CompileError::semantic_with_context(
        "concat/extend/merge expects array argument",
        ErrorContext::new()
            .with_code(codes::TYPE_MISMATCH)
            .with_help("concat/extend/merge expects an array argument"),
    )
}

pub(crate) fn check_integer_items(items: &[Value]) -> Result<(), CompileError> {
    match items.iter().find(|item| !matches!(item, Value::Int(_) | Value::UInt { .. })) {
        None => Ok(()),
        Some(wrong) => Err(CompileError::semantic_with_context(
            format!("a list of integers takes only integers, got {}", wrong.type_name()),
            ErrorContext::new().with_code(codes::TYPE_MISMATCH),
        )),
    }
}

/// `extend`/`merge` on a packed `[u8]`. Packed bytes are appended in place;
/// integers truncate modulo 256 into `u8`, matching `push` and compiled `[u8]`.
/// Anything that is no integer is a type error, as in compiled code.
pub(crate) fn byte_array_extend(bytes: &mut Vec<u8>, other: &Value) -> Result<Option<Vec<Value>>, CompileError> {
    if let Value::ByteArray(more) | Value::FrozenByteArray(more) = other {
        bytes.extend_from_slice(more);
        return Ok(None);
    }
    let items = generic_array_values(other).ok_or_else(not_an_array_argument)?;
    check_integer_items(&items)?;
    for item in &items {
        match item {
            Value::UInt { value, .. } => bytes.push(*value as u8),
            Value::Int(value) => bytes.push(*value as u8),
            _ => unreachable!("check_integer_items verified every element is an integer"),
        }
    }
    Ok(None)
}

/// `concat` on a list of floats: another element is a runtime type error, never
/// a mixed list. An integer is not converted, as in compiled code.
pub(crate) fn float_array_concat(
    arr: &[Value],
    other: &Value,
    float_kind: Option<crate::value::FloatArrayKind>,
) -> Result<Value, CompileError> {
    let items = generic_array_values(other).ok_or_else(not_an_array_argument)?;
    if let Some(wrong) = items.iter().find(|item| !matches!(item, Value::Float(_) | Value::Float32(_))) {
        return Err(CompileError::semantic_with_context(
            format!("a list of floats takes only floats (an integer is not converted), got {}", wrong.type_name()),
            ErrorContext::new().with_code(codes::TYPE_MISMATCH),
        ));
    }
    let mut joined = arr.to_vec();
    match float_kind {
        Some(kind) => {
            for item in items {
                joined.push(kind.check_runtime_float_value(item)?);
            }
        }
        None => joined.extend(items),
    }
    Ok(Value::array(crate::value::ArrayData::from(joined).with_float_kind(float_kind)))
}

/// Element equality for `contains` / `has` / `index_of` / `last_index_of`:
/// bridges `nil` <-> `Option::None` and bare `x` <-> `Option::Some(x)` (one
/// layer) while keeping strict `PartialEq` between unwrapped values (so
/// `Int(1) != Float(1.0)` and `Some(None) != None`).
fn array_elem_eq(a: &Value, b: &Value) -> bool {
    if a.is_nil_like() || b.is_nil_like() {
        return a.is_nil_like() && b.is_nil_like();
    }
    a.unwrap_option_payload() == b.unwrap_option_payload()
}

pub(crate) fn array_push_value_with_float_kind(
    arr: &[Value],
    item: Value,
    float_kind: Option<crate::value::FloatArrayKind>,
) -> Value {
    let mut new_arr = arr.to_vec();
    new_arr.push(item);
    Value::array(crate::value::ArrayData::from(new_arr).with_float_kind(float_kind))
}

/// Search in index order without reversing or widening the receiver.
/// The caller supplies the equality policy (strict values or typed numeric lookup).
pub(super) fn array_lookup(method: &str, len: usize, matches: impl FnMut(usize) -> bool) -> Value {
    let index = if method == "last_index_of" {
        (0..len).rposition(matches)
    } else {
        (0..len).position(matches)
    };
    match method {
        "has" | "contains" => Value::Bool(index.is_some()),
        _ => Value::Int(index.map_or(-1, |i| i as i64)),
    }
}

/// Methods of a PACKED array answered without materializing its boxed view.
///
/// `handle_array_methods` takes `&[Value]`, so dispatching a packed array to it
/// builds the whole boxed view (64 bytes per element) -- per call, for the
/// `self.buf.len()` a framebuffer loop makes on every scanline. These arms
/// return exactly what the boxed arms return; every other method falls through
/// to the boxed handler unchanged.
#[allow(clippy::too_many_arguments)]
pub fn handle_packed_array_methods(
    arr: &crate::value::ArrayData,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if !arr.is_packed() {
        return Ok(None);
    }
    Ok(Some(match method {
        // The boxed arms ignore (do not evaluate) any arguments.
        "len" | "length" => Value::Int(arr.len() as i64),
        "is_empty" => Value::Bool(arr.is_empty()),
        "first" => arr.get_value(0).unwrap_or(Value::Nil),
        "last" => arr.len().checked_sub(1).and_then(|i| arr.get_value(i)).unwrap_or(Value::Nil),
        "index_of" | "last_index_of" => {
            let needle = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            array_lookup(method, arr.len(), |i| arr.get_value(i).is_some_and(|item| item == needle))
        }
        // Same evaluation order and errors as the boxed `write_span` arm.
        "write_span" => {
            let src = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let dst_off = eval_arg(args, 1, Value::Int(-1), env, functions, classes, enums, impl_methods)?
                .as_int()
                .unwrap_or(-1);
            let src_off = eval_arg(args, 2, Value::Int(-1), env, functions, classes, enums, impl_methods)?
                .as_int()
                .unwrap_or(-1);
            let count = eval_arg(args, 3, Value::Int(0), env, functions, classes, enums, impl_methods)?
                .as_int()
                .unwrap_or(0);
            if count <= 0 {
                Value::Int(0)
            } else {
                let src_len = match &src {
                    Value::Array(values) => values.len(),
                    _ => write_span_source(&src)?.len(),
                };
                write_span_range_check(arr.len(), src_len, dst_off, src_off, count)?;
                Value::Int(count)
            }
        }
        // Same evaluation order and errors as the boxed `fill_span` arm.
        "fill_span" => {
            let (dst_off, count, _value) =
                eval_fill_span_args(args, env, functions, classes, enums, impl_methods)?;
            if count <= 0 {
                Value::Int(0)
            } else {
                fill_span_range_check(arr.len(), dst_off, count)?;
                Value::Int(count)
            }
        }
        _ => return Ok(None),
    }))
}

/// Value-level array append used by direct and chained dispatch.
pub(crate) fn array_push_value(arr: &[Value], item: Value) -> Value {
    let mut result = arr.to_vec();
    result.push(item);
    Value::array(result)
}

/// Shared array sum semantics for direct (`interpreter_method`) and chained
/// (`interpreter_helpers::method_dispatch`) receivers.
pub(crate) fn sum_array_values(arr: &[Value]) -> Value {
    let mut total: i64 = 0;
    let mut ftotal = 0.0f64;
    let mut has_float = false;
    for item in arr {
        match item {
            Value::Int(n) => total = total.wrapping_add(*n),
            Value::UInt { value, .. } => total = total.wrapping_add(*value as i64),
            Value::Float(f) => {
                has_float = true;
                ftotal += *f;
            }
            Value::Float32(f) => {
                has_float = true;
                ftotal += *f as f64;
            }
            _ => {}
        }
    }
    if has_float {
        Value::Float(total as f64 + ftotal)
    } else {
        Value::Int(total)
    }
}

/// Handle Array methods
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_array_methods(
    arr: &[Value],
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    let result = match method {
        "len" | "length" => Value::Int(arr.len() as i64),
        "ndim" => Value::Int(array_ndim(arr)),
        "is_empty" => Value::Bool(arr.is_empty()),
        "first" => arr.first().cloned().unwrap_or(Value::Nil),
        "last" => arr.last().cloned().unwrap_or(Value::Nil),
        // Array `get` / `at`: bounds-checked element access under the FLAT
        // Option encoding — the bare element in range, `Value::Nil` otherwise
        // (including negative indices, which are signed-checked and never
        // saturate to 0).
        //
        // Owner decision (2026-11-09, array_get_contract_drift_crypto_2026-10-18):
        // `a.get(i)` returns `T?` on EVERY lane; `a[i]` is the direct form.
        // `.get(i)` and `.at(i)` are the same operation. The original seed
        // implementation of that decision returned a BOXED `Value::some(elem)`,
        // diverging from the pure-Simple interpreter's flat encoding (bare
        // word = Some payload, nil = None — see its
        // `match_enum_variant_pattern`). That divergence broke every
        // `arr.get(i).<method>(...)` chain in the stdlib (e.g. the js engine's
        // `parts.get(i).trim()`, seedfix 2026-11-11) with
        // "method not found on value of type enum in nested call context".
        // Flat returns plus the matcher's flat `Some` arm (interpreter_patterns.rs)
        // restore pure-Simple parity: chains work AND `Some(v)`/`None` patterns
        // bind. JIT/native lanes keep their typed Optional form untouched.
        //
        // The index is read as *signed* on purpose: `eval_arg_usize` cannot
        // represent `at(-1)`; a negative index must resolve to absent, not
        // wrap (or saturate) to another element.
        "get" | "at" => {
            let idx_val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            match idx_val {
                Value::Int(idx) if idx >= 0 && (idx as usize) < arr.len() => arr[idx as usize].clone(),
                Value::UInt { value, .. } if usize::try_from(value).is_ok_and(|u| u < arr.len()) => {
                    arr[value as usize].clone()
                }
                _ => Value::Nil,
            }
        }
        "has" | "contains" => {
            let needle = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Value::Bool(arr.iter().any(|item| array_elem_eq(item, &needle)))
        }
        "push" | "append" => {
            let item = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            array_push_value(arr, item)
        }
        "pop" => {
            // `pop` REMOVES AND RETURNS THE LAST ELEMENT. That is the language's own
            // definition of the method, in both places that define it:
            //   * method_registry/builtins.rs — "removes and returns the last element",
            //     is_mutating: true;
            //   * hir/lower/expr/mod.rs — types `[T].pop()` as the ELEMENT type `T`
            //     (explicitly contrasted there with `push`, typed as the array).
            // The Cranelift/LLVM backends match it via `rt_array_pop`.
            //
            // Empty array yields Nil, consistent with `first`/`last`/`get` above and
            // with the identifier-lvalue path in interpreter_helpers/patterns.rs
            // (`vec.pop().unwrap_or(Value::Nil)`).
            //
            // This handler only ever sees a BORROWED slice, so it cannot write the
            // trimmed receiver back; that is each owning caller's job, and neither
            // caller reads the trimmed array off this return value:
            //   * identifier receiver — interpreter_helpers/patterns.rs mutates the
            //     binding in place via `apply_array_mutation_in_place`;
            //   * field/index/deep place — `evaluate_method_call_with_self_update`
            //     re-derives the trimmed array from the RECEIVER (it must, precisely
            //     because this result is the element, not the array).
            // A non-place receiver (`[10, 20, 30].pop()`) has nothing to write back to.
            arr.last().cloned().unwrap_or(Value::Nil)
        }
        // Bulk in-place span copy. Like `pop` above, this handler only ever sees a
        // BORROWED slice, so it cannot write the mutated receiver back: the owning
        // callers do that (identifier receiver — interpreter_helpers/patterns.rs
        // fast path; field/index/deep place — `evaluate_method_call_with_self_update`
        // re-derives the mutated array from the RECEIVER, exactly as it does for
        // `pop`). The expression result is the COUNT WRITTEN, not the array.
        // This arm still runs the copy on a clone so bounds errors surface loudly
        // even for a non-place receiver, and so the shared kernel is the single
        // source of truth for the semantics.
        "write_span" => {
            let src = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let dst_off = eval_arg(args, 1, Value::Int(-1), env, functions, classes, enums, impl_methods)?
                .as_int()
                .unwrap_or(-1);
            let src_off = eval_arg(args, 2, Value::Int(-1), env, functions, classes, enums, impl_methods)?
                .as_int()
                .unwrap_or(-1);
            let count = eval_arg(args, 3, Value::Int(0), env, functions, classes, enums, impl_methods)?
                .as_int()
                .unwrap_or(0);
            // Validation and count only (the same errors `array_write_span`
            // raises); the write itself is the owning caller's.
            if count <= 0 {
                Value::Int(0)
            } else {
                let src_len = match &src {
                    Value::Array(values) => values.len(),
                    _ => write_span_source(&src)?.len(),
                };
                write_span_range_check(arr.len(), src_len, dst_off, src_off, count)?;
                Value::Int(count)
            }
        }
        // Bulk in-place volatile fill: validation and count only, exactly like
        // `write_span` above -- the owning caller performs the write on the
        // place it resolved (identifier fast path / place-mutation leaf /
        // `evaluate_method_call_with_self_update` write-back).
        "fill_span" => {
            let (dst_off, count, _value) =
                eval_fill_span_args(args, env, functions, classes, enums, impl_methods)?;
            if count <= 0 {
                Value::Int(0)
            } else {
                fill_span_range_check(arr.len(), dst_off, count)?;
                Value::Int(count)
            }
        }
        "concat" | "extend" | "merge" => {
            let other = eval_arg(
                args,
                0,
                Value::array(vec![]),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            if let Some(other_arr) = generic_array_values(&other) {
                let mut new_arr = arr.to_vec();
                new_arr.extend(other_arr);
                Value::array(new_arr)
            } else {
                return Err(not_an_array_argument());
            }
        }
        "insert" => {
            let idx = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)? as usize;
            let item = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mut new_arr = arr.to_vec();
            if idx > new_arr.len() {
                return Err(index_out_of_bounds(idx as i64, new_arr.len()));
            }
            new_arr.insert(idx, item);
            Value::array(new_arr)
        }
        // Returns the REMOVED ELEMENT, not the mutated array. The mutation is
        // written back to the receiver binding by the `MUTATING_METHODS` path in
        // interpreter_helpers/patterns.rs, exactly as it is for `pop`; this arm
        // only decides the EXPRESSION VALUE. Returning the post-mutation array
        // here (the previous behaviour) contradicted the sibling `pop`, the
        // sibling `Dict.remove(key)`, and mutable_by_default_spec.spl's
        // `expect removed == 2`.
        // doc/08_tracking/bug/array_remove_returns_mutated_array_not_removed_element_2026-07-20.md
        "remove" => {
            let idx = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)? as usize;
            let mut new_arr = arr.to_vec();
            if idx >= new_arr.len() {
                return Err(index_out_of_bounds(idx as i64, new_arr.len()));
            }
            new_arr.remove(idx)
        }
        "rev" | "reverse" => {
            let mut new_arr = arr.to_vec();
            new_arr.reverse();
            Value::array(new_arr)
        }
        "slice" => {
            // A negative bound counts from the end, as `arr[a:b]` and `rt_slice` do.
            let len = arr.len() as i64;
            let start = eval_arg(args, 0, Value::Int(0), env, functions, classes, enums, impl_methods)?;
            let end = eval_arg(args, 1, Value::Int(len), env, functions, classes, enums, impl_methods)?;
            let start = normalize_index(start.as_int().unwrap_or(0), len);
            let end = normalize_index(end.as_int().unwrap_or(len), len).max(start);
            Value::array(arr[start as usize..end as usize].to_vec())
        }
        "map" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            return Ok(Some(eval_array_map(
                arr,
                func,
                functions,
                classes,
                enums,
                impl_methods,
            )?));
        }
        "filter" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            return Ok(Some(eval_array_filter(
                arr,
                func,
                functions,
                classes,
                enums,
                impl_methods,
            )?));
        }
        "merge" | "concat" => {
            let other = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            match other {
                Value::Array(other_arr) => {
                    let mut result = arr.to_vec();
                    result.extend_from_slice(&other_arr);
                    Value::array(result)
                }
                _ => {
                    return Err(CompileError::semantic("merge expects an array argument".to_string()));
                }
            }
        }
        "reduce" | "fold" => {
            let init = eval_arg(args, 0, Value::Int(0), env, functions, classes, enums, impl_methods)?;
            let func = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            return Ok(Some(eval_array_reduce(
                arr,
                init,
                func,
                functions,
                classes,
                enums,
                impl_methods,
            )?));
        }
        "find" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            return Ok(Some(eval_array_find(
                arr,
                func,
                functions,
                classes,
                enums,
                impl_methods,
            )?));
        }
        "any" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            return Ok(Some(eval_array_any(
                arr,
                func,
                functions,
                classes,
                enums,
                impl_methods,
            )?));
        }
        "all" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            return Ok(Some(eval_array_all(
                arr,
                func,
                functions,
                classes,
                enums,
                impl_methods,
            )?));
        }
        "join" => {
            let sep =
                eval_arg(args, 0, Value::text(""), env, functions, classes, enums, impl_methods)?.to_display_string();
            // Decision 39: join takes text elements only; non-text elements stop
            // with the same error as the self-hosted interpreter and native lanes.
            // Text-like items contribute raw bytes so mid-codepoint slice fragments
            // (Value::StrBytes) reassemble without lossy U+FFFD replacement.
            let mut joined: Vec<u8> = Vec::new();
            for (i, v) in arr.iter().enumerate() {
                if i > 0 {
                    joined.extend_from_slice(sep.as_bytes());
                }
                match v.text_bytes_view() {
                    Some(b) => joined.extend_from_slice(b),
                    None => return Err(CompileError::runtime("join needs text elements")),
                }
            }
            Value::text_from_bytes(joined)
        }
        "sum" => {
            // `[u8]`/`[u16]`/`[u32]`/`[u64]` elements are `Value::UInt`; they
            // used to be skipped, so `[0xffffffffu32, 3u32].sum()` was 0 here
            // while the JIT (`rt_array_sum`) returned the real sum. Same i64
            // two's-complement wrap as the C lane. A float element promotes the
            // result to float(int_sum) + float_sum, as `rt_array_sum` does
            // (floats were skipped too, so `[1.5, 2.25].sum()` was 0).
            // doc/08_tracking/bug/interp_unsigned_array_sum_returns_zero_2026-11-23.md
            sum_array_values(arr)
        }
        "index_of" | "last_index_of" => {
            let needle = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            array_lookup(method, arr.len(), |i| array_elem_eq(&arr[i], &needle))
        }
        "sort" => {
            let mut new_arr = arr.to_vec();
            new_arr.sort_by(|a, b| match (a, b) {
                (Value::Int(a), Value::Int(b)) => a.cmp(b),
                (Value::Float(a), Value::Float(b)) => a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal),
                (Value::Str(a), Value::Str(b)) => a.cmp(b),
                // `[u8]`/`[u64]` elements are `Value::UInt`: order them (and
                // mixed signed/unsigned pairs) numerically. They used to fall
                // to Equal, so `max` kept the last element, `sorted` the input.
                _ => super::numeric_ordering(a, b).unwrap_or(std::cmp::Ordering::Equal),
            });
            Value::array(new_arr)
        }
        "sort_by" => {
            // `xs.sort_by(\a, b: a - b)`: comparator returns an int (sign is the
            // ordering) or a bool (true = a before b). Stable merge sort so a
            // comparator error propagates instead of panicking.
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            // A call drops surplus arguments, so a key function with fewer than
            // two parameters would silently produce a wrong order.
            let param_count = match &func {
                Value::Lambda { params, .. } => Some(params.len()),
                Value::Function { def, .. } => Some(def.params.len()),
                _ => None,
            };
            if let Some(n) = param_count {
                if n < 2 {
                    return Err(CompileError::semantic(
                        "sort_by takes a comparison with two parameters, such as `\\x, y: x - y`; for a key function use sort_by_key of std.nogc_sync_mut.collection_helpers".to_string(),
                    ));
                }
            }
            let mut items = arr.to_vec();
            let mut width = 1;
            while width < items.len() {
                let mut merged = Vec::with_capacity(items.len());
                let mut start = 0;
                while start < items.len() {
                    let mid = (start + width).min(items.len());
                    let end = (start + 2 * width).min(items.len());
                    let (mut i, mut j) = (start, mid);
                    while i < mid && j < end {
                        // reduce over [right] with init left calls func(left, right).
                        let ord = eval_array_reduce(
                            &[items[j].clone()],
                            items[i].clone(),
                            func.clone(),
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        let right_first = match ord {
                            Value::Int(n) => n > 0,
                            Value::Bool(b) => !b,
                            other => {
                                return Err(CompileError::semantic(format!(
                                    "sort_by comparator must return an int or bool, got {}",
                                    other.type_name()
                                )))
                            }
                        };
                        // Ties keep the left element first (stable).
                        if right_first {
                            merged.push(items[j].clone());
                            j += 1;
                        } else {
                            merged.push(items[i].clone());
                            i += 1;
                        }
                    }
                    merged.extend_from_slice(&items[i..mid]);
                    merged.extend_from_slice(&items[j..end]);
                    start = end;
                }
                items = merged;
                width *= 2;
            }
            Value::array(items)
        }
        "sort_desc" => {
            let mut new_arr = arr.to_vec();
            new_arr.sort_by(|a, b| match (a, b) {
                (Value::Int(a), Value::Int(b)) => b.cmp(a),
                (Value::Float(a), Value::Float(b)) => b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal),
                (Value::Str(a), Value::Str(b)) => b.cmp(a),
                _ => super::numeric_ordering(b, a).unwrap_or(std::cmp::Ordering::Equal),
            });
            Value::array(new_arr)
        }
        "enumerate" => {
            let result: Vec<Value> = arr
                .iter()
                .enumerate()
                .map(|(i, v)| Value::Tuple(vec![Value::Int(i as i64), v.clone()]))
                .collect();
            Value::array(result)
        }
        "zip" => {
            let other = eval_arg(
                args,
                0,
                Value::array(vec![]),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            if let Some(other_arr) = generic_array_values(&other) {
                let result: Vec<Value> = arr
                    .iter()
                    .zip(other_arr.iter())
                    .map(|(a, b)| Value::Tuple(vec![a.clone(), b.clone()]))
                    .collect();
                Value::array(result)
            } else {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("zip expects an array argument");
                return Err(CompileError::semantic_with_context("zip expects array argument", ctx));
            }
        }
        "flat_map" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mapped = eval_array_map(arr, func, functions, classes, enums, impl_methods)?;
            if let Value::Array(mapped_arr) = mapped {
                let mut result = Vec::new();
                for item in mapped_arr.iter() {
                    if let Value::Array(inner) = item {
                        result.extend(inner.iter().cloned());
                    } else {
                        result.push(item.clone());
                    }
                }
                Value::array(result)
            } else {
                Value::array(vec![])
            }
        }
        "flatten" => {
            let mut result = Vec::new();
            for item in arr {
                if let Value::Array(inner) = item {
                    result.extend(inner.iter().cloned());
                } else {
                    result.push(item.clone());
                }
            }
            Value::array(result)
        }
        "take" => {
            let n = eval_arg_usize(args, 0, arr.len(), env, functions, classes, enums, impl_methods)?;
            Value::array(arr.iter().take(n).cloned().collect::<Vec<Value>>())
        }
        "skip" | "drop" => {
            let n = eval_arg_usize(args, 0, 0, env, functions, classes, enums, impl_methods)?;
            Value::array(arr.iter().skip(n).cloned().collect::<Vec<Value>>())
        }
        "take_while" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mut result = Vec::new();
            if let Value::Lambda {
                params,
                body,
                env: captured,
            } = func
            {
                let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                for item in arr {
                    let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                        &captured,
                        &params,
                        std::slice::from_ref(item),
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    let pred = crate::interpreter::interpreter_helpers::eval_lambda_body(
                        &body,
                        params.return_type(),
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    if !is_condition_present(&body, &pred) {
                        break;
                    }
                    result.push(item.clone());
                }
            }
            Value::array(result)
        }
        "skip_while" | "drop_while" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mut result = Vec::new();
            let mut dropping = true;
            if let Value::Lambda {
                params,
                body,
                env: captured,
            } = func
            {
                let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                for item in arr {
                    if dropping {
                        let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                            &captured,
                            &params,
                            std::slice::from_ref(item),
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        let pred = crate::interpreter::interpreter_helpers::eval_lambda_body(
                            &body,
                            params.return_type(),
                            &mut local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        if !is_condition_present(&body, &pred) {
                            dropping = false;
                            result.push(item.clone());
                        }
                    } else {
                        result.push(item.clone());
                    }
                }
            }
            Value::array(result)
        }
        "chunk" | "chunks" => {
            let size = eval_arg_usize(args, 0, 1, env, functions, classes, enums, impl_methods)?.max(1);
            let result: Vec<Value> = arr.chunks(size).map(|chunk| Value::array(chunk.to_vec())).collect();
            Value::array(result)
        }
        "uniq" | "unique" | "distinct" => {
            let mut seen = Vec::new();
            let mut result = Vec::new();
            for item in arr {
                if !seen.contains(item) {
                    seen.push(item.clone());
                    result.push(item.clone());
                }
            }
            Value::array(result)
        }
        "min" => {
            let min_val = arr.iter().min_by(|a, b| match (a, b) {
                (Value::Int(a), Value::Int(b)) => a.cmp(b),
                (Value::Float(a), Value::Float(b)) => a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal),
                (Value::Str(a), Value::Str(b)) => a.cmp(b),
                // `[u8]`/`[u64]` elements are `Value::UInt`: order them (and
                // mixed signed/unsigned pairs) numerically. They used to fall
                // to Equal, so `max` kept the last element, `sorted` the input.
                _ => super::numeric_ordering(a, b).unwrap_or(std::cmp::Ordering::Equal),
            });
            min_val.cloned().unwrap_or(Value::Nil)
        }
        "max" => {
            let max_val = arr.iter().max_by(|a, b| match (a, b) {
                (Value::Int(a), Value::Int(b)) => a.cmp(b),
                (Value::Float(a), Value::Float(b)) => a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal),
                (Value::Str(a), Value::Str(b)) => a.cmp(b),
                // `[u8]`/`[u64]` elements are `Value::UInt`: order them (and
                // mixed signed/unsigned pairs) numerically. They used to fall
                // to Equal, so `max` kept the last element, `sorted` the input.
                _ => super::numeric_ordering(a, b).unwrap_or(std::cmp::Ordering::Equal),
            });
            max_val.cloned().unwrap_or(Value::Nil)
        }
        "count" => {
            if args.len() != 1 {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("pass a predicate function, such as `xs.count(\\x: x == value)`");
                return Err(CompileError::semantic_with_context(
                    "type error: count takes a predicate function; pass a function",
                    ctx,
                ));
            }
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            match func {
                Value::Lambda {
                    params,
                    body,
                    env: captured,
                } => {
                    let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                    let mut count = 0i64;
                    for item in arr {
                        let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                            &captured,
                            &params,
                            std::slice::from_ref(item),
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        let pred = crate::interpreter::interpreter_helpers::eval_lambda_body(
                            &body,
                            params.return_type(),
                            &mut local_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        if is_condition_present(&body, &pred) {
                            count += 1;
                        }
                    }
                    Value::Int(count)
                }
                Value::Function {
                    ref def,
                    ref captured_env,
                    ..
                } => {
                    let mut count = 0i64;
                    for item in arr {
                        let mut call_env = Env::clone(captured_env);
                        let pred = crate::interpreter::interpreter_call::exec_function_with_values(
                            def,
                            std::slice::from_ref(item),
                            &mut call_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        if pred.truthy() {
                            count += 1;
                        }
                    }
                    Value::Int(count)
                }
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("pass a predicate function, such as `xs.count(\\x: x == value)`");
                    return Err(CompileError::semantic_with_context(
                        "type error: count takes a predicate function, not a value; pass a function",
                        ctx,
                    ));
                }
            }
        }
        "partition" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mut pass = Vec::new();
            let mut fail = Vec::new();
            if let Value::Lambda {
                params,
                body,
                env: captured,
            } = func
            {
                let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                for item in arr {
                    let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                        &captured,
                        &params,
                        std::slice::from_ref(item),
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    let pred = crate::interpreter::interpreter_helpers::eval_lambda_body(
                        &body,
                        params.return_type(),
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    if is_condition_present(&body, &pred) {
                        pass.push(item.clone());
                    } else {
                        fail.push(item.clone());
                    }
                }
            }
            Value::Tuple(vec![Value::array(pass), Value::array(fail)])
        }
        "group_by" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mut groups: indexmap::IndexMap<String, (Value, Vec<Value>)> = indexmap::IndexMap::new();
            if let Value::Lambda {
                params,
                body,
                env: captured,
            } = func
            {
                let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                for item in arr {
                    let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                        &captured,
                        &params,
                        std::slice::from_ref(item),
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    let key = crate::interpreter::interpreter_helpers::eval_lambda_body(
                        &body,
                        params.return_type(),
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    groups
                        .entry(key.to_key_string())
                        .or_insert_with(|| (key, Vec::new()))
                        .1
                        .push(item.clone());
                }
            }
            let result: crate::value::DictMap = groups
                .into_iter()
                .map(|(k, (key, v))| (k, Value::wrap_dict_entry(&key, Value::array(v))))
                .collect();
            Value::Dict(Arc::new(result))
        }
        "compact" => {
            // Remove nil/None values from array, unwrap Some values
            let result: Vec<Value> = arr
                .iter()
                .filter_map(|v| {
                    match v {
                        Value::Nil => None,
                        Value::Enum {
                            ref enum_name,
                            ref variant,
                            ref payload,
                        } if enum_name == "Option" => {
                            if variant == "Some" {
                                payload.as_ref().map(|p| p.as_ref().clone())
                            } else {
                                None // Option::None
                            }
                        }
                        other => Some(other.clone()),
                    }
                })
                .collect();
            Value::array(result)
        }
        "rotate" => {
            // Rotate array elements by n positions (left if positive, right if negative)
            if arr.is_empty() {
                return Ok(Some(Value::array(vec![])));
            }
            let n = eval_arg(args, 0, Value::Int(1), env, functions, classes, enums, impl_methods)?
                .as_int()
                .unwrap_or(1);
            let len = arr.len() as i64;
            let n = ((n % len) + len) % len; // Normalize to positive range
            let pivot = n as usize;
            let mut result = arr[pivot..].to_vec();
            result.extend_from_slice(&arr[..pivot]);
            Value::array(result)
        }
        "shuffle" => {
            // Randomize array order
            use rand::seq::SliceRandom;
            use rand::thread_rng;
            let mut result = arr.to_vec();
            let mut rng = thread_rng();
            result.shuffle(&mut rng);
            Value::array(result)
        }
        "sample" => {
            // Return random element(s) from array
            use rand::seq::SliceRandom;
            use rand::thread_rng;
            if arr.is_empty() {
                return Ok(Some(Value::Nil));
            }
            let n = args
                .first()
                .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                .transpose()?
                .and_then(|v| v.as_int().ok());

            let mut rng = thread_rng();
            match n {
                Some(count) if count > 0 => {
                    // Return array of n random elements
                    let sample: Vec<Value> = arr.choose_multiple(&mut rng, count as usize).cloned().collect();
                    Value::array(sample)
                }
                _ => {
                    // Return single random element
                    arr.choose(&mut rng).cloned().unwrap_or(Value::Nil)
                }
            }
        }
        "transpose" => {
            // Transpose 2D array (array of arrays)
            if arr.is_empty() {
                return Ok(Some(Value::array(vec![])));
            }

            // Check if all elements are arrays
            let inner_arrays: Vec<&[Value]> = arr
                .iter()
                .map(|v| match v {
                    Value::Array(a) => Some(a.as_slice()),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("transpose requires a 2D array (array of arrays)");
                    CompileError::semantic_with_context("transpose requires array of arrays", ctx)
                })?;

            if inner_arrays.is_empty() {
                return Ok(Some(Value::array(vec![])));
            }

            // Find max length
            let max_len = inner_arrays.iter().map(|a| a.len()).max().unwrap_or(0);

            // Transpose
            let mut result = vec![vec![]; max_len];
            for inner in inner_arrays {
                for (i, val) in inner.iter().enumerate() {
                    result[i].push(val.clone());
                }
            }

            Value::array(result.into_iter().map(Value::array).collect::<Vec<Value>>())
        }
        "fetch" => {
            // Get element at index with default value if out of bounds
            let idx = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)? as usize;
            let default = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            arr.get(idx).cloned().unwrap_or(default)
        }
        "clear" => {
            // Return empty array (functional style - original is not modified)
            Value::array(vec![])
        }
        "reserve" => {
            // `[T].reserve(additional)` is a capacity hint (std `Reserve`
            // trait: `fn reserve(additional: usize)`): it never changes
            // contents. The interpreter's `Vec<Value>` model has implicit
            // capacity, so the only observable work is evaluating the
            // argument; the receiver is untouched (deliberately NOT in the
            // self-update MUTATING_METHODS list -- write-back would clobber
            // the receiver with this unit value).
            let _additional = eval_arg(args, 0, Value::Int(0), env, functions, classes, enums, impl_methods)?;
            Value::Nil
        }
        "sorted" => {
            // Alias for sort - returns a new sorted array
            let mut new_arr = arr.to_vec();
            new_arr.sort_by(|a, b| match (a, b) {
                (Value::Int(a), Value::Int(b)) => a.cmp(b),
                (Value::Float(a), Value::Float(b)) => a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal),
                (Value::Str(a), Value::Str(b)) => a.cmp(b),
                // `[u8]`/`[u64]` elements are `Value::UInt`: order them (and
                // mixed signed/unsigned pairs) numerically. They used to fall
                // to Equal, so `max` kept the last element, `sorted` the input.
                _ => super::numeric_ordering(a, b).unwrap_or(std::cmp::Ordering::Equal),
            });
            Value::array(new_arr)
        }
        "reversed" => {
            // Alias for reverse - returns a new reversed array
            let mut new_arr = arr.to_vec();
            new_arr.reverse();
            Value::array(new_arr)
        }
        "copy" | "clone" => {
            // Return a shallow copy of the array
            Value::array(arr.to_vec())
        }
        "all_truthy" => {
            // Check if all elements are truthy (without a predicate function)
            Value::Bool(arr.iter().all(|v| v.truthy()))
        }
        "any_truthy" => {
            // Check if any element is truthy (without a predicate function)
            Value::Bool(arr.iter().any(|v| v.truthy()))
        }
        "count_of" => {
            // Count occurrences of a specific value
            let needle = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let count = arr.iter().filter(|v| *v == &needle).count();
            Value::Int(count as i64)
        }
        "fill" => {
            // Fill array with a value (returns new array of same length)
            let value = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Value::array(vec![value; arr.len()])
        }
        "ptr" | "data_ptr" => {
            // Return raw pointer to array's data as i64 (for SFFI/codegen)
            let ptr = arr.as_ptr() as i64;
            Value::Int(ptr)
        }
        _ => return Ok(None),
    };
    Ok(Some(result))
}

/// Handle Tuple methods
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_tuple_methods(
    tup: &[Value],
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    let result = match method {
        "len" | "length" => Value::Int(tup.len() as i64),
        "is_empty" => Value::Bool(tup.is_empty()),
        "get" => {
            let idx = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods)?;
            usize::try_from(idx)
                .ok()
                .and_then(|i| tup.get(i))
                .cloned()
                .unwrap_or(Value::Nil)
        }
        "first" => tup.first().cloned().unwrap_or(Value::Nil),
        "last" => tup.last().cloned().unwrap_or(Value::Nil),
        "to_array" => Value::array(tup.to_vec()),
        "has" | "contains" => {
            let needle = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Value::Bool(tup.contains(&needle))
        }
        "index_of" => {
            let needle = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            for (i, item) in tup.iter().enumerate() {
                if item == &needle {
                    return Ok(Some(Value::Int(i as i64)));
                }
            }
            Value::Int(-1)
        }
        "rev" | "reverse" => {
            let mut new_tup = tup.to_vec();
            new_tup.reverse();
            Value::Tuple(new_tup)
        }
        "map" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            if let Value::Lambda {
                params,
                body,
                env: captured,
            } = func
            {
                let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                let mut result = Vec::new();
                for item in tup {
                    let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                        &captured,
                        &params,
                        std::slice::from_ref(item),
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    let mapped = crate::interpreter::interpreter_helpers::eval_lambda_body(
                        &body,
                        params.return_type(),
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    result.push(mapped);
                }
                Value::Tuple(result)
            } else {
                Value::Tuple(tup.to_vec())
            }
        }
        "zip" => {
            let other = eval_arg(
                args,
                0,
                Value::Tuple(vec![]),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            match other {
                Value::Tuple(other_tup) | Value::LabeledTuple { values: other_tup, .. } => {
                    let result: Vec<Value> = tup
                        .iter()
                        .zip(other_tup.iter())
                        .map(|(a, b)| Value::Tuple(vec![a.clone(), b.clone()]))
                        .collect();
                    Value::Tuple(result)
                }
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("zip expects a tuple argument");
                    return Err(CompileError::semantic_with_context("zip expects tuple argument", ctx));
                }
            }
        }
        "enumerate" => {
            let result: Vec<Value> = tup
                .iter()
                .enumerate()
                .map(|(i, v)| Value::Tuple(vec![Value::Int(i as i64), v.clone()]))
                .collect();
            Value::Tuple(result)
        }
        _ => return Ok(None),
    };
    Ok(Some(result))
}

/// Handle FrozenArray methods (read-only operations only)
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_frozen_array_methods(
    arr: &std::sync::Arc<crate::value::ArrayData>,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // Reject mutation methods on frozen arrays
    match method {
        "push" | "append" | "pop" | "insert" | "remove" | "clear" | "reverse" | "sort" => {
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_OPERATION)
                .with_help("Cannot mutate a frozen array. Use freeze() to create immutable copies.");
            return Err(CompileError::semantic_with_context(
                format!("Cannot call {}() on frozen array", method),
                ctx,
            ));
        }
        _ => {}
    }

    // Allow all read-only operations by delegating to regular array handler
    handle_array_methods(arr.as_ref(), method, args, env, functions, classes, enums, impl_methods)
}

fn repack_byte_result(value: Value, frozen: bool) -> Value {
    let Value::Array(values) = value else {
        return value;
    };
    let bytes: Option<Vec<u8>> = values
        .iter()
        .map(|value| match value {
            Value::UInt { value, .. } => u8::try_from(*value).ok(),
            Value::Int(value) => u8::try_from(*value).ok(),
            _ => None,
        })
        .collect();
    match bytes {
        Some(bytes) if frozen => Value::frozen_byte_array(bytes),
        Some(bytes) => Value::byte_array(bytes),
        None => Value::Array(values),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn handle_byte_array_methods(
    bytes: &[u8],
    frozen: bool,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if frozen
        && matches!(
            method,
            "push" | "append" | "pop" | "insert" | "remove" | "clear" | "reverse" | "sort" | "extend" | "merge"
        )
    {
        let ctx = ErrorContext::new()
            .with_code(codes::INVALID_OPERATION)
            .with_help("Cannot mutate a frozen byte array");
        return Err(CompileError::semantic_with_context(
            format!("Cannot call {}() on frozen byte array", method),
            ctx,
        ));
    }
    // Packed fast paths: read-only metadata ops must NOT widen the blob into
    // a Vec<Value> — one Value per byte. Font loading measures a ~1.7MB TTF
    // via per-glyph `.len()` checks; widening made each call O(n) and the
    // interpreted font path spun at 100% CPU (2.4B Value allocs in 25s —
    // see doc/08_tracking/bug/interpreter_byte_array_len_widening_spin_2026-08-13.md).
    if args.is_empty() {
        match method {
            "len" | "length" => return Ok(Some(Value::Int(bytes.len() as i64))),
            "is_empty" => return Ok(Some(Value::Bool(bytes.is_empty()))),
            // The packed payload, as `rt_array_data_ptr` returns it. Widening
            // first (below) answered with the `Vec<Value>` cell pointer, so FFI
            // consumers read tagged value cells instead of the bytes
            // (seed_interp_mut_out_param_writeback_and_u8_data_ptr_2026-08-31, gap 2).
            // `bytes` borrows the value's shared `Arc<Vec<u8>>`, so the pointer
            // stays valid while the caller retains the array.
            "ptr" | "data_ptr" => return Ok(Some(Value::Int(bytes.as_ptr() as i64))),
            _ => {}
        }
    }
    if matches!(method, "index_of" | "last_index_of") {
        let needle = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
        return Ok(Some(array_lookup(method, bytes.len(), |i| {
            let item = Value::UInt {
                value: u64::from(bytes[i]),
                width: 8,
            };
            item == needle
        })));
    }
    if matches!(method, "extend" | "merge") {
        let other = eval_arg(args, 0, Value::array(vec![]), env, functions, classes, enums, impl_methods)?;
        let mut joined = bytes.to_vec();
        let widened = byte_array_extend(&mut joined, &other)?;
        return Ok(Some(widened.map_or_else(|| Value::byte_array(joined), Value::array)));
    }
    // `write_span` validates and yields the COUNT; the receiver write-back is
    // the caller's (`evaluate_method_call_with_self_update` tail / the place and
    // identifier kernels). Answer it here without widening the whole buffer --
    // the generic arm below would copy every byte into a `Vec<Value>` per call.
    if method == "write_span" && !frozen {
        let src = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
        let dst_off = eval_arg(args, 1, Value::Int(-1), env, functions, classes, enums, impl_methods)?
            .as_int()
            .unwrap_or(-1);
        let src_off = eval_arg(args, 2, Value::Int(-1), env, functions, classes, enums, impl_methods)?
            .as_int()
            .unwrap_or(-1);
        let count = eval_arg(args, 3, Value::Int(0), env, functions, classes, enums, impl_methods)?
            .as_int()
            .unwrap_or(0);
        if count <= 0 {
            return Ok(Some(Value::Int(0)));
        }
        let source = write_span_source(&src)?;
        write_span_range_check(bytes.len(), source.len(), dst_off, src_off, count)?;
        return Ok(Some(Value::Int(count)));
    }
    if std::env::var("SIMPLE_TRACE_BIG_BYTEARRAY").is_ok() && bytes.len() > 1_000_000 {
        eprintln!("[bigba] method={method} len={}", bytes.len());
    }
    #[cfg(test)]
    BYTE_ARRAY_WIDEN_COUNT.with(|count| count.set(count.get() + 1));
    let values = Value::byte_array_values(bytes);
    handle_array_methods(&values, method, args, env, functions, classes, enums, impl_methods)
        .map(|result| result.map(|value| repack_byte_result(value, frozen)))
}

#[cfg(test)]
mod byte_array_metadata_fast_path_tests {
    use super::super::evaluate_method_call;
    use super::*;

    fn call_value(value: Value, method: &str, args: &[Argument]) -> Result<Value, CompileError> {
        let mut env = Env::new();
        env.insert("subject".to_string(), value);
        evaluate_method_call(
            &Box::new(Expr::Identifier("subject".to_string())),
            method,
            args,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &Enums::new(),
            &ImplMethods::new(),
        )
    }

    fn assert_metadata_without_widening(value: Value, expected_len: i64, expected_empty: bool) {
        for (method, expected) in [
            ("len", Value::Int(expected_len)),
            ("length", Value::Int(expected_len)),
            ("is_empty", Value::Bool(expected_empty)),
        ] {
            let (result, widen_count) = measure_byte_array_widens(|| call_value(value.clone(), method, &[]));
            assert_eq!(result.expect("metadata method"), expected);
            assert_eq!(widen_count, 0, "{method} widened packed byte storage");
        }
    }

    #[test]
    fn bytes_evidence_byte_backed_and_array_metadata_preserve_direct_semantics() {
        for bytes in [Vec::new(), vec![3, 7, 11]] {
            let expected_len = bytes.len() as i64;
            let expected_empty = bytes.is_empty();
            assert_metadata_without_widening(Value::byte_array(bytes.clone()), expected_len, expected_empty);
            assert_metadata_without_widening(Value::frozen_byte_array(bytes.clone()), expected_len, expected_empty);
            assert_metadata_without_widening(
                Value::StrBytes(std::sync::Arc::new(bytes)),
                expected_len,
                expected_empty,
            );
        }

        for values in [Vec::new(), vec![Value::Int(1), Value::Int(2)]] {
            let expected_len = values.len() as i64;
            let expected_empty = values.is_empty();
            assert_metadata_without_widening(Value::array(values.clone()), expected_len, expected_empty);
            assert_metadata_without_widening(Value::frozen_array(values), expected_len, expected_empty);
        }
    }

    /// seed_interp_mut_out_param_writeback_and_u8_data_ptr_2026-08-31 gap 2:
    /// `[u8].data_ptr()` must address the packed bytes, not widened value cells.
    #[test]
    fn byte_array_data_ptr_addresses_the_packed_payload() {
        for value in [
            Value::byte_array(vec![1, 2, 3, 4]),
            Value::frozen_byte_array(vec![1, 2, 3, 4]),
        ] {
            for method in ["data_ptr", "ptr"] {
                let ptr = call_value(value.clone(), method, &[])
                    .expect("data_ptr")
                    .as_int()
                    .expect("int pointer");
                let (Value::ByteArray(bytes) | Value::FrozenByteArray(bytes)) = &value else { unreachable!() };
                assert_eq!(ptr, bytes.as_ptr() as i64, "{method} must return the packed byte pointer");
                // SAFETY: `ptr` addresses `bytes`, which `value` keeps alive here.
                let word = unsafe { std::ptr::read_unaligned(ptr as *const u32) };
                assert_eq!(word, 0x0403_0201);
            }
        }
    }

    #[test]
    fn bytes_evidence_byte_array_fallback_and_mutation_contracts_are_unchanged() {
        let bogus_arg = [Argument::new(None, Expr::Integer(99))];
        let (fallback, widen_count) =
            measure_byte_array_widens(|| call_value(Value::byte_array(vec![1, 2]), "len", &bogus_arg));
        assert_eq!(fallback.expect("legacy len fallback"), Value::Int(2));
        assert_eq!(
            widen_count, 1,
            "argument-bearing len incorrectly took the direct fast path"
        );

        let push = [Argument::new(None, Expr::Integer(9))];
        assert!(call_value(Value::frozen_byte_array(vec![1]), "push", &push).is_err());
        assert_eq!(
            call_value(Value::byte_array(vec![1]), "push", &push).expect("mutable push"),
            Value::byte_array(vec![1, 9])
        );
    }
}

/// Handle FixedSizeArray methods (no size-changing operations)
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_fixed_size_array_methods(
    size: usize,
    data: &[Value],
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // Reject size-changing methods on fixed-size arrays
    match method {
        "push" | "append" | "pop" | "insert" | "remove" | "clear" | "extend" | "concat" => {
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_OPERATION)
                .with_help(format!(
                    "Fixed-size arrays have a fixed length of {}. Cannot change size with {}().",
                    size, method
                ));
            return Err(CompileError::semantic_with_context(
                format!("Cannot call {}() on fixed-size array [T; {}]", method, size),
                ctx,
            ));
        }
        _ => {}
    }

    // Allow all read-only and non-size-changing operations
    handle_array_methods(data, method, args, env, functions, classes, enums, impl_methods)
}

/// Handle FrozenDict methods (read-only operations only)
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_frozen_dict_methods(
    map: &std::sync::Arc<crate::value::DictMap>,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // Reject mutation methods on frozen dicts
    match method {
        "insert" | "set" | "remove" | "delete" | "clear" | "update" => {
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_OPERATION)
                .with_help("Cannot mutate a frozen dict. Use freeze() to create immutable copies.");
            return Err(CompileError::semantic_with_context(
                format!("Cannot call {}() on frozen dict", method),
                ctx,
            ));
        }
        _ => {}
    }

    // Allow all read-only operations by delegating to regular dict handler
    handle_dict_methods(map.as_ref(), method, args, env, functions, classes, enums, impl_methods)
}

/// Apply a dict mutating method to a `&mut HashMap<String, Value>` in place.
///
/// This is the single mutation kernel shared by BOTH the ownership-gated in-place
/// fast path (uniquely-owned dict -- `Arc::make_mut` in
/// `interpreter_helpers/patterns.rs`) and the clone-then-mutate slow path in
/// `handle_dict_methods` below, so the two paths are provably byte-for-byte
/// identical in semantics; only *where* the `HashMap` lives differs. Same
/// discipline as `apply_array_mutation_in_place` for arrays.
///
/// Unlike the array kernel this returns `()`, not `Option<Value>`: every dict
/// mutator's expression result is the DICT itself. `d.remove(k)` yields the
/// updated dict, deliberately UNLIKE `array.remove(i)`, which returns the removed
/// element (2026-07-20 contract fix). Pinned by
/// `test/05_perf/interp/dict_mutator_scaling_spec.spl`.
///
/// Arguments are pre-evaluated by the caller, exactly once: `key` is the raw key
/// `Value` (not just its string form -- `set`/`insert` needs it for
/// `wrap_dict_entry`, which preserves a non-text key's original type), and `value`
/// carries the payload for `set`/`insert` or the other dict for `merge`/`extend`.
/// A missing `merge`/`extend` argument is the caller's empty-dict default, which
/// is a no-op; a non-dict argument is the same `TYPE_MISMATCH` the functional arm
/// has always raised.
pub(crate) fn apply_dict_mutation_in_place(
    method: &str,
    map: &mut crate::value::DictMap,
    key: Option<Value>,
    value: Option<Value>,
) -> Result<(), CompileError> {
    match method {
        "set" | "insert" => {
            let key_val = key.unwrap_or(Value::Nil);
            let key_str = key_val.to_key_string();
            map.insert(key_str, Value::wrap_dict_entry(&key_val, value.unwrap_or(Value::Nil)));
        }
        "remove" | "delete" => {
            map.shift_remove(&key.unwrap_or(Value::Nil).to_key_string());
        }
        "merge" | "extend" => match value {
            Some(Value::Dict(other)) => {
                // Merging a module namespace copies its fns into a plain dict.
                crate::interpreter::interpreter_call::gate_module_namespace_handout(&other)?;
                map.extend(other.iter().map(|(k, v)| (k.clone(), v.clone())));
            }
            _ => {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("merge expects a dict argument");
                return Err(CompileError::semantic_with_context("merge expects dict argument", ctx));
            }
        },
        "clear" => map.clear(),
        _ => {}
    }
    Ok(())
}

/// Read-only dict methods over already-evaluated arguments, for a chained
/// receiver (`f().unwrap().contains_key(k)`) dispatched through
/// `call_method_on_value_with_args`. Same semantics as the matching arms of
/// [`handle_dict_methods`], including the private-fn gate on a module
/// namespace's `get`/`get_or`. `None` = not a read method served here.
/// Bug: seed_nested_call_dict_methods_missing_2026-11-28.
pub(crate) fn dict_read_method_on_values(
    map: &crate::value::DictMap,
    method: &str,
    args: &[Value],
) -> Result<Option<Value>, CompileError> {
    let arg = |i: usize| args.get(i).cloned().unwrap_or(Value::Nil);
    let gate_private_fn = |key: &str| -> Result<(), CompileError> {
        if let Some(Value::Function { def, .. }) = map.get(key) {
            if matches!(def.visibility, simple_parser::ast::Visibility::Private)
                && def.name == key
                && crate::interpreter::is_module_namespace_dict(map)
            {
                crate::interpreter::interpreter_call::gate_private_call(&def.name, def)?;
            }
        }
        Ok(())
    };
    let result = match method {
        "len" | "length" => Value::Int(map.len() as i64),
        "is_empty" => Value::Bool(map.is_empty()),
        "has" | "contains_key" | "contains" => Value::Bool(map.contains_key(&arg(0).to_key_string())),
        "get" | "get_or" => {
            let key_val = arg(0);
            let key = key_val.to_key_string();
            gate_private_fn(&key)?;
            let default = if method == "get_or" { arg(1) } else { Value::Nil };
            map.get(&key)
                .cloned()
                .map(|stored| Value::unwrap_dict_entry(&key_val, stored))
                .map(|stored| if method == "get" { some_result(stored) } else { stored })
                .unwrap_or(default)
        }
        "keys" => {
            note_keys_materialization();
            Value::array(
                crate::value::dict_entries_ordered(map)
                    .into_iter()
                    .map(|(k, v)| Value::dict_entry_key_for_iteration(v, k))
                    .collect::<Vec<_>>(),
            )
        }
        "values" => {
            // Hands a module namespace's values out: same gate as the direct form.
            crate::interpreter::interpreter_call::gate_module_namespace_handout(map)?;
            note_keys_materialization();
            Value::array(
                crate::value::dict_entries_ordered(map)
                    .into_iter()
                    .map(|(_, v)| Value::dict_entry_value_for_iteration(v))
                    .collect::<Vec<_>>(),
            )
        }
        _ => return Ok(None),
    };
    Ok(Some(result))
}

/// `dict.get(k)` is a `T?` that is returned bare, except for a `Result`:
/// `get(k)?.is_err()` must navigate to the `Result`, not return its `Err`.
fn some_result(value: Value) -> Value {
    match &value {
        Value::Enum { enum_name, .. } if enum_name == "Result" => Value::some(value),
        _ => value,
    }
}

/// Handle Dict methods
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_dict_methods(
    map: &crate::value::DictMap,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // Every method that reads no fn out of the dict, or reads one key that
    // its own arm judges, skips the namespace gate; any other method hands a
    // module namespace's values out (or copies it) and is judged first.
    if !matches!(
        method,
        "len" | "length" | "is_empty" | "has" | "contains_key" | "contains" | "keys" | "get" | "get_or"
    ) {
        crate::interpreter::interpreter_call::gate_module_namespace_handout(map)?;
    }
    let result = match method {
        "len" | "length" => Value::Int(map.len() as i64),
        "is_empty" => Value::Bool(map.is_empty()),
        "has" | "contains_key" | "contains" => {
            let key = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?.to_key_string();
            Value::Bool(map.contains_key(&key))
        }
        "get" => {
            let key_val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let key = key_val.to_key_string();
            let stored = map.get(&key).cloned();
            // `m.get("f")` on a module namespace names `f` like `m["f"]`.
            if let Some(Value::Function { def, .. }) = &stored {
                if matches!(def.visibility, simple_parser::ast::Visibility::Private)
                    && def.name == key
                    && crate::interpreter::is_module_namespace_dict(map)
                {
                    crate::interpreter::interpreter_call::gate_private_call(&def.name, def)?;
                }
            }
            stored
                .map(|stored| some_result(Value::unwrap_dict_entry(&key_val, stored)))
                .unwrap_or(Value::Nil)
        }
        // `keys`/`values`/`entries` all iterate in INSERTION order through
        // `dict_entries_ordered`, so `keys()[i]` and `values()[i]` describe
        // the SAME entry (doc/07_guide/language/dict_iteration_order.md).
        "keys" => {
            note_keys_materialization();
            let keys: Vec<Value> = crate::value::dict_entries_ordered(map)
                .into_iter()
                .map(|(k, v)| Value::dict_entry_key_for_iteration(v, k))
                .collect();
            Value::array(keys)
        }
        "values" => {
            note_keys_materialization();
            let vals: Vec<Value> = crate::value::dict_entries_ordered(map)
                .into_iter()
                .map(|(_, v)| Value::dict_entry_value_for_iteration(v))
                .collect();
            Value::array(vals)
        }
        // The three arms below are the CLONE-THEN-MUTATE lane: this entry point only
        // ever receives a `&HashMap`, so it cannot mutate the caller's Arc and must
        // copy. When the receiver is a bare identifier the statement path in
        // `interpreter_helpers/patterns.rs` owns the slot and runs the same kernel
        // through `Arc::make_mut` instead, which is what makes dict building and
        // draining O(N) rather than O(N^2).
        "set" | "insert" => {
            let key_val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let value = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mut new_map = map.clone();
            apply_dict_mutation_in_place(method, &mut new_map, Some(key_val), Some(value))?;
            Value::Dict(Arc::new(new_map))
        }
        "remove" | "delete" => {
            let key_val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mut new_map = map.clone();
            apply_dict_mutation_in_place(method, &mut new_map, Some(key_val), None)?;
            Value::Dict(Arc::new(new_map))
        }
        "merge" | "extend" => {
            let other = eval_arg(
                args,
                0,
                Value::Dict(Arc::new(crate::value::DictMap::new())),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let mut new_map = map.clone();
            apply_dict_mutation_in_place(method, &mut new_map, None, Some(other))?;
            Value::Dict(Arc::new(new_map))
        }
        // Already O(1) -- a fresh empty map costs nothing to build, so this arm
        // does NOT go through the kernel's clone-then-mutate shape (that would
        // make `clear` linear). The kernel's own `clear` arm is the in-place
        // equivalent used by the identifier fast path.
        "clear" => {
            // Return empty dict (functional style - original is not modified)
            Value::Dict(Arc::new(crate::value::DictMap::new()))
        }
        "clone" | "copy" => {
            // Return a shallow copy of the dict
            Value::Dict(Arc::new(map.clone()))
        }
        "get_or" => {
            let key_val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let key = key_val.to_key_string();
            let default = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            // Names `f` like `m.get("f")`.
            if let Some(Value::Function { def, .. }) = map.get(&key) {
                if matches!(def.visibility, simple_parser::ast::Visibility::Private)
                    && def.name == key
                    && crate::interpreter::is_module_namespace_dict(map)
                {
                    crate::interpreter::interpreter_call::gate_private_call(&def.name, def)?;
                }
            }
            map.get(&key)
                .cloned()
                .map(|stored| Value::unwrap_dict_entry(&key_val, stored))
                .unwrap_or(default)
        }
        "entries" | "items" => {
            let entries: Vec<Value> = crate::value::dict_entries_ordered(map)
                .into_iter()
                .map(|(k, v)| {
                    Value::Tuple(vec![
                        Value::dict_entry_key_for_iteration(v, k),
                        Value::dict_entry_value_for_iteration(v),
                    ])
                })
                .collect();
            Value::array(entries)
        }
        "map_values" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            return Ok(Some(eval_dict_map_values(
                map,
                func,
                functions,
                classes,
                enums,
                impl_methods,
            )?));
        }
        // `Map<K, V>` lowers to the builtin dict, so `map.for_each(\k, v: ...)`
        // has to land here; before this arm existed it failed with
        // "method `for_each` not found on type `dict`" while the array form
        // worked. `each` is accepted as the alias, matching the array arm in
        // codegen/llvm/functions.rs.
        "for_each" | "each" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            return Ok(Some(eval_dict_for_each(
                map,
                func,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?));
        }
        "filter" => {
            let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            return Ok(Some(eval_dict_filter(
                map,
                func,
                functions,
                classes,
                enums,
                impl_methods,
            )?));
        }
        "compact" => {
            // Remove nil/None entries, unwrap Some values
            let result: crate::value::DictMap = map
                .iter()
                .filter_map(|(k, stored)| match Value::dict_entry_value_ref(stored) {
                    Value::Nil => None,
                    Value::Enum {
                        ref enum_name,
                        ref variant,
                        ref payload,
                    } if enum_name == "Option" => {
                        if variant == "Some" {
                            payload
                                .as_ref()
                                .map(|p| (k.clone(), Value::rewrap_dict_entry(stored, p.as_ref().clone())))
                        } else {
                            None
                        }
                    }
                    _ => Some((k.clone(), stored.clone())),
                })
                .collect();
            Value::Dict(Arc::new(result))
        }
        "fetch" => {
            // Get value at key, or default if not present
            let key_val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let key = key_val.to_key_string();
            let default = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            map.get(&key)
                .cloned()
                .map(|stored| Value::unwrap_dict_entry(&key_val, stored))
                .unwrap_or(default)
        }
        "setdefault" => {
            // Get value if key exists, otherwise set and return default
            let key_val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let default = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let mut new_map = map.clone();
            let stored = new_map
                .entry(key_val.to_key_string())
                .or_insert_with(|| Value::wrap_dict_entry(&key_val, default.clone()));
            let value = Value::dict_entry_value_for_iteration(stored);
            // Return tuple of [value, new_dict]
            Value::Tuple(vec![value, Value::Dict(Arc::new(new_map))])
        }
        "dig" => {
            // Navigate nested structures safely
            // dig("key1", "key2", "key3") -> dict["key1"]["key2"]["key3"]
            let mut current: Value = Value::Dict(Arc::new(map.clone()));

            for arg in args {
                let key = evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?;
                current = match &current {
                    Value::Dict(m) => crate::interpreter::module_dict_get(m, &key.to_key_string())
                        .map(|stored| Value::unwrap_dict_entry(&key, stored))
                        .unwrap_or(Value::Nil),
                    Value::Array(a) => {
                        if let Ok(idx) = key.as_int() {
                            a.get(idx as usize).cloned().unwrap_or(Value::Nil)
                        } else {
                            Value::Nil
                        }
                    }
                    _ => Value::Nil,
                };

                // Stop if we hit nil
                if matches!(current, Value::Nil) {
                    break;
                }
            }

            current
        }
        _ => {
            // Check if the dict contains a callable value at this key (module-style calls)
            if let Some(value) = map.get(method) {
                match value {
                    Value::Function { def, captured_env, .. } => {
                        // Call the function with the provided arguments
                        // Use the caller's env for evaluating arguments, but merge with captured_env for the function body
                        let mut merged_env = Env::clone(captured_env);
                        merged_env.extend(env.clone());
                        let result = exec_function(
                            def,
                            args,
                            &mut merged_env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                            None,
                        )?;
                        return Ok(Some(result));
                    }
                    Value::Lambda {
                        params,
                        body,
                        env: captured,
                    } => {
                        let result = crate::interpreter::interpreter_call::exec_lambda(
                            params,
                            body,
                            args,
                            env,
                            &mut Env::clone(captured),
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?;
                        return Ok(Some(result));
                    }
                    Value::Constructor { class_name } => {
                        // Instantiate the class
                        let result = instantiate_class(class_name, args, env, functions, classes, enums, impl_methods)?;
                        return Ok(Some(result));
                    }
                    _ => return Ok(None),
                }
            }
            return Ok(None);
        }
    };
    Ok(Some(result))
}

// Lane C10 regression coverage: take_while/skip_while/count/partition lambda
// predicates must trust `.?`'s own presence decision instead of re-testing
// the unwrapped payload's truthiness. See
// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md
// ("Known follow-up") and N2's `is_condition_present` (interpreter_control.rs).
#[cfg(test)]
mod is_condition_present_tests {
    use super::*;

    fn exists_check_cond() -> Expr {
        Expr::ExistsCheck(Box::new(Expr::Identifier("x".to_string())))
    }

    #[test]
    fn trusts_exists_check_presence_for_falsy_payload() {
        let cond = exists_check_cond();
        assert!(is_condition_present(&cond, &Value::Int(0)));
        assert!(is_condition_present(&cond, &Value::Bool(false)));
    }

    #[test]
    fn trusts_exists_check_absence_for_nil() {
        let cond = exists_check_cond();
        assert!(!is_condition_present(&cond, &Value::Nil));
    }

    #[test]
    fn falls_back_to_generic_truthy_for_non_exists_check() {
        let cond = Expr::Integer(0);
        assert!(!is_condition_present(&cond, &Value::Int(0)));
        assert!(is_condition_present(&cond, &Value::Int(1)));
    }
}

/// Mechanism test for the KEYSINLOOP rule in
/// `scripts/check/check-cow-alias-hotpath.shs`.
///
/// The rule's claim is that a `.keys()` on a LOOP-INVARIANT receiver inside a
/// loop body re-materializes the whole key array on every iteration -- O(n) per
/// iteration, O(n^2) per loop -- while the hoisted form materializes it once
/// and pays nothing per iteration. Both halves are asserted here against the
/// real `exec_for`, so the ratchet rests on measured interpreter behaviour
/// rather than on a plausible-sounding story about it.
///
/// Counting materializations (not wall time) makes the assertion deterministic
/// and size-independent: it is exact on a loaded box, where a timing threshold
/// would be flaky, and it stays true no matter how fast the machine is.
#[cfg(test)]
mod keys_materialization_tests {
    use super::*;
    // interpreter::interpreter_method::collections::<this mod> -> 3 supers is
    // the `interpreter` module, where exec_for is in scope.
    use super::super::super::exec_for;
    use simple_parser::ast::{Block, ForStmt, Node, Pattern};
    use simple_parser::Span;

    const ENTRIES: usize = 64;
    const ITERATIONS: usize = 200;

    fn span() -> Span {
        Span::new(0, 0, 0, 0)
    }

    fn dict_of(n: usize) -> Value {
        let mut map = crate::value::DictMap::new();
        for i in 0..n {
            map.insert(format!("k{i}"), Value::Int(i as i64));
        }
        Value::Dict(Arc::new(map))
    }

    fn keys_call() -> Expr {
        Expr::MethodCall {
            receiver: Box::new(Expr::Identifier("d".to_string())),
            method: "keys".to_string(),
            args: vec![],
            generic_args: vec![],
        }
    }

    /// Runs `for x in <iterable>: <body>` and returns how many key arrays the
    /// dict materialized in total.
    fn run_loop(iterable: Expr, body: Vec<Node>) -> usize {
        let mut env = Env::new();
        env.insert("d".to_string(), dict_of(ENTRIES));
        env.insert(
            "ticks".to_string(),
            Value::array((0..ITERATIONS).map(|i| Value::Int(i as i64)).collect::<Vec<_>>()),
        );

        let for_stmt = ForStmt {
            span: span(),
            pattern: Pattern::Identifier("x".to_string()),
            iterable,
            body: Block {
                span: span(),
                statements: body,
            },
            simd_requested: false,
            is_suspend: false,
            invariants: vec![],
            label: None,
        };

        let (result, materializations) = measure_keys_materializations(|| {
            exec_for(
                &for_stmt,
                &mut env,
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            )
        });
        result.expect("exec_for");
        materializations
    }

    #[test]
    fn keys_in_loop_body_materializes_once_per_iteration() {
        // The shape the ratchet forbids: an invariant receiver, called inside
        // the body. One full key array per iteration.
        let n = run_loop(
            Expr::Identifier("ticks".to_string()),
            vec![Node::Expression(keys_call())],
        );
        assert_eq!(
            n, ITERATIONS,
            "a .keys() inside the body must materialize once per iteration -- \
             that is the O(n^2) the KEYSINLOOP rule exists to catch"
        );
    }

    #[test]
    fn hoisted_keys_materializes_once_regardless_of_iteration_count() {
        // The fix shape: evaluated once as the loop's own iterable. Per
        // ITERATION cost is zero, which is the property the rewrites in
        // trait_coherence / regalloc / vulkan_backend bought.
        let n = run_loop(keys_call(), vec![]);
        assert_eq!(
            n, 1,
            "a hoisted .keys() must materialize exactly once for the whole \
             loop, so the per-iteration materialization count is 0"
        );
    }

    #[test]
    fn hoisted_count_does_not_grow_with_the_dict() {
        // Size-independence: the hoisted form is 1 at any dict size, so the
        // assertion above is not an artifact of this particular ENTRIES value.
        for size in [1usize, 8, 512] {
            let mut env = Env::new();
            env.insert("d".to_string(), dict_of(size));
            let for_stmt = ForStmt {
                span: span(),
                pattern: Pattern::Identifier("x".to_string()),
                iterable: keys_call(),
                body: Block {
                    span: span(),
                    statements: vec![],
                },
                simd_requested: false,
                is_suspend: false,
                invariants: vec![],
                label: None,
            };
            let (result, n) = measure_keys_materializations(|| {
                exec_for(
                    &for_stmt,
                    &mut env,
                    &mut HashMap::new(),
                    &mut HashMap::new(),
                    &HashMap::new(),
                    &HashMap::new(),
                )
            });
            result.expect("exec_for");
            assert_eq!(
                n, 1,
                "hoisted .keys() must stay at 1 materialization for a {size}-entry dict"
            );
        }
    }

    #[test]
    fn array_get_accepts_unsigned_integer_indices() {
        let arr = vec![Value::text("a"), Value::text("b"), Value::text("c")];
        let mut env = Env::new();
        for width in [8u8, 16, 32, 64] {
            env.insert("idx".to_string(), Value::UInt { value: 2, width });
            let arg = Argument::new(None, Expr::Identifier("idx".to_string()));
            let res = handle_array_methods(
                &arr,
                "get",
                &[arg],
                &mut env,
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            )
            .expect("get succeeds")
            .expect("get returns value");
            assert_eq!(res, Value::text("c"));
        }
        env.insert("oob".to_string(), Value::UInt { value: 99, width: 8 });
        let oob_arg = Argument::new(None, Expr::Identifier("oob".to_string()));
        let oob_res = handle_array_methods(
            &arr,
            "at",
            &[oob_arg],
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("at succeeds")
        .expect("at returns Nil on OOB");
        assert_eq!(oob_res, Value::Nil);
    }
}
