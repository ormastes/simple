// Argument binding and validation for function calls

use std::sync::Arc;
use super::macros::*;
use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::evaluate_expr;
use crate::interpreter::await_value;
use crate::interpreter_unit::{is_unit_type, validate_unit_type};
use crate::value::*;
use simple_parser::ast::{Argument, ClassDef, EnumDef, Expr, FunctionDef, Parameter, SelfMode, Type, UnaryOp};
use std::collections::HashMap;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

const METHOD_SELF: &str = "self";

/// Interpreter twin of the HIR `reject_callable_for_enum_slot` check: a
/// function or type (constructor) value bound to a parameter declared as a
/// user enum (`Kind` or `Kind?`) can never be an enum value. Without this the
/// interpreter (and every non-strict JIT run that falls back to it) bound
/// `kind_name(Vec4f)` and a later `case Some(I8):` matched it silently.
/// Bug: doc/08_tracking/bug/match_on_callable_scrutinee_silently_takes_first_arm_2026-11-14.md
///
/// `EnumVariantConstructor` (an unapplied payload variant such as `Kind.Pay`)
/// is not refused here. `mod X:` dicts used to store unit variants in that
/// encoding; they now store `Value::Enum` (fixed 2026-11-14), so refusing it
/// is a possible later tightening, not done in that fix.
pub(crate) fn reject_callable_for_enum_param(value: &Value, ty: Option<&Type>, enums: &Enums) -> Option<String> {
    // Value shape first: it is a plain discriminant test, so the hot binding
    // path never pays the enum-table lookup for ordinary data arguments.
    let callable = matches!(
        value,
        Value::Constructor { .. }
            | Value::Function { .. }
            | Value::Lambda { .. }
            | Value::BlockClosure { .. }
            | Value::NativeFunction(_)
            | Value::EnumType { .. }
            | Value::TraitType { .. }
    );
    if !callable {
        return None;
    }
    let enum_name = match ty? {
        Type::Simple(name) => name,
        Type::Optional(inner) => match inner.as_ref() {
            Type::Simple(name) => name,
            _ => return None,
        },
        _ => return None,
    };
    let enum_known = enums.contains_key(enum_name)
        || crate::interpreter::GLOBAL_ENUMS.with(|cell| cell.borrow().contains_key(enum_name));
    if matches!(enum_name.as_str(), "Option" | "Result") || !enum_known {
        return None;
    }
    Some(format!(
        "is declared as enum `{enum_name}` but receives a {} value {}",
        value.type_name(),
        value.to_display_string()
    ))
}

/// BUG-ADMISSION (doc/08_tracking/bug/bool_typed_parameter_accepts_non_bool_and_jit_corrupts_it_2026-08-04):
/// does this argument expression statically prove a non-`bool` value at a
/// `bool`-typed parameter? Only literal shapes qualify: an integer/float/text
/// literal or a bare `nil`. Existence probes (`x.?`), Option payloads,
/// coalesces, and every non-literal expression stay on the deliberate runtime
/// PRESENCE contract (`present_value_as_bool_arg`): the runtime cannot tell
/// `f(5)` from `f(x.?)`, but a literal is unambiguous. This is intentionally
/// NOT a general argument-type check — typed non-bool identifiers need the
/// HM-parity checker and are tracked as remaining scope in the bug doc.
pub(crate) fn non_bool_literal_arg_kind(expr: &Expr) -> Option<&'static str> {
    match expr {
        Expr::Integer(_) | Expr::TypedInteger(..) => Some("integer"),
        Expr::Float(_) | Expr::TypedFloat(..) => Some("float"),
        Expr::String(_) | Expr::TypedString(..) | Expr::FString { .. } => Some("text"),
        Expr::Array(_) | Expr::ArrayRepeat { .. } => Some("array"),
        Expr::Tuple(_) => Some("tuple"),
        Expr::Dict(_) => Some("dict"),
        Expr::Nil => Some("nil"),
        // `~0`, `-1`: a sign or bit-not over a numeric literal is still a literal.
        Expr::Unary {
            op: UnaryOp::Neg | UnaryOp::BitNot,
            operand,
        } => match non_bool_literal_arg_kind(operand)? {
            kind @ ("integer" | "float") => Some(kind),
            _ => None,
        },
        _ => None,
    }
}

/// Check declared boolean and narrow-integer parameters before argument evaluation.
/// A rejected call must not run argument side effects.
fn reject_typed_literal_arg(expr: &Expr, param: &Parameter) -> Option<CompileError> {
    if let Some(message) = crate::impl_duplicate_check::integer_literal_range_mismatch(param.ty.as_ref()?, expr) {
        return Some(CompileError::semantic(message));
    }
    if !matches!(param.ty.as_ref(), Some(Type::Simple(n)) if n == "bool") {
        return None;
    }
    let kind = non_bool_literal_arg_kind(expr)?;
    let ctx = ErrorContext::new()
        .with_code(codes::TYPE_MISMATCH)
        .with_help(format!(
            "pass a `bool` value or an existence probe (`x.?`); a {kind} literal is not a bool"
        ));
    Some(CompileError::semantic_with_context(
        format!(
            "type mismatch: parameter '{}' is declared 'bool' but the argument is a {kind} literal",
            param.name
        ),
        ctx,
    ))
}

fn expr_may_have_literal_mismatch(expr: &Expr) -> bool {
    match expr {
        Expr::Integer(_)
        | Expr::TypedInteger(..)
        | Expr::Float(_)
        | Expr::TypedFloat(..)
        | Expr::String(_)
        | Expr::TypedString(..)
        | Expr::FString { .. }
        | Expr::Array(_)
        | Expr::ArrayRepeat { .. }
        | Expr::Tuple(_)
        | Expr::Dict(_)
        | Expr::Nil => true,
        Expr::Unary {
            op: UnaryOp::Neg | UnaryOp::BitNot,
            operand,
        } => matches!(non_bool_literal_arg_kind(operand.as_ref()), Some("integer" | "float")),
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => {
            expr_may_have_literal_mismatch(then_branch)
                || else_branch.as_deref().is_some_and(expr_may_have_literal_mismatch)
        }
        Expr::Match { arms, .. } => arms.iter().any(|arm| match arm.body.statements.last() {
            Some(simple_parser::ast::Node::Expression(value)) => expr_may_have_literal_mismatch(value),
            _ => false,
        }),
        Expr::Lambda { .. } | Expr::DoBlock(_) | Expr::UnsafeBlock(..) => true,
        Expr::Call { .. } | Expr::MethodCall { .. } => {
            crate::impl_duplicate_check::unwrap_some_literal_arg(expr).is_some()
        }
        _ => false,
    }
}

fn param_may_reject_literal(param: &Parameter) -> bool {
    let Some(ty) = param.ty.as_ref() else {
        return false;
    };
    matches!(ty, Type::Simple(n) if n == "bool") || crate::impl_duplicate_check::has_narrow_integer_payload(ty)
}

/// Static literal admission pre-scan:
/// mirror the binding cursor so a literal non-bool argument at a `bool`
/// parameter is rejected BEFORE any argument is evaluated. Spreads fan out per
/// element with a statically unknown count, so a call containing one keeps the
/// pure runtime contract; variadic callees are excluded by the caller.
pub(crate) fn reject_typed_literal_args(
    args: &[Argument],
    params_to_bind: &[&Parameter],
    named_params: &std::collections::HashSet<&str>,
) -> Result<(), CompileError> {
    if args.is_empty()
        || !args.iter().any(|a| expr_may_have_literal_mismatch(&a.value))
        || !params_to_bind.iter().any(|p| param_may_reject_literal(p))
        || args.iter().any(|a| matches!(a.value, Expr::Spread(_)))
    {
        return Ok(());
    }
    let mut admission_idx = 0usize;
    for arg in args {
        if let Some(name) = &arg.name {
            if let Some(param) = params_to_bind.iter().find(|p| &p.name == name) {
                if let Some(err) = reject_typed_literal_arg(&arg.value, param) {
                    return Err(err);
                }
            }
            continue;
        }
        while admission_idx < params_to_bind.len() && named_params.contains(params_to_bind[admission_idx].name.as_str())
        {
            admission_idx += 1;
        }
        let Some(param) = params_to_bind.get(admission_idx) else {
            break;
        };
        if let Some(err) = reject_typed_literal_arg(&arg.value, param) {
            return Err(err);
        }
        admission_idx += 1;
    }
    Ok(())
}

/// Convenience wrapper for pre-evaluated / static / UFCS / method call sites
/// that have a raw `Parameter` slice and AST `Argument` slice without prebuilt
/// lookup sets. When `skip_self` is `true` (mirroring `SelfMode::SkipSelf`),
/// any parameter named `self` is excluded from positional/named admission.
pub(crate) fn reject_typed_literal_args_with_self(
    params: &[Parameter],
    args: &[Argument],
    skip_self: bool,
) -> Result<(), CompileError> {
    if args.is_empty()
        || !args.iter().any(|a| expr_may_have_literal_mismatch(&a.value))
        || args.iter().any(|a| matches!(a.value, Expr::Spread(_)))
    {
        return Ok(());
    }
    let mut has_candidate_param = false;
    for param in params {
        if skip_self && param.name == METHOD_SELF {
            continue;
        }
        if param.variadic {
            return Ok(());
        }
        if param_may_reject_literal(param) {
            has_candidate_param = true;
        }
    }
    if !has_candidate_param {
        return Ok(());
    }
    let params_to_bind: Vec<&Parameter> = params
        .iter()
        .filter(|p| !(skip_self && p.name == METHOD_SELF))
        .collect();
    let named_params: std::collections::HashSet<&str> = args.iter().filter_map(|a| a.name.as_deref()).collect();
    reject_typed_literal_args(args, &params_to_bind, &named_params)
}

/// Convenience wrapper for pre-evaluated / static / UFCS call sites that have
/// a raw `Parameter` slice and AST `Argument` slice without prebuilt lookup sets.
pub(crate) fn reject_typed_literal_args_for_slice(params: &[Parameter], args: &[Argument]) -> Result<(), CompileError> {
    reject_typed_literal_args_with_self(params, args, false)
}

/// `f(a.pop())` (also `first`, `last`) into a parameter of the plain type `T`:
/// refused, also for a full array (decision 21, amendment 1). The text is the
/// one of the self-hosted MIR and of the JIT. Runs before the arguments are
/// evaluated: the receiver is a name, a field of one, an array literal, or a
/// call `g()` whose function declares an array result.
pub(crate) fn reject_accessor_args(
    callee: &str,
    params: &[Parameter],
    args: &[Argument],
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
) -> Result<(), CompileError> {
    if !args.iter().any(|arg| accessor_call(&arg.value).is_some()) || args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
        return Ok(());
    }
    let mut positional = params
        .iter()
        .filter(|p| p.name != METHOD_SELF && !args.iter().any(|a| a.name.as_deref() == Some(p.name.as_str())));
    for (index, arg) in args.iter().enumerate() {
        let param = match &arg.name {
            Some(name) => params.iter().find(|p| &p.name == name),
            None => positional.next(),
        };
        let Some(param) = param else { break };
        if param.variadic {
            break;
        }
        if let Some(ty) = &param.ty {
            reject_accessor_arg(callee, index, ty, &arg.value, env, functions, classes, enums)?;
        }
    }
    Ok(())
}

/// The payload slots of an enum variant follow the same rule.
pub(crate) fn reject_accessor_payload(
    enum_def: &EnumDef,
    variant_name: &str,
    args: &[Argument],
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
) -> Result<(), CompileError> {
    if !args.iter().any(|arg| accessor_call(&arg.value).is_some()) {
        return Ok(());
    }
    let fields = enum_def.variants.iter().find(|v| v.name == variant_name).and_then(|v| v.fields.as_ref());
    for (index, (arg, field)) in args.iter().zip(fields.into_iter().flatten()).enumerate() {
        let callee = format!("{}.{variant_name}", enum_def.name);
        reject_accessor_arg(&callee, index, &field.ty, &arg.value, env, functions, classes, enums)?;
    }
    Ok(())
}

/// The receiver and the name of a call `a.pop()`, `a.first()` or `a.last()`.
fn accessor_call(expr: &Expr) -> Option<(&Expr, &str)> {
    match expr {
        Expr::MethodCall { receiver, method, args, .. }
            if args.is_empty() && matches!(method.as_str(), "pop" | "first" | "last") =>
        {
            Some((receiver.as_ref(), method.as_str()))
        }
        _ => None,
    }
}

/// `es.pop()` (also `first`, `last`) as an operand of arithmetic or an ordering
/// comparison, a range bound or an index: on an empty array the program stops,
/// as at a plain binding (decision 21), instead of reading the absent value as 0.
/// Bug: seed_empty_accessor_reads_zero_and_index_pop_refused_2026-12-24.
pub(crate) fn stop_absent_accessor(
    expr: &Expr,
    value: &Value,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> Result<(), CompileError> {
    let absent = match value {
        Value::Nil => true,
        Value::Enum { enum_name, variant, .. } => enum_name == "Option" && variant == "None",
        _ => false,
    };
    match accessor_call(expr) {
        Some((receiver, method)) if absent && names_an_array(receiver, env, functions, classes) => {
            Err(CompileError::semantic(format!("{method} on empty array")))
        }
        _ => Ok(()),
    }
}

fn reject_accessor_arg(
    callee: &str,
    index: usize,
    declared: &Type,
    arg: &Expr,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
) -> Result<(), CompileError> {
    let Some((receiver, method)) = accessor_call(arg) else { return Ok(()) };
    fn peel_capability(ty: &Type) -> &Type {
        match ty {
            Type::Capability { inner, .. } => inner.as_ref(),
            other => other,
        }
    }
    let resolved = crate::interpreter::resolve_declared_type_alias(peel_capability(declared));
    let declared = peel_capability(&resolved);
    // A plain type: a number, bool, char, text, or a declared class or non-Option
    // enum (after resolving type aliases). An optional, `any`, and a type
    // parameter take the value as it is.
    let Type::Simple(name) = declared else { return Ok(()) };
    let plain = name != "Option"
        && (matches!(
            name.as_str(),
            "i8" | "i16"
                | "i32"
                | "i64"
                | "isize"
                | "int"
                | "u8"
                | "u16"
                | "u32"
                | "u64"
                | "usize"
                | "uint"
                | "f32"
                | "f64"
                | "float"
                | "bool"
                | "char"
                | "text"
                | "str"
                | "String"
        ) || classes.contains_key(name)
            || enums.contains_key(name)
            || crate::interpreter::GLOBAL_ENUMS.with(|cell| cell.borrow().contains_key(name)));
    if !plain || !names_an_array(receiver, env, functions, classes) {
        return Ok(());
    }
    Err(CompileError::semantic(format!(
        "call '{callee}': argument type mismatch at {index}: optional '{name}?' value from `.{method}()` into non-optional \
         parameter (declared '{name}'); unwrap it first (`if val`, or `.unwrap()` under a length guard)"
    )))
}

fn names_an_array(
    expr: &Expr,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> bool {
    fn read(expr: &Expr, env: &Env) -> Option<Value> {
        match expr {
            Expr::Identifier(name) => env.get(name).cloned().or_else(|| {
                crate::interpreter::MODULE_GLOBALS.with(|cell| cell.borrow().get(name.as_str()).cloned())
            }),
            Expr::FieldAccess { receiver, field } => match read(receiver, env)? {
                Value::Object { fields, .. } => fields.get(field).cloned(),
                Value::ClassInstance(instance) => instance.field(field),
                _ => None,
            },
            _ => None,
        }
    }
    // The declared result of `g()` or `obj.g()`; an undeclared one is not known
    // without the call.
    let declared_result = match expr {
        Expr::Call { callee, .. } => match callee.as_ref() {
            Expr::Identifier(name) => match env.get(name) {
                Some(Value::Function { def, .. }) => def.return_type.clone(),
                Some(_) => None,
                None => crate::interpreter::interpreter_call::caller_bound_function(name, functions)
                    .and_then(|def| def.return_type.clone()),
            },
            _ => None,
        },
        Expr::MethodCall { receiver, method, .. } => {
            let class = match read(receiver, env) {
                Some(Value::Object { class, .. }) => Some(class),
                Some(Value::ClassInstance(instance)) => Some(instance.class().to_string()),
                _ => None,
            };
            class
                .and_then(|class| classes.get(&class))
                .and_then(|def| def.methods.iter().find(|m| &m.name == method))
                .and_then(|m| m.return_type.clone())
        }
        _ => None,
    };
    matches!(expr, Expr::Array(_))
        || declared_result
            .is_some_and(|ty| matches!(crate::interpreter::resolve_declared_type_alias(&ty), Type::Array { .. }))
        || matches!(
            read(expr, env),
            Some(Value::Array(_) | Value::FrozenArray(_) | Value::ByteArray(_) | Value::FrozenByteArray(_))
        )
}

// Value-type (struct) arguments are passed by copy. Until 2026-08-21 every
// bind built a `HashSet` of ALL value-type class names by iterating and
// cloning every entry of `classes` (thousands in the self-hosted compiler) on
// EVERY call -- ~0.2 ms per intra-module call, the dominant cost of
// interpreting the driver (a 23 KB file took 128 s to parse). The copy is now
// a post-pass over the bound map with a by-name lookup per Object argument.
fn copy_value_type_in_place(value: &mut Value, classes: &HashMap<String, Arc<ClassDef>>) {
    crate::perf_counters::bump(&crate::perf_counters::VT_CALLS, 1);
    match value {
        Value::Object { class, fields } => {
            if classes.get(class.as_str()).is_some_and(|def| def.is_value_type) {
                crate::perf_counters::bump(&crate::perf_counters::VT_OBJECT_FIELD_CLONES, 1);
                *fields = Arc::new((**fields).clone());
            }
        }
        Value::Array(items) => {
            crate::perf_counters::bump(&crate::perf_counters::VT_ARRAY_ELEMS_SCANNED, items.len() as u64);
            // Recurse only when an element is itself a VALUE-type object: the
            // pre-2026-08-21 code never touched arrays, so cloning an array of
            // reference-class objects here would change aliasing semantics.
            // A packed array holds only Int / u32 scalars, never an object.
            if !items.is_packed() && items.iter().any(|item| {
                matches!(item, Value::Object { class, .. }
                    if classes.get(class.as_str()).is_some_and(|def| def.is_value_type))
            }) {
                crate::perf_counters::bump(&crate::perf_counters::VT_ARRAY_CLONES, 1);
                crate::perf_counters::bump(&crate::perf_counters::VT_ARRAY_ELEMS_CLONED, items.len() as u64);
                let mut copied: Vec<Value> = items.to_vec();
                for item in copied.iter_mut() {
                    copy_value_type_in_place(item, classes);
                }
                *items = Arc::new(ArrayData::from(copied));
            }
        }
        _ => {}
    }
}

/// Declared array parameter types whose elements can never be a value-type
/// object: `[text]`, `[i64]`, `[bool]`, ... A `[T]` of a scalar primitive is
/// the only shape the per-call element scan below can skip EXACTLY -- it
/// holds no `Value::Object` in any well-typed program, so the scan's answer
/// is "no value-type element" by construction. Everything else (a named
/// element type, `[Any]`, a nested array, no annotation) keeps the scan.
fn array_param_has_scalar_elements(param: &Parameter) -> bool {
    let Some(Type::Array { element, .. }) = param.ty.as_ref() else {
        return false;
    };
    let Type::Simple(name) = element.as_ref() else {
        return false;
    };
    matches!(
        name.as_str(),
        "text"
            | "str"
            | "String"
            | "bool"
            | "char"
            | "int"
            | "float"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "f32"
            | "f64"
    )
}

fn copy_value_type_params(
    bound: &mut HashMap<String, Value>,
    params: &[Parameter],
    classes: &HashMap<String, Arc<ClassDef>>,
) {
    for (name, value) in bound.iter_mut() {
        // SCALARARR (2026-08-22): the value-type element scan is O(len) per
        // array argument per call. The lexer passes its whole `source_chars:
        // [text]` (tens of thousands of entries) to `core_token_text_matches`
        // once per token, which made interpreted lexing quadratic in the
        // source (12,590 elements x 5,625 calls = 70M scans for three small
        // fixture files). A declared scalar element type answers the scan
        // without reading the array.
        if let Value::Array(items) = value {
            if params
                .iter()
                .any(|param| param.name == *name && array_param_has_scalar_elements(param))
            {
                continue;
            }
            crate::perf_counters::trace_array("vt_arg_scan", name, items.len());
        }
        copy_value_type_in_place(value, classes);
    }
}

/// Static empty map to avoid allocation on every `bind_args` call.
static EMPTY_INJECTED: std::sync::LazyLock<HashMap<String, Value>> = std::sync::LazyLock::new(HashMap::new);

/// Coerce a non-`bool` argument landing on a `bool` parameter to a PRESENCE bool.
///
/// `.?` returns `T?` by design — "Existence Check (`.?`) — Returns `T?` ... the
/// value itself if present, `nil` if absent" — so that `if val` can bind it
/// (doc/07_guide/quick_reference/syntax_quick_reference.md). Crucially it yields
/// the PAYLOAD, not an `Option` wrapper: `Expr::ExistsCheck` in
/// interpreter/expr.rs unwraps Some/Ok, decides presence (nil, and empty
/// array/dict/str, are absent), then returns the bare value or `Value::Nil`.
///
/// The same guide steers callers to `.?` over `is_*` predicates, so the corpus is
/// full of `verify(x.?)` against `fn verify(condition: bool)` — 2,174 sites in
/// 1,676 spec files. Because the payload is bare, such a call bound e.g.
/// `Value::Int(42)` straight into a `bool` parameter: no coercion, and no
/// diagnostic at parse, resolve, or call time. The specs then reported
/// `expected 42 to equal true`.
///
/// Presence is the only coercion consistent with `.?`'s contract, and it is
/// applied HERE rather than in `.?` itself because `.?` must keep returning the
/// payload for `if val` binding and `??`:
///   * `Value::Nil` (absent, including the emptied collections above) -> `false`
///   * a real `Value::Bool` -> passed through unchanged, so `verify(a == b)` and
///     `verify(flag)` keep exact value semantics
///   * any other present value -> `true`
/// Truthiness would be wrong here: `verify(d.get(k).?)` on a stored `0` asks
/// whether the key is present, and must not answer `false`.
///
/// This coerces rather than rejects. Rejecting a non-`bool` argument is the
/// stricter reading of the same defect, but it would turn thousands of existing
/// call sites into hard errors at once; that belongs in its own change.
///
/// Returns `None` when the rule does not apply, so callers fall through.
pub(crate) fn present_value_as_bool_arg(value: &Value, ty: Option<&Type>) -> Option<Value> {
    if !matches!(ty, Some(Type::Simple(n)) if n == "bool") {
        return None;
    }
    match value {
        // Already the declared type — never reinterpret a real bool.
        Value::Bool(_) => None,
        Value::Nil => Some(Value::Bool(false)),
        // An explicit Option wrapper can still reach a bool param on paths that
        // do not route through `.?`; presence is the same answer there.
        Value::Enum { enum_name, variant, .. } if enum_name == "Option" => Some(Value::Bool(variant == "Some")),
        _ => Some(Value::Bool(true)),
    }
}

/// Name the callee (and, when the debug call stack is live, the calling
/// `.spl` frames) in a binder error. The arity diagnostic alone carried NO
/// location — "function expects 7 argument(s), but 8 were provided" inside a
/// native-build of the self-hosted compiler took a whole lane to place. Every
/// binder call site holds the `FunctionDef`, so the name is free; the caller
/// chain is populated only under `SIMPLE_DEBUG_FIELD_ACCESS=1`.
/// Implicit `T -> T?` at the call boundary, SCALAR payloads only: a plain
/// non-nil scalar bound to a scalar `T?` parameter becomes `Some(value)`. The pure-Simple MIR lowering does the
/// same (`mir_lowering_stmts.spl` Optional arm -> `ensure_option_handle`) and
/// `-> T?` returns are already Some-wrapped (`function_exec.rs`). Without it,
/// `param?` on a scalar `T?` saw a raw scalar and failed with "? operator requires Result or
/// Option type" while `match param: case Some(x)` accepted it.
/// `nil` stays nil (the interpreter's None) and `any?` is left untouched,
/// matching the return-side rule. `?` itself stays strict on non-Options.
/// Bug: doc/08_tracking/bug/gzip_header_parse_optional_arg_question_op_2026-11-28.md
pub(crate) fn wrap_plain_into_optional_param(value: Value, ty: Option<&Type>) -> Value {
    let Some(Type::Optional(inner)) = ty else {
        return value;
    };
    // Scalar payloads only, exactly MIR's `scalar_payload` gate
    // (mir_lowering_stmts.spl Optional arm): a heap `T?` (array, text, record)
    // is natively the same raw nullable pointer as `T`, and library code uses
    // it directly (`for b in member` on a `[u8]?` field), so wrapping it here
    // would diverge from native. `any?` is not scalar and stays untouched.
    let scalar = matches!(
        inner.as_ref(),
        Type::Simple(name) if matches!(
            name.as_str(),
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "usize" | "isize" | "uint" | "int" | "f32" | "f64" | "float" | "bool" | "char"
        )
    );
    if !scalar {
        return value;
    }
    match &value {
        Value::Nil => value,
        Value::Enum { enum_name, .. } if enum_name == "Option" => value,
        _ => Value::Enum {
            enum_name: "Option".to_string(),
            variant: "Some".to_string(),
            payload: Some(Box::new(value)),
        },
    }
}

pub(crate) fn name_callee(err: CompileError, func: &FunctionDef) -> CompileError {
    match err {
        CompileError::SemanticWithContext(mut e) => {
            let stack = crate::interpreter::debug_call_stack_snapshot();
            let callers = if stack.is_empty() {
                " (set SIMPLE_DEBUG_FIELD_ACCESS=1 for the calling frames)".to_string()
            } else {
                let tail = &stack[stack.len().saturating_sub(4)..];
                format!(" (call stack: {})", tail.join(" -> "))
            };
            e.message = format!(
                "in call to `{}` (declared at line {}): {}{}",
                func.name, func.span.line, e.message, callers
            );
            CompileError::SemanticWithContext(e)
        }
        other => other,
    }
}

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn bind_args(
    func: &FunctionDef,
    captured_env: Option<&Env>,
    args: &[Argument],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_mode: SelfMode,
) -> Result<HashMap<String, Value>, CompileError> {
    bind_args_with_injected(
        func,
        captured_env,
        args,
        outer_env,
        functions,
        classes,
        enums,
        impl_methods,
        self_mode,
        &EMPTY_INJECTED,
    )
}

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn bind_args_with_injected(
    func: &FunctionDef,
    captured_env: Option<&Env>,
    args: &[Argument],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_mode: SelfMode,
    injected: &HashMap<String, Value>,
) -> Result<HashMap<String, Value>, CompileError> {
    bind_args_impl(
        func,
        captured_env,
        args,
        outer_env,
        functions,
        classes,
        enums,
        impl_methods,
        self_mode,
        injected,
        None,
    )
}

/// `bind_args`, also returning the caller place of each argument for the
/// post-call `mut` write-back. Each argument is evaluated exactly once, in
/// source order, and its place is resolved at that same moment (see
/// `evaluate_argument_with_place`).
#[allow(clippy::too_many_arguments)] // reason: mirrors bind_args
pub(crate) fn bind_args_with_places(
    func: &FunctionDef,
    captured_env: Option<&Env>,
    args: &[Argument],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_mode: SelfMode,
) -> Result<(HashMap<String, Value>, Vec<Option<crate::interpreter::place::Place>>), CompileError> {
    let mut places = Vec::with_capacity(args.len());
    let bound = bind_args_impl(
        func,
        captured_env,
        args,
        outer_env,
        functions,
        classes,
        enums,
        impl_methods,
        self_mode,
        &EMPTY_INJECTED,
        Some(&mut places),
    )?;
    Ok((bound, places))
}

#[allow(clippy::too_many_arguments)]
fn bind_args_impl(
    func: &FunctionDef,
    captured_env: Option<&Env>,
    args: &[Argument],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_mode: SelfMode,
    injected: &HashMap<String, Value>,
    mut places: Option<&mut Vec<Option<crate::interpreter::place::Place>>>,
) -> Result<HashMap<String, Value>, CompileError> {
    let params = &func.params;
    let params_to_bind: Vec<_> = params
        .iter()
        .filter(|p| !(self_mode.should_skip_self() && p.name == METHOD_SELF))
        .collect();

    // Check if there's a variadic parameter (should be last)
    let variadic_param_idx = params_to_bind.iter().position(|p| p.variadic);

    // Parameters claimed by a NAMED argument anywhere in this call. A positional
    // argument must fill the next parameter that is not in this set, otherwise
    // `f(x: 10, y)` rebinds `x` and leaves `y` unbound (struct-shorthand bug,
    // test/feature/usage/struct_shorthand_spec.spl).
    let named_params: std::collections::HashSet<&str> = args.iter().filter_map(|a| a.name.as_deref()).collect();

    let mut bound = HashMap::with_capacity(params_to_bind.len());
    let mut positional_idx = 0usize;
    let mut variadic_values = Vec::new();

    if variadic_param_idx.is_none() {
        reject_typed_literal_args(args, &params_to_bind, &named_params)?;
    }

    let coerce_param = |value: Value, ty: Option<&Type>| -> Value {
        let resolved_ty = ty.map(crate::interpreter::resolve_declared_type_alias);
        let ty = resolved_ty.as_ref();
        // Unsigned-int coercion for u8..u64 parameter types.
        let value = match ty {
            Some(Type::Simple(type_name)) if matches!(type_name.as_str(), "u8" | "u16" | "u32" | "u64") => {
                let width: u8 = match type_name.as_str() {
                    "u8" => 8,
                    "u16" => 16,
                    "u32" => 32,
                    "u64" => 64,
                    _ => unreachable!(),
                };
                match value {
                    Value::UInt { .. } => value,
                    Value::Int(i) => {
                        let masked: u64 = match width {
                            8 => (i as u8) as u64,
                            16 => (i as u16) as u64,
                            32 => (i as u32) as u64,
                            64 => i as u64,
                            _ => i as u64,
                        };
                        Value::UInt { value: masked, width }
                    }
                    other => other,
                }
            }
            // A bare literal bound to `[u8]` packs like every other typed binding.
            _ => crate::interpreter::coerce_to_declared_type(value, ty),
        };
        // A non-bool landing on a `bool` parameter is a PRESENCE test, not an
        // unwrap. Must run BEFORE the generic Some(x) -> x below, which would
        // otherwise deliver the raw payload. See present_value_as_bool_arg.
        if let Some(b) = present_value_as_bool_arg(&value, ty) {
            return b;
        }
        // Unwrap Some(x) -> x when binding into a CONCRETE non-Optional parameter.
        // Mirrors the return-value unwrap in function_exec: `-> T?` functions
        // Some-wrap their plain returns, so passing such a value to a `param: T`
        // site (e.g. `if v != nil: emit(v)` where v came from a `-> WidgetNode?`
        // call and `emit(node: WidgetNode)`) must not leave it Option-wrapped.
        if let (
            Some(t),
            Value::Enum {
                enum_name,
                variant,
                payload,
            },
        ) = (ty, &value)
        {
            if enum_name == "Option" && variant == "Some" && super::function_exec::return_type_unwraps_option_some(t) {
                if let Some(inner) = payload {
                    return (**inner).clone();
                }
            }
        }
        wrap_plain_into_optional_param(value, ty)
    };

    for arg in args {
        // Check if this is a spread expression (args...)
        if let Expr::Spread(inner) = &arg.value {
            // Evaluate the inner expression (should be variadic/array/tuple)
            let spread_val = evaluate_expr(inner, outer_env, functions, classes, enums, impl_methods)?;
            if let Some(places) = places.as_deref_mut() {
                places.push(None);
            }

            // Extract values from spread
            let spread_values: Vec<Value> = match spread_val {
                Value::Array(arr) => arr.to_vec(),
                Value::Tuple(tup) => tup,
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("the spread operator (...) can only be used with arrays or tuples");
                    return Err(CompileError::semantic_with_context(
                        "spread operator requires array or tuple value".to_string(),
                        ctx,
                    ));
                }
            };

            // Bind each spread value to the next positional parameter
            for spread_item in spread_values {
                if let Some(var_idx) = variadic_param_idx {
                    if positional_idx == var_idx {
                        // This value goes into variadic parameter
                        variadic_values.push(spread_item);
                    } else if positional_idx < var_idx {
                        // Regular parameter before variadic
                        let param = params_to_bind[positional_idx];
                        let val = coerce_param(wrap_trait_object!(spread_item, param.ty.as_ref()), param.ty.as_ref());
                        validate_unit!(&val, param.ty.as_ref(), format!("parameter '{}'", param.name), enums);
                        bound.insert(param.name.clone(), val);
                    } else {
                        let ctx = ErrorContext::new()
                            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                            .with_help("check the function signature and provide the correct number of arguments");
                        return Err(CompileError::semantic_with_context(
                            format!(
                                "function expects {} argument(s), but more were provided",
                                params_to_bind.len()
                            ),
                            ctx,
                        ));
                    }
                } else {
                    // No variadic - bind to regular parameters
                    while positional_idx < params_to_bind.len()
                        && named_params.contains(params_to_bind[positional_idx].name.as_str())
                    {
                        positional_idx += 1;
                    }
                    if positional_idx >= params_to_bind.len() {
                        let ctx = ErrorContext::new()
                            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                            .with_help("check the function signature and provide the correct number of arguments");
                        return Err(CompileError::semantic_with_context(
                            format!(
                                "function expects {} argument(s), but more were provided",
                                params_to_bind.len()
                            ),
                            ctx,
                        ));
                    }
                    let param = params_to_bind[positional_idx];
                    let val = coerce_param(wrap_trait_object!(spread_item, param.ty.as_ref()), param.ty.as_ref());
                    validate_unit!(&val, param.ty.as_ref(), format!("parameter '{}'", param.name), enums);
                    bound.insert(param.name.clone(), val);
                }
                positional_idx += 1;
            }
        } else {
            // Normal argument (not spread)
            // A literal array or `bool`-typed parameter inherits its expected
            // target type before evaluation (so `[a.?, false]` / `a.?` /
            // `if c: a.? else: false` see `bool` presence, while non-bool
            // params clear any outer `bool` target).
            let matched_param_ty = {
                let param = if let Some(name) = &arg.name {
                    params_to_bind.iter().copied().find(|p| &p.name == name)
                } else {
                    params_to_bind
                        .iter()
                        .skip(positional_idx)
                        .copied()
                        .find(|p| !named_params.contains(p.name.as_str()))
                };
                param.and_then(|p| p.ty.as_ref()).and_then(|ty| {
                    let resolved = crate::interpreter::resolve_declared_type_alias(ty);
                    if matches!(resolved, Type::Simple(ref n) if n == "bool") {
                        Some(resolved)
                    } else if matches!(arg.value, Expr::Array(_) | Expr::ArrayRepeat { .. })
                        && matches!(resolved, Type::Array { .. })
                    {
                        Some(resolved)
                    } else {
                        None
                    }
                })
            };
            let _arg_expected_target = crate::interpreter::push_expected_target_type(matched_param_ty);
            let val = match places.as_deref_mut() {
                Some(places) => {
                    let (val, place) = super::function_exec::evaluate_argument_with_place(
                        &arg.value,
                        outer_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    places.push(place);
                    val
                }
                None => evaluate_expr(&arg.value, outer_env, functions, classes, enums, impl_methods)?,
            };
            // Automatically await Promise arguments
            let val = await_value(val)?;

            if let Some(name) = &arg.name {
                // Named argument
                let param = params_to_bind.iter().find(|p| &p.name == name);
                if param.is_none() {
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_VARIABLE)
                        .with_help("check the function signature for valid parameter names");
                    return Err(CompileError::semantic_with_context(
                        format!("unknown argument '{}'", name),
                        ctx,
                    ));
                }
                // Validate call-site label on named argument
                if let Some(label) = &arg.label {
                    if let Some(p) = param {
                        if let Some(expected) = &p.call_site_label {
                            if label != expected {
                                let ctx = ErrorContext::new().with_code(codes::TYPE_MISMATCH).with_help(format!(
                                    "parameter '{}' expects label '{}', not '{}'",
                                    name, expected, label
                                ));
                                return Err(CompileError::semantic_with_context(
                                    format!("call-site label mismatch: expected '{}' but got '{}'", expected, label),
                                    ctx,
                                ));
                            }
                        } else {
                            let ctx = ErrorContext::new()
                                .with_code(codes::TYPE_MISMATCH)
                                .with_help(format!("parameter '{}' does not declare a call-site label", name));
                            return Err(CompileError::semantic_with_context(
                                format!("unexpected call-site label '{}' on argument '{}'", label, name),
                                ctx,
                            ));
                        }
                    }
                }
                let val = coerce_param(
                    wrap_trait_object!(val, param.and_then(|p| p.ty.as_ref())),
                    param.and_then(|p| p.ty.as_ref()),
                );
                validate_unit!(&val, param.and_then(|p| p.ty.as_ref()), format!("parameter '{}'", name), enums);
                bound.insert(name.clone(), val);
            } else {
                // Positional argument
                if let Some(var_idx) = variadic_param_idx {
                    if positional_idx >= var_idx {
                        // This and all remaining positional args go into variadic parameter
                        variadic_values.push(val);
                    } else {
                        // Regular positional parameter before variadic
                        let param = params_to_bind[positional_idx];
                        let val = coerce_param(wrap_trait_object!(val, param.ty.as_ref()), param.ty.as_ref());
                        validate_unit!(&val, param.ty.as_ref(), format!("parameter '{}'", param.name), enums);
                        bound.insert(param.name.clone(), val);
                    }
                } else {
                    // No variadic parameter - normal positional binding
                    while positional_idx < params_to_bind.len()
                        && named_params.contains(params_to_bind[positional_idx].name.as_str())
                    {
                        positional_idx += 1;
                    }
                    if positional_idx >= params_to_bind.len() {
                        let ctx = ErrorContext::new()
                            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                            .with_help("check the function signature and provide the correct number of arguments");
                        // Report the exact count when every argument is a plain
                        // expression (no spread), matching the pre-evaluated
                        // `bind_args_with_values` wording the diagnostics pin.
                        let provided = if args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
                            "more".to_string()
                        } else {
                            args.len().to_string()
                        };
                        return Err(CompileError::semantic_with_context(
                            format!(
                                "function expects {} argument(s), but {} were provided",
                                params_to_bind.len(),
                                provided
                            ),
                            ctx,
                        ));
                    }
                    let param = params_to_bind[positional_idx];
                    // Validate call-site label on positional argument
                    if let Some(label) = &arg.label {
                        if let Some(expected) = &param.call_site_label {
                            if label != expected {
                                let ctx = ErrorContext::new().with_code(codes::TYPE_MISMATCH).with_help(format!(
                                    "parameter '{}' expects label '{}', not '{}'",
                                    param.name, expected, label
                                ));
                                return Err(CompileError::semantic_with_context(
                                    format!("call-site label mismatch: expected '{}' but got '{}'", expected, label),
                                    ctx,
                                ));
                            }
                        } else {
                            let ctx = ErrorContext::new()
                                .with_code(codes::TYPE_MISMATCH)
                                .with_help(format!("parameter '{}' does not declare a call-site label", param.name));
                            return Err(CompileError::semantic_with_context(
                                format!(
                                    "unexpected call-site label '{}' on argument for parameter '{}'",
                                    label, param.name
                                ),
                                ctx,
                            ));
                        }
                    }
                    let val = coerce_param(wrap_trait_object!(val, param.ty.as_ref()), param.ty.as_ref());
                    validate_unit!(&val, param.ty.as_ref(), format!("parameter '{}'", param.name), enums);
                    bound.insert(param.name.clone(), val);
                }
                positional_idx += 1;
            }
        }
    }

    // Bind variadic parameter with collected values
    if let Some(var_idx) = variadic_param_idx {
        let param = params_to_bind[var_idx];
        bound.insert(param.name.clone(), Value::Tuple(variadic_values));
    }

    for param in &params_to_bind {
        if !bound.contains_key(&param.name) {
            if let Some(default_expr) = &param.default {
                crate::impl_duplicate_check::check_declared_integer_literal(param.ty.as_ref(), default_expr)
                    .map_err(CompileError::semantic)?;
                let v = super::function_exec::evaluate_default(
                    default_expr,
                    super::function_exec::function_module_owner(func).as_ref(),
                    captured_env,
                    outer_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                let v = coerce_param(wrap_trait_object!(v, param.ty.as_ref()), param.ty.as_ref());
                validate_unit!(
                    &v,
                    param.ty.as_ref(),
                    format!("parameter '{}' default value", param.name)
                );
                bound.insert(param.name.clone(), v);
            } else if let Some(injected_val) = injected.get(&param.name) {
                bound.insert(param.name.clone(), injected_val.clone());
            } else {
                if std::env::var("SIMPLE_DEBUG_ARG_BINDING").is_ok() {
                    // Built HERE, on the error path only: hoisted out of the
                    // loop it allocated one Vec plus one String per parameter
                    // on EVERY call, for a diagnostic that is off by default.
                    let all_param_names: Vec<&str> = params_to_bind.iter().map(|p| p.name.as_str()).collect();
                    eprintln!(
                        "[DEBUG arg_binding TMP] missing param '{}'; full param list={:?}; args given={}",
                        param.name,
                        all_param_names,
                        args.len()
                    );
                }
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("check the function signature and provide the correct number of arguments");
                return Err(CompileError::semantic_with_context(
                    format!(
                        "function expects argument for parameter '{}', but none was provided",
                        param.name
                    ),
                    ctx,
                ));
            }
        }
    }

    copy_value_type_params(&mut bound, params, classes);
    Ok(bound)
}

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn bind_args_with_values(
    func: &FunctionDef,
    captured_env: Option<&Env>,
    args: &[Value],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_mode: SelfMode,
) -> Result<HashMap<String, Value>, CompileError> {
    bind_args_with_values_named(
        func,
        captured_env,
        args,
        &[],
        outer_env,
        functions,
        classes,
        enums,
        impl_methods,
        self_mode,
    )
}

/// Map already-evaluated argument VALUES onto parameters, honouring the call's
/// named arguments.
///
/// `arg_exprs` is the parallel un-evaluated argument list (same length as
/// `args`) whose `name` fields carry `f(b = 1, a = 2)` labels. The
/// pre-evaluated method-dispatch paths used to drop those labels and bind
/// purely by position, so `m.subtract(subtrahend = 15, minuend = 50)` computed
/// `15 - 50`. Pass an empty slice for a call with no labels.
#[allow(clippy::too_many_arguments)] // reason: mirrors bind_args_with_values' locked signature
pub(crate) fn bind_args_with_values_named(
    func: &FunctionDef,
    captured_env: Option<&Env>,
    args: &[Value],
    arg_exprs: &[Argument],
    outer_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_mode: SelfMode,
) -> Result<HashMap<String, Value>, CompileError> {
    let params = &func.params;
    let skip_self = self_mode.should_skip_self();
    let is_bindable = |p: &&Parameter| !(skip_self && p.name == METHOD_SELF);
    // Counted without materialising the parameter list: the `Vec` below is
    // needed only by the labelled/default routing path.
    let bindable_len = params.iter().filter(|p| is_bindable(p)).count();

    // A variadic parameter swallows every trailing positional argument, so the
    // fixed arity is only an upper bound when there is none. Without this the
    // pre-evaluated (method-dispatch) binder rejected `c.addall(1, 2, 3)` with
    // "function expects 1 argument(s), but 3 were provided" while the
    // expression binder `bind_args` bound the same call fine — the whole
    // variadic-on-methods defect. Indexed over the BINDABLE parameters, and
    // computed without materialising them, so the container budget the
    // wholly-positional fast path below exists to protect is unchanged.
    let variadic_idx = params.iter().filter(is_bindable).position(|p| p.variadic);
    if variadic_idx.is_none() && args.len() > bindable_len {
        let ctx = ErrorContext::new()
            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
            .with_help("check the function signature and provide the correct number of arguments");
        return Err(CompileError::semantic_with_context(
            format!(
                "function expects {} argument(s), but {} were provided",
                bindable_len,
                args.len()
            ),
            ctx,
        ));
    }

    let coerce_param = |value: Value, ty: Option<&Type>| -> Value {
        let resolved_ty = ty.map(crate::interpreter::resolve_declared_type_alias);
        let ty = resolved_ty.as_ref();
        // Unsigned-int coercion for u8..u64 parameter types.
        let value = match ty {
            Some(Type::Simple(type_name)) if matches!(type_name.as_str(), "u8" | "u16" | "u32" | "u64") => {
                let width: u8 = match type_name.as_str() {
                    "u8" => 8,
                    "u16" => 16,
                    "u32" => 32,
                    "u64" => 64,
                    _ => unreachable!(),
                };
                match value {
                    Value::UInt { .. } => value,
                    Value::Int(i) => {
                        let masked: u64 = match width {
                            8 => (i as u8) as u64,
                            16 => (i as u16) as u64,
                            32 => (i as u32) as u64,
                            64 => i as u64,
                            _ => i as u64,
                        };
                        Value::UInt { value: masked, width }
                    }
                    other => other,
                }
            }
            // A bare literal bound to `[u8]` packs like every other typed binding.
            _ => crate::interpreter::coerce_to_declared_type(value, ty),
        };
        // A non-bool landing on a `bool` parameter is a PRESENCE test, not an
        // unwrap. Must run BEFORE the generic Some(x) -> x below, which would
        // otherwise deliver the raw payload. See present_value_as_bool_arg.
        if let Some(b) = present_value_as_bool_arg(&value, ty) {
            return b;
        }
        // Unwrap Some(x) -> x when binding into a CONCRETE non-Optional parameter.
        // Mirrors the return-value unwrap in function_exec: `-> T?` functions
        // Some-wrap their plain returns, so passing such a value to a `param: T`
        // site (e.g. `if v != nil: emit(v)` where v came from a `-> WidgetNode?`
        // call and `emit(node: WidgetNode)`) must not leave it Option-wrapped.
        if let (
            Some(t),
            Value::Enum {
                enum_name,
                variant,
                payload,
            },
        ) = (ty, &value)
        {
            if enum_name == "Option" && variant == "Some" && super::function_exec::return_type_unwraps_option_some(t) {
                if let Some(inner) = payload {
                    return (**inner).clone();
                }
            }
        }
        wrap_plain_into_optional_param(value, ty)
    };

    let mut bound = HashMap::new();
    if crate::is_debug_mode() {
        eprintln!(
            "[DEBUG bind_args_with_values] called with {} args, {} params",
            args.len(),
            bindable_len
        );
    }

    // WHOLLY-POSITIONAL FAST PATH. When every argument is positional and there
    // are exactly as many as there are bindable parameters, the routing below
    // is an identity: argument `i` fills parameter `i`, no default is consulted,
    // and no parameter is claimed by name. Taking that case directly saves the
    // two `Vec`s the routing needs (the parameter list and the routed-value
    // slots), neither of which outlives the call, on the most frequent
    // interpreted call shape there is. Everything the general path does to each
    // value — await, trait-object wrap, unit validation, coercion — is done
    // here in the same order, against the same parameter, so a value that binds
    // differently under the two paths is a bug in this equivalence and not a
    // deliberate difference.
    // A variadic parameter is excluded: its slot binds a TUPLE of the tail, not
    // the one value sitting at its index, so the identity this fast path rests
    // on does not hold for it (`c.addall(7)` must bind `(7,)`, not `7`).
    if variadic_idx.is_none() && args.len() == bindable_len && arg_exprs.iter().all(|arg| arg.name.is_none()) {
        if !arg_exprs.is_empty()
            && arg_exprs.len() == args.len()
            && !arg_exprs.iter().any(|a| matches!(a.value, Expr::Spread(_)))
        {
            for (param, arg) in params.iter().filter(is_bindable).zip(arg_exprs.iter()) {
                if let Some(err) = reject_typed_literal_arg(&arg.value, param) {
                    return Err(err);
                }
            }
        }
        for (param, value) in params.iter().filter(is_bindable).zip(args.iter()) {
            let value = await_value(value.clone())?;
            let value = coerce_param(wrap_trait_object!(value, param.ty.as_ref()), param.ty.as_ref());
            validate_unit!(&value, param.ty.as_ref(), format!("parameter '{}'", param.name), enums);
            crate::perf_counters::bump(&crate::perf_counters::MECALL_STRING_ALLOCS, 1);
            bound.insert(param.name.clone(), value);
        }
        copy_value_type_params(&mut bound, params, classes);
        return Ok(bound);
    }

    let params_to_bind: Vec<_> = params.iter().filter(is_bindable).collect();
    if bindable_len > 0 {
        // The parameter list and the routed-value slots below; both die with
        // the call.
        crate::perf_counters::bump(&crate::perf_counters::MECALL_CONTAINER_ALLOCS, 2);
    }

    // Route each supplied value to the parameter it actually names. A named
    // argument binds by name; a positional one fills the next parameter no
    // named argument claims.
    let mut value_for_param: Vec<Option<Value>> = vec![None; params_to_bind.len()];
    let mut variadic_values: Vec<Value> = Vec::new();
    {
        let named_params: std::collections::HashSet<&str> =
            arg_exprs.iter().filter_map(|a| a.name.as_deref()).collect();
        if variadic_idx.is_none() && !arg_exprs.is_empty() && arg_exprs.len() == args.len() {
            reject_typed_literal_args(arg_exprs, &params_to_bind, &named_params)?;
        }
        let mut positional_idx = 0usize;
        for (idx, value) in args.iter().enumerate() {
            let slot = match arg_exprs.get(idx).and_then(|a| a.name.as_deref()) {
                Some(name) => match params_to_bind.iter().position(|p| p.name == name) {
                    Some(pos) if Some(pos) == variadic_idx => {
                        // A label that names the variadic parameter contributes
                        // one element to its tail, never a whole-slot bind.
                        variadic_values.push(value.clone());
                        continue;
                    }
                    Some(pos) => pos,
                    None => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::UNDEFINED_VARIABLE)
                            .with_help("check the function signature for valid parameter names");
                        return Err(CompileError::semantic_with_context(
                            format!("unknown argument '{}'", name),
                            ctx,
                        ));
                    }
                },
                None => {
                    while positional_idx < params_to_bind.len()
                        && named_params.contains(params_to_bind[positional_idx].name.as_str())
                    {
                        positional_idx += 1;
                    }
                    // At or past the variadic slot every remaining positional
                    // argument joins the tail — including the one that lands
                    // exactly on it, which is why a 1-argument call binds a
                    // 1-element tuple rather than the bare value.
                    if variadic_idx.is_some_and(|vi| positional_idx >= vi) {
                        variadic_values.push(value.clone());
                        continue;
                    }
                    if positional_idx >= params_to_bind.len() {
                        let ctx = ErrorContext::new()
                            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                            .with_help("check the function signature and provide the correct number of arguments");
                        return Err(CompileError::semantic_with_context(
                            format!(
                                "function expects {} argument(s), but more were provided",
                                params_to_bind.len()
                            ),
                            ctx,
                        ));
                    }
                    let slot = positional_idx;
                    positional_idx += 1;
                    slot
                }
            };
            value_for_param[slot] = Some(value.clone());
        }
    }

    for (idx, param) in params_to_bind.iter().enumerate() {
        if Some(idx) == variadic_idx {
            // Same representation the expression binder produces (`bind_args`):
            // a Tuple of the collected tail, empty when nothing was supplied.
            // Not coerced or unit-validated — `param.ty` describes an ELEMENT.
            bound.insert(param.name.clone(), Value::Tuple(std::mem::take(&mut variadic_values)));
            continue;
        }
        let value = if let Some(v) = value_for_param[idx].take() {
            // Automatically await Promise arguments
            await_value(v)?
        } else if let Some(default_expr) = &param.default {
            crate::impl_duplicate_check::check_declared_integer_literal(param.ty.as_ref(), default_expr)
                .map_err(CompileError::semantic)?;
            super::function_exec::evaluate_default(
                default_expr,
                super::function_exec::function_module_owner(func).as_ref(),
                captured_env,
                outer_env,
                functions,
                classes,
                enums,
                impl_methods,
            )?
        } else {
            let ctx = ErrorContext::new()
                .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                .with_help("check the function signature and provide the correct number of arguments");
            return Err(CompileError::semantic_with_context(
                format!(
                    "function expects argument for parameter '{}', but none was provided",
                    param.name
                ),
                ctx,
            ));
        };

        let value = coerce_param(wrap_trait_object!(value, param.ty.as_ref()), param.ty.as_ref());
        validate_unit!(&value, param.ty.as_ref(), format!("parameter '{}'", param.name), enums);
        crate::perf_counters::bump(&crate::perf_counters::MECALL_STRING_ALLOCS, 1);
        bound.insert(param.name.clone(), value);
    }

    copy_value_type_params(&mut bound, params, classes);
    Ok(bound)
}

#[cfg(test)]
mod scalar_array_param_tests {
    use super::*;
    use simple_parser::ast::Mutability;
    use simple_parser::token::Span;

    fn param(name: &str, ty: Option<Type>) -> Parameter {
        Parameter {
            span: Span::new(0, 0, 1, 1),
            name: name.to_string(),
            ty,
            default: None,
            mutability: Mutability::Immutable,
            inject: false,
            variadic: false,
            call_site_label: None,
        }
    }

    fn array_of(elem: Type) -> Type {
        Type::Array {
            element: Box::new(elem),
            size: None,
        }
    }

    // SCALARARR: only a declared `[scalar]` element type may skip the
    // per-call value-type element scan; a named element type, `[Any]`, a
    // nested array, and an unannotated parameter must all keep it.
    #[test]
    fn scalar_element_arrays_skip_the_scan_everything_else_keeps_it() {
        for scalar in [
            "text", "str", "String", "bool", "char", "i64", "u8", "f64", "int", "float",
        ] {
            assert!(
                array_param_has_scalar_elements(&param("xs", Some(array_of(Type::Simple(scalar.into()))))),
                "[{scalar}] must skip"
            );
        }
        assert!(!array_param_has_scalar_elements(&param(
            "xs",
            Some(array_of(Type::Simple("Point".into())))
        )));
        assert!(!array_param_has_scalar_elements(&param(
            "xs",
            Some(array_of(Type::Simple("Any".into())))
        )));
        assert!(!array_param_has_scalar_elements(&param(
            "xs",
            Some(array_of(array_of(Type::Simple("text".into()))))
        )));
        assert!(!array_param_has_scalar_elements(&param(
            "xs",
            Some(Type::Simple("text".into()))
        )));
        assert!(!array_param_has_scalar_elements(&param("xs", None)));
    }

    // The skip must be keyed by PARAMETER NAME: a `[Point]` value-type array
    // bound next to a `[text]` one is still deep-copied.
    #[test]
    fn copy_value_type_params_skips_only_the_scalar_array() {
        let mut classes: HashMap<String, Arc<ClassDef>> = HashMap::new();
        let point = ClassDef {
            span: Span::new(0, 0, 0, 0),
            name: "Point".to_string(),
            generic_params: vec![],
            where_clause: vec![],
            fields: vec![],
            methods: vec![],
            parent: None,
            visibility: simple_parser::ast::Visibility::Private,
            effects: vec![],
            attributes: vec![],
            doc_comment: None,
            is_generic_template: false,
            specialization_of: None,
            type_bindings: HashMap::new(),
            invariant: None,
            macro_invocations: vec![],
            mixins: vec![],
            is_value_type: true,
        };
        classes.insert("Point".to_string(), Arc::new(point));
        let fields = Arc::new(HashMap::from([("x".to_string(), Value::Int(1))]));
        let pt = Value::Object {
            class: "Point".to_string(),
            fields: Arc::clone(&fields),
        };
        let params = vec![
            param("chars", Some(array_of(Type::Simple("text".into())))),
            param("pts", Some(array_of(Type::Simple("Point".into())))),
        ];
        let chars = Arc::new(ArrayData::from(vec![Value::text("a"), Value::text("b")]));
        let pts = Arc::new(ArrayData::from(vec![pt]));
        let mut bound: HashMap<String, Value> = HashMap::new();
        bound.insert("chars".to_string(), Value::Array(Arc::clone(&chars)));
        bound.insert("pts".to_string(), Value::Array(Arc::clone(&pts)));
        copy_value_type_params(&mut bound, &params, &classes);
        // `[text]`: same Arc, untouched.
        match &bound["chars"] {
            Value::Array(a) => assert!(Arc::ptr_eq(a, &chars)),
            other => panic!("chars became {other:?}"),
        }
        // `[Point]`: copied (new array Arc, new field map Arc).
        match &bound["pts"] {
            Value::Array(a) => {
                assert!(!Arc::ptr_eq(a, &pts));
                match &a[0] {
                    Value::Object { fields: f, .. } => assert!(!Arc::ptr_eq(f, &fields)),
                    other => panic!("pts[0] became {other:?}"),
                }
            }
            other => panic!("pts became {other:?}"),
        }
    }

    fn parse_call_args(call_src: &str) -> Vec<Argument> {
        let parsed = simple_parser::Parser::new(call_src).parse().expect("fixture");
        match parsed.items.first() {
            Some(simple_parser::ast::Node::Expression(Expr::Call { args, .. })) => args.clone(),
            other => panic!("expected call expr in `{call_src}`, got {other:?}"),
        }
    }

    fn parse_expr_arg(expr_src: &str) -> Vec<Argument> {
        let src = format!("val _v = {expr_src}\n");
        let parsed = simple_parser::Parser::new(&src).parse().expect("expr fixture");
        let Some(simple_parser::ast::Node::Let(let_stmt)) = parsed.items.first() else {
            panic!("expected let stmt for `{expr_src}`");
        };
        vec![Argument {
            name: None,
            value: let_stmt.value.clone().expect("initializer"),
            span: Span::new(0, 0, 1, 1),
            label: None,
        }]
    }

    #[test]
    fn literal_precheck_covers_unary_if_match_and_skips_non_literals() {
        let non_lit = parse_call_args("f(x, true, g(1))");
        assert!(!non_lit.iter().any(|a| expr_may_have_literal_mismatch(&a.value)));

        for src in ["f(1)", "f(-1)", "f(~0)", "f(\"hi\")", "f([1])", "f(nil)"] {
            let args = parse_call_args(src);
            assert!(
                expr_may_have_literal_mismatch(&args[0].value),
                "expected precheck true for `{src}`"
            );
        }
        let if_args = parse_call_args("f(if cond: 300 else: x)");
        assert!(expr_may_have_literal_mismatch(&if_args[0].value));
        let match_args = parse_expr_arg("match z:\n    case 1:\n        300");
        assert!(expr_may_have_literal_mismatch(&match_args[0].value));

        let plain_params = vec![
            param("self", Some(Type::Simple("bool".into()))),
            param("n", Some(Type::Simple("i64".into()))),
            param("s", Some(Type::Simple("text".into()))),
        ];
        assert!(reject_typed_literal_args_with_self(&plain_params, &parse_call_args("f(1, \"ok\")"), true).is_ok());

        let bool_params = vec![param("flag", Some(Type::Simple("bool".into())))];
        assert!(reject_typed_literal_args_with_self(&bool_params, &parse_call_args("f(1)"), false).is_err());
        assert!(reject_typed_literal_args_with_self(&bool_params, &parse_call_args("f(-1)"), false).is_err());
        assert!(reject_typed_literal_args_with_self(&bool_params, &parse_call_args("f(true)"), false).is_ok());

        let u8_params = vec![param("byte", Some(Type::Simple("u8".into())))];
        assert!(reject_typed_literal_args_with_self(&u8_params, &parse_call_args("f(255)"), false).is_ok());
        assert!(reject_typed_literal_args_with_self(&u8_params, &parse_call_args("f(300)"), false).is_err());
        assert!(reject_typed_literal_args_with_self(&u8_params, &if_args, false).is_err());
        assert!(reject_typed_literal_args_with_self(&u8_params, &match_args, false).is_err());
    }
}
