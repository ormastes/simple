// ORCHESTRATOR NOTE: the killed agent ALSO modified interpreter_control.rs (callers updated to a 5-arg match_pattern-style signature). That partial is saved at /tmp/a3_partial_interpreter_control.rs; the repo copy was reset to upstream. If you change the fn signature in interpreter_patterns.rs you must update those callers too.
//! Pattern matching functions for the interpreter
//!
//! This module provides pattern matching implementations used by match expressions
//! and other pattern-based constructs.

use std::borrow::Cow;
use std::collections::HashMap;

use crate::error::CompileError;
use crate::value::Value;
use simple_parser::ast::{Expr, FStringPart, Pattern, Type};

use super::{Classes, Enums, Env, ImplMethods, BLOCK_SCOPED_ENUMS, CONST_NAMES, GLOBAL_ENUMS, IMMUTABLE_MODULE_GLOBALS, MODULE_GLOBALS};

fn pattern_enum_name_matches(pattern_name: &str, value_name: &str) -> bool {
    if pattern_name == "_" || pattern_name == value_name || matches!(pattern_name, "Option" | "Result") {
        return true;
    }

    MODULE_GLOBALS.with(|cell| {
        matches!(
            cell.borrow().get(pattern_name),
            Some(Value::EnumType { enum_name }) if enum_name == value_name
        )
    })
}

/// Declared payload slot count of the user variant `enum_name.variant`, looked
/// up in the module enums, then block-scoped, then global enums. `None` for
/// Option/Result and for an enum whose definition is not visible here.
pub(crate) fn declared_variant_arity(enum_name: &str, variant: &str, enums: Option<&Enums>) -> Option<usize> {
    if matches!(enum_name, "Option" | "Result") {
        return None;
    }
    let arity = |def: &simple_parser::ast::EnumDef| {
        def.variants
            .iter()
            .find(|v| v.name == variant)
            .map(|v| v.fields.as_ref().map_or(0, |f| f.len()))
    };
    if let Some(def) = enums.and_then(|defs| defs.get(enum_name)) {
        return arity(def);
    }
    if let Some(n) = BLOCK_SCOPED_ENUMS.with(|cell| cell.try_borrow().ok()?.get(enum_name).and_then(|def| arity(def))) {
        return Some(n);
    }
    GLOBAL_ENUMS.with(|cell| cell.try_borrow().ok()?.get(enum_name).and_then(|def| arity(def)))
}

/// Does the user enum `enum_name` declare its own `Some` or `None` variant?
/// Such an enum is matched by variant name, never through the flat-Option
/// look-through in `pattern_matches`.
fn enum_declares_option_variant(enum_name: &str, enums: &Enums) -> bool {
    let declares = |def: &simple_parser::ast::EnumDef| def.variants.iter().any(|v| v.name == "Some" || v.name == "None");
    if let Some(def) = enums.get(enum_name) {
        return declares(def);
    }
    if BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().get(enum_name).is_some_and(|def| declares(def))) {
        return true;
    }
    GLOBAL_ENUMS.with(|cell| cell.borrow().get(enum_name).is_some_and(|def| declares(def)))
}

/// Number of times an Option pattern (`Some(..)` / `None` / `nil`) was tested
/// against a `Result` value. Counted on every detection; the stderr warning is
/// printed once per process so a hot loop cannot flood the log.
pub(crate) static OPTION_PATTERN_OVER_RESULT_HITS: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);
static OPTION_PATTERN_OVER_RESULT_WARNED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// An Option-shaped pattern (`Some(..)`, `None`, `nil`) can never match a
/// `Result` value (`Ok`/`Err`): the arm silently matches nothing and the
/// binding keeps its previous value.
/// See doc/08_tracking/bug/option_pattern_against_result_value_matches_nothing_2026-09-19.md.
/// Returns true when `value` is a `Result` enum value (the caller then
/// falls through to "no match").
fn warn_option_pattern_over_result(pattern_text: &str, value: &Value) -> bool {
    use std::sync::atomic::Ordering;
    let is_result = matches!(value, Value::Enum { enum_name, .. } if enum_name == "Result");
    if !is_result {
        return false;
    }
    OPTION_PATTERN_OVER_RESULT_HITS.fetch_add(1, Ordering::Relaxed);
    if !OPTION_PATTERN_OVER_RESULT_WARNED.swap(true, Ordering::Relaxed) {
        eprintln!(
            "warning[option-pattern-on-result]: `case {}` is an Option pattern tested against a \
             `Result` value (Ok/Err); it can never match. Use `case Ok(..)`/`case Err(..)`. \
             (reported once per process)",
            pattern_text
        );
    }
    true
}

/// Check if a pattern is a catch-all that covers any value.
/// Raw i64 of an integer literal pattern (`0`, `42i32`, `0x300u64`).
fn int_literal_bits(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Integer(i) | Expr::TypedInteger(i, _) => Some(*i),
        _ => None,
    }
}

/// Numeric value of an integer literal pattern, for comparing against an
/// unsigned scrutinee. A `u64`-suffixed literal above i64::MAX is lexed as its
/// bit pattern (`0xFFFF_FFFF_FFFF_FFFFu64` -> -1i64) and is read back as
/// unsigned; every other literal keeps its signed value, so a negative literal
/// never equals (and sits below) every `Value::UInt`.
fn int_pattern_bound(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::TypedInteger(i, simple_parser::NumericSuffix::U64) => Some(*i as u64 as i128),
        _ => int_literal_bits(expr).map(i128::from),
    }
}

pub(crate) fn is_catch_all_pattern(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Wildcard => true,
        Pattern::Identifier(_) | Pattern::MutIdentifier(_) | Pattern::MoveIdentifier(_) => true,
        Pattern::Or(patterns) => patterns.iter().any(is_catch_all_pattern),
        Pattern::Typed { pattern, .. } => is_catch_all_pattern(pattern),
        _ => false,
    }
}

/// Match a sequence pattern (tuple or array) against a value.
pub(super) fn match_sequence_pattern(
    value: &Value,
    patterns: &[Pattern],
    bindings: &mut HashMap<String, Value>,
    enums: &Enums,
    classes: &Classes,
    is_tuple: bool,
) -> Result<bool, CompileError> {
    match_sequence_pattern_inner(value, patterns, bindings, enums, classes, is_tuple, None)
}

fn match_sequence_pattern_inner(
    value: &Value,
    patterns: &[Pattern],
    bindings: &mut HashMap<String, Value>,
    enums: &Enums,
    classes: &Classes,
    is_tuple: bool,
    env: Option<&Env>,
) -> Result<bool, CompileError> {
    // A `T?` tuple/array value (`fn pair() -> (i64, i64)?`, `Some((3, 4))`,
    // `Some([1, 2])`) is wrapped in `Option::Some(...)` on the interpreter
    // while flat on the JIT. Peel one Option::Some layer so `case (a, b):`
    // and `if val (a, b) = o:` match identically on both engines.
    let value = match value {
        Value::Enum {
            enum_name,
            variant,
            payload: Some(inner),
        } if enum_name == "Option" && variant == "Some" => inner.as_ref(),
        other => other,
    };
    let values: Cow<'_, [Value]> = if is_tuple {
        if let Value::Tuple(vals) = value {
            Cow::Borrowed(vals.as_slice())
        } else {
            return Ok(false);
        }
    } else {
        match value {
            Value::Array(vals) | Value::FrozenArray(vals) => Cow::Borrowed(vals.as_slice()),
            Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Cow::Owned(Value::byte_array_values(bytes)),
            _ => return Ok(false),
        }
    };

    // Check for Rest pattern to support variable-length matching
    // e.g., [first, ..rest] or [first, second, ..]
    let rest_index = patterns.iter().position(|p| matches!(p, Pattern::Rest));

    if let Some(rest_idx) = rest_index {
        // Patterns before the rest
        let before_rest = &patterns[..rest_idx];
        // Patterns after the rest (if any - skip the Rest itself)
        let after_rest = if rest_idx + 1 < patterns.len() {
            &patterns[rest_idx + 1..]
        } else {
            &[]
        };

        // Minimum values needed: before_rest.len() + after_rest.len()
        let min_needed = before_rest.len() + after_rest.len();
        if values.len() < min_needed {
            return Ok(false);
        }

        // Match patterns before rest
        for (pat, val) in before_rest.iter().zip(values.iter()) {
            if !pattern_matches_inner(pat, val, bindings, enums, classes, env, false)? {
                return Ok(false);
            }
        }

        // Match patterns after rest (from the end)
        for (i, pat) in after_rest.iter().enumerate() {
            let val_idx = values.len() - after_rest.len() + i;
            if !pattern_matches_inner(pat, &values[val_idx], bindings, enums, classes, env, false)? {
                return Ok(false);
            }
        }

        // Collect rest elements
        let rest_start = before_rest.len();
        let rest_end = values.len() - after_rest.len();
        let rest_values: Vec<Value> = values[rest_start..rest_end].to_vec();

        // If there's an identifier after .., bind it to the rest
        // Look for NamedRest pattern which would be Pattern::Identifier after Rest
        // For now, rest patterns just match (they don't bind)
        // A future enhancement could support [first, ..rest] with named rest

        // Store rest in a special binding if followed by an identifier
        // This is a simplified approach - full support would need parser changes
        bindings.insert("__rest__".to_string(), Value::array(rest_values));

        Ok(true)
    } else {
        // No rest pattern - exact match required
        if patterns.len() != values.len() {
            return Ok(false);
        }

        for (pat, val) in patterns.iter().zip(values.iter()) {
            if !pattern_matches_inner(pat, val, bindings, enums, classes, env, false)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A callable or type value: a scrutinee no enum-variant arm can ever match.
fn is_callable_or_type_value(value: &Value) -> bool {
    matches!(
        value,
        Value::Constructor { .. }
            | Value::Function { .. }
            | Value::Lambda { .. }
            | Value::BlockClosure { .. }
            | Value::NativeFunction(_)
            | Value::EnumType { .. }
            | Value::EnumVariantConstructor { .. }
            | Value::TraitType { .. }
    )
}

/// The arm text of a variant-shaped pattern that cannot match a callable or
/// type scrutinee, if `pattern` (seen through `|` and `: T`) contains one.
/// `Some`/`None`/`Ok`/`Err` are excluded: a nullable callable (`fn_opt: (fn)?`)
/// legitimately matches `case Some(f):` through the flat Option encoding.
fn variant_arm_over_callable(pattern: &Pattern) -> Option<String> {
    match pattern {
        Pattern::Identifier(name) if crate::pattern_case_naming::case_name_is_spelled_like_a_variant(name) => {
            Some(name.clone())
        }
        Pattern::Enum { name, variant, .. } if !matches!(variant.as_str(), "Some" | "None" | "Ok" | "Err") => {
            Some(if name == "_" { variant.clone() } else { format!("{name}.{variant}") })
        }
        Pattern::Or(alternatives) => alternatives.iter().find_map(variant_arm_over_callable),
        Pattern::Typed { pattern, .. } => variant_arm_over_callable(pattern),
        _ => None,
    }
}

/// `_`, or a binder NOT spelled like a variant, at the top of `pattern` or in
/// one of its `|` alternatives. Unlike [`is_catch_all_pattern`], `I8` does not
/// count: over a callable it is exactly the silent first-arm binding.
fn has_binder_or_wildcard_alternative(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Wildcard | Pattern::MutIdentifier(_) | Pattern::MoveIdentifier(_) => true,
        Pattern::Identifier(name) => !crate::pattern_case_naming::case_name_is_spelled_like_a_variant(name),
        Pattern::Or(alternatives) => alternatives.iter().any(has_binder_or_wildcard_alternative),
        Pattern::Typed { pattern, .. } => has_binder_or_wildcard_alternative(pattern),
        _ => false,
    }
}

/// A variant-shaped pattern NODE (not looking through `|`/`: T`, which recurse
/// on their own) that can never match a callable or type value.
fn variant_node_over_callable(pattern: &Pattern) -> Option<String> {
    match pattern {
        Pattern::Identifier(_) | Pattern::Enum { .. } => variant_arm_over_callable(pattern),
        _ => None,
    }
}

thread_local! {
    /// True while [`match_arm_matches`] is testing an arm. Only then does
    /// [`pattern_matches`] refuse a variant-spelled SUB-pattern over a callable
    /// payload; `val`/`if val`/`for` destructuring keeps binding it.
    static MATCH_ARM_MODE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The first sub-pattern refused under [`MATCH_ARM_MODE`] in the current arm.
    static MATCH_ARM_REFUSAL: std::cell::RefCell<Option<(String, String)>> = const { std::cell::RefCell::new(None) };
}

/// Enters arm mode with no recorded refusal; restores the previous state on
/// drop, including on `?` error paths.
struct MatchArmModeGuard {
    prev_mode: bool,
    prev_refusal: Option<(String, String)>,
}

impl MatchArmModeGuard {
    fn enter() -> Self {
        let prev_mode = MATCH_ARM_MODE.with(|m| m.replace(true));
        let prev_refusal = MATCH_ARM_REFUSAL.with(|r| r.borrow_mut().take());
        Self { prev_mode, prev_refusal }
    }

    fn take_refusal(&self) -> Option<(String, String)> {
        MATCH_ARM_REFUSAL.with(|r| r.borrow_mut().take())
    }
}

impl Drop for MatchArmModeGuard {
    fn drop(&mut self) {
        MATCH_ARM_MODE.with(|m| m.set(self.prev_mode));
        let prev = self.prev_refusal.take();
        MATCH_ARM_REFUSAL.with(|r| *r.borrow_mut() = prev);
    }
}

/// `value` is pre-rendered as "<type_name> value <display>".
fn callable_scrutinee_error(subject: &str, value: &str, arm: &str) -> CompileError {
    let ctx = crate::error::ErrorContext::new()
        .with_code(crate::error::codes::INVALID_PATTERN)
        .with_help("the scrutinee should be an enum value; check that the enum variant expression did not resolve to a same-named class, function or type");
    CompileError::semantic_with_context(
        format!("invalid pattern: {subject} is a {value}, not an enum value; {arm} can never match it"),
        ctx,
    )
}

fn describe_callable(value: &Value) -> String {
    format!("{} value {}", value.type_name(), value.to_display_string())
}

/// Match one `match` arm. Identical to [`pattern_matches`] except that a
/// variant-shaped arm reached with a constructor/function/type scrutinee is a
/// runtime error instead of a silent answer: `case I8:` used to bind such a
/// value irrefutably, so the match took its first arm with exit 0
/// (match_on_callable_scrutinee_silently_takes_first_arm_2026-11-14). Only the
/// match-arm loops call this; `val`/`if val`/`for` binding keeps
/// [`pattern_matches`], where `val Handler = some_fn` is a legitimate binding.
///
/// The same holds for a variant-spelled SUB-pattern (`case W(I8):`,
/// `case Some(I8):`) reached with a callable payload: under arm mode it fails
/// to match and is recorded, and the arm errors if it then does not match at
/// all. An alternative that does match (`case W(I8 | f):`, `case W(I8) | _:`)
/// still wins, as at the top level.
/// Resolve a capitalized/SCREAMING_SNAKE bare match arm name to an immutable
/// module-level constant in `env`. Lowercase names and locally-shadowed names
/// return `None` so they remain ordinary bindings.
/// Bug: `seed_match_arm_named_constant_takes_every_value_2026-12-25`
fn resolve_match_constant(name: &str, env: Option<&Env>) -> Option<Value> {
    if !crate::pattern_case_naming::case_name_is_spelled_like_a_variant(name) {
        return None;
    }
    let is_const_owner = |owner: &str, source_name: &str| {
        IMMUTABLE_MODULE_GLOBALS.with(|cell| {
            cell.borrow()
                .iter()
                .any(|(o, n)| o.as_ref() == owner && n == source_name)
        })
    };
    let accept_value = |val: Value| (!is_callable_or_type_value(&val)).then_some(val);
    if let Some(env) = env {
        if env.is_local(name) {
            return None;
        }
        if let Some((owner, source_name)) = env.global_binding(name) {
            if is_const_owner(&owner, &source_name) {
                return crate::interpreter::owned_global(&owner, &source_name).and_then(accept_value);
            }
            return None;
        }
        if env.scope().is_none() {
            let owner = crate::interpreter::CURRENT_EXEC_MODULE
                .with(|cell| cell.borrow().clone())
                .unwrap_or_else(|| std::sync::Arc::from("<entry>"));
            if is_const_owner(&owner, name) {
                if let Some(val) = crate::interpreter::owned_global(&owner, name).and_then(accept_value) {
                    return Some(val);
                }
            }
            if let Some((target_owner, target_name)) = crate::interpreter::owner_bindings(&owner)
                .and_then(|b| b.get(name).map(std::borrow::Cow::into_owned))
            {
                if is_const_owner(&target_owner, &target_name) {
                    if let Some(val) =
                        crate::interpreter::owned_global(&target_owner, &target_name).and_then(accept_value)
                    {
                        return Some(val);
                    }
                }
                return None;
            }
            // Also check glob imports into the executing module.
            for glob_owner in crate::interpreter::owner_glob_sources(&owner) {
                if is_const_owner(&glob_owner, name) {
                    if let Some(val) = crate::interpreter::owned_global(&glob_owner, name).and_then(accept_value) {
                        return Some(val);
                    }
                }
            }
            return None;
        }
        // Inside a function frame with a GlobalScope: check the frame's own
        // module owner, its explicit bindings, and its glob sources.
        if let Some(scope) = env.scope() {
            let owner = scope.owner();
            if is_const_owner(owner, name) {
                if let Some(val) = crate::interpreter::owned_global(owner, name).and_then(accept_value) {
                    return Some(val);
                }
            }
            for glob_owner in crate::interpreter::owner_glob_sources(owner) {
                if is_const_owner(&glob_owner, name) {
                    if let Some(val) = crate::interpreter::owned_global(&glob_owner, name).and_then(accept_value) {
                        return Some(val);
                    }
                }
            }
        }
        return None;
    }
    // Direct unit-test callers without an Env: consult entry-module constants or CONST_NAMES.
    if is_const_owner("<entry>", name) {
        if let Some(val) = crate::interpreter::owned_global("<entry>", name).and_then(accept_value) {
            return Some(val);
        }
    }
    if CONST_NAMES.with(|cell| cell.borrow().contains(name)) {
        return MODULE_GLOBALS
            .with(|cell| cell.borrow().get(name).cloned())
            .and_then(accept_value);
    }
    None
}

pub(crate) fn match_arm_matches(
    pattern: &Pattern,
    value: &Value,
    bindings: &mut HashMap<String, Value>,
    enums: &Enums,
    classes: &Classes,
) -> Result<bool, CompileError> {
    match_arm_matches_with_env_opt(pattern, value, bindings, enums, classes, None)
}

pub(crate) fn match_arm_matches_in_env(
    pattern: &Pattern,
    value: &Value,
    bindings: &mut HashMap<String, Value>,
    enums: &Enums,
    classes: &Classes,
    env: &Env,
) -> Result<bool, CompileError> {
    match_arm_matches_with_env_opt(pattern, value, bindings, enums, classes, Some(env))
}

fn match_arm_matches_with_env_opt(
    pattern: &Pattern,
    value: &Value,
    bindings: &mut HashMap<String, Value>,
    enums: &Enums,
    classes: &Classes,
    env: Option<&Env>,
) -> Result<bool, CompileError> {
    // An arm with a real catch-all alternative (`case _ | I8:`, `case f | I8:`)
    // still matches anything.
    if is_callable_or_type_value(value) && !has_binder_or_wildcard_alternative(pattern) {
        if let Some(arm) = variant_arm_over_callable(pattern) {
            return Err(callable_scrutinee_error(
                "match scrutinee",
                &describe_callable(value),
                &format!("arm `case {arm}:`"),
            ));
        }
    }
    let guard = MatchArmModeGuard::enter();
    let matched = pattern_matches_inner(pattern, value, bindings, enums, classes, env, true)?;
    if !matched {
        if let Some((sub, payload)) = guard.take_refusal() {
            return Err(callable_scrutinee_error(
                "match payload",
                &payload,
                &format!("sub-pattern `{sub}`"),
            ));
        }
    }
    Ok(matched)
}

/// Match whether a `Pattern::Enum { name: enum_name, variant, .. }` can denote
/// a positional class/struct pattern for a `Value::Object { class, .. }`,
/// respecting owner-qualified class identities (`__spl_flat_...__Name`).
fn positional_class_pattern_matches_name(class: &str, enum_name: &str, variant: &str) -> bool {
    let name_matches = enum_name == "_"
        || matches!(enum_name, "Option" | "Result")
        || crate::interpreter::class_identity_matches(class, enum_name);
    name_matches && crate::interpreter::class_identity_matches(class, variant)
}

/// Check if a pattern matches a value, populating bindings.
pub(crate) fn pattern_matches(
    pattern: &Pattern,
    value: &Value,
    bindings: &mut HashMap<String, Value>,
    enums: &Enums,
    classes: &Classes,
) -> Result<bool, CompileError> {
    pattern_matches_inner(pattern, value, bindings, enums, classes, None, false)
}

fn pattern_matches_inner(
    pattern: &Pattern,
    value: &Value,
    bindings: &mut HashMap<String, Value>,
    enums: &Enums,
    classes: &Classes,
    env: Option<&Env>,
    top_level: bool,
) -> Result<bool, CompileError> {
    // Pattern matching is unchanged by the reference-semantics class carrier
    // (class_instance_reference_storage_2026-11-03.md): a `Value::ClassInstance`
    // is matched through an `Object` view of its class + fields. Field values are
    // Arc-clones, so a class-typed field bound by a sub-pattern keeps its identity.
    // Binding patterns (`x`, `Some(x)` via recursion, Or/Typed wrappers) bind the
    // ORIGINAL handle `orig`: the view is a snapshot, so binding it would detach
    // `x` from the shared instance and drop every later mutation through it.
    let orig = value;
    let object_view;
    let value = if let Value::ClassInstance(instance) = value {
        object_view = Value::Object {
            class: instance.class().to_string(),
            fields: std::sync::Arc::new(instance.fields_snapshot()),
        };
        &object_view
    } else {
        value
    };
    // Inside a `match` arm, a variant-spelled sub-pattern over a callable
    // payload (`case W(I8):` on `W(Vec4f)`) does not bind: it fails and is
    // recorded, and `match_arm_matches` errors if the whole arm then fails.
    // Value shape first, so data values never pay the thread-local read.
    if is_callable_or_type_value(orig) && MATCH_ARM_MODE.with(|m| m.get()) {
        if let Some(sub) = variant_node_over_callable(pattern) {
            MATCH_ARM_REFUSAL.with(|r| {
                let mut slot = r.borrow_mut();
                if slot.is_none() {
                    *slot = Some((sub, describe_callable(orig)));
                }
            });
            return Ok(false);
        }
    }
    match pattern {
        Pattern::Wildcard => Ok(true),

        Pattern::Identifier(name) => {
            // Special case: if matching an enum and the identifier matches a variant name,
            // treat it as a unit variant pattern (not a binding)
            if let Value::Enum {
                enum_name,
                variant,
                payload,
            } = value
            {
                // Check if this identifier is a known variant of the enum
                // Look in module-level enums, block-scoped enums, and GLOBAL_ENUMS
                let enum_def = enums
                    .get(enum_name)
                    .cloned()
                    .or_else(|| BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()))
                    .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()));
                if let Some(enum_def) = enum_def {
                    let is_variant = enum_def.variants.iter().any(|v| &v.name == name);
                    if is_variant {
                        // A bare variant name is a variant test, not a binding: it matches
                        // on the variant alone, whether or not the variant carries a payload
                        // (`case Clocked:` against `Clocked(dom)`). The payload is ignored.
                        let _ = payload;
                        return Ok(variant == name);
                    }
                    // Before refusing as an unknown variant, check whether `name` is
                    // a known module constant (e.g. `val DEFAULT_COLOR = Color.Red`).
                    if MATCH_ARM_MODE.with(|m| m.get()) {
                        if let Some(const_val) = resolve_match_constant(name, env) {
                            return Ok(orig.nullable_eq(&const_val));
                        }
                    }
                    // See doc/08_tracking/bug/case_bare_ident_is_irrefutable_binding_2026-08-01.md
                    if !enum_def.variants.is_empty()
                        && crate::pattern_case_naming::case_name_is_spelled_like_a_variant(name)
                    {
                        return Err(CompileError::Semantic(format!(
                            "`case {name}:` is not a variant of enum `{enum_name}`, so it is an \
                             irrefutable BINDING that matches every remaining value and makes \
                             every later arm (including `case _:`) unreachable. Use a qualified \
                             variant (`case {enum_name}.{name}:`), or a lowercase name if a \
                             binding was really intended."
                        )));
                    }
                }
            }
            if MATCH_ARM_MODE.with(|m| m.get())
                && crate::pattern_case_naming::case_name_is_spelled_like_a_variant(name)
            {
                if let Some(const_val) = resolve_match_constant(name, env) {
                    return Ok(orig.nullable_eq(&const_val));
                }
                if top_level {
                    // Capitalized / SCREAMING_SNAKE arm name that is neither a
                    // variant of the matched enum nor a known module constant:
                    // refuse, matching the JIT/native HIR lane.
                    // Bug: seed_match_arm_named_constant_takes_every_value_2026-12-25
                    return Err(CompileError::Semantic(format!(
                        "`case {name}:` is not a known constant or variant, so it would be an \
                         irrefutable BINDING that matches every remaining value and makes \
                         every later arm (including `case _:`) unreachable. Declare `{name}` \
                         as a module constant (`val`/`const`), qualify an enum variant, or \
                         use a lowercase name if a binding was really intended."
                    )));
                }
            }
            // Normal identifier pattern - bind the value
            bindings.insert(name.clone(), orig.clone());
            Ok(true)
        }

        Pattern::MutIdentifier(name) => {
            bindings.insert(name.clone(), orig.clone());
            Ok(true)
        }

        Pattern::MoveIdentifier(name) => {
            // Move pattern - transfers ownership during pattern matching
            // For the interpreter, this behaves the same as a regular binding
            bindings.insert(name.clone(), orig.clone());
            Ok(true)
        }

        Pattern::Literal(lit_expr) => {
            if matches!(lit_expr.as_ref(), Expr::Nil) {
                if warn_option_pattern_over_result("nil", value) {
                    return Ok(false);
                }
                return Ok(matches!(value, Value::Nil)
                    || matches!(value, Value::Enum { ref variant, .. } if variant == "None"));
            }
            // A `T?` value (`Some(3)`, `Some("hi")`, `Some(true)`) is wrapped
            // in `Option::Some(...)` on the interpreter while flat on the JIT.
            // Peel one Option::Some layer for non-nil literal arms so `case 3:`
            // matches `Some(3)` and never matches `None` / `nil`.
            let value = match value {
                Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(inner),
                } if enum_name == "Option" && variant == "Some" => inner.as_ref(),
                Value::Enum {
                    enum_name,
                    variant,
                    ..
                } if enum_name == "Option" && variant == "None" => return Ok(false),
                Value::Nil => return Ok(false),
                other => other,
            };
            match lit_expr.as_ref() {
                Expr::Integer(_) | Expr::TypedInteger(_, _) => {
                    match value {
                        Value::Int(v) => Ok(int_literal_bits(lit_expr) == Some(*v)),
                        // An unsuffixed literal above i64::MAX (`0x8000000000000000`)
                        // is lexed as its i64 bit pattern, indistinguishable in the
                        // AST from `case -N`. Against a 64-bit unsigned scrutinee
                        // compare the 64-bit pattern, as JIT/native do; otherwise
                        // `case 0x8000000000000000` never matched
                        // (seed_interp_u64_high_bit_literal_pattern_2026-11-06).
                        Value::UInt { value: v, width: 64 }
                            if matches!(lit_expr.as_ref(), Expr::Integer(i) if *i < 0) =>
                        {
                            Ok(int_literal_bits(lit_expr) == Some(*v as i64))
                        }
                        // Narrower unsigned scrutinees (`b: u8`) compare by numeric
                        // VALUE, so a negative literal never matches.
                        Value::UInt { value: v, .. } => Ok(Some(*v as i128) == int_pattern_bound(lit_expr)),
                        _ => Ok(false),
                    }
                }
                Expr::Float(f) | Expr::TypedFloat(f, _) => {
                    match value {
                        Value::Float(v) => Ok((*v - *f).abs() < f64::EPSILON),
                        Value::Float32(v) => Ok((*v as f64 - *f).abs() < f32::EPSILON as f64),
                        _ => Ok(false),
                    }
                }
                Expr::String(s) => {
                    if let Value::Str(v) = value {
                        Ok(**v == *s)
                    } else {
                        Ok(false)
                    }
                }
                // Handle FString patterns (strings parsed as f-strings with only literal parts)
                Expr::FString { parts, .. } => {
                    // Build the full string from literal parts
                    let mut pattern_str = String::new();
                    for part in parts {
                        match part {
                            FStringPart::Literal(s) => pattern_str.push_str(s),
                            FStringPart::Expr(_) | FStringPart::DebugExpr(_) => {
                                // FStrings with expressions cannot be used as patterns
                                return Ok(false);
                            }
                        }
                    }
                    if let Value::Str(v) = value {
                        Ok(**v == pattern_str)
                    } else {
                        Ok(false)
                    }
                }
                Expr::Symbol(sym) => {
                    if let Value::Symbol(v) = value {
                        Ok(v == sym)
                    } else {
                        Ok(false)
                    }
                }
                Expr::Bool(b) => {
                    if let Value::Bool(v) = value {
                        Ok(*v == *b)
                    } else {
                        Ok(false)
                    }
                }
                _ => Ok(false),
            }
        }

        Pattern::Enum {
            name: enum_name,
            variant,
            payload,
        } => {
            // Warn-only shape check (DEFAULT OFF), for
            // doc/08_tracking/bug/option_pattern_accepted_on_non_option_scrutinee_2026-07-27.md
            //
            // An `Option`/`Result` pattern tested against a value that is not an
            // enum, not nil and not a class instance is a TYPE ERROR that the
            // compiler currently accepts and then answers silently and
            // differently per engine. Measured 2026-08-01 at 9349ff90f60:
            // the interpreter falls through to the fallback arm, while the
            // default (JIT) engine TAKES the `Some` arm.
            //
            // CORRECTION 2026-08-05: that earlier reading also claimed the JIT
            // "binds a CORRUPT value" (`i64 6` binds `<value:0x6>`,
            // `[10,20,30].first()` binds a DENORMAL FLOAT). Re-measured by VALUE
            // rather than by `to_text` --- `x == 42`, `x == "hi"`, `x.len()`,
            // `x.field` --- the JIT binding is CORRECT for i64, text, bool, f64,
            // array and class instances. `<value:0x6>` and the denormal float
            // are artifacts of `to_text` over an untagged raw value, a separate
            // and still-open rendering defect. The binding itself is sound, which
            // is why the interpreter is now aligned to it (see the `Some` JIT
            // parity block near the end of this arm).
            //
            // What remains a genuine type error is a `Some`/`Ok`/`Err` pattern
            // over a value that is not nullable at all; that is what this
            // warn-only check is for. Both engines still exit 0 with no
            // diagnostic when it is off.
            //
            // Checked on the VALUE, not on an inferred type, so it has no false
            // positives: `Value::Enum` (any real enum, including Option/Result),
            // `Value::Nil` (`None`) and `Value::Object` (positional class
            // pattern, handled further down) are all excluded below.
            //
            // Default-off because promotion to a hard error must be staged: the
            // tree carries ~2,746 Option-shaped and ~4,211 Result-shaped pattern
            // sites across 620 owned files. Enable with
            // SIMPLE_DIAG_OPTION_PATTERN_SHAPE=1 to measure the true fallout
            // before any promotion. Do NOT make this quieter --- the silence is
            // the bug.
            if matches!(variant.as_str(), "Some" | "None" | "Ok" | "Err")
                && !matches!(value, Value::Enum { .. } | Value::Nil | Value::Object { .. })
                && crate::hir::lower::option_pattern_shape_diag::shape_gate()
                    != crate::hir::lower::option_pattern_shape_diag::ShapeGate::Off
            {
                if crate::hir::lower::option_pattern_shape_diag::shape_gate()
                    == crate::hir::lower::option_pattern_shape_diag::ShapeGate::Error
                {
                    return Err(CompileError::Semantic(format!(
                        "error[SPL-PAT-001]: `case {}(...)` tested against a \
                         non-Option/non-Result value of runtime kind `{}`",
                        variant,
                        value.type_name()
                    )));
                }
                eprintln!(
                    "warning[SPL-PAT-001]: `case {}(...)` tested against a \
                     non-Option/non-Result value of runtime kind `{}`; this pattern can \
                     never legitimately match and the compiler answers it silently \
                     (the default engine binds a corrupt value)",
                    variant,
                    value.type_name()
                );
            }

            if matches!(variant.as_str(), "Some" | "None") && matches!(enum_name.as_str(), "Option" | "_") {
                if warn_option_pattern_over_result(variant.as_str(), value) {
                    return Ok(false);
                }
            }

            // Special case: Nil matches Option::None
            if matches!(value, Value::Nil)
                && (enum_name == "Option" || enum_name == "_")
                && variant == "None"
                && payload.is_none()
            {
                return Ok(true);
            }
            // Flat Option encoding (parity with the pure-Simple interpreter's
            // `match_enum_variant_pattern`): a bare non-Nil, non-Enum value IS
            // its own `Some` payload. The pure-Simple interpreter has always
            // matched `case Some(x)` this way (flat raw-or-nil word); the seed
            // matcher lacked the arm, which forced the 2026-11-09 array-get
            // change to box results as real `Option::Some` values and thereby
            // broke every `arr.get(i).<method>()` chain in the stdlib
            // (seedfix 2026-11-11 js-runtime failure). Enum scrutinees keep
            // the name-keyed arm below — only flat values take this path.
            if variant == "Some"
                && matches!(enum_name.as_str(), "Option" | "_")
                && !matches!(value, Value::Enum { .. } | Value::Nil)
            {
                return match payload {
                    None => Ok(true),
                    Some(patterns) if patterns.len() == 1 => {
                        pattern_matches_inner(&patterns[0], value, bindings, enums, classes, env, false)
                    }
                    _ => Ok(false),
                };
            }
            if let Value::Enum {
                enum_name: ve,
                variant: vv,
                payload: value_payload,
            } = value
            {
                // Handle "_" placeholder for unqualified user-defined enum variants
                // When pattern has enum_name="_", match any enum with the correct variant.
                // Also treat "Option" and "Result" as wildcards: the parser hardcodes
                // `case Some(...)` → Pattern::Enum{name:"Option"} and `case Ok/Err(...)` →
                // Pattern::Enum{name:"Result"}, so user-defined enums with variants named
                // Some/None/Ok/Err would otherwise fail to match. The variant name check
                // on line 245 prevents cross-variant leakage.
                let enum_matches = pattern_enum_name_matches(enum_name, ve);
                if enum_matches && variant == vv {
                    // Both have no payload
                    if payload.is_none() && value_payload.is_none() {
                        return Ok(true);
                    }
                    // A payload pattern whose slot count differs from the
                    // declared variant is an error, never a silent non-match
                    // (or a whole-payload bind). Same rule as HIR lowering
                    // (`check_enum_pattern_arity`) and the pure frontend.
                    // seed_stale_arity_enum_pattern_silently_unmatched_2026-12-11
                    if let Some(patterns) = payload {
                        if !patterns.iter().any(|p| matches!(p, Pattern::Rest)) {
                            // Enum names are looked up by bare name, and two
                            // modules can declare same-named enums with
                            // different shapes; only trust the declaration
                            // when it agrees with the runtime payload shape.
                            let shape_agrees = |declared: usize| match (declared, value_payload) {
                                (0, None) => true,
                                (1, Some(_)) => true,
                                (n, Some(vp)) if n >= 2 => {
                                    matches!(vp.as_ref(), Value::Tuple(vals) if vals.len() == n)
                                }
                                _ => false,
                            };
                            if let Some(declared) =
                                declared_variant_arity(ve, vv, Some(enums)).filter(|d| shape_agrees(*d))
                            {
                                if declared != patterns.len() {
                                    return Err(CompileError::Semantic(format!(
                                        "error[E1003] enum pattern payload arity differs from declared variant: \
                                         {}.{} pattern has {} slot(s), declaration has {}",
                                        ve,
                                        vv,
                                        patterns.len(),
                                        declared
                                    )));
                                }
                            }
                        }
                    }
                    // Pattern has payload patterns, value has payload
                    if let (Some(patterns), Some(vp)) = (payload, value_payload) {
                        // READ side of the enum-payload provenance diagnostic
                        // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1).
                        crate::interpreter::note_enum_payload_function("match-arm", ve, vv, 0, vp.as_ref());
                        if patterns.len() == 1 {
                            // Single payload - match directly
                            if pattern_matches_inner(&patterns[0], vp.as_ref(), bindings, enums, classes, env, false)? {
                                return Ok(true);
                            }
                        } else {
                            // Multiple payload patterns - payload should be a tuple
                            if let Value::Tuple(values) = vp.as_ref() {
                                if patterns.len() == values.len() {
                                    let mut all_match = true;
                                    for (pat, val) in patterns.iter().zip(values.iter()) {
                                        if !pattern_matches_inner(pat, val, bindings, enums, classes, env, false)? {
                                            all_match = false;
                                            break;
                                        }
                                    }
                                    if all_match {
                                        return Ok(true);
                                    }
                                }
                            }
                        }
                    }
                    // Pattern has no payload but value does - match any payload
                    if payload.is_none() && value_payload.is_some() {
                        return Ok(true);
                    }
                }
                // A `T?` value holding a user enum or `Result` is
                // `Option::Some(<enum>)`. A non-Option variant pattern
                // (`Ok(v)`, `Err(e)`, `Ev.Action(n)`) looks through one
                // `Option::Some` wrapper instead of falling to the wildcard
                // (match_on_optional_enum_variant_falls_to_wildcard_2026-08-07,
                // seed_plain_ok_arm_on_optional_result_takes_err_2026-12-31).
                // `Option` patterns (`Some`/`None`) and nested `Option` values
                // (`Option<Option<T>>`) are never unwrapped here.
                if ve == "Option"
                    && vv == "Some"
                    && !matches!(variant.as_str(), "Some" | "None")
                    && enum_name != "Option"
                {
                    if let Some(inner) = value_payload {
                        if matches!(inner.as_ref(), Value::Enum { enum_name: inner_e, .. } if inner_e != "Option") {
                            return pattern_matches_inner(pattern, inner.as_ref(), bindings, enums, classes, env, top_level);
                        }
                    }
                }
                // The converse: a `Kind?` slot holding a BARE `Kind` value (no
                // Option wrapper -- parameter binding, typed `val` and field
                // init never Some-wrap) is its own `Some` payload, exactly like
                // the bare scalar handled by the flat-Option arm above. Without
                // this no `case Some(...)` arm matched it at all (`Some(F32)`,
                // `Some(Wrap(n))`, even `Some(x)` fell to `case _:`). Excluded:
                // Option/Result values, and an enum that declares its own
                // `Some`/`None` variants (`enum Opt: Some(i64) | None`), which
                // keeps the name-keyed match above. When the definition is not
                // visible here, a value whose variant is itself spelled
                // `Some`/`None` is left alone for the same reason.
                // optional_enum_some_variant_match_engine_divergence_2026-11-14
                if variant == "Some"
                    && matches!(enum_name.as_str(), "Option" | "_")
                    && !matches!(ve.as_str(), "Option" | "Result")
                    && !matches!(vv.as_str(), "Some" | "None")
                    && !enum_declares_option_variant(ve, enums)
                {
                    return match payload {
                        None => Ok(true),
                        Some(patterns) if patterns.len() == 1 => {
                            pattern_matches_inner(&patterns[0], value, bindings, enums, classes, env, false)
                        }
                        _ => Ok(false),
                    };
                }
            }

            // Positional class/struct pattern: `case ClassName(a, b, c)` where the value is
            // a class instance (`Value::Object`).  The parser emits this as
            // `Pattern::Enum { name: "_", variant: "ClassName", payload: Some([…]) }` because
            // it cannot distinguish enum variants from class names at parse time.
            //
            // When `name == "_"` (user-defined, unresolved) and `variant` matches the object's
            // class name, bind the payload patterns to the class fields in declaration order.
            // This is the correct semantics: positional patterns follow the field order in the
            // class definition.
            if let Value::Object {
                class,
                fields: obj_fields,
            } = value
            {
                if positional_class_pattern_matches_name(class, enum_name, variant) {
                    match payload {
                        None => {
                            // Unit pattern `case Foo:` — matches any instance of Foo
                            return Ok(true);
                        }
                        Some(patterns) => {
                            // Positional: look up field order from ClassDef (owner-aware for shared names)
                            if let Some(class_def) =
                                crate::interpreter::resolve_class_for_instance(classes, class, obj_fields)
                            {
                                let field_names: Vec<&str> = class_def.fields.iter().map(|f| f.name.as_str()).collect();
                                if patterns.len() != field_names.len() {
                                    // Arity mismatch — clean failure (not an error, just no-match)
                                    return Ok(false);
                                }
                                let mut temp_bindings = HashMap::new();
                                let mut all_match = true;
                                for (pat, field_name) in patterns.iter().zip(field_names.iter()) {
                                    if let Some(field_val) = obj_fields.get(*field_name) {
                                        if !pattern_matches_inner(pat, field_val, &mut temp_bindings, enums, classes, env, false)? {
                                            all_match = false;
                                            break;
                                        }
                                    } else {
                                        all_match = false;
                                        break;
                                    }
                                }
                                if all_match {
                                    bindings.extend(temp_bindings);
                                    return Ok(true);
                                }
                            }
                            // ClassDef not found — fall through to Ok(false)
                        }
                    }
                }
            }

            // JIT parity for `case Some(p)` over a NULLABLE `T?`.
            //
            // A nullable `T?` is NOT an `Option` enum at runtime in either
            // engine: measured 2026-08-05, both the interpreter and the default
            // (JIT) engine store a bare `T` bound to a `T?` as the RAW value,
            // and `nil` as `Value::Nil`. Neither engine ever `Some`-wraps at the
            // coercion site (parameter binding, `val v: T? = <bare>`, return).
            //
            // The two engines then diverged in the PATTERN, not the coercion:
            // the JIT's `Some(p)` arm matches any non-nil, non-enum value and
            // binds `p` to the value itself, while this function fell through to
            // `Ok(false)` below --- silently, with no error. That made every
            // `case Some(...)` over a `T?` dead under the interpreter, which is
            // the only engine the spec suite runs.
            //
            // The JIT reference behaviour, measured by VALUE (not by `to_text`,
            // which has separate rendering defects that made an earlier reading
            // of this call it "corrupt"):
            //   i64 42     -> binds x, `x == 42`   is true
            //   text "hi"  -> binds x, `x == "hi"` is true
            //   bool true  -> binds x, `x == true` is true
            //   f64 2.5    -> binds x, `x == 2.5`  is true
            //   [1,2,3]    -> binds x, `x.len()`   is 3
            //   class inst -> binds x, `x.field`   reads correctly
            //   nil        -> does NOT match `Some`; takes the `None` arm
            //
            // Scope is deliberately `Some` only, and only when the pattern
            // carries payload sub-patterns. Both restrictions are measured, not
            // assumed:
            //   * `case Ok(x)` / `case Err(e)` over a bare value do NOT match
            //     under the JIT either, so widening this to `Result` would
            //     invent a third behaviour rather than match the reference.
            //   * `case Some:` with no payload already matched in both engines
            //     via the arm above, so it needs nothing here.
            //
            // `Value::Enum` and `Value::Nil` are excluded so real `Option::Some`
            // destructuring (handled above) and `None`/nil (handled at the top of
            // this arm) keep their existing, already-correct behaviour.
            if enum_name == "Option" && variant == "Some" && !matches!(value, Value::Enum { .. } | Value::Nil) {
                if let Some(patterns) = payload {
                    if patterns.len() == 1 {
                        return pattern_matches_inner(&patterns[0], value, bindings, enums, classes, env, false);
                    }
                }
            }

            Ok(false)
        }

        Pattern::Tuple(patterns) => match_sequence_pattern_inner(value, patterns, bindings, enums, classes, true, env),
        Pattern::Array(patterns) => match_sequence_pattern_inner(value, patterns, bindings, enums, classes, false, env),

        Pattern::Struct { name, fields } => {
            if let Value::Object {
                class,
                fields: obj_fields,
            } = value
            {
                if crate::interpreter::class_identity_matches(class, name) {
                    if std::env::var("SIMPLE_DEBUG_MATCH").as_deref() == Ok("1") {
                        eprintln!(
                            "[DEBUG Pattern::Struct] class={} obj_fields={:?}",
                            class,
                            obj_fields.keys().collect::<Vec<_>>()
                        );
                        for (k, v) in obj_fields.iter() {
                            eprintln!("  field {} = {:?}", k, v);
                        }
                    }
                    for (field_name, field_pat) in fields {
                        if let Some(field_val) = obj_fields.get(field_name) {
                            if !pattern_matches_inner(field_pat, field_val, bindings, enums, classes, env, false)? {
                                return Ok(false);
                            }
                        } else {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
            }
            Ok(false)
        }

        Pattern::Or(patterns) => {
            // A callable-payload refusal recorded by a losing alternative is
            // dropped when a later alternative matches, like its bindings.
            let saved_refusal = MATCH_ARM_MODE
                .with(|m| m.get())
                .then(|| MATCH_ARM_REFUSAL.with(|r| r.borrow().clone()));
            for pat in patterns {
                let mut temp_bindings = HashMap::new();
                if pattern_matches_inner(pat, orig, &mut temp_bindings, enums, classes, env, top_level)? {
                    if let Some(saved) = saved_refusal {
                        MATCH_ARM_REFUSAL.with(|r| *r.borrow_mut() = saved);
                    }
                    bindings.extend(temp_bindings);
                    return Ok(true);
                }
            }
            Ok(false)
        }

        Pattern::Typed { pattern, ty } => {
            let type_matches = match ty {
                Type::Simple(name) => value.matches_type(name),
                Type::Union(types) => types.iter().any(|t| {
                    if let Type::Simple(name) = t {
                        value.matches_type(name)
                    } else {
                        true
                    }
                }),
                _ => true,
            };

            if type_matches {
                pattern_matches_inner(pattern, orig, bindings, enums, classes, env, top_level)
            } else {
                Ok(false)
            }
        }

        Pattern::Range { start, end, inclusive } => {
            // Peel one Option::Some layer so range patterns over `i64?`/`u8?`
            // match `Some(3)` and never match `None`/`nil`, matching the JIT.
            let value = match value {
                Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(inner),
                } if enum_name == "Option" && variant == "Some" => inner.as_ref(),
                Value::Enum {
                    enum_name,
                    variant,
                    ..
                } if enum_name == "Option" && variant == "None" => return Ok(false),
                Value::Nil => return Ok(false),
                other => other,
            };
            // Range patterns only work with integers. Signed and unsigned
            // scrutinees compare by numeric value in i128, so a `Value::UInt`
            // (`u: u64`, `x.to_u64()`) is in `1..=9` exactly when its value is.
            // An `Int` scrutinee keeps the historical i64 comparison against
            // the literal's raw bits.
            // Bounds must be integer literals.
            let (val, start_val, end_val) = match value {
                Value::Int(v) => (
                    *v as i128,
                    int_literal_bits(start).map(i128::from),
                    int_literal_bits(end).map(i128::from),
                ),
                Value::UInt { value: v, .. } => (*v as i128, int_pattern_bound(start), int_pattern_bound(end)),
                _ => return Ok(false),
            };
            let (Some(start_val), Some(end_val)) = (start_val, end_val) else {
                return Ok(false);
            };
            // Check if value is in range
            if *inclusive {
                Ok(val >= start_val && val <= end_val)
            } else {
                Ok(val >= start_val && val < end_val)
            }
        }

        Pattern::Rest => Ok(true),
    }
}

/// Extract the covered variant name from a pattern (for exhaustiveness checking).
/// Returns Some(variant_name) for enum patterns, None for wildcards/catch-all.
fn extract_covered_variant(pattern: &Pattern) -> Option<String> {
    match pattern {
        Pattern::Enum { variant, .. } => Some(variant.clone()),
        Pattern::Or(patterns) => {
            // Or patterns cover all their sub-patterns
            // Return the first one for simplicity (all should be checked)
            patterns.first().and_then(extract_covered_variant)
        }
        Pattern::Typed { pattern, .. } => extract_covered_variant(pattern),
        // Wildcard, Identifier, etc. are catch-all - they cover everything
        _ => None,
    }
}

/// Collect all variant names covered by a list of match arm patterns.
/// Returns (covered_variants, has_catch_all).
pub(crate) fn collect_covered_variants(patterns: &[&Pattern]) -> (Vec<String>, bool) {
    let mut covered = Vec::new();
    let mut has_catch_all = false;

    for pattern in patterns {
        if is_catch_all_pattern(pattern) {
            has_catch_all = true;
        } else if let Some(variant) = extract_covered_variant(pattern) {
            if !covered.contains(&variant) {
                covered.push(variant);
            }
        }
        // For Or patterns, collect all sub-variants
        if let Pattern::Or(sub_patterns) = pattern {
            for sub_pat in sub_patterns {
                if let Some(variant) = extract_covered_variant(sub_pat) {
                    if !covered.contains(&variant) {
                        covered.push(variant);
                    }
                }
            }
        }
    }

    (covered, has_catch_all)
}

/// Check if a match expression covers all variants of an enum.
/// Returns None if exhaustive, Some(missing_variants) otherwise.
pub(crate) fn check_enum_exhaustiveness(
    enum_name: &str,
    arm_patterns: &[&Pattern],
    enums: &Enums,
) -> Option<Vec<String>> {
    // Get the enum definition from module-level, block-scoped, or global enums
    let enum_def = enums
        .get(enum_name)
        .cloned()
        .or_else(|| BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()))
        .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()))?;

    // Get all variant names from the enum definition
    let all_variants: Vec<String> = enum_def.variants.iter().map(|v| v.name.clone()).collect();

    // Collect covered variants from patterns
    let (covered, has_catch_all) = collect_covered_variants(arm_patterns);

    // If there's a catch-all, all variants are covered
    if has_catch_all {
        return None;
    }

    // Find missing variants
    let missing: Vec<String> = all_variants.into_iter().filter(|v| !covered.contains(v)).collect();

    if missing.is_empty() {
        None
    } else {
        Some(missing)
    }
}

/// Map the bindings of a MATCHED arm pattern to the storage they alias inside
/// the match subject: `(binding name, steps from subject root to the aliased
/// storage)`. This is the provenance the post-arm container merge uses to
/// carry shared-handle mutations (array/dict/bytearray fields) from a payload
/// binding back into the subject without touching value-semantic scalars.
///
/// Only structurally unambiguous aliases are reported: whole-subject
/// identifier patterns, enum-variant payload patterns, positional
/// class/struct payload patterns (declaration order), and tuple/array
/// element patterns. Literal, wildcard, and guard-shaped patterns bind
/// nothing worth merging (or nothing at all).
pub(crate) fn pattern_subject_binding_paths(
    pattern: &Pattern,
    subject: &Value,
    classes: &Classes,
) -> Vec<(String, Vec<crate::interpreter::place::SubjectStep>)> {
    use crate::interpreter::place::SubjectStep;
    fn prepend(
        paths: Vec<(String, Vec<SubjectStep>)>,
        step: SubjectStep,
    ) -> Vec<(String, Vec<SubjectStep>)> {
        paths
            .into_iter()
            .map(|(name, mut steps)| {
                steps.insert(0, step.clone());
                (name, steps)
            })
            .collect()
    }
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) | Pattern::MoveIdentifier(name) => {
            vec![(name.clone(), Vec::new())]
        }
        Pattern::Typed { pattern, .. } => pattern_subject_binding_paths(pattern, subject, classes),
        Pattern::Wildcard | Pattern::Literal(_) | Pattern::Range { .. } | Pattern::Rest => Vec::new(),
        // Named struct pattern `case Point(x: a, y: b)`: field patterns alias
        // the object's fields by name.
        Pattern::Struct { fields, .. } => {
            let Value::Object { fields: obj_fields, .. } = subject else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for (field_name, pat) in fields {
                let Some(field_val) = obj_fields.get(field_name) else {
                    continue;
                };
                out.extend(prepend(
                    pattern_subject_binding_paths(pat, field_val, classes),
                    SubjectStep::Field(field_name.clone()),
                ));
            }
            out
        }
        Pattern::Tuple(patterns) | Pattern::Array(patterns) => {
            let elements: Option<Vec<&Value>> = match subject {
                Value::Tuple(values) => patterns
                    .len()
                    .eq(&values.len())
                    .then(|| values.iter().collect()),
                Value::Array(items) => patterns
                    .len()
                    .eq(&items.len())
                    .then(|| (0..items.len()).map(|i| &items[i]).collect()),
                _ => None,
            };
            let Some(elements) = elements else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for (idx, (pat, elem)) in patterns.iter().zip(elements).enumerate() {
                out.extend(prepend(
                    pattern_subject_binding_paths(pat, elem, classes),
                    SubjectStep::Index(idx as i64),
                ));
            }
            out
        }
        Pattern::Enum {
            name: enum_name,
            variant,
            payload,
        } => match (subject, payload) {
            // Real enum subject: payload patterns alias the variant payload.
            (
                Value::Enum {
                    enum_name: value_name,
                    variant: value_variant,
                    payload: value_payload,
                },
                Some(patterns),
            ) if pattern_enum_name_matches(enum_name, value_name)
                && variant == value_variant
                && value_payload.is_some() =>
            {
                let value_payload = value_payload.as_ref().expect("checked above");
                if patterns.len() == 1 {
                    prepend(
                        pattern_subject_binding_paths(&patterns[0], value_payload, classes),
                        SubjectStep::Payload,
                    )
                } else if let Value::Tuple(values) = value_payload.as_ref() {
                    if patterns.len() != values.len() {
                        return Vec::new();
                    }
                    let mut out = Vec::new();
                    for (idx, (pat, elem)) in patterns.iter().zip(values.iter()).enumerate() {
                        for (name, mut steps) in pattern_subject_binding_paths(pat, elem, classes) {
                            steps.insert(0, SubjectStep::Index(idx as i64));
                            steps.insert(0, SubjectStep::Payload);
                            out.push((name, steps));
                        }
                    }
                    out
                } else {
                    Vec::new()
                }
            }
            // Positional class/struct pattern: payload patterns alias fields
            // in declaration order (same rule `pattern_matches` binds by).
            (Value::Object { class, fields }, Some(patterns))
                if positional_class_pattern_matches_name(class, enum_name, variant) =>
            {
                let Some(class_def) = crate::interpreter::resolve_class_for_instance(classes, class, fields) else {
                    return Vec::new();
                };
                let field_names: Vec<&str> = class_def.fields.iter().map(|f| f.name.as_str()).collect();
                if patterns.len() != field_names.len() {
                    return Vec::new();
                }
                let mut out = Vec::new();
                for (pat, field_name) in patterns.iter().zip(field_names) {
                    let Some(field_val) = fields.get(field_name) else {
                        continue;
                    };
                    out.extend(prepend(
                        pattern_subject_binding_paths(pat, field_val, classes),
                        SubjectStep::Field(field_name.to_string()),
                    ));
                }
                out
            }
            _ => Vec::new(),
        },
        // `Pattern::Or` / guard combinations: an alternative arm may bind
        // through a different route; conservatively merge nothing.
        _ => Vec::new(),
    }
}

/// After a match arm ran, carry container mutations made through its payload
/// bindings back into the match subject (the "two-hop" place chain: payload
/// binding -> enum payload -> array element / field -> subject root). Reads
/// the post-arm subject from its place when the subject is an lvalue, merges
/// each still-live binding's shared containers into it, and writes it back.
/// Value-semantic scalar fields are never carried (see
/// `merge_shared_collection_fields`). `binding_values` must be the POST-arm
/// values of the bindings named by `pattern_subject_binding_paths`.
pub(crate) fn merge_match_arm_subject_bindings(
    subject_place: Option<&crate::interpreter::place::Place>,
    subject_fallback: &Value,
    pattern: &Pattern,
    binding_values: &[(String, Value)],
    env: &mut crate::value::Env,
    classes: &Classes,
) {
    let paths = pattern_subject_binding_paths(pattern, subject_fallback, classes);
    if paths.is_empty() {
        return;
    }
    let mut current = subject_place
        .and_then(|place| crate::interpreter::place::place_slot_ref(env, place).cloned())
        .unwrap_or_else(|| subject_fallback.clone());
    // The arm itself stored a new value into the subject place (e.g.
    // `case Some(cur): var s = cur; s.xs.push(x); g = Some(s)`). That explicit
    // store is the newer truth: merging the stale payload binding's containers
    // over it would rewind the store. See
    // doc/08_tracking/bug/executable_authority_registry_slots_lost_on_store_2026-11-15.md.
    if subject_place.is_some() && current != *subject_fallback {
        return;
    }
    let mut changed = false;
    for (name, steps) in &paths {
        let Some((_, binding)) = binding_values.iter().find(|(n, _)| n == name) else {
            continue;
        };
        if crate::interpreter::place::merge_subject_step(&mut current, steps, binding) {
            changed = true;
        }
    }
    if changed {
        if let Some(place) = subject_place {
            crate::interpreter::place::write_place(env, place, current);
        }
    }
}

/// Evaluate a match subject THROUGH its place when the subject is an lvalue:
/// index expressions run exactly once, and the post-arm payload-binding merge
/// gets the place to write back through. Non-place subjects keep their
/// previous evaluate-once behavior with `place == None`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_match_subject(
    subject_expr: &Expr,
    env: &mut crate::value::Env,
    functions: &mut HashMap<String, std::sync::Arc<simple_parser::ast::FunctionDef>>,
    classes: &mut Classes,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Value, Option<crate::interpreter::place::Place>), CompileError> {
    let place = crate::interpreter::place::resolve_place(subject_expr, env, functions, classes, enums, impl_methods)?;
    let value = match &place {
        Some(p) => match crate::interpreter::place::place_slot_ref(env, p) {
            Some(v) => v.clone(),
            None => crate::interpreter::evaluate_expr(subject_expr, env, functions, classes, enums, impl_methods)?,
        },
        None => crate::interpreter::evaluate_expr(subject_expr, env, functions, classes, enums, impl_methods)?,
    };
    Ok((value, place))
}

/// Post-arm reconciliation shared by every match executor: while the arm's
/// payload bindings are still live in `env`, collect their (possibly
/// mutated) values and merge shared containers back into the match subject
/// through its place. No-op for patterns that bind nothing aliasing the
/// subject.
pub(crate) fn merge_arm_bindings_into_subject(
    subject_place: Option<&crate::interpreter::place::Place>,
    subject: &Value,
    pattern: &Pattern,
    env: &mut crate::value::Env,
    classes: &Classes,
) {
    let paths = pattern_subject_binding_paths(pattern, subject, classes);
    if paths.is_empty() {
        return;
    }
    let binding_values: Vec<(String, Value)> = paths
        .iter()
        .filter_map(|(name, _)| env.get(name).cloned().map(|v| (name.clone(), v)))
        .collect();
    merge_match_arm_subject_bindings(subject_place, subject, pattern, &binding_values, env, classes);
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use simple_parser::ast::{Expr, Pattern};
    use simple_parser::Parser;
    use crate::interpreter::MODULE_GLOBALS;
    use crate::interpreter::evaluate_module;
    use crate::value::Value;

    use super::{match_arm_matches, pattern_matches, OPTION_PATTERN_OVER_RESULT_HITS};

    /// Start each snippet from a fresh interpreter, like one `simple run`
    /// process. Without it a previous snippet's module globals (functions
    /// included) on the same test thread answered calls in the next one.
    fn fresh_interpreter() {
        crate::interpreter::clear_module_cache();
        crate::interpreter::clear_interpreter_state();
    }

    /// Run a Simple snippet and return the exit code.
    /// Use `main = <expr>` to set a numeric exit code (0 = ok, non-zero = error).
    fn run(src: &str) -> i32 {
        fresh_interpreter();
        let mut parser = Parser::new(src);
        let module = parser.parse().expect("parse");
        evaluate_module(&module.items).expect("evaluate")
    }

    #[test]
    fn explicit_enum_alias_matches_canonical_value_despite_conflicting_glob_name() {
        MODULE_GLOBALS.with(|cell| {
            let mut globals = cell.borrow_mut();
            globals.insert(
                "LapackError".to_string(),
                Value::EnumType {
                    enum_name: "ScienceLinalgError".to_string(),
                },
            );
            globals.insert(
                "LinalgError".to_string(),
                Value::EnumType {
                    enum_name: "GlobLinalgError".to_string(),
                },
            );
        });

        let pattern = Pattern::Enum {
            name: "LapackError".to_string(),
            variant: "Singular".to_string(),
            payload: None,
        };
        let matching_value = Value::Enum {
            enum_name: "ScienceLinalgError".to_string(),
            variant: "Singular".to_string(),
            payload: None,
        };
        let conflicting_value = Value::Enum {
            enum_name: "GlobLinalgError".to_string(),
            variant: "Singular".to_string(),
            payload: None,
        };
        let mut bindings = HashMap::new();
        let enums = HashMap::new();
        let classes = HashMap::new();

        assert!(pattern_matches(&pattern, &matching_value, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pattern, &conflicting_value, &mut bindings, &enums, &classes).unwrap());

        MODULE_GLOBALS.with(|cell| {
            let mut globals = cell.borrow_mut();
            globals.remove("LapackError");
            globals.remove("LinalgError");
        });
    }

    // --- `case Some(p)` over a nullable `T?` (JIT parity) ---
    //
    // These lock the fix for
    // doc/08_tracking/bug/interpreter_bare_arg_not_some_wrapped_at_optional_param_2026-08-04.md.
    // Each asserts a VALUE, not just that an arm was taken: a test that only
    // checked "the Some arm fired" would pass even if the binding were garbage,
    // which is exactly the mistake the original report made about the JIT.

    /// An arm that copies the payload, grows it, and stores it back into the
    /// matched global must keep the store: the post-arm payload merge must not
    /// overwrite it with the stale binding's (empty) array.
    #[test]
    fn match_arm_store_into_subject_global_is_not_rewound_by_payload_merge() {
        let src = r#"
struct S:
    n: i64
    xs: [i64]

var g: S? = nil

fn reset():
    g = Some(S(n: 0, xs: []))

fn add(x: i64):
    match g:
        case Some(cur):
            var s = cur
            s.xs.push(x)
            s.n = s.n + 1
            g = Some(s)
        case None:
            pass

fn len_of() -> i64:
    match g:
        case Some(c): c.xs.len() * 10 + c.n
        case None: -1

reset()
add(5)
add(6)
main = len_of() - 22
"#;
        assert_eq!(run(src), 0);
    }

    #[test]
    fn some_pattern_matches_bare_value_at_nullable_param_and_binds_it() {
        let src = r#"
fn probe(v: i64?) -> i64:
    match v:
        case Some(x): x
        case None: -1
        case _: -2

main = probe(42) - 42
"#;
        assert_eq!(
            run(src),
            0,
            "`case Some(x)` over a bare i64 at a `T?` param must fire and bind 42, as the JIT does"
        );
    }

    #[test]
    fn some_pattern_matches_bare_value_at_nullable_local() {
        // Not a parameter — a local with a declared `T?` type. Proves the defect
        // was never in argument binding.
        let src = r#"
fn probe() -> i64:
    val v: i64? = 7
    match v:
        case Some(x): x
        case None: -1
        case _: -2

main = probe() - 7
"#;
        assert_eq!(
            run(src),
            0,
            "`case Some(x)` over a bare local `T?` must fire and bind 7"
        );
    }

    #[test]
    fn nil_still_takes_the_none_arm_and_never_matches_some() {
        // The honest direction. `Some` must not become irrefutable.
        let src = r#"
fn probe(v: i64?) -> i64:
    match v:
        case Some(_): 1
        case None: 0
        case _: 2

main = probe(nil)
"#;
        assert_eq!(run(src), 0, "nil must take the `None` arm, never `Some`");
    }

    #[test]
    fn some_pattern_binds_text_not_just_integers() {
        let src = r#"
fn probe(v: text?) -> i64:
    match v:
        case Some(x): if x == "hi": 0 else: 3
        case None: 1
        case _: 2

main = probe("hi")
"#;
        assert_eq!(run(src), 0, "`case Some(x)` over a bare text must bind the text itself");
    }

    #[test]
    fn real_option_enum_some_still_destructures() {
        // The pre-existing `Value::Enum` path must be untouched by the new
        // fallback: an explicitly constructed `Some(...)` still destructures.
        let src = r#"
fn probe(v: i64?) -> i64:
    match v:
        case Some(x): x
        case None: -1
        case _: -2

main = probe(Some(9)) - 9
"#;
        assert_eq!(run(src), 0, "an explicit `Some(9)` must still destructure to 9");
    }

    #[test]
    fn user_enum_variant_pattern_looks_through_option_some() {
        let src = r#"
enum Ev:
    Action(name: text)
    Other

fn mk() -> Ev?:
    return Ev.Action(name: "go")

fn probe() -> i64:
    match mk():
        case Ev.Action(n): 1
        case _: 0

main = probe() - 1
"#;
        assert_eq!(run(src), 0, "`Ev.Action(n)` must match Option::Some(Ev.Action) from a `Ev?` fn");
    }

    #[test]
    fn ok_and_err_patterns_do_not_match_a_bare_value() {
        // Measured JIT behaviour: `case Ok(x)` over a bare value does NOT match.
        // Widening the fix to Result would invent a third behaviour.
        let src = r#"
fn probe(v: i64?) -> i64:
    match v:
        case Ok(_): 1
        case Err(_): 2
        case _: 0

main = probe(5)
"#;
        assert_eq!(
            run(src),
            0,
            "`case Ok(x)` over a bare value must NOT match, matching the JIT"
        );
    }

    // --- Positional class pattern (the bug) ---

    #[test]
    fn positional_class_3field_matches_and_binds() {
        // Regression for: case P(x, y, z) over a class instance silently no-matched.
        // The match arm should fire and each binding should carry the correct field value.
        let src = r#"
class P:
    x: i64
    y: i64
    z: i64

var result_ = -1
val p = P(x: 10, y: 20, z: 30)
match p:
    case P(a, b, c):
        if a == 10 and b == 20 and c == 30:
            result_ = 0
        else:
            result_ = 2
    case _:
        result_ = 1
main = result_
"#;
        let code = run(src);
        assert_eq!(code, 0, "3-field positional class match should fire and bind correctly");
    }

    #[test]
    fn positional_class_20field_matches() {
        // Wide destructure (20 fields) — the production case from flat_ast_bridge_part1.spl.
        let src = r#"
class Big:
    f1: i64
    f2: i64
    f3: i64
    f4: i64
    f5: i64
    f6: i64
    f7: i64
    f8: i64
    f9: i64
    f10: i64
    f11: i64
    f12: i64
    f13: i64
    f14: i64
    f15: i64
    f16: i64
    f17: i64
    f18: i64
    f19: i64
    f20: i64

var result_ = -1
val b = Big(f1: 1, f2: 2, f3: 3, f4: 4, f5: 5, f6: 6, f7: 7, f8: 8, f9: 9, f10: 10, f11: 11, f12: 12, f13: 13, f14: 14, f15: 15, f16: 16, f17: 17, f18: 18, f19: 19, f20: 20)
match b:
    case Big(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20):
        if a1 == 1 and a20 == 20:
            result_ = 0
        else:
            result_ = 2
    case _:
        result_ = 1
main = result_
"#;
        let code = run(src);
        assert_eq!(
            code, 0,
            "20-field positional class match should fire and bind in declaration order"
        );
    }

    #[test]
    fn positional_class_arity_mismatch_does_not_match() {
        // Arity mismatch: 2 patterns for a 3-field class → clean no-match, not a panic.
        let src = r#"
class P:
    x: i64
    y: i64
    z: i64

var result_ = -1
val p = P(x: 1, y: 2, z: 3)
match p:
    case P(a, b):
        result_ = 1
    case _:
        result_ = 0
main = result_
"#;
        let code = run(src);
        assert_eq!(
            code, 0,
            "arity mismatch should produce clean no-match (fall through to wildcard)"
        );
    }

    #[test]
    fn named_field_struct_pattern_still_works() {
        // Named-field patterns (Pattern::Struct via `{ }` brace syntax) must be unaffected.
        let src = r#"
class P:
    x: i64
    y: i64

var result_ = -1
val p = P(x: 5, y: 6)
match p:
    case P { x, y }:
        if x == 5 and y == 6:
            result_ = 0
        else:
            result_ = 2
    case _:
        result_ = 1
main = result_
"#;
        let code = run(src);
        assert_eq!(
            code, 0,
            "named-field struct pattern must still work after positional class fix"
        );
    }

    // --- WALL2-SEED regression tests (hir_stmt_expr_payload_extraction_nil_2026-07-17.md) ---
    //
    // Root cause: `evaluate_method_call`'s `use_bare_module_fallback` gate
    // (interpreter_method/mod.rs) decided whether `Receiver.method(args)` was
    // a bare global lookup using ONLY `env.get(receiver_name).is_some()` and
    // `classes.contains_key(receiver_name)`. `env` here is the CURRENT
    // (often function-local) environment, which does not carry the
    // module-level `Value::EnumType` binding that `evaluate_module_impl`'s
    // first pass inserts only into the module-level `env` -- so for ANY
    // enum-variant constructor call `EnumName.Variant(args)` made from
    // INSIDE a function/method body, `receiver_in_env` was wrongly `false`.
    // When the enum type also wasn't a class, `use_bare_module_fallback`
    // returned `true` and looked up `field`/`method` (the VARIANT name, e.g.
    // "Expr") as a bare global function or class name, completely bypassing
    // enum-variant resolution. This was silent and harmless for variant
    // names with no global collision (`Val`, `Assign`, ...), but for a
    // variant whose bare name ALSO happens to be a real global class/struct
    // name anywhere in the program (`StmtKind.Expr` / `HirStmtKind.Expr`,
    // colliding with the unrelated `struct Expr:` AST node type), the
    // enum-variant call silently misconstructed the WRONG value
    // (`Value::Object{class:"Expr",...}` instead of
    // `Value::Enum{enum_name:"StmtKind", variant:"Expr", payload:...}`).
    // `rt_enum_discriminant`/`rt_enum_payload` and `Pattern::Enum` matching
    // then either return the not-an-enum sentinel or silently fall through
    // to a match's wildcard arm.
    //
    // Fix: `use_bare_module_fallback` now also takes `receiver_is_enum`
    // (checked against `enums`/`GLOBAL_ENUMS`/`BLOCK_SCOPED_ENUMS`, mirroring
    // the fallback `Expr::Identifier` resolution already used elsewhere in
    // the interpreter), and skips the bare-global-lookup shortcut whenever
    // the receiver is a genuine enum type -- letting control reach the
    // correct `Value::EnumType` variant-construction arm further down.

    #[test]
    fn enum_variant_colliding_with_class_name_constructs_correctly_inside_fn_body() {
        // Minimal isolation of the construction-level defect: `StmtKind`'s
        // first variant is named "Expr", which collides with the unrelated
        // global `class Expr:`. Constructing `StmtKind.Expr(x)` from WITHIN a
        // plain `fn` body (not module top-level) must still produce a real
        // enum value -- `rt_enum_discriminant` must NOT return -1 (its
        // not-an-enum sentinel).
        let src = r#"
extern fn rt_enum_discriminant(value: StmtKind) -> i64

class Expr:
    kind: i64

enum StmtKind:
    Expr(Expr)
    Val(text, Expr)

fn make() -> i64:
    val e = Expr(kind: 7)
    val v = StmtKind.Expr(e)
    rt_enum_discriminant(v)

var result_ = -1
result_ = make()
var exit_code = 0
if result_ == -1:
    exit_code = 1
main = exit_code
"#;
        let code = run(src);
        assert_eq!(
            code, 0,
            "StmtKind.Expr(x) constructed inside a fn body must be a real enum value \
             (rt_enum_discriminant != -1), not a misrouted bare `Expr` class instance"
        );
    }

    #[test]
    fn enum_variant_colliding_with_class_name_constructs_correctly_at_module_level() {
        // Sibling of the fn-body test above: the SAME construction at module
        // top-level always worked (module-level `env` does carry the
        // `Value::EnumType` binding) -- kept as a same-shape control case so
        // a future regression in the OTHER direction is caught too.
        let src = r#"
extern fn rt_enum_discriminant(value: StmtKind) -> i64

class Expr:
    kind: i64

enum StmtKind:
    Expr(Expr)
    Val(text, Expr)

val e = Expr(kind: 7)
val v = StmtKind.Expr(e)
val disc = rt_enum_discriminant(v)
var exit_code = 0
if disc == -1:
    exit_code = 1
main = exit_code
"#;
        let code = run(src);
        assert_eq!(
            code, 0,
            "StmtKind.Expr(x) at module level must construct a real enum value"
        );
    }

    #[test]
    fn enum_variant_disc_dispatch_and_payload_extraction_survive_class_name_collision() {
        // Full production shape: a `me` (mutable-self) METHOD whose body does
        // disc-dispatch pre-checks (rt_enum_discriminant against
        // freshly-constructed exemplar enum values that all reuse the SAME
        // `sk_dummy` local as a payload for multiple different constructor
        // calls), then falls into a single-arm
        // `match ...: case StmtKind.Expr(einner): einner  case _: sk_dummy`
        // extraction -- exactly the idiom in
        // src/compiler/20.hir/hir_lowering/statements.spl `lower_hir_stmt`
        // and src/compiler/50.mir/mir_lowering_stmts.spl `lower_stmt`.
        let src = r#"
extern fn rt_enum_discriminant(value: StmtKind) -> i64
extern fn rt_enum_payload(value: StmtKind) -> Expr

enum ExprKind:
    NilLit
    IntLit(i64)

class Expr:
    kind: ExprKind

enum StmtKind:
    Expr(Expr)
    Val(text, Expr)
    Assign(Expr, Expr)

class Stmt:
    kind: StmtKind

class HirLowering:
    symbols: [text]

impl HirLowering:
    me lower(s: Stmt) -> i64:
        val stmt_kind_value: StmtKind = s.kind
        val sk_disc: i64 = rt_enum_discriminant(stmt_kind_value)
        val sk_dummy: Expr = Expr(kind: ExprKind.NilLit)
        if sk_disc == rt_enum_discriminant(StmtKind.Val("", sk_dummy)):
            return -1
        if sk_disc == rt_enum_discriminant(StmtKind.Assign(sk_dummy, sk_dummy)):
            return -2
        if sk_disc == rt_enum_discriminant(StmtKind.Expr(sk_dummy)):
            val expr_t: Expr = match stmt_kind_value:
                case StmtKind.Expr(einner):
                    einner
                case _:
                    sk_dummy
            match expr_t.kind:
                case ExprKind.IntLit(n):
                    return n
                case _:
                    return -99
        return -100

var result_ = -1
val hl = HirLowering(symbols: [])
val s = Stmt(kind: StmtKind.Expr(Expr(kind: ExprKind.IntLit(42))))
result_ = hl.lower(s)
main = result_
"#;
        let code = run(src);
        assert_eq!(
            code, 42,
            "method-form disc-dispatch + single-arm match must extract the real payload (42), \
             not the wildcard/NilLit fallback (-99) or misroute (-100/-1/-2)"
        );
    }

    #[test]
    fn enum_variant_real_value_also_built_inside_fn_reproduces_coincidental_routing_match() {
        // Closes the loop on the documented production symptom exactly:
        // BOTH the disc-dispatch exemplar (`StmtKind.Expr(sk_dummy)`) AND the
        // "real" `stmt_kind_value` are constructed from INSIDE a function
        // (`build_stmt`, mirroring the self-hosted parser's own
        // statement-construction functions, which are never called at module
        // top-level either). Pre-fix, BOTH constructions hit the same
        // `use_bare_module_fallback` misroute, so
        // `rt_enum_discriminant(stmt_kind_value)` and
        // `rt_enum_discriminant(StmtKind.Expr(sk_dummy))` collapse to the
        // SAME not-an-enum sentinel (-1) and coincidentally compare equal --
        // disc-dispatch ROUTES into the Expr branch "successfully" for the
        // wrong reason, then the single-arm match's payload extraction fails
        // (stmt_kind_value is a `Value::Object{class:"Expr",...}`, not
        // `Value::Enum`, so `Pattern::Enum` matching falls through to
        // `case _`), returning -99 -- not the -100 misroute-never-matched
        // symptom the sibling test above shows when only the exemplar is
        // broken.
        let src = r#"
extern fn rt_enum_discriminant(value: StmtKind) -> i64

enum ExprKind:
    NilLit
    IntLit(i64)

class Expr:
    kind: ExprKind

enum StmtKind:
    Expr(Expr)
    Val(text, Expr)

class Stmt:
    kind: StmtKind

fn build_stmt(payload: i64) -> Stmt:
    val inner = Expr(kind: ExprKind.IntLit(payload))
    Stmt(kind: StmtKind.Expr(inner))

class HirLowering:
    symbols: [text]

impl HirLowering:
    me lower(s: Stmt) -> i64:
        val stmt_kind_value: StmtKind = s.kind
        val sk_disc: i64 = rt_enum_discriminant(stmt_kind_value)
        val sk_dummy: Expr = Expr(kind: ExprKind.NilLit)
        if sk_disc == rt_enum_discriminant(StmtKind.Val("", sk_dummy)):
            return -1
        if sk_disc == rt_enum_discriminant(StmtKind.Expr(sk_dummy)):
            val expr_t: Expr = match stmt_kind_value:
                case StmtKind.Expr(einner):
                    einner
                case _:
                    sk_dummy
            match expr_t.kind:
                case ExprKind.IntLit(n):
                    return n
                case _:
                    return -99
        return -100

var result_ = -1
val hl = HirLowering(symbols: [])
val s = build_stmt(42)
result_ = hl.lower(s)
main = result_
"#;
        let code = run(src);
        assert_eq!(
            code, 42,
            "real value built inside a fn (like the self-hosted parser's own statement \
             constructors) must extract the true payload (42), not -99 (coincidental-routing \
             wildcard fallback) or -100/-1"
        );
    }

    #[test]
    fn enum_variant_first_declared_payload_survives_field_access_through_fn_param() {
        // Sibling regression: a first-declared, payload-carrying enum
        // variant, read via a struct FIELD (not a fresh local) that crosses a
        // function-call boundary, then extracted with a single-arm match +
        // wildcard -- must NOT silently return the wildcard fallback.
        let src = r#"
enum StmtKind:
    Expr(i64)
    Other

class Stmt:
    kind: StmtKind

fn extract(s: Stmt) -> i64:
    val stmt_kind_value = s.kind
    match stmt_kind_value:
        case StmtKind.Expr(einner):
            einner
        case _:
            -1

var result_ = -1
val s = Stmt(kind: StmtKind.Expr(42))
result_ = extract(s)
main = result_
"#;
        let code = run(src);
        assert_eq!(
            code, 42,
            "single-arm match must extract the real payload (42), not fall to wildcard (-1)"
        );
    }

    #[test]
    fn enum_positional_pattern_unaffected() {
        // Enum variant positional patterns must continue to work.
        let src = r#"
enum Color:
    Red
    Green
    Blue(i64)

var result_ = -1
val c = Color.Blue(42)
match c:
    case Color.Blue(n):
        if n == 42:
            result_ = 0
        else:
            result_ = 2
    case _:
        result_ = 1
main = result_
"#;
        let code = run(src);
        assert_eq!(code, 0, "enum positional pattern must be unaffected by the class fix");
    }

    // --- SdnValue-style regression (hir_stmt_expr_payload_extraction_nil_2026-07-17.md,
    //     "New fresh-vs-deployed divergence" follow-up) ---
    //
    // A DIFFERENT collision site than the Wall-2 fix above: `SdnValue.Int(42)`
    // failed with "unknown static method Int on class SdnValue" whenever an
    // unrelated `struct SdnValue`/`class SdnValue` (real collisions:
    // src/compiler/70.backend/backend_types.spl and
    // src/compiler/80.driver/init.spl, neither of which defines an `Int`
    // method) is ALSO loaded into the interpreter's global `classes`/`enums`
    // registries alongside the real `enum SdnValue:` (src/lib/common/sdn/
    // value.spl). `Expr::Identifier` resolution (interpreter/expr/
    // literals.rs) checks `classes` before `enums`, so the bare identifier
    // `SdnValue` always resolves to `Value::Constructor`, routing the call to
    // `handle_constructor_methods` (interpreter_method/special/objects.rs),
    // which previously errored outright instead of falling back to
    // enum-variant construction when the requested method name is a genuine
    // variant on a same-named enum. Root-caused as a PRE-EXISTING defect
    // (identical on the 2026-07-11 deployed seed binary and a from-scratch
    // fresh build -- not a Wall-2 (b1a58671) regression: that fix's
    // `use_bare_module_fallback` gate isn't even reached here, since
    // `classes.contains_key("SdnValue")` is already true).
    //
    // Fix: `handle_constructor_methods` now falls back to enum-variant
    // construction (mirroring `Value::EnumType`'s construction arm in
    // `interpreter_method/mod.rs`) when, and only when, the class has no
    // matching static method AND a same-named enum genuinely declares the
    // requested method as a variant -- real static-method resolution is
    // never shadowed.

    #[test]
    fn sdnvalue_style_enum_variant_survives_class_name_collision_on_constructor_call() {
        // Minimal isolation of the production shape: a `struct SdnValue`
        // with only an unrelated static method (`empty`, no `Int`) collides
        // by name with `enum SdnValue: Int(i64)`. Constructing
        // `SdnValue.Int(42)` must produce the real enum variant, not an
        // "unknown static method" error and not a misrouted class instance.
        //
        // The construction happens INSIDE a plain `fn` body, matching the
        // production shape and the Wall-2 tests above: at module top level,
        // `evaluate_module_impl`'s first pass pre-registers a direct
        // `Value::EnumType` binding for "SdnValue" straight into the
        // module-level `env`, so a bare top-level `SdnValue.Int(42)` finds
        // that binding via `env.get()` before `classes`/`enums` are ever
        // consulted -- masking this bug entirely. Only a function-local
        // `env` (which does not carry that module-level binding) reaches
        // `Expr::Identifier`'s `classes`-before-`enums` fallback ordering
        // and exercises the real defect + fix.
        let src = r#"
struct SdnValue:
    data: i64

impl SdnValue:
    static fn empty() -> SdnValue:
        SdnValue(data: 0)

enum SdnValue:
    Null
    Int(i64)

fn construct_and_extract() -> i64:
    val v = SdnValue.Int(42)
    match v:
        case SdnValue.Int(n):
            n
        case _:
            -1

main = construct_and_extract()
"#;
        let code = run(src);
        assert_eq!(
            code, 42,
            "SdnValue.Int(42) constructed inside a fn body must produce the real enum variant \
             (payload 42) even though an unrelated same-named `struct SdnValue` with no `Int` \
             method is also in scope"
        );
    }

    #[test]
    fn sdnvalue_style_real_static_method_still_wins_over_colliding_enum_variant_name() {
        // Control case: when the class DOES have a real static method
        // matching the call, that method must still win -- the enum-variant
        // fallback must only activate on genuine "no matching static method"
        // failures, never shadow a real constructor/static method. Also
        // called from inside a `fn` body, for the same reason as above.
        let src = r#"
struct SdnValue:
    data: i64

impl SdnValue:
    static fn empty() -> SdnValue:
        SdnValue(data: 99)

enum SdnValue:
    Null
    Int(i64)

fn construct() -> i64:
    val v = SdnValue.empty()
    v.data

main = construct()
"#;
        let code = run(src);
        assert_eq!(
            code, 99,
            "a real static method on the class must still be called normally, not shadowed \
             by the enum-variant fallback"
        );
    }

    // --- Option pattern against a `Result` value (diagnosed, matches nothing) ---
    // doc/08_tracking/bug/option_pattern_against_result_value_matches_nothing_2026-09-19.md

    fn result_ok() -> Value {
        Value::Enum {
            enum_name: "Result".to_string(),
            variant: "Ok".to_string(),
            payload: Some(Box::new(Value::Int(1))),
        }
    }

    #[test]
    fn option_patterns_over_result_value_match_nothing_and_are_counted() {
        use std::sync::atomic::Ordering;
        let enums = HashMap::new();
        let classes = HashMap::new();
        let some = Pattern::Enum {
            name: "Option".to_string(),
            variant: "Some".to_string(),
            payload: Some(vec![Pattern::Identifier("v".to_string())]),
        };
        let none = Pattern::Enum {
            name: "Option".to_string(),
            variant: "None".to_string(),
            payload: None,
        };
        let nil = Pattern::Literal(Box::new(Expr::Nil));
        for pat in [&some, &none, &nil] {
            let before = OPTION_PATTERN_OVER_RESULT_HITS.load(Ordering::Relaxed);
            let mut bindings = HashMap::new();
            assert!(!pattern_matches(pat, &result_ok(), &mut bindings, &enums, &classes).unwrap());
            assert!(bindings.is_empty(), "an Option pattern over a Result must not bind");
            assert!(OPTION_PATTERN_OVER_RESULT_HITS.load(Ordering::Relaxed) > before);
        }
    }

    #[test]
    fn option_patterns_over_real_option_values_are_not_diagnosed() {
        use std::sync::atomic::Ordering;
        let enums = HashMap::new();
        let classes = HashMap::new();
        let nil = Pattern::Literal(Box::new(Expr::Nil));
        let before = OPTION_PATTERN_OVER_RESULT_HITS.load(Ordering::Relaxed);
        let mut bindings = HashMap::new();
        assert!(pattern_matches(&nil, &Value::Nil, &mut bindings, &enums, &classes).unwrap());
        assert_eq!(OPTION_PATTERN_OVER_RESULT_HITS.load(Ordering::Relaxed), before);
    }

    // --- bare `case Variant:` arm against a PAYLOAD-carrying variant ---
    // Bug: doc/08_tracking/bug/match_unqualified_imported_enum_variant_default_arms_2026-10-24.md
    // The bare identifier arm was required to see `payload.is_none()`, so a
    // payload variant matched no arm and the fn faulted "missing return".

    const BARE_PAYLOAD_ENUM: &str = "enum PK:\n    Comb(s: i64)\n    Clocked(d: i64)\n    Idle\n";

    #[test]
    fn bare_arm_matches_payload_variant() {
        let src = format!(
            "{BARE_PAYLOAD_ENUM}fn f(k: PK) -> i64:\n    match k:\n        case Comb: 1\n        case Clocked: 2\n        case Idle: 3\nmain = f(PK.Clocked(9)) + 10 * f(PK.Comb(1)) + 100 * f(PK.Idle)\n"
        );
        assert_eq!(run(&src), 2 + 10 + 300);
    }

    #[test]
    fn bare_arm_payload_variant_with_default_arm() {
        let src = format!(
            "{BARE_PAYLOAD_ENUM}fn f(k: PK) -> i64:\n    match k:\n        case Clocked: 2\n        case _: 7\nmain = f(PK.Clocked(9)) + 10 * f(PK.Comb(1))\n"
        );
        assert_eq!(run(&src), 2 + 70);
    }

    #[test]
    fn qualified_arm_still_matches_payload_variant() {
        let src = format!(
            "{BARE_PAYLOAD_ENUM}fn f(k: PK) -> i64:\n    match k:\n        case PK.Comb: 1\n        case PK.Clocked: 2\n        case PK.Idle: 3\nmain = f(PK.Clocked(9)) + 10 * f(PK.Comb(1))\n"
        );
        assert_eq!(run(&src), 12);
    }

    #[test]
    fn bare_arm_payload_variant_nested_in_match() {
        let src = format!(
            "{BARE_PAYLOAD_ENUM}fn f(a: PK, b: PK) -> i64:\n    match a:\n        case Comb:\n            match b:\n                case Clocked: 5\n                case _: 6\n        case _: 9\nmain = f(PK.Comb(1), PK.Clocked(2)) + 10 * f(PK.Comb(1), PK.Idle) + 100 * f(PK.Idle, PK.Idle)\n"
        );
        assert_eq!(run(&src), 5 + 60 + 900);
    }

    // --- `Value::UInt` scrutinee vs integer literal / range patterns ---
    // Bug: doc/08_tracking/bug/2026-10-30_seed_uint_scrutinee_never_matches_int_patterns.md

    fn uint(v: u64) -> Value {
        Value::UInt { value: v, width: 64 }
    }

    fn matches(pat: &Pattern, v: &Value) -> bool {
        let mut bindings = HashMap::new();
        pattern_matches(pat, v, &mut bindings, &HashMap::new(), &HashMap::new()).unwrap()
    }

    fn int_range(start: i64, end: i64, inclusive: bool) -> Pattern {
        Pattern::Range {
            start: Box::new(Expr::Integer(start)),
            end: Box::new(Expr::Integer(end)),
            inclusive,
        }
    }

    #[test]
    fn uint_scrutinee_matches_int_range_patterns_by_value() {
        assert!(matches(&int_range(1, 9, true), &uint(5)));
        assert!(matches(&int_range(1, 9, true), &uint(9)));
        assert!(!matches(&int_range(1, 9, false), &uint(9)));
        assert!(!matches(&int_range(1, 9, true), &uint(0)));
        // A negative start bound is below every UInt; the value still counts.
        assert!(matches(&int_range(-5, 5, true), &uint(3)));
        // u64::MAX is not -1: it must not fall into a range around zero.
        assert!(!matches(&int_range(-1, 0, true), &uint(u64::MAX)));
    }

    #[test]
    fn uint_scrutinee_never_matches_a_negative_int_literal() {
        let minus_one = Pattern::Literal(Box::new(Expr::Integer(-1)));
        // A narrower unsigned scrutinee never matches a negative literal. (A
        // 64-bit one compares bit patterns: see
        // `u64_scrutinee_matches_an_over_i64_max_unsuffixed_literal`.)
        assert!(!matches(&minus_one, &Value::UInt { value: 255, width: 8 }));
        let zero = Pattern::Literal(Box::new(Expr::Integer(0)));
        assert!(matches(&zero, &uint(0)));
        // A `u64`-suffixed literal above i64::MAX is lexed as its bit pattern
        // (`0xFFFF_FFFF_FFFF_FFFFu64` -> -1i64) and must still match.
        let max_u64 = Pattern::Literal(Box::new(Expr::TypedInteger(-1, simple_parser::NumericSuffix::U64)));
        assert!(matches(&max_u64, &uint(u64::MAX)));
    }

    /// seed_interp_u64_high_bit_literal_pattern_2026-11-06: `case
    /// 0x8000000000000000` is lexed as i64::MIN and must match that u64.
    #[test]
    fn u64_scrutinee_matches_an_over_i64_max_unsuffixed_literal() {
        let high_bit = Pattern::Literal(Box::new(Expr::Integer(i64::MIN)));
        assert!(matches(&high_bit, &uint(0x8000_0000_0000_0000)));
        assert!(!matches(&high_bit, &uint(5)));
        let src = "fn classify(u: u64) -> i64:\n    match u:\n        case 0x8000000000000000: 1\n        case _: 2\nfn probe() -> i64:\n    val s: u64 = 0x8000000000000000\n    classify(s) * 10 + classify(5)\nmain = probe()\n";
        assert_eq!(run(src), 12);
    }

    #[test]
    fn uint_match_end_to_end_takes_the_right_arm() {
        let src = "fn classify(u: u64) -> i64:
    match u:
        case 0: 1
        case 1..=9: 2
        case 10..100: 3
        case _: 4
main = classify(0) + 10 * classify(5) + 100 * classify(42) + 1000 * classify(1000)
";
        assert_eq!(run(src), 1 + 20 + 300 + 4000);
    }

    // --- match_on_callable_scrutinee_silently_takes_first_arm_2026-11-14 ---
    //
    // A `match` whose scrutinee is a constructor / function / type value (not
    // an enum value) used to bind the first variant-spelled arm (`case I8:`)
    // as an irrefutable binding, so the match silently answered with arm 1.
    // It must fail loudly and name the value's runtime kind instead.
    //
    // The fixtures pass the value through an UNTYPED `code(k)` parameter: a
    // `k: Kind` parameter now refuses a callable at the call boundary
    // (`reject_callable_for_enum_param`), before the match is reached, and
    // this suite pins the match-arm check itself.

    fn run_err(src: &str) -> String {
        fresh_interpreter();
        let mut parser = Parser::new(src);
        let module = parser.parse().expect("parse");
        match evaluate_module(&module.items) {
            Ok(code) => panic!("expected a runtime error, program exited with {code}"),
            Err(e) => format!("{e:?}"),
        }
    }

    #[test]
    fn match_on_constructor_value_errors_instead_of_taking_first_arm() {
        let src = "class Vec4f:\n    x: i64\nenum Kind:\n    I8\n    F32\nfn code(k) -> i64:\n    match k:\n        case I8: 1\n        case F32: 2\n        case _: 3\nmain = code(Vec4f)\n";
        let err = run_err(src);
        assert!(err.contains("can never match it"), "wrong error: {err}");
        assert!(err.contains("constructor value"), "error must name the value kind: {err}");
        assert!(err.contains("case I8"), "error must name the arm: {err}");
    }

    #[test]
    fn statement_and_val_match_on_constructor_value_error_too() {
        // Statement form (`exec_match_core`) and `val r = match` form.
        let stmt = "class Vec4f:\n    x: i64\nenum Kind:\n    I8\n    F32\nfn code(k) -> i64:\n    var r = 0\n    match k:\n        case I8:\n            r = 1\n        case F32:\n            r = 2\n    r\nmain = code(Vec4f)\n";
        let err = run_err(stmt);
        assert!(err.contains("can never match it") && err.contains("constructor value"), "wrong error: {err}");
        let val_form = "class Vec4f:\n    x: i64\nenum Kind:\n    I8\n    F32\nfn code(k) -> i64:\n    val r = match k:\n        case Kind.I8: 1\n        case _: 3\n    r\nmain = code(Vec4f)\n";
        let err = run_err(val_form);
        // The parser may lower `Kind.I8` to an unqualified variant pattern, so
        // only the variant name is asserted.
        assert!(err.contains("can never match it") && err.contains("I8:"), "wrong error: {err}");
    }

    #[test]
    fn earlier_binder_or_wildcard_arm_still_wins_over_callable() {
        let src = "enum Kind:\n    I8\n    F32\nfn helper() -> i64:\n    7\nfn code(k) -> i64:\n    match k:\n        case _: 5\n        case I8: 1\nmain = code(helper)\n";
        assert_eq!(run(src), 5);
    }

    #[test]
    fn match_on_function_value_errors_instead_of_taking_first_arm() {
        let src = "enum Kind:\n    I8\n    F32\nfn helper() -> i64:\n    1\nfn code(k) -> i64:\n    match k:\n        case I8: 1\n        case F32: 2\nmain = code(helper)\n";
        let err = run_err(src);
        assert!(err.contains("can never match it"), "wrong error: {err}");
        assert!(err.contains("function value"), "error must name the value kind: {err}");
    }

    #[test]
    fn variant_spelled_arms_against_callables_refuse_directly() {
        let enums = HashMap::new();
        let classes = HashMap::new();
        let pattern = Pattern::Identifier("I8".to_string());
        for value in [
            Value::Constructor { class_name: "Vec4f".to_string() },
            Value::EnumType { enum_name: "Kind".to_string() },
            Value::EnumVariantConstructor {
                enum_name: "Kind".to_string(),
                variant_name: "Wrap".to_string(),
            },
        ] {
            let mut bindings = HashMap::new();
            let got = match_arm_matches(&pattern, &value, &mut bindings, &enums, &classes);
            assert!(got.is_err(), "`case I8:` over {} must be refused", value.type_name());
            assert!(bindings.is_empty());
        }
        let ctor = Value::Constructor { class_name: "Vec4f".to_string() };
        // `case I8 | F32:` and a qualified `case Kind.I8:` are refused too.
        let or_pat = Pattern::Or(vec![Pattern::Identifier("I8".to_string()), Pattern::Identifier("F32".to_string())]);
        let qualified = Pattern::Enum { name: "Kind".to_string(), variant: "I8".to_string(), payload: None };
        for p in [&or_pat, &qualified] {
            let mut bindings = HashMap::new();
            assert!(match_arm_matches(p, &ctor, &mut bindings, &enums, &classes).is_err());
        }
        // Controls: lowercase binders and `_` still match a callable, `case
        // Some(f):` keeps the flat-Option binding, a capitalized arm over plain
        // data (`case WS_OPCODE_TEXT:` on an i64) still binds, and the shared
        // binder `pattern_matches` (`val Handler = some_fn`) is unchanged.
        let mut bindings = HashMap::new();
        assert!(match_arm_matches(&Pattern::Identifier("f".to_string()), &ctor, &mut bindings, &enums, &classes).unwrap());
        assert!(match_arm_matches(&Pattern::Wildcard, &ctor, &mut bindings, &enums, &classes).unwrap());
        let or_catch_all = Pattern::Or(vec![Pattern::Wildcard, Pattern::Identifier("I8".to_string())]);
        assert!(match_arm_matches(&or_catch_all, &ctor, &mut bindings, &enums, &classes).unwrap());
        let or_binder = Pattern::Or(vec![Pattern::Identifier("I8".to_string()), Pattern::Identifier("f".to_string())]);
        assert!(match_arm_matches(&or_binder, &ctor, &mut bindings, &enums, &classes).unwrap());
        let some_f = Pattern::Enum {
            name: "Option".to_string(),
            variant: "Some".to_string(),
            payload: Some(vec![Pattern::Identifier("f".to_string())]),
        };
        assert!(match_arm_matches(&some_f, &ctor, &mut bindings, &enums, &classes).unwrap());
        // An unknown capitalized arm over plain data (`case I8:` on an i64 when `I8` is
        // not a declared constant) is now refused instead of silently binding every value
        // (seed_match_arm_named_constant_takes_every_value_2026-12-25).
        assert!(match_arm_matches(&pattern, &Value::Int(2), &mut bindings, &enums, &classes).is_err());
        assert!(pattern_matches(&Pattern::Identifier("Handler".to_string()), &ctor, &mut bindings, &enums, &classes).unwrap());
    }

    // Residual: a variant-spelled SUB-pattern over a callable payload
    // (`case W(I8):` on `W(Vec4f)`) bound it silently.
    #[test]
    fn nested_variant_sub_pattern_over_callable_payload_is_refused() {
        let enums = HashMap::new();
        let classes = HashMap::new();
        let ctor = Value::Constructor { class_name: "Vec4f".to_string() };
        let wrapped = Value::Enum {
            enum_name: "Wrap".to_string(),
            variant: "W".to_string(),
            payload: Some(Box::new(ctor.clone())),
        };
        let w = |p: Pattern| Pattern::Enum { name: "_".to_string(), variant: "W".to_string(), payload: Some(vec![p]) };
        let some = |p: Pattern| Pattern::Enum { name: "Option".to_string(), variant: "Some".to_string(), payload: Some(vec![p]) };
        let i8 = || Pattern::Identifier("I8".to_string());
        let qualified = Pattern::Enum { name: "Kind".to_string(), variant: "I8".to_string(), payload: None };
        for (pattern, value) in [
            (w(i8()), &wrapped),
            (w(qualified), &wrapped),
            (some(i8()), &ctor),
            (Pattern::Tuple(vec![i8(), Pattern::Wildcard]), &Value::Tuple(vec![ctor.clone(), Value::Int(1)])),
        ] {
            let mut bindings = HashMap::new();
            let err = match_arm_matches(&pattern, value, &mut bindings, &enums, &classes).unwrap_err();
            assert!(format!("{err:?}").contains("sub-pattern `"), "{err:?}");
            assert!(bindings.is_empty());
        }
        // A matching alternative still wins; binders still bind.
        for pattern in [
            w(Pattern::Or(vec![i8(), Pattern::Identifier("f".to_string())])),
            Pattern::Or(vec![w(i8()), Pattern::Wildcard]),
            w(Pattern::Identifier("f".to_string())),
        ] {
            let mut bindings = HashMap::new();
            assert!(match_arm_matches(&pattern, &wrapped, &mut bindings, &enums, &classes).unwrap());
        }
        // `case (W(I8) | W(f), 0):` on `(W(Vec4f), 1)`: the matching `W(f)`
        // drops the `I8` refusal, so the arm is a plain miss, not an error.
        let or_then_miss = Pattern::Tuple(vec![
            Pattern::Or(vec![w(i8()), w(Pattern::Identifier("f".to_string()))]),
            Pattern::Literal(Box::new(Expr::Integer(0))),
        ]);
        let pair = Value::Tuple(vec![wrapped.clone(), Value::Int(1)]);
        let mut bindings = HashMap::new();
        assert!(!match_arm_matches(&or_then_miss, &pair, &mut bindings, &enums, &classes).unwrap());
        // Outside a match arm (`val`/`if val` destructuring) nothing changes,
        // and the arm mode does not leak out of `match_arm_matches`.
        let mut bindings = HashMap::new();
        assert!(pattern_matches(&w(i8()), &wrapped, &mut bindings, &enums, &classes).unwrap());
        assert!(matches!(bindings.get("I8"), Some(Value::Constructor { .. })));
        assert!(!super::MATCH_ARM_MODE.with(|m| m.get()));
    }

    // JIT residual of the same bug, interpreter twin: a callable bound to a
    // `Kind` / `Kind?` parameter is refused at the call boundary. Without it,
    // `case Some(I8):` over a `Kind?` parameter matched a constructor silently
    // (printed "i8", rc 0), and every non-strict JIT run that falls back to
    // the interpreter inherited that.
    #[test]
    fn callable_bound_to_enum_parameter_is_refused_at_the_call() {
        let decls = "class Vec4f:\n    x: i64\nenum Kind:\n    I8\n    F32\nfn helper() -> i64:\n    1\n";
        for (callee, call, kind) in [
            ("fn code(k: Kind) -> i64:\n    match k:\n        case _: 3\n", "code(Vec4f)", "constructor value"),
            ("fn code(k: Kind) -> i64:\n    match k:\n        case _: 3\n", "code(helper)", "function value"),
            ("fn code(k: Kind?) -> i64:\n    match k:\n        case Some(I8): 1\n        case _: 3\n", "code(Vec4f)", "constructor value"),
            ("fn code(k: Kind) -> i64:\n    match k:\n        case _: 3\n", "code(k: Vec4f)", "constructor value"),
        ] {
            let err = run_err(&format!("{decls}{callee}main = {call}\n"));
            assert!(
                err.contains("is declared as enum `Kind`") && err.contains(kind) && err.contains("parameter 'k'"),
                "wrong error for {call}: {err}"
            );
        }
        // Typed `val` twin: `val k: Kind? = Vec4f` then `case Some(I8):`
        // answered 1 silently.
        let err = run_err(&format!(
            "{decls}fn code() -> i64:\n    val k: Kind? = Vec4f\n    match k:\n        case Some(I8): 1\n        case _: 3\nmain = code()\n"
        ));
        assert!(
            err.contains("binding `k`") && err.contains("is declared as enum `Kind`") && err.contains("constructor value"),
            "wrong error for typed val: {err}"
        );
        // Controls: a real variant into `Kind` and `Kind?`, and a function
        // into a fn-typed parameter, still bind.
        let fns = "fn code(k: Kind) -> i64:\n    match k:\n        case I8: 1\n        case _: 3\nfn opt(k: Kind?) -> i64:\n    match k:\n        case _: 30\nfn apply(f: fn() -> i64) -> i64:\n    f()\n";
        assert_eq!(run(&format!("{decls}{fns}main = code(Kind.I8)\n")), 1);
        assert_eq!(run(&format!("{decls}{fns}main = code(Kind.F32)\n")), 3);
        assert_eq!(run(&format!("{decls}{fns}main = opt(Kind.F32)\n")), 30);
        assert_eq!(run(&format!("{decls}{fns}main = 100 * apply(helper)\n")), 100);
    }

    // --- optional_enum_some_variant_match_engine_divergence_2026-11-14 ---

    // The `main = expr` harness used to take `case _:` for a real `Kind.I8`
    // while `simple run` of the same source answered the `I8` arm. Cause: `run`
    // reused the thread's interpreter state, so an earlier snippet's
    // `fn code(...)` (here: one with only `case _: 3`) answered the call. The
    // CLI evaluates one module per process and never saw it.
    #[test]
    fn harness_real_enum_value_takes_its_variant_arm() {
        let decls = "enum Kind:\n    I8\n    F32\n";
        let stale = "fn code(k: Kind) -> i64:\n    match k:\n        case _: 3\n";
        assert_eq!(run(&format!("{decls}{stale}main = code(Kind.I8)\n")), 3);
        let untyped = "fn code(k) -> i64:\n    match k:\n        case I8: 1\n        case F32: 2\n        case _: 3\n";
        let typed = "fn code(k: Kind) -> i64:\n    match k:\n        case I8: 1\n        case F32: 2\n        case _: 3\n";
        for callee in [untyped, typed] {
            assert_eq!(run(&format!("{decls}{callee}main = code(Kind.I8)\n")), 1, "{callee}");
            assert_eq!(run(&format!("{decls}{callee}main = code(Kind.F32)\n")), 2, "{callee}");
        }
    }

    // A `Kind?` slot holding a bare `Kind` value is its own `Some` payload,
    // exactly like a bare scalar in a `T?` slot.
    #[test]
    fn some_variant_pattern_looks_through_a_bare_enum_in_an_optional_slot() {
        let decls = "enum Kind:\n    I8\n    F32\n    Wrap(i64)\n";
        let opt = "fn opt(k: Kind?) -> i64:\n    match k:\n        case Some(I8): 1\n        case Some(F32): 2\n        case Some(Wrap(n)): 10 + n\n        case None: 4\n        case _: 5\n";
        for (call, want) in [("opt(Kind.F32)", 2), ("opt(Kind.I8)", 1), ("opt(Kind.Wrap(7))", 17), ("opt(nil)", 4), ("opt(Some(Kind.F32))", 2)] {
            assert_eq!(run(&format!("{decls}{opt}main = {call}\n")), want, "{call}");
        }
        let binder = "fn b(k: Kind?) -> i64:\n    match k:\n        case Some(x): 1\n        case _: 5\n";
        assert_eq!(run(&format!("{decls}{binder}main = b(Kind.F32)\n")), 1);
        assert_eq!(run(&format!("{decls}{binder}main = b(nil)\n")), 5);
    }

    // Guards: a user enum that declares its own `Some` keeps name-keyed
    // matching (its other variants never match `case Some(x):`), and Result /
    // None / nil never match `Some`.
    #[test]
    fn some_pattern_look_through_keeps_its_guards() {
        let own_some = "enum Opt:\n    Some(i64)\n    None\nfn f(o: Opt) -> i64:\n    match o:\n        case Some(x): x\n        case _: 99\n";
        assert_eq!(run(&format!("{own_some}main = f(Opt.None)\n")), 99);
        assert_eq!(run(&format!("{own_some}main = f(Opt.Some(7))\n")), 7);
        let none_some = "fn f(o) -> i64:\n    match o:\n        case Some(x): 1\n        case _: 5\n";
        assert_eq!(run(&format!("{none_some}main = f(None)\n")), 5);
        assert_eq!(run(&format!("{none_some}main = f(nil)\n")), 5);
        assert_eq!(run(&format!("{none_some}main = f(Ok(1))\n")), 5);
        assert_eq!(run(&format!("{none_some}main = f(Err(1))\n")), 5);
    }

    // --- seed_interp_enum_pattern_binds_foreign_variant_2026-12-17 ---

    #[test]
    fn struct_pattern_matches_despite_foreign_enum_variant_with_same_name() {
        let src = r#"
enum Foreign:
    BlockId(i64)

struct BlockId:
    id: i64

fn extract(b: BlockId) -> i64:
    match b:
        case BlockId(x): x
        case _: -1

main = extract(BlockId(id: 3)) - 3
"#;
        assert_eq!(run(src), 0);
    }

    #[test]
    fn enum_pattern_still_matches_foreign_variant_when_struct_shares_name() {
        let src = r#"
enum Foreign:
    BlockId(i64)

struct BlockId:
    id: i64

fn extract_unqualified(e: Foreign) -> i64:
    match e:
        case BlockId(x): x
        case _: -1

fn extract_qualified(e: Foreign) -> i64:
    match e:
        case Foreign.BlockId(x): x
        case _: -1

main = (extract_unqualified(Foreign.BlockId(7)) - 7) + (extract_qualified(Foreign.BlockId(7)) - 7)
"#;
        assert_eq!(run(src), 0);
    }

    #[test]
    fn multi_field_struct_positional_destructuring_despite_foreign_enum_variant() {
        let src = r#"
enum Foreign:
    Pair(i64, i64)

struct Pair:
    left: i64
    right: i64

fn from_struct(p: Pair) -> i64:
    match p:
        case Pair(a, b): a * 100 + b
        case _: -1

fn from_enum(e: Foreign) -> i64:
    match e:
        case Pair(a, b): a * 100 + b
        case _: -1

main = (from_struct(Pair(left: 10, right: 20)) - 1020) + (from_enum(Foreign.Pair(10, 20)) - 1020)
"#;
        assert_eq!(run(src), 0);
    }

    #[test]
    fn unit_struct_and_unit_enum_variant_preserve_distinct_matching() {
        let src = r#"
enum Foreign:
    UnitTag

struct UnitTag:
    pass

fn from_struct(u: UnitTag) -> i64:
    match u:
        case UnitTag(): 1
        case _: -1

fn from_enum(e: Foreign) -> i64:
    match e:
        case UnitTag: 2
        case _: -1

main = (from_struct(UnitTag()) - 1) + (from_enum(Foreign.UnitTag) - 2)
"#;
        assert_eq!(run(src), 0);
    }

    #[test]
    fn owner_flattened_struct_pattern_matches_despite_shared_class_and_foreign_enum() {
        use std::sync::Arc;
        use simple_parser::ast::{Attribute, Node};

        fresh_interpreter();
        let owner_a = crate::interpreter::normalize_path_key(std::path::Path::new("/probe/block_owner_a.spl"))
            .to_string_lossy()
            .into_owned();
        let owner_b = crate::interpreter::normalize_path_key(std::path::Path::new("/probe/block_owner_b.spl"))
            .to_string_lossy()
            .into_owned();
        let owner_a = owner_a.as_str();
        let owner_b = owner_b.as_str();

        let parse_struct_as_class = |src: &str, owner: &str, mangled: &str| {
            let module = Parser::new(src).parse().expect("parse struct");
            let s = module
                .items
                .into_iter()
                .find_map(|n| match n {
                    Node::Struct(s) => Some(s),
                    _ => None,
                })
                .expect("struct");
            let mut c = crate::interpreter::core_types::struct_def_to_class_def(&s);
            c.name = mangled.to_string();
            c.attributes.push(Attribute {
                span: c.span,
                name: format!("{}{owner}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX),
                value: None,
                args: None,
                named_args: None,
            });
            Arc::new(c)
        };

        let mangled_a = crate::interpreter::flatten_owner_mangled_name(owner_a, "BlockId");
        let mangled_b = crate::interpreter::flatten_owner_mangled_name(owner_b, "BlockId");
        let def_a = parse_struct_as_class("struct BlockId:\n    id: i64\n", owner_a, &mangled_a);
        let def_b = parse_struct_as_class("struct BlockId:\n    other_id: i64\n", owner_b, &mangled_b);
        crate::interpreter::record_flattened_owner_class(&def_a);
        crate::interpreter::record_flattened_owner_class(&def_b);

        let foreign_enum = Parser::new("enum Foreign:\n    BlockId(i64)\n")
            .parse()
            .expect("parse enum")
            .items
            .into_iter()
            .find_map(|n| match n {
                Node::Enum(e) => Some(Arc::new(e)),
                _ => None,
            })
            .expect("enum");
        let mut enums = HashMap::new();
        enums.insert("Foreign".to_string(), foreign_enum);
        let classes = HashMap::new();

        let pat = Pattern::Enum {
            name: "_".to_string(),
            variant: "BlockId".to_string(),
            payload: Some(vec![Pattern::Identifier("x".to_string())]),
        };

        let mut fields_a = HashMap::new();
        fields_a.insert("id".to_string(), Value::Int(3));
        let obj_a = Value::Object {
            class: mangled_a.clone(),
            fields: Arc::new(fields_a.clone()),
        };
        let inst_a = Value::ClassInstance(Arc::new(crate::value::ClassInstance::new(
            mangled_a.clone(),
            fields_a,
        )));

        let mut fields_b = HashMap::new();
        fields_b.insert("other_id".to_string(), Value::Int(9));
        let obj_b = Value::Object {
            class: mangled_b,
            fields: Arc::new(fields_b),
        };

        let enum_val = Value::Enum {
            enum_name: "Foreign".to_string(),
            variant: "BlockId".to_string(),
            payload: Some(Box::new(Value::Int(7))),
        };

        crate::interpreter::with_exec_owner(Some(Arc::from(owner_a)), || {
            let mut bindings = HashMap::new();
            assert!(
                pattern_matches(&pat, &obj_a, &mut bindings, &enums, &classes).unwrap(),
                "owner-flattened BlockId Value::Object must match `case BlockId(x):` in owner_a"
            );
            assert_eq!(bindings.get("x"), Some(&Value::Int(3)));

            let mut inst_bindings = HashMap::new();
            assert!(
                pattern_matches(&pat, &inst_a, &mut inst_bindings, &enums, &classes).unwrap(),
                "owner-flattened BlockId Value::ClassInstance must match `case BlockId(x):` in owner_a"
            );
            assert_eq!(inst_bindings.get("x"), Some(&Value::Int(3)));

            let mut wrong_owner_bindings = HashMap::new();
            assert!(
                !pattern_matches(&pat, &obj_b, &mut wrong_owner_bindings, &enums, &classes).unwrap(),
                "foreign owner_b BlockId must NOT match `case BlockId(x):` in owner_a"
            );

            let mut enum_bindings = HashMap::new();
            assert!(
                pattern_matches(&pat, &enum_val, &mut enum_bindings, &enums, &classes).unwrap(),
                "Foreign.BlockId(7) must still match `case BlockId(x):`"
            );
            assert_eq!(enum_bindings.get("x"), Some(&Value::Int(7)));

            let paths = super::pattern_subject_binding_paths(&pat, &obj_a, &classes);
            assert!(
                paths.len() == 1
                    && paths[0].0 == "x"
                    && matches!(
                        paths[0].1.as_slice(),
                        [crate::interpreter::place::SubjectStep::Field(f)] if f == "id"
                    ),
                "expected field `id` alias path for owner-flattened BlockId"
            );
        });
    }

    #[test]
    fn literal_and_range_patterns_unwrap_option_some_and_reject_none() {
        let enums = super::Enums::new();
        let classes = super::Classes::new();
        let mut bindings = HashMap::new();

        let pat_3 = Pattern::Literal(Box::new(Expr::Integer(3)));
        let pat_hi = Pattern::Literal(Box::new(Expr::String("hi".to_string())));
        let pat_true = Pattern::Literal(Box::new(Expr::Bool(true)));
        let pat_false = Pattern::Literal(Box::new(Expr::Bool(false)));
        let pat_nil = Pattern::Literal(Box::new(Expr::Nil));
        let pat_range = Pattern::Range {
            start: Box::new(Expr::Integer(1)),
            end: Box::new(Expr::Integer(5)),
            inclusive: true,
        };

        let some_3 = Value::some(Value::Int(3));
        let some_3_u8 = Value::some(Value::UInt { value: 3, width: 8 });
        let some_0 = Value::some(Value::Int(0));
        let some_hi = Value::some(Value::text("hi"));
        let some_true = Value::some(Value::Bool(true));
        let some_false = Value::some(Value::Bool(false));
        let opt_none = Value::none();

        assert!(pattern_matches(&pat_3, &some_3, &mut bindings, &enums, &classes).unwrap());
        assert!(pattern_matches(&pat_3, &some_3_u8, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_3, &some_0, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_3, &opt_none, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_3, &Value::Nil, &mut bindings, &enums, &classes).unwrap());

        assert!(pattern_matches(&pat_hi, &some_hi, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_hi, &opt_none, &mut bindings, &enums, &classes).unwrap());

        assert!(pattern_matches(&pat_true, &some_true, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_true, &some_false, &mut bindings, &enums, &classes).unwrap());
        assert!(pattern_matches(&pat_false, &some_false, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_false, &opt_none, &mut bindings, &enums, &classes).unwrap());

        assert!(pattern_matches(&pat_nil, &opt_none, &mut bindings, &enums, &classes).unwrap());
        assert!(pattern_matches(&pat_nil, &Value::Nil, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_nil, &some_3, &mut bindings, &enums, &classes).unwrap());

        assert!(pattern_matches(&pat_range, &some_3, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_range, &some_0, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_range, &opt_none, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_range, &Value::Nil, &mut bindings, &enums, &classes).unwrap());
    }

    #[test]
    fn ok_err_patterns_unwrap_single_option_some_and_reject_none_and_nested_option() {
        let enums = super::Enums::new();
        let classes = super::Classes::new();

        let pat_ok = Pattern::Enum {
            name: "Result".to_string(),
            variant: "Ok".to_string(),
            payload: Some(vec![Pattern::Identifier("v".to_string())]),
        };
        let pat_err = Pattern::Enum {
            name: "Result".to_string(),
            variant: "Err".to_string(),
            payload: Some(vec![Pattern::Identifier("e".to_string())]),
        };
        let pat_none = Pattern::Enum {
            name: "Option".to_string(),
            variant: "None".to_string(),
            payload: None,
        };

        let some_ok = Value::some(Value::Enum {
            enum_name: "Result".to_string(),
            variant: "Ok".to_string(),
            payload: Some(Box::new(Value::Int(11))),
        });
        let some_err = Value::some(Value::Enum {
            enum_name: "Result".to_string(),
            variant: "Err".to_string(),
            payload: Some(Box::new(Value::text("bad"))),
        });
        let opt_none = Value::none();
        let some_none = Value::some(Value::none());
        let some_some_ok = Value::some(some_ok.clone());

        let mut bindings = HashMap::new();
        assert!(pattern_matches(&pat_ok, &some_ok, &mut bindings, &enums, &classes).unwrap());
        assert_eq!(bindings.get("v"), Some(&Value::Int(11)));

        bindings.clear();
        assert!(!pattern_matches(&pat_err, &some_ok, &mut bindings, &enums, &classes).unwrap());
        assert!(bindings.is_empty());

        bindings.clear();
        assert!(!pattern_matches(&pat_ok, &some_err, &mut bindings, &enums, &classes).unwrap());
        assert!(bindings.is_empty());

        bindings.clear();
        assert!(pattern_matches(&pat_err, &some_err, &mut bindings, &enums, &classes).unwrap());
        assert_eq!(bindings.get("e"), Some(&Value::text("bad")));

        bindings.clear();
        assert!(!pattern_matches(&pat_ok, &opt_none, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_err, &opt_none, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_ok, &Value::Nil, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_err, &Value::Nil, &mut bindings, &enums, &classes).unwrap());

        // Option<Option<T>>: Some(None) does not match outer None, and double-wrapped
        // Some(Some(Ok(11))) does not unwrap two Option layers.
        bindings.clear();
        assert!(!pattern_matches(&pat_none, &some_none, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_ok, &some_none, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_err, &some_none, &mut bindings, &enums, &classes).unwrap());
        assert!(!pattern_matches(&pat_ok, &some_some_ok, &mut bindings, &enums, &classes).unwrap());
    }
}
