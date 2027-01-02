// Call expression evaluation (main dispatcher)

pub(crate) mod bdd;
mod block_execution;
mod builtins;
mod core;
pub(crate) use core::arg_binding::present_value_as_bool_arg;
pub(crate) use core::arg_binding::reject_callable_for_enum_param;
pub(crate) use core::arg_binding::non_bool_literal_arg_kind;
pub(crate) use core::aop_runtime;
mod mock;

// Re-export public items
pub use bdd::{clear_bdd_state, get_blocked_test_count, get_ignored_tests, get_test_results, record_external_test_result};
pub use core::clear_class_instantiation_state;
pub(crate) use bdd::{
    eval_cmp_on_values, exec_block_value, finish_bare_expect_statement, finish_bdd_matcher, push_bdd_failure,
    BDD_AFTER_ALL, BDD_AFTER_EACH, BDD_BEFORE_EACH, BDD_CONTEXT_DEFS, BDD_COUNTS, BDD_EXPECT_FAILED,
    BDD_EXPECT_PROVISIONAL, BDD_EXPECT_SEQ, BDD_FAILURE_MSG, BDD_INDENT, BDD_LAZY_VALUES, BDD_MATCHER_COUNT,
    BDD_MATCHER_RAN, BDD_INSIDE_IT, BDD_PROVISIONAL_MSG, BDD_PROVISIONAL_SEQ, BDD_SHARED_EXAMPLES,
};
pub(crate) use core::{
    bind_args, bind_args_with_injected, bind_args_with_values, bind_args_with_values_named, name_callee,
    reject_accessor_args, reject_accessor_payload, stop_absent_accessor, reject_typed_literal_args_for_slice, reject_typed_literal_args_with_self,
    captured_env_with_live_globals, evaluate_default, with_definition_env,
    exec_function,
    exec_function_with_captured_env, exec_function_with_values,
    exec_function_with_values_and_self, exec_function_with_values_and_writeback, evaluate_arguments_with_places, evaluate_arguments_with_places_for_candidates, exec_ufcs_function_with_values, exec_lambda, write_back_borrow_arguments, execute_function_body,
    instantiate_class, instantiate_class_with_def, noinit_named_type_default, publish_and_repoint, publish_before_block_clone,
    publish_live_bound_globals, refresh_live_bound_globals, sync_live_bound_globals, sync_owned_captured_globals,
    ProceedContext, IN_NEW_METHOD,
};
pub(crate) use core::function_exec::{merge_shared_collection_fields, write_back_method_identifier_arg, plain_method_value_receiver, publish_method_receiver, note_receiver_field_replacement, clear_plain_method_self_writes, take_param_forwards, note_forwarded_replacements, forward_receiver_replacements, return_type_unwraps_option_some};
pub(crate) use core::bitfield_support::instantiate_bitfield_from_args;

use std::sync::Arc;
use std::borrow::Borrow;
use std::io::Write;
use std::path::Path;
use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::{
    call_extern_function, dispatch_context_method, evaluate_expr, BUILTIN_CHANNEL, CONTEXT_OBJECT, EXTERN_FUNCTIONS,
    CLASS_OVERLOADS, FUNCTION_OVERLOADS, GLOBAL_ENUMS, GLOBAL_IMPL_METHODS, BITFIELDS, CURRENT_EXEC_MODULE,
    FUNCTION_MODULE_OWNER, TRAIT_IMPLS,
};
use crate::interpreter::module_cache::MODULE_CLASSES_CACHE;
use crate::runtime_profile;
use crate::value::*;
use simple_parser::ast::{Argument, ClassDef, EnumDef, Expr, FunctionDef, Type};
use std::collections::HashMap;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

const METHOD_SELF: &str = "self";

fn enum_variant_arity_error(enum_name: &str, variant_name: &str, expected: usize, actual: usize) -> CompileError {
    let ctx = ErrorContext::new()
        .with_code(codes::ARGUMENT_COUNT_MISMATCH)
        .with_help(format!("pass exactly {expected} payload argument(s)"));
    CompileError::semantic_with_context(
        format!(
            "enum construction `{enum_name}.{variant_name}`: payload arity mismatch: expected {expected}, got {actual}"
        ),
        ctx,
    )
}

/// Apply an unapplied payload variant (`Kind.Pay`, or `X.Pay` out of a
/// `mod X:` dict) to its arguments: arity check, then one payload value or a
/// tuple of them.
pub(crate) fn construct_enum_variant(
    enum_name: String,
    variant_name: String,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let enum_def = crate::interpreter::owner_module_enum(&enum_name)
        .or_else(|| enums.get(&enum_name).cloned())
        .or_else(|| crate::interpreter::BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().get(&enum_name).cloned()))
        .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(&enum_name).cloned()));
    if let Some(enum_def) = &enum_def {
        validate_enum_variant_arity(enum_def, &variant_name, args.len())?;
        reject_accessor_payload(enum_def, &variant_name, args, env, functions, classes, enums)?;
    }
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
        let vals = match &enum_def {
            Some(enum_def) => bind_enum_payload(enum_def, &variant_name, args, vals?)?,
            None => vals?,
        };
        Some(Box::new(Value::Tuple(vals)))
    };
    Ok(Value::Enum {
        enum_name,
        variant: variant_name,
        payload,
    })
}

/// Payload values in declared field order. `values` are the arguments in
/// written order, already evaluated and counted; a named one goes to the field
/// of that name (`Shape.Rect(h: 9, w: 2)`), the others fill the remaining
/// fields in order, as in a function call. A single value has one place, and a
/// variant with unnamed fields has no names to bind: both stay as written.
pub(crate) fn bind_enum_payload(
    enum_def: &EnumDef,
    variant_name: &str,
    args: &[Argument],
    values: Vec<Value>,
) -> Result<Vec<Value>, CompileError> {
    if values.len() < 2 || args.iter().all(|arg| arg.name.is_none()) {
        return Ok(values);
    }
    let fields = enum_def
        .variants
        .iter()
        .find(|variant| variant.name == variant_name)
        .and_then(|variant| variant.fields.as_ref());
    let names = fields.and_then(|fields| fields.iter().map(|f| f.name.as_deref()).collect::<Option<Vec<_>>>());
    let Some(names) = names else {
        return Ok(values);
    };
    let refuse = |problem: String| {
        let ctx = ErrorContext::new()
            .with_code(codes::UNDEFINED_VARIABLE)
            .with_help(format!("the fields are: {}", names.join(", ")));
        CompileError::semantic_with_context(
            format!("enum construction `{}.{variant_name}`: {problem}", enum_def.name),
            ctx,
        )
    };
    let mut slots: Vec<Option<Value>> = vec![None; names.len()];
    let mut positional = Vec::new();
    for (arg, value) in args.iter().zip(values) {
        let Some(name) = arg.name.as_deref() else {
            positional.push(value);
            continue;
        };
        let index = names
            .iter()
            .position(|field| *field == name)
            .ok_or_else(|| refuse(format!("unknown argument '{name}'")))?;
        if slots[index].replace(value).is_some() {
            return Err(refuse(format!("argument '{name}' is given twice")));
        }
    }
    let mut positional = positional.into_iter();
    slots
        .into_iter()
        .map(|slot| slot.or_else(|| positional.next()))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| refuse("a field has no argument".to_string()))
}

pub(crate) fn validate_enum_variant_arity(
    enum_def: &EnumDef,
    variant_name: &str,
    actual: usize,
) -> Result<(), CompileError> {
    let Some(variant) = enum_def.variants.iter().find(|variant| variant.name == variant_name) else {
        return Ok(());
    };
    let expected = variant.fields.as_ref().map_or(0, Vec::len);
    if actual == expected {
        return Ok(());
    }
    Err(enum_variant_arity_error(&enum_def.name, variant_name, expected, actual))
}

/// Cached `SIMPLE_DEBUG_OVERLOAD_SELECT` flag. This is read on the hot overload-
/// resolution path (per candidate, per param, and recursively per array element),
/// where calling `std::env::var_os` every time is pathologically slow — it locks
/// the process environment and allocates on each call, which stalled interpreted
/// native-build for minutes. The flag never changes during a run, so read it once.
fn debug_overload_select() -> bool {
    use std::sync::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("SIMPLE_DEBUG_OVERLOAD_SELECT").is_some())
}

/// Cached `SIMPLE_DEBUG_DUPDISPATCH` flag -- level-gated diagnostics for
/// cross-module duplicate-name dispatch (default off, zero cost when unset).
fn debug_dupdispatch() -> bool {
    use std::sync::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("SIMPLE_DEBUG_DUPDISPATCH").is_some())
}

fn value_type_matches_name(value: &Value, expected: &str) -> bool {
    let matched = expected == "Any"
        || value.type_name() == expected
        || value.matches_type(expected)
        || matches!((value, expected), (Value::Str(_), "text"))
        // A concrete object's class name never equals a TRAIT-typed parameter's
        // name verbatim (`fn run(h: ScreenHost)` called with a `Screen2dHost`
        // that does `impl ScreenHost for Screen2dHost`). Fall back to
        // TRAIT_IMPLS so trait-typed params accept any concrete type that
        // implements the trait — the same fallback
        // interpreter_method/special/objects.rs applies to trait-typed
        // constructor params (fat32_core_lfn_static_new_trait_param_2026-07-20).
        // Without it, EVERY overloaded free function with a trait-typed
        // parameter failed overload scoring with "no caller-authorized
        // overload ... matches the supplied arguments".
        || match value.aggregate_class() {
            Some(class) => TRAIT_IMPLS
                .with(|cell| cell.borrow().contains_key(&(expected.to_string(), class.to_string()))),
            None => false,
        };
    if debug_overload_select() {
        println!(
            "[type-match] expected={expected} runtime={} class={:?} display={} matched={matched}",
            value.type_name(),
            value.aggregate_class(),
            value.to_display_string()
        );
    }
    matched
}

/// UFCS receiver gate: may `recv` be bound as `func`'s first argument?
///
/// `x.m()` falls back to a free `fn m(p0, ..)` found by NAME only, so an
/// integer receiver used to bind to `to_hex(color: Color)` and fail later with
/// "undefined field 'r'" (ufcs_to_hex_resolves_color_free_fn_2026-12-03.md).
/// A primitive receiver (int/float/bool/text) is rejected when `p0` is
/// declared as a class/struct or enum it is not; every other shape (untyped,
/// generic, trait, alias, aggregate receiver) is accepted unchanged, so the
/// gate only removes bindings that cannot type-check.
pub(crate) fn ufcs_receiver_accepted(
    func: &FunctionDef,
    recv: &Value,
    classes: &HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
) -> bool {
    if !matches!(
        recv,
        Value::Int(_) | Value::UInt { .. } | Value::Float(_) | Value::Float32(_) | Value::Bool(_) | Value::Str(_)
    ) {
        return true;
    }
    let Some(Type::Simple(name) | Type::Generic { name, .. }) = func.params.first().and_then(|p| p.ty.as_ref()) else {
        return true;
    };
    if func.generic_params.iter().any(|g| g == name) {
        return true;
    }
    if !classes.contains_key(name.as_str()) && !enums.contains_key(name.as_str()) {
        return true;
    }
    value_type_matches_name(recv, name)
}

fn value_matches_type(value: &Value, ty: &Type) -> bool {
    match ty {
        Type::Simple(name) | Type::Generic { name, .. } => value_type_matches_name(value, name),
        Type::Array { element, .. } => match value {
            // Overload scoring runs this per candidate, per call. Simple arrays
            // are homogeneous (every element of a `[T]` value shares element
            // type), so the first element is representative — testing it is
            // equivalent to testing all of them, and an empty array matches any
            // element type exactly as `.all()` over an empty slice did (true).
            // The old exhaustive `items.iter().all(..)` walk made overload
            // dispatch O(array_len) PER CANDIDATE: an Engine2D erased-receiver
            // method call whose scored values include a large backing buffer (a
            // framebuffer pixel array) cost 1+ second each and scaled with the
            // impl/candidate count — the interpreter dispatch cliff
            // (doc/08_tracking/bug/showcase_lanes_regressions_2026-07-18.md
            // item 6, bisected to a10935e78a). Bounding this to O(1) removes the
            // cliff without changing which overload is selected for homogeneous
            // arrays.
            Value::Array(items) => items.get_value(0).is_none_or(|item| value_matches_type(&item, element)),
            Value::FrozenArray(items) => items.first().is_none_or(|item| value_matches_type(item, element)),
            // A `[u8]` parameter receives a packed byte buffer at runtime, not
            // a Value::Array — and a byte buffer can ONLY hold u8 elements, so
            // the element check is discharged by construction. Without these
            // arms every `[u8]` parameter (file blobs, digests, framebuffers)
            // failed overload scoring when the fn had any co-compiled overload.
            Value::ByteArray(_) | Value::FrozenByteArray(_) => {
                matches!(element.as_ref(), Type::Simple(name) if name == "u8")
                    || matches!(element.as_ref(), Type::Simple(name) if name == "Any")
            }
            // Tuples may be heterogeneous, but are bounded by (small) declared
            // arity rather than data size, so keep the exhaustive check to
            // preserve dispatch semantics for tuple-as-array-argument matches.
            Value::Tuple(items) => items.iter().all(|item| value_matches_type(item, element)),
            _ => false,
        },
        _ => true,
    }
}

/// The generic class or enum whose static methods a mangled `Owner__m` call
/// name denotes: just the two fields scoring reads, so a `ClassDef` and an
/// `EnumDef` (enums are not in the `classes` table) share one path.
#[derive(Clone, Copy)]
struct StaticOwner<'a> {
    generic_params: &'a [String],
    methods: &'a [FunctionDef],
}

impl<'a> StaticOwner<'a> {
    fn of_class(class: &'a ClassDef) -> Self {
        Self { generic_params: &class.generic_params, methods: &class.methods }
    }

    fn of_enum(def: &'a EnumDef) -> Self {
        Self { generic_params: &def.generic_params, methods: &def.methods }
    }
}

/// The type parameters in scope for one candidate's parameter types: its own
/// (`fn f<T>`) plus, for a static method reached by its mangled `Class__m`
/// name, the owning class's (`class Box<T>: static fn make(v: T)`). The
/// mangled registration is a clone of the method, so `own` alone lacks the
/// class's parameters and `T` would be compared as a class name.
#[derive(Clone, Copy)]
struct ScopeParams<'a> {
    own: &'a [String],
    class: &'a [String],
}

impl<'a> ScopeParams<'a> {
    fn of(func: &'a FunctionDef, owner: Option<StaticOwner<'a>>) -> Self {
        Self {
            own: &func.generic_params,
            class: owner.map_or(&[][..], |owner| static_method_class_params(func, owner)),
        }
    }

    fn names(self, name: &str) -> bool {
        self.own.iter().chain(self.class).any(|p| p == name)
    }

    fn mentioned_in(self, ty: &Type) -> bool {
        type_mentions_param(ty, self.own) || type_mentions_param(ty, self.class)
    }

    /// Type parameters the candidate is generic over, for the tie rule: its
    /// own, plus the class's when a parameter type spells one of them.
    fn generic_count(self, func: &FunctionDef) -> usize {
        let class_used = func
            .params
            .iter()
            .any(|p| p.ty.as_ref().is_some_and(|ty| type_mentions_param(ty, self.class)));
        self.own.len() + if class_used { self.class.len() } else { 0 }
    }
}

/// `class`'s type parameters when `func` is one of `class`'s own static
/// methods (same name and declaration span), else none. Per candidate: the
/// overload set of a mangled name is keyed process-wide, so another module's
/// non-generic `Box` contributes its own `Box__make` to the same set.
fn static_method_class_params<'a>(func: &FunctionDef, class: StaticOwner<'a>) -> &'a [String] {
    let declared_here = class
        .methods
        .iter()
        .any(|m| m.name == func.name && m.span == func.span);
    if declared_here {
        class.generic_params
    } else {
        &[]
    }
}

/// The generic class or enum whose static method a mangled `Owner__m` call
/// name denotes, resolved through the call site's `classes` / `enums` tables
/// (the same tables the registration wrote). `None` for a plain name, a
/// non-generic owner, or a prefix that names no owner declaring a static `m`.
/// Every `__` position is tried, since an owner-mangled name itself contains
/// `__`. `scoped` is the enum the calling module sees under the prefix's source
/// name (`scoped_static_enum`): the flat `enums` table holds the LAST enum of a
/// bare name, which may be another module's.
fn mangled_static_owner<'a>(
    name: &str,
    classes: &'a HashMap<String, Arc<ClassDef>>,
    enums: &'a HashMap<String, Arc<EnumDef>>,
    scoped: Option<&'a EnumDef>,
) -> Option<StaticOwner<'a>> {
    name.match_indices("__").find_map(|(at, _)| {
        let (prefix, method) = (&name[..at], &name[at + 2..]);
        if prefix.is_empty() || method.is_empty() {
            return None;
        }
        let owner = match classes.get(prefix) {
            Some(class) => StaticOwner::of_class(class),
            None => StaticOwner::of_enum(
                scoped
                    .filter(|def| def.name == crate::interpreter::flatten_owner_source_name(prefix))
                    .or_else(|| enums.get(prefix).map(|def| &**def))?,
            ),
        };
        let has_static = owner.methods.iter().any(|m| {
            m.name == method && (m.is_static || !m.params.iter().any(|p| p.name == METHOD_SELF))
        });
        (!owner.generic_params.is_empty() && has_static).then_some(owner)
    })
}

/// The enum the calling module sees under the type part of a mangled static
/// name (its own declaration or the one it imports), for names several modules
/// declare. See `mangled_static_owner`.
fn scoped_static_enum(name: &str) -> Option<Arc<EnumDef>> {
    name.match_indices("__").find_map(|(at, _)| {
        let prefix = &name[..at];
        (!prefix.is_empty())
            .then(|| crate::interpreter::owner_module_enum(crate::interpreter::flatten_owner_source_name(prefix)))
            .flatten()
    })
}

/// `(class, method)` for every `__` split of a `Class__method` name whose
/// class name is declared by several modules.
fn shared_class_splits(name: &str) -> impl Iterator<Item = (&str, &str)> {
    name.match_indices("__")
        .map(|(at, _)| (&name[..at], &name[at + 2..]))
        .filter(|(class, method)| {
            !class.is_empty() && !method.is_empty() && crate::interpreter::class_name_is_shared(class)
        })
}

/// Static method `Class__m` of a class whose name several modules declare.
/// Registration stores every class after the first under its owner identity
/// (`<identity>__m`); the first keeps the bare name. The class the calling
/// module sees as `Class` (its own declaration, an import, a facade or glob
/// re-export) picks the owner, so a bare `Class__m` that belongs to ANOTHER
/// module's `Class` is not run in its place. `None` when `name` is not such a
/// reference or the caller's `Class` is the bare-named first one.
fn scoped_static_function(name: &str, functions: &HashMap<String, Arc<FunctionDef>>) -> Option<Arc<FunctionDef>> {
    shared_class_splits(name)
        .find_map(|(class, method)| scoped_static_name(class, method, functions))
        .and_then(|scoped| functions.get(&scoped).cloned())
}

/// The registered name of static `method` of the `class` (or enum) the calling
/// module sees, when that owner keyed its statics by identity. `None` for the
/// first-loaded owner, which keeps the bare `class__method`.
fn scoped_static_name(class: &str, method: &str, functions: &HashMap<String, Arc<FunctionDef>>) -> Option<String> {
    crate::interpreter::owner_module_def(class, |owner, class| {
        let scoped = format!("{}__{method}", crate::interpreter::flatten_owner_mangled_name(owner, class));
        functions.contains_key(&scoped).then(|| Arc::new(scoped))
    })
    .map(|scoped| scoped.as_str().to_owned())
}

/// The registered mangled free function (`Type__m`) behind `Type.m(..)`, for a
/// static of an enum (or a class registered only mangled). A type name several
/// modules declare resolves to the `Type` the calling module sees. Dispatching
/// that name through `evaluate_identifier_user_call` scores every overload, as
/// `Type__m(..)` does. `None` when no such function is registered.
pub(crate) fn mangled_static_name(type_name: &str, method_name: &str, functions: &HashMap<String, Arc<FunctionDef>>) -> Option<String> {
    mangled_static_name_from(format!("{type_name}__{method_name}"), type_name, method_name, functions)
}

/// [`mangled_static_name`] for a caller that already built `plain`
/// (`<type_name>__<method_name>`).
pub(crate) fn mangled_static_name_from(
    plain: String,
    type_name: &str,
    method_name: &str,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<String> {
    let mangled = if crate::interpreter::enum_name_is_shared(type_name)
        || crate::interpreter::class_name_is_shared(type_name)
        || crate::interpreter::is_shared_enum_static(&plain)
    {
        scoped_static_name(type_name, method_name, functions).unwrap_or(plain)
    } else {
        plain
    };
    functions.contains_key(&mangled).then_some(mangled)
}

/// The error for `Class__m` when nothing is registered under that name, no
/// scope binds `Class`, and two or more owner-mangled `Class__m` exist.
fn ambiguous_static_reference(name: &str, functions: &HashMap<String, Arc<FunctionDef>>) -> Option<CompileError> {
    let suffix = format!("__{name}");
    let mut owners: Vec<&str> = functions
        .keys()
        .filter(|key| key.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX) && key.ends_with(&suffix))
        .map(String::as_str)
        .collect();
    if owners.len() < 2 {
        return None;
    }
    owners.sort_unstable();
    let (class, _) = shared_class_splits(name).next()?;
    Some(CompileError::semantic_with_context(
        format!("reference to `{name}` is ambiguous: {} modules declare class `{class}`", owners.len()),
        ErrorContext::new()
            .with_code(codes::UNDEFINED_FUNCTION)
            .with_help(format!("import one `{class}` into this module, or qualify the call through the module that declares it"))
            .with_note(format!("candidates: {}", owners.join(", "))),
    ))
}

/// Score of `value` against a parameter type `ty` that mentions one of the
/// type parameters in scope for the candidate (`params`), or `None` when the value's
/// outer shape rejects it. The parameter itself matches anything; the shape
/// around it is checked exactly as `value_matches_type` checks a concrete
/// type, with the same per-shape scores as `overload_score_in_scope`:
///  - bare `T` (or `T<..>`): any value, score 0;
///  - `[E]`: an array-like value (first element checked against `E`), 4;
///  - `Name<..>` (`Option<T>`, `Dict<K, V>`, ...): the outer name, 2;
///  - anything else (`T?`, tuples, fn types): accepted, 1, as before.
fn generic_position_score(value: &Value, ty: &Type, params: ScopeParams<'_>) -> Option<usize> {
    match ty {
        Type::Simple(name) | Type::Generic { name, .. } if params.names(name) => Some(0),
        Type::Generic { name, .. } => value_type_matches_name(value, name).then_some(2),
        Type::Array { element, .. } => {
            let element_ok = |item: &Value| {
                if params.mentioned_in(element) {
                    generic_position_score(item, element, params).is_some()
                } else {
                    value_matches_type(item, element)
                }
            };
            let fits = match value {
                Value::Array(items) => items.get_value(0).is_none_or(|item| element_ok(&item)),
                Value::FrozenArray(items) => items.first().is_none_or(element_ok),
                Value::ByteArray(_) | Value::FrozenByteArray(_) => true,
                Value::Tuple(items) => items.iter().all(element_ok),
                _ => false,
            };
            fits.then_some(4)
        }
        _ => Some(1),
    }
}

/// Exact score tie between two candidates: the one with fewer type
/// parameters is the more specific and wins (`g(v)` over `g<T>(v: T)`), so
/// the choice never depends on declaration order. A class-level parameter
/// counts for a static method whose parameter types spell it
/// (`static fn make(v)` over `static fn make(v: T)` in `class Box<T>`).
fn fewer_type_params(new: &FunctionDef, best: &FunctionDef, class: Option<StaticOwner<'_>>) -> bool {
    ScopeParams::of(new, class).generic_count(new) < ScopeParams::of(best, class).generic_count(best)
}

fn overload_score(func: &FunctionDef, class: Option<StaticOwner<'_>>, values: &[Value]) -> Option<usize> {
    // A parameter type is spelled in the CANDIDATE's module: score an
    // owner-exact class instance (`__spl_flat_...`) through that scope.
    let owner_exact = crate::interpreter::renamed_classes_present()
        && values.iter().any(|value| {
        value
            .aggregate_class()
            .is_some_and(|class| class.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX))
    });
    if owner_exact {
        let owner = self::core::function_exec::function_module_owner(func);
        return crate::interpreter::with_exec_owner(owner, || overload_score_in_scope(func, class, values));
    }
    overload_score_in_scope(func, class, values)
}

fn overload_score_in_scope(func: &FunctionDef, class: Option<StaticOwner<'_>>, values: &[Value]) -> Option<usize> {
    // Defaulted parameters are optional at the call site: `fn f(a, b = 1)`
    // called with one value must still score, otherwise any overloaded fn
    // whose signature carries a default becomes uncallable with the defaults
    // omitted ("no caller-authorized overload ... matches").
    let required = func.params.iter().filter(|p| p.default.is_none()).count();
    if values.len() < required || values.len() > func.params.len() {
        return None;
    }

    let debug_overloads = debug_overload_select();
    let scope = ScopeParams::of(func, class);
    let mut score = 0usize;
    for (param, value) in func.params.iter().zip(values.iter()) {
        if debug_overloads {
            println!(
                "[overload] fn={} param={} ty={:?} value_type={} value={}",
                func.name,
                param.name,
                param.ty,
                value.type_name(),
                value.to_display_string()
            );
        }
        if let Some(ty) = &param.ty {
            // A position spelled with one of the candidate's type parameters
            // (its own, or for a mangled `Class__m` static method its
            // class's) keeps its outer shape check (`[T]` still needs an
            // array, `Dict<K, V>` a Dict); only the parameter itself is not
            // compared as a class name. A bare `T` accepts any value and
            // ranks like an untyped one (score 0), so a concrete overload
            // that matches still wins and the generic one is chosen
            // otherwise. Bug: interpreter_generic_overload_candidate_never_scores_2026-11-30.
            if scope.mentioned_in(ty) {
                match generic_position_score(value, ty, scope) {
                    Some(s) => {
                        score += s;
                        continue;
                    }
                    None => {
                        if debug_overloads {
                            println!("[overload]   -> no match (generic shape)");
                        }
                        return None;
                    }
                }
            }
            if !value_matches_type(value, ty) {
                if debug_overloads {
                    println!("[overload]   -> no match");
                }
                return None;
            }
            score += match ty {
                Type::Array { .. } => 4,
                Type::Simple(_) | Type::Generic { .. } => 2,
                _ => 1,
            };
        }
    }
    if debug_overloads {
        println!("[overload]   -> score={score}");
    }
    Some(score)
}

/// Reject a call that reaches a private top-level `fn` of another directory.
/// Applied wherever the CALLER names the function (bare, import-bound,
/// module-qualified), never at callee entry: a module may hand its own
/// private fn to anyone as a value. The caller is `private_call_caller()`:
/// a module top level, a function's owner, or the entry file
/// (private_call_gate_skips_import_bound_and_entry_calls_2026-11-14).
pub(crate) fn gate_private_call(name: &str, func: &Arc<FunctionDef>) -> Result<(), CompileError> {
    if !matches!(
        func.visibility,
        simple_parser::ast::Visibility::Private | simple_parser::ast::Visibility::Internal
    ) {
        return Ok(());
    }
    let Some(owner) = function_module_owner(func) else {
        return Ok(());
    };
    // The entry's own fns are never in the private registry; skip the
    // caller lookup on that hot path.
    if &*owner == "<entry>" {
        return Ok(());
    }
    let cur = crate::interpreter::interpreter_module::private_call_caller();
    crate::interpreter::interpreter_module::check_private_call_visibility(name, &owner, &cur)
}

/// A module namespace handed out whole (`values`, `entries`, iteration, a
/// copy made to mutate or merge it) names every private fn it stores under
/// that fn's own name, exactly as `m["f"]` names one. A dict program code
/// built is not a namespace and is not judged.
pub(crate) fn gate_module_namespace_handout(map: &DictMap) -> Result<(), CompileError> {
    if !crate::interpreter::is_module_namespace_dict(map) {
        return Ok(());
    }
    gate_namespace_private_entries(map)
}

/// The refusal of `m.f(..)` where the module `m` has no function `f`, in the
/// words of the JIT (`hir/lower/expr/mod.rs`). A module is a `Value::Dict`
/// here, but `f` never means the dictionary method of that name.
/// Bug: seed_module_call_runs_dictionary_method_2026-12-31.
pub(crate) fn missing_module_function(receiver: Option<&Expr>, map: &Arc<DictMap>, method: &str) -> CompileError {
    fn spelled(expr: &Expr) -> Option<String> {
        match expr {
            // The scratch local of `m?.f()` is no name the program wrote.
            Expr::Identifier(name) if !name.starts_with("__") => Some(name.clone()),
            Expr::FieldAccess { receiver, field } => Some(format!("{}.{field}", spelled(receiver)?)),
            _ => None,
        }
    }
    let module = receiver
        .and_then(spelled)
        .or_else(|| crate::interpreter::module_namespace_name(map))
        .unwrap_or_else(|| "?".to_string());
    let ctx = ErrorContext::new()
        .with_code(codes::UNDEFINED_FUNCTION)
        .with_help("check the name, or import the module that defines the function");
    CompileError::semantic_with_context(format!("module `{module}` has no function `{method}`"), ctx)
}

/// `module_dict_make_mut` for a program's `d[k] = v`: the write copies a
/// module namespace into a plain dict, so the namespace is judged first.
pub(crate) fn namespace_make_mut_for_write(dict: &mut Arc<DictMap>) -> Result<&mut DictMap, CompileError> {
    gate_module_namespace_handout(dict)?;
    Ok(crate::interpreter::module_dict_make_mut(dict))
}

/// The judging half of `gate_module_namespace_handout`, for a caller that
/// already knows the entries come from a namespace (its flat surface).
/// Judged in name order, so the refusal names the same fn on every lane
/// (namespace insertion order differs between the JIT and interpreter loaders).
pub(crate) fn gate_namespace_private_entries(entries: &DictMap) -> Result<(), CompileError> {
    let mut private_fns: Vec<&Arc<FunctionDef>> = entries
        .iter()
        .filter_map(|(key, stored)| match stored {
            Value::Function { def, .. }
                if matches!(
                    def.visibility,
                    simple_parser::ast::Visibility::Private | simple_parser::ast::Visibility::Internal
                ) && def.name == *key =>
            {
                Some(def)
            }
            _ => None,
        })
        .collect();
    private_fns.sort_by(|a, b| a.name.cmp(&b.name));
    for def in private_fns {
        gate_private_call(&def.name, def)?;
    }
    Ok(())
}

/// Identity-keyed lookup into `FUNCTION_MODULE_OWNER` (see its doc comment):
/// `None` when this candidate's owning module was never recorded (e.g. a
/// struct's mangled static-method overload registration doesn't tag one).
pub(crate) fn function_module_owner(func: &Arc<FunctionDef>) -> Option<Arc<str>> {
    let key = Arc::as_ptr(func) as usize;
    FUNCTION_MODULE_OWNER
        .with(|cell| cell.borrow().get(&key).cloned())
        .or_else(|| attribute_module_owner(func))
}

/// The owner a candidate's flatten attribute names, for a candidate that
/// `FUNCTION_MODULE_OWNER` never recorded.
fn attribute_module_owner(func: &FunctionDef) -> Option<Arc<str>> {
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
}

/// `function_module_owner(func) == owner`, read through an already-held
/// borrow of `FUNCTION_MODULE_OWNER` without cloning the owner `Arc`: the
/// per-call overload scans compare many candidates against one owner.
fn owned_by(owners: &HashMap<usize, Arc<str>>, func: &Arc<FunctionDef>, owner: &str) -> bool {
    match owners.get(&(Arc::as_ptr(func) as usize)) {
        Some(recorded) => **recorded == *owner,
        None => attribute_module_owner(func).is_some_and(|o| *o == *owner),
    }
}

/// Every registered definition of `name`: the overload set plus the flat-map
/// entry (which is not always in the overload set).
/// Conservative return metadata for a named call, without evaluating its arguments.
/// Unknown/ambiguous bindings must retain ordinary runtime integer dispatch.
pub(crate) fn declared_signed_call_return_width(
    name: &str,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<u8> {
    if super::interpreter_eval::PRELUDE_UNSHADOWABLE.contains(&name)
        || env.get(&crate::decorator_apply::decorated_fn_key(name)).is_some()
    {
        return None;
    }
    let width = |def: &FunctionDef| {
        if !def.generic_params.is_empty() || !def.decorators.is_empty() {
            return None;
        }
        match def.return_type.as_ref()? {
            Type::Simple(t) => match t.as_str() {
                "i8" => Some(8),
                "i16" => Some(16),
                "i32" => Some(32),
                "i64" => Some(64),
                _ => None,
            },
            _ => None,
        }
    };
    if env.is_local(name) {
        return match env.get(name) {
            Some(Value::Function { def, .. }) => width(def),
            _ => None,
        };
    }
    let candidates = all_candidates(name, functions);
    if candidates.len() != 1 {
        return None;
    }
    if let Some(bound) = env.get(name) {
        match bound {
            Value::Function { def, .. } if Arc::ptr_eq(def, &candidates[0]) => {}
            _ => return None,
        }
    }
    width(&candidates[0])
}

fn all_candidates(name: &str, functions: &HashMap<String, Arc<FunctionDef>>) -> Vec<Arc<FunctionDef>> {
    let mut out = FUNCTION_OVERLOADS
        .with(|cell| cell.borrow().get(name).cloned())
        .unwrap_or_default();
    if let Some(flat) = functions.get(name) {
        if !out.iter().any(|c| Arc::ptr_eq(c, flat)) {
            out.push(Arc::clone(flat));
        }
    }
    out
}

/// The definition of `name` DECLARED BY `owner`, if exactly that one exists.
fn candidate_declared_by(
    owner: &str,
    name: &str,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<Arc<FunctionDef>> {
    all_candidates(name, functions)
        .into_iter()
        .find(|candidate| function_module_owner(candidate).is_some_and(|o| *o == *owner))
}

/// Owner key of the module that WROTE the code now running, in the form
/// `FUNCTION_MODULE_OWNER` records: `CURRENT_EXEC_MODULE` alone is `None` at
/// the entry's top level (an `it` body included). Entry-file fns are owned by
/// `<entry>`, not by the entry file's key.
fn lexical_caller_owner() -> Arc<str> {
    let caller = crate::interpreter::interpreter_module::private_call_caller();
    crate::interpreter::interpreter_module::exec_owner_of(&caller)
}

/// The calling module's OWN declaration of `name`, when `found` (what a
/// bare-name table handed back) belongs to another module. The flat function
/// table and the flattened top-level env are last-registration-wins, so two
/// modules with a same-named private helper used to reach whichever loaded
/// last through a fn value, UFCS or a pipeline, and the private-call gate
/// then judged the wrong definition.
pub(crate) fn caller_own_function(name: &str, found: &Arc<FunctionDef>) -> Option<Arc<FunctionDef>> {
    // Only a private helper is module-local by intent; a `pub` fn keeps the
    // flat lookup (and costs nothing here on the UFCS hot path).
    if !matches!(found.visibility, simple_parser::ast::Visibility::Private) {
        return None;
    }
    let found_owner = function_module_owner(found)?;
    let caller = crate::interpreter::interpreter_module::private_call_caller();
    if *found_owner == *caller {
        return None;
    }
    // Entry-file fns are owned by `<entry>`, not by the entry file's key.
    let caller_is_entry = crate::interpreter::CURRENT_FILE.with(|c| {
        c.borrow()
            .as_deref()
            .is_some_and(|entry| *crate::interpreter::normalize_path_key(entry).to_string_lossy() == *caller)
    });
    let caller_owner: &str = if caller_is_entry { "<entry>" } else { &caller };
    if *found_owner == *caller_owner {
        return None;
    }
    FUNCTION_OVERLOADS.with(|cell| {
        cell.borrow().get(name).and_then(|candidates| {
            candidates
                .iter()
                .find(|candidate| function_module_owner(candidate).is_some_and(|owner| *owner == *caller_owner))
                .cloned()
        })
    })
}

/// The definition a bare `name` names for the code now running, at the
/// fallbacks that take the flat table's entry (fn value, UFCS, pipeline):
/// the calling module's own declaration first (`caller_own_function`).
pub(crate) fn caller_bound_function(
    name: &str,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<Arc<FunctionDef>> {
    let flat = functions.get(name)?;
    Some(caller_own_function(name, flat).unwrap_or_else(|| Arc::clone(flat)))
}

/// True when module `owner` itself DECLARES `name` (owner-mangled symbol or an
/// owner-matched candidate). Used when recording a re-export binding: a module
/// that declares the function wins over any same-named symbol its own glob
/// imports expose, so the recorded origin must be that module, not the
/// glob-reachable twin (std.io_runtime -> nogc_sync_mut.io_runtime.file_write
/// was rebound to io.file_ops.file_write, a different body).
pub(in crate::interpreter) fn function_declared_by(
    owner: &str,
    name: &str,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> bool {
    functions.contains_key(&crate::interpreter::flatten_owner_mangled_name(owner, name))
        || candidate_declared_by(owner, name, functions).is_some()
}

/// Explicit-import dispatch for a bare call of a MULTIPLY-defined name.
///
/// `use m.{f}` records an owner binding (`record_flattened_import_binding` /
/// `record_import_binding`) for the importing module, but until 2026-08-31 a
/// CALL of `f` never consulted it when the name resolved at all: the overload
/// selector (`select_overload`) broke same-score ties by FIRST REGISTRATION
/// unless the caller's own module declared a candidate, so an import from
/// module A silently executed module B's same-named body whenever B's module
/// happened to register first. Measured concrete case:
/// `llvm_native_link_orchestrator.spl` imported `host_os` from `std.platform`
/// (env-first, total) and got `std.io_runtime`'s uname-based copy instead,
/// which returned "" on Windows. See
/// doc/08_tracking/bug/import_ignored_for_duplicate_name_dispatch_2026-08-31.md.
///
/// Selection is by module OWNER, never by bare name -- same rule as the
/// aliased-import fallback further down `evaluate_call`, resolved through the
/// SAME two steps (owner-mangled symbol, then owner-matched candidate) so the
/// two lanes cannot disagree. Deliberate non-goals, each a fall-through to
/// the historical selection rather than a new behavior:
///  - the calling module declares `name` itself: the local definition keeps
///    winning (the existing tie-break already prefers it);
///  - the binding's owner cannot be matched to any candidate (unresolved
///    facade chain, unknown owner tags): no guess is made;
///  - the bound candidate does not accept these arguments
///    (`overload_score` None): programs that today lean on a different-arity
///    same-named function from another module keep working.
/// Walk re-export facades from the binding (`source_owner`, `source_name`)
/// to the module that actually DECLARES the function, mirroring the bounded
/// chain walk HIR lowering performs in `collect_flattened_import_aliases`.
/// At each hop, a candidate declared by the current owner wins; otherwise
/// follow the owner's own binding for the symbol, or its recorded glob edge
/// ("*" -- `export use m.*`), whose per-name expansion cannot see plain
/// functions. A hop that lands back on the CALLING module is refused: a
/// poisoned facade binding pointing at the caller's own wrapper is exactly
/// the recursion trap the aliased-import fallback documents. Bounded so a
/// cyclic facade graph cannot hang. Returns the declaring (owner, name) and
/// its first definition.
fn walk_import_binding_to_declaration(
    current: &Arc<str>,
    mut source_owner: Arc<str>,
    mut source_name: String,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<(Arc<str>, String, Arc<FunctionDef>)> {
    for _ in 0..16 {
        let target = functions
            .get(&crate::interpreter::flatten_owner_mangled_name(&source_owner, &source_name))
            .cloned()
            .or_else(|| candidate_declared_by(&source_owner, &source_name, functions));
        if let Some(target) = target {
            return Some((source_owner, source_name, target));
        }
        let hop = crate::interpreter::owner_bindings(&source_owner)
            .and_then(|bindings| {
                bindings
                    .get(&source_name)
                    .map(std::borrow::Cow::into_owned)
                    .filter(|next| *next.0 != *source_owner || next.1 != source_name)
                    .or_else(|| bindings.get("*").map(|glob| (Arc::clone(&glob.0), source_name.clone())))
            })
            .or_else(|| {
                let globs = crate::interpreter::owner_glob_sources(&source_owner);
                globs.into_iter().find_map(|g| {
                    if *g == *source_owner || *g == **current {
                        return None;
                    }
                    let has_decl = functions
                        .contains_key(&crate::interpreter::flatten_owner_mangled_name(&g, &source_name))
                        || candidate_declared_by(&g, &source_name, functions).is_some();
                    has_decl.then(|| (g, source_name.clone()))
                })
            });
        match hop {
            Some((next_owner, next_name))
                if *next_owner != **current && (*next_owner != *source_owner || next_name != source_name) =>
            {
                source_owner = next_owner;
                source_name = next_name;
            }
            _ => return None,
        }
    }
    None
}

/// The functions that `namespace.name` means when `namespace` is a module
/// (`use m`, `use m as namespace`): what that module declares or hands on
/// under `name`. The flat table knows one function per bare name, of whatever
/// module came last. `None` when `namespace` is no such module or no function
/// is found through it.
pub(crate) fn module_functions(
    namespace: &str,
    name: &str,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<Vec<Arc<FunctionDef>>> {
    let source = crate::interpreter::module_namespace_source(namespace)?;
    // The usual case: one function has this name, and it is of that module.
    let single = FUNCTION_OVERLOADS.with(|cell| cell.borrow().get(name).is_none_or(|all| all.len() < 2));
    if let Some(flat) = functions.get(name).filter(|_| single) {
        if FUNCTION_MODULE_OWNER.with(|cell| owned_by(&cell.borrow(), flat, &source)) {
            return Some(vec![Arc::clone(flat)]);
        }
    }
    let current = CURRENT_EXEC_MODULE
        .with(|cell| cell.borrow().clone())
        .unwrap_or_else(|| Arc::from("<entry>"));
    let (owner, source_name, first) =
        walk_import_binding_to_declaration(&current, source, name.to_string(), functions)?;
    let mut found = vec![first];
    for candidate in all_candidates(&source_name, functions) {
        if !Arc::ptr_eq(&candidate, &found[0]) && function_module_owner(&candidate).is_some_and(|o| o == owner) {
            found.push(candidate);
        }
    }
    Some(found)
}

/// `namespace.name(args)` for a module `namespace`; `None` when it is none
/// (`module_functions`).
#[allow(clippy::too_many_arguments)]
/// Execute a resolved function call with AOP `before` / `after_*` interception.
///
/// Shared by every user-function call path (`m.f()`, P4 overload/import-bound
/// dispatch, `Value::Function` dispatch, and P5 flat dispatch) so cross-module
/// advice cannot be bypassed by overload resolution or qualified calls.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_with_aop(
    func: &FunctionDef,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    run: impl FnOnce(
        &mut Env,
        &mut HashMap<String, Arc<FunctionDef>>,
        &mut HashMap<String, Arc<ClassDef>>,
    ) -> Result<Value, CompileError>,
) -> Result<Value, CompileError> {
    if core::aop_runtime::has_advice() {
        if let Some(denial) = core::aop_runtime::run_before(func, env, functions, classes, enums, impl_methods)? {
            return Ok(denial);
        }
        let result = run(env, functions, classes)?;
        core::aop_runtime::run_after(func, &result, env, functions, classes, enums, impl_methods)?;
        Ok(result)
    } else {
        run(env, functions, classes)
    }
}

pub(crate) fn call_module_function(
    namespace: &str,
    name: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    let Some(candidates) = module_functions(namespace, name, functions) else {
        return Ok(None);
    };
    // A bare-name call spelled `m.f()`: same visibility rule.
    gate_private_call(&candidates[0].name, &candidates[0])?;
    if candidates.len() == 1 {
        let func = &candidates[0];
        return run_with_aop(func, env, functions, classes, enums, impl_methods, |env, functions, classes| {
            core::exec_function(func, args, env, functions, classes, enums, impl_methods, None)
        })
        .map(Some);
    }
    let (values, places) = core::evaluate_arguments_with_places(args, env, functions, classes, enums, impl_methods)?;
    // The values are in the order of the call, so named ones do not rank.
    let by_type = if args.iter().any(|arg| arg.name.is_some()) {
        None
    } else {
        select_overload(&candidates, &values, None)
    };
    let func = by_type
        .or_else(|| {
            candidates
                .iter()
                .find(|f| {
                    let required = f.params.iter().filter(|p| p.default.is_none()).count();
                    (required..=f.params.len()).contains(&values.len())
                })
                .cloned()
        })
        .unwrap_or_else(|| Arc::clone(&candidates[0]));
    run_with_aop(&func, env, functions, classes, enums, impl_methods, |env, functions, classes| {
        core::exec_function_with_values_and_writeback(
            &func,
            values,
            places,
            args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )
    })
    .map(Some)
}

fn visibility_caller_for_owner(current: &Arc<str>) -> Arc<str> {
    if &**current == "<entry>" {
        if let Some(entry_path) = crate::interpreter::get_current_file() {
            return Arc::from(
                crate::interpreter::normalize_path_key(&entry_path)
                    .to_string_lossy()
                    .as_ref(),
            );
        }
    }
    Arc::clone(current)
}

fn caller_has_import_route_for(
    owner: &Arc<str>,
    name: &str,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> bool {
    let vis_caller = visibility_caller_for_owner(owner);
    if let Some(bindings) = crate::interpreter::owner_bindings(owner) {
        if let Some((src_owner, src_name)) = bindings.explicit(name) {
            if walk_import_binding_to_declaration(owner, Arc::clone(src_owner), src_name.clone(), functions).is_some() {
                return true;
            }
        }
        if let Some((src_owner, src_name)) = bindings.get(name).map(std::borrow::Cow::into_owned) {
            if let Some((decl_owner, decl_name, _)) =
                walk_import_binding_to_declaration(owner, src_owner, src_name, functions)
            {
                if crate::interpreter::interpreter_module::is_fn_visible_to(&decl_name, &decl_owner, &vis_caller) {
                    return true;
                }
            }
        }
    }
    for glob_owner in crate::interpreter::owner_glob_sources(owner) {
        if let Some((decl_owner, decl_name, _)) =
            walk_import_binding_to_declaration(owner, glob_owner, name.to_string(), functions)
        {
            if crate::interpreter::interpreter_module::is_fn_visible_to(&decl_name, &decl_owner, &vis_caller) {
                return true;
            }
        }
    }
    false
}

fn all_runtime_tier_identical_classes(source_name: &str) -> bool {
    let defs = crate::interpreter::owned_class_candidates(source_name);
    let active: Vec<_> = defs
        .iter()
        .filter(|(owner, _)| crate::interpreter::is_active_eval_owner(owner))
        .collect();
    if active.len() < 2 {
        return false;
    }
    let first_def = &active[0].1;
    active
        .iter()
        .all(|(owner, def)| is_runtime_tier_owner(owner) && same_class_layout(def, first_def))
}

fn import_bound_candidate(
    name: &str,
    functions: &HashMap<String, Arc<FunctionDef>>,
    values: &[Value],
    named: bool,
    pool: &[Arc<FunctionDef>],
) -> Result<Option<Arc<FunctionDef>>, CompileError> {
    // The loader records root imports under the same <entry> owner used
    // for root function declarations. Top-level execution has no active
    // function owner, but its explicit import bindings still apply.
    let current = CURRENT_EXEC_MODULE
        .with(|cell| cell.borrow().clone())
        .unwrap_or_else(|| Arc::from("<entry>"));
    // The caller's own declaration is ONE of the visible definitions, not a
    // veto: when the module also imports `name`, the arguments choose
    // (`own_vs_import_bound`). Bug: seed_same_name_fn_binding_2026-11-27.
    let own = FUNCTION_MODULE_OWNER.with(|cell| {
        let owners = cell.borrow();
        pool.iter()
            .chain(functions.get(name))
            .find(|candidate| owned_by(&owners, candidate, &current))
            .cloned()
    });
    if debug_dupdispatch() {
        let b = crate::interpreter::owner_bindings(&current);
        eprintln!(
            "[dupdispatch] probe name={name} current={current} has_table={} entry={:?}",
            b.is_some(),
            b.as_ref().and_then(|t| t.get(name).map(std::borrow::Cow::into_owned))
        );
    }
    let bindings = crate::interpreter::owner_bindings(&current);
    let explicit_binding = bindings
        .as_ref()
        .and_then(|b| b.explicit(name))
        .cloned();
    // Two glob imports (`use a.*`, `use b.*`) that both provide `name`, with
    // no explicit import of it and no own definition: the HIR lane refuses
    // the call (`flatten_owned_callable` rule 3 / `flatten_ambiguous_callable`).
    // The latest layer used to win silently here -- `use` order chose the
    // definition. Same rule as the JIT: distinct visible DECLARATIONS count
    // (two facades re-exporting one function are one), and public ones are
    // preferred over private ones. Bug:
    // seed_interp_glob_evicts_selective_import_and_option_arg_unchecked_2026-12-08.
    let (source_owner, source_name, target) = if let Some((src_owner, src_name)) = explicit_binding {
        match walk_import_binding_to_declaration(&current, src_owner, src_name, functions) {
            Some(found) => found,
            None => return Ok(None),
        }
    } else {
        let mut offered: Vec<(Arc<str>, String)> = Vec::new();
        if let Some(ref b) = bindings {
            for cand in b.layer_bindings(name) {
                if !offered.contains(&cand) {
                    offered.push(cand);
                }
            }
            if offered.is_empty() {
                if let Some(cand) = b.get(name).map(std::borrow::Cow::into_owned) {
                    if !offered.contains(&cand) {
                        offered.push(cand);
                    }
                }
            }
        }
        for glob_owner in crate::interpreter::owner_glob_sources(&current) {
            let cand = (glob_owner, name.to_string());
            if !offered.contains(&cand) {
                offered.push(cand);
            }
        }
        if offered.is_empty() {
            return Ok(None);
        }
        let vis_current = visibility_caller_for_owner(&current);
        let mut declarers: Vec<(Arc<str>, String, Arc<FunctionDef>)> = Vec::new();
        for (owner, source_name) in offered {
            if let Some((decl_owner, decl_name, target)) =
                walk_import_binding_to_declaration(&current, owner, source_name, functions)
            {
                let visible =
                    crate::interpreter::interpreter_module::is_fn_visible_to(&decl_name, &decl_owner, &vis_current);
                if visible && !declarers.iter().any(|(o, n, _)| *o == decl_owner && *n == decl_name) {
                    declarers.push((decl_owner, decl_name, target));
                }
            }
        }
        if declarers.len() > 1 {
            let public: Vec<_> = declarers
                .iter()
                .filter(|(o, n, _)| !crate::interpreter::interpreter_module::is_private_fn_of(o, n))
                .cloned()
                .collect();
            if !public.is_empty() {
                declarers = public;
            }
        }
        if own.is_none() && declarers.len() > 1 {
            let mut owners: Vec<String> = declarers.iter().map(|(o, _, _)| o.to_string()).collect();
            owners.sort();
            owners.dedup();
            return Err(CompileError::semantic(format!(
                "ambiguous call to `{name}`: {} glob imports of `{current}` provide it ({}) and the module \
                 neither defines nor selectively imports it, so no definition can be selected. Qualify \
                 the reference with a selective import (`use <module>.{{{name}}}`) naming the intended \
                 definition, or rename the duplicate definitions to unique names. \
                 [compiler_cross_module_private_symbol_collision]",
                owners.len(),
                owners.join(", "),
            )));
        }
        match declarers.into_iter().next() {
            Some(found) => found,
            None => return Ok(None),
        }
    };
    // The binding names a module, and that module may declare several
    // overloads of the name (`fn kind<T>(v: T)` beside `fn kind(o: Other)`):
    // the arguments choose among ALL of them. The resolved `target` is only
    // the first declaration found, so scoring it alone bound whichever one
    // was registered first. This also changes non-generic sets: with
    // `la.f(a: i64)` and `la.f(x)`, `use la.{f}` + `f("s")` now runs la's
    // `f(x)` instead of falling through to another module's `f(s: text)`.
    // `pool` is the call's own overload list (no per-call allocation);
    // only an aliased import (`use m.{f as g}`) looks its source name up.
    // Bug: interpreter_generic_overload_candidate_never_scores_2026-11-30.
    let alias_pool;
    let import_pool: &[Arc<FunctionDef>] = if source_name == name {
        pool
    } else {
        alias_pool = all_candidates(&source_name, functions);
        &alias_pool
    };
    if let Some(own) = own {
        return own_vs_import_bound(name, &own, pool, &target, import_pool, values, named);
    }
    if debug_dupdispatch() {
        eprintln!(
            "[dupdispatch] import-bound name={name} current={current} source_owner={source_owner} source_name={source_name} target_owner={:?}",
            function_module_owner(&target)
        );
    }
    Ok(best_declared(&target, import_pool, &|f| overload_score(f, None, values)).map(|(_, f)| f))
}

/// The best-scoring definition among `first` and every other definition in
/// `pool` declared by `first`'s owning module (just `first` when its owner
/// is unknown). Higher score wins; an exact tie goes to the candidate with
/// fewer type parameters, then to the earlier one (`first` leads).
fn best_declared(
    first: &Arc<FunctionDef>,
    pool: &[Arc<FunctionDef>],
    score: &dyn Fn(&FunctionDef) -> Option<usize>,
) -> Option<(usize, Arc<FunctionDef>)> {
    let mut best: Option<(usize, &Arc<FunctionDef>)> = score(first).map(|s| (s, first));
    // Fast path: a pool holding no definition besides `first` has no
    // sibling to rank, so its owner is never looked up.
    if pool.iter().all(|candidate| Arc::ptr_eq(candidate, first)) {
        return best.map(|(s, f)| (s, Arc::clone(f)));
    }
    // Same-owner siblings of `first`, found under ONE borrow of the owner
    // map with no `Arc` clone per candidate; scored after the borrow ends.
    let siblings: smallvec::SmallVec<[bool; 8]> = FUNCTION_MODULE_OWNER.with(|cell| {
        let owners = cell.borrow();
        let owner = match owners.get(&(Arc::as_ptr(first) as usize)) {
            Some(recorded) => Some(Arc::clone(recorded)),
            None => attribute_module_owner(first),
        };
        pool.iter()
            .map(|candidate| {
                owner
                    .as_deref()
                    .is_some_and(|owner| !Arc::ptr_eq(candidate, first) && owned_by(&owners, candidate, owner))
            })
            .collect()
    });
    for (candidate, _) in pool.iter().zip(&siblings).filter(|(_, sibling)| **sibling) {
        if let Some(s) = score(candidate) {
            let better = match &best {
                None => true,
                Some((b, current)) => s > *b || (s == *b && fewer_type_params(candidate, current, None)),
            };
            if better {
                best = Some((s, candidate));
            }
        }
    }
    best.map(|(s, f)| (s, Arc::clone(f)))
}

/// The caller declares `name` AND imports another module's `name`: both are
/// visible, so the arguments choose. Each side is that module's whole
/// overload set (`best_declared`), represented by its best-fitting
/// definition. `Ok(None)` hands the call to the own-module-first selection
/// (the own definition fits at least as well); `Ok(Some(import))` when only
/// -- or best -- the import fits. Two distinct signatures that fit equally
/// well are a compile error, the twin of the HIR lowerer's
/// `select_flatten_call_candidate`.
fn own_vs_import_bound(
    name: &str,
    own: &Arc<FunctionDef>,
    own_pool: &[Arc<FunctionDef>],
    import: &Arc<FunctionDef>,
    import_pool: &[Arc<FunctionDef>],
    values: &[Value],
    named: bool,
) -> Result<Option<Arc<FunctionDef>>, CompileError> {
    if Arc::ptr_eq(own, import)
        || function_module_owner(own).is_some_and(|o| function_module_owner(import).is_some_and(|i| i == o))
    {
        return Ok(None);
    }
    // Named arguments do not rank (positional `values` misorder them): fit
    // is arity-only and any two fitting candidates tie, mirroring the HIR
    // lowerer.
    let score = |f: &FunctionDef| {
        if named {
            let required = f.params.iter().filter(|p| p.default.is_none()).count();
            (values.len() >= required && values.len() <= f.params.len()).then_some(0)
        } else {
            overload_score(f, None, values)
        }
    };
    let Some((import_score, import)) = best_declared(import, import_pool, &score) else {
        return Ok(None);
    };
    match best_declared(own, own_pool, &score) {
        None => Ok(Some(import)),
        Some((own_score, _)) if own_score > import_score => Ok(None),
        Some((own_score, _)) if own_score < import_score => Ok(Some(import)),
        Some((_, own)) => {
            // A position spelled with the definition's own type parameter
            // accepts anything, exactly like an untyped one, so it renders
            // as `_`: `fn f(x)` and `fn f<T>(x: T)` are the same signature
            // and the own definition keeps winning the tie.
            let sig = |f: &FunctionDef| {
                f.params
                    .iter()
                    .map(|p| match &p.ty {
                        Some(t) if !type_mentions_param(t, &f.generic_params) => format!("{t:?}"),
                        _ => "_".to_string(),
                    })
                    .collect::<Vec<_>>()
            };
            if sig(&own) == sig(&import) {
                return Ok(None);
            }
            Err(CompileError::semantic(format!(
                "ambiguous call to `{name}`: this module defines `{name}` and also imports one, and the arguments fit both definitions equally. Rename one definition or import the other under an alias. [compiler_cross_module_private_symbol_collision]"
            )))
        }
    }
}

/// The extern an aliased import binds `name` to, if any: walk the calling
/// module's `use m.{x as name}` binding (and re-export facades, bounded) to a
/// source name that is a registered extern under a DIFFERENT name.
pub(crate) fn aliased_extern_target(name: &str) -> Option<String> {
    let current = CURRENT_EXEC_MODULE
        .with(|cell| cell.borrow().clone())
        .unwrap_or_else(|| Arc::from("<entry>"));
    let (mut owner, mut source) =
        crate::interpreter::owner_bindings(&current).and_then(|b| b.get(name).map(std::borrow::Cow::into_owned))?;
    for _ in 0..8 {
        if source != name && EXTERN_FUNCTIONS.with(|cell| cell.borrow().contains(source.as_str())) {
            // A body-less alias binds the target its DECLARING module names
            // (todo 1138), not whatever the caller would resolve `source` to.
            return Some(crate::interpreter::extern_link_target_of(&owner, &source).unwrap_or(source));
        }
        let (next_owner, next_source) =
            crate::interpreter::owner_bindings(&owner).and_then(|b| b.get(&source).map(std::borrow::Cow::into_owned))?;
        if next_owner == owner && next_source == source {
            return None;
        }
        owner = next_owner;
        source = next_source;
    }
    None
}

/// The function an aliased import binds `name` to in the lexical calling
/// module (`use m.{f as name}`), when the alias differs from the source.
fn aliased_function_target(name: &str, functions: &HashMap<String, Arc<FunctionDef>>) -> Option<Arc<FunctionDef>> {
    let current = lexical_caller_owner();
    let (owner, source) =
        crate::interpreter::owner_bindings(&current).and_then(|b| b.get(name).map(std::borrow::Cow::into_owned))?;
    if source == name {
        return None;
    }
    walk_import_binding_to_declaration(&current, owner, source, functions).map(|(_, _, def)| def)
}

/// True when `func`'s owning module matches the module of the function whose
/// body is currently executing. False (never preferred) when either side is
/// unknown, so callers with no module info behave exactly as before.
fn is_current_module_candidate(func: &Arc<FunctionDef>) -> bool {
    let current = CURRENT_EXEC_MODULE.with(|cell| cell.borrow().clone());
    let owner = function_module_owner(func);
    if debug_overload_select() {
        println!("[module-tie] fn={} current={:?} owner={:?}", func.name, current, owner);
    }
    match (current, owner) {
        (Some(cur), Some(owner)) => cur == owner,
        _ => false,
    }
}

/// Runtime-tier library directories. Each runtime tier of the standard
/// library re-declares its shim modules under its own family
/// (`src/lib/<tier>/engine/render/shader.spl` and friends), and those
/// per-tier declarations of one struct are intended to be interchangeable:
/// a `gc_async_mut` value handed to a parameter typed by another tier's
/// byte-identical shim is the same type, not a wrong-owner argument.
const RUNTIME_TIER_DIRS: [&str; 9] = [
    "gc_async_immut",
    "gc_async_mut",
    "gc_sync_immut",
    "gc_sync_mut",
    "nogc_async_immut",
    "nogc_async_mut",
    "nogc_async_mut_noalloc",
    "nogc_sync_immut",
    "nogc_sync_mut",
];

/// Whether the class registry owner path lives inside a runtime-tier library
/// directory (the `src/lib/<tier>/` component of a normalized module path).
fn is_runtime_tier_owner(owner: &str) -> bool {
    // Anchored to a src/lib/<tier-family> prefix (normalized to '/'): any
    // single path component must not qualify, or a user directory literally
    // named `gc_async_mut` would satisfy the tier-owner leg of the
    // tier-shim exemption.
    let normalized = owner.replace('\\', "/");
    let mut parts = normalized.split('/');
    let src = parts.next() == Some("src") && parts.next() == Some("lib");
    src && parts.next().is_some_and(|family| RUNTIME_TIER_DIRS.contains(&family))
}

/// Structural layout identity: same value/reference kind and the same field
/// names in the same order with the same declared types.
fn same_class_layout(a: &ClassDef, b: &ClassDef) -> bool {
    a.is_value_type == b.is_value_type
        && a.fields.len() == b.fields.len()
        && a.fields.iter().zip(&b.fields).all(|(x, y)| x.name == y.name && x.ty == y.ty)
}

/// Tier-shim exemption predicate for `provable_class_rejection`. True when
/// the value's class is one of a same-named family whose EVERY definition is
/// declared inside runtime-tier shim directories and is layout-identical to
/// the value's own definition. Same-name classes from anywhere else (user
/// modules, test fixtures) never qualify: a genuinely different owner of an
/// identically-laid-out class keeps its E1003 rejection. The value carries
/// an owner-exact (`__spl_flat_...`) identity here: owner-exact matching can
/// never succeed across tiers even though the shim declarations are
/// byte-identical, so without the exemption every legitimate cross-tier
/// call of the family reports a spurious "selects none of the overloads"
/// (doc/08_tracking/bug/provable_class_rejection_rejects_tier_shim_structs_2026-11-28.md).
fn tier_shim_family_equivalent(instance_class: &str) -> bool {
    let source = crate::interpreter::flatten_owner_source_name(instance_class);
    let defs = crate::interpreter::owned_class_candidates(source);
    if defs.len() < 2 {
        return false;
    }
    let Some((_, instance_def)) = defs.iter().find(|(_, def)| def.name == instance_class) else {
        return false;
    };
    defs.iter()
        .all(|(owner, def)| is_runtime_tier_owner(owner) && same_class_layout(def, instance_def))
}

/// Whether `ty` names one of `params` (a function's own type parameters)
/// anywhere inside it: `T`, `Option<T>`, `[T]`, `Dict<K, V>`, `T?`, `(T, i64)`,
/// `fn(T) -> U`, ... Such a parameter cannot prove a class mismatch, since
/// `value_matches_type` compares only the outer name. Exhaustive on purpose:
/// a new `Type` variant must decide here whether it can carry a parameter.
fn type_mentions_param(ty: &Type, params: &[String]) -> bool {
    if params.is_empty() {
        return false;
    }
    let any = |types: &[Type]| types.iter().any(|t| type_mentions_param(t, params));
    match ty {
        Type::Simple(name) => params.iter().any(|p| p == name),
        Type::Generic { name, args } => params.iter().any(|p| p == name) || any(args),
        Type::Capability { inner, .. } | Type::Pointer { inner, .. } | Type::Optional(inner) => {
            type_mentions_param(inner, params)
        }
        Type::Tuple(items) | Type::Union(items) => any(items),
        Type::LabeledTuple(fields) => fields.iter().any(|f| type_mentions_param(&f.ty, params)),
        Type::Array { element, .. } | Type::Simd { element, .. } => type_mentions_param(element, params),
        Type::Function { params: fn_params, ret } => {
            any(fn_params) || ret.as_deref().is_some_and(|r| type_mentions_param(r, params))
        }
        Type::Constructor { target, args } => {
            type_mentions_param(target, params) || args.as_deref().is_some_and(any)
        }
        Type::TypeBinding { value, .. } => type_mentions_param(value, params),
        Type::DynTrait(name) => params.iter().any(|p| p == name),
        Type::UnitWithRepr { .. }
        | Type::SelfType
        | Type::ConstKeySet { .. }
        | Type::DependentKeys { .. } => false,
    }
}

/// A discriminating class-argument position where every arity-compatible
/// candidate declares a typed parameter that rejects the value. Returns the
/// demangled class name only when the mismatch is provable at runtime: the
/// value carries a concrete class identity (an aggregate class, never an
/// erased/untyped value) and no fallback dispatch could legitimately accept
/// it. The per-candidate comparison mirrors `overload_score`'s owner-scoped
/// walk, so a candidate can never disagree with the score that rejected it,
/// except for the runtime-tier shim families above, whose owner-exact
/// identity can never match across tiers (byte-identical per-tier
/// re-declarations of one struct).
/// Bug: interpreter_wrong_owner_arg_overload_fallthrough_2026_11_27.
fn provable_class_rejection(
    candidates: &[Arc<FunctionDef>],
    values: &[Value],
    class: Option<StaticOwner<'_>>,
) -> Option<String> {
    let owner_exact = crate::interpreter::renamed_classes_present()
        && values.iter().any(|value| {
            value
                .aggregate_class()
                .is_some_and(|class| class.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX))
        });
    let arity_ok = |func: &FunctionDef| {
        let required = func.params.iter().filter(|p| p.default.is_none()).count();
        (required..=func.params.len()).contains(&values.len())
    };
    for (index, value) in values.iter().enumerate() {
        let Some(class_name) = value.aggregate_class() else {
            continue;
        };
        let value_source = crate::interpreter::flatten_owner_source_name(class_name);
        let mut saw_typed = false;
        let mut saw_same_name = false;
        let mut accepted = false;
        for func in candidates {
            if !arity_ok(func) {
                continue;
            }
            let Some(param) = func.params.get(index) else {
                continue;
            };
            let Some(ty) = &param.ty else {
                // An untyped parameter accepts every value; this position
                // cannot prove a mismatch.
                accepted = true;
                break;
            };
            // A parameter whose type mentions one of the candidate's type
            // parameters (`fn f<T>(value: T)`, `Option<T>`, `[T]`, ..., or a
            // class-level `T` of a mangled `Class__m` static method) cannot
            // prove a mismatch, exactly like an untyped one;
            // `value_matches_type` compares `T` (or `Option`) as a class name
            // and would turn every class argument into a rejection.
            // Regression of interpreter_wrong_owner_arg_overload_fallthrough_2026_11_27.
            if ScopeParams::of(func, class).mentioned_in(ty) {
                accepted = true;
                break;
            }
            saw_typed = true;
            if !saw_same_name {
                if let Type::Simple(ty_name) | Type::Generic { name: ty_name, .. } = ty {
                    saw_same_name = crate::interpreter::flatten_owner_source_name(ty_name) == value_source;
                }
            }
            let owner = self::core::function_exec::function_module_owner(func);
            let matched = if owner_exact {
                crate::interpreter::with_exec_owner(owner, || value_matches_type(value, ty))
            } else {
                value_matches_type(value, ty)
            };
            if matched {
                accepted = true;
                break;
            }
        }
        if saw_typed && !accepted {
            // A discriminating parameter spelled with the value's own class
            // name may still be a runtime-tier shim declaration: the
            // owner-exact walk above can never match across tiers, so the
            // fall-through dispatch (pre-2026-11-27 behavior) resolves the
            // call instead of reporting a spurious rejection.
            if owner_exact && saw_same_name && tier_shim_family_equivalent(class_name) {
                continue;
            }
            return Some(crate::interpreter::flatten_owner_source_name(class_name).to_string());
        }
    }
    None
}

/// The evaluated values with every positional `x.?` argument replaced by its
/// presence bool (`Nil` -> false, anything else -> true), for overload
/// selection only. `None` when no `.?` argument exists or the values cannot be
/// aligned with the argument list (named or spread arguments).
fn presence_selection_values(args: &[Argument], values: &[Value]) -> Option<Vec<Value>> {
    if args.len() != values.len() || args.iter().any(|a| a.name.is_some() || a.label.is_some()) {
        return None;
    }
    if !args.iter().any(|a| matches!(a.value, Expr::ExistsCheck(_))) {
        return None;
    }
    Some(
        args.iter()
            .zip(values)
            .map(|(arg, value)| match (&arg.value, value) {
                (Expr::ExistsCheck(_), Value::Bool(_)) => Value::Bool(true),
                (Expr::ExistsCheck(_), Value::Nil) => Value::Bool(false),
                (Expr::ExistsCheck(_), _) => Value::Bool(true),
                _ => value.clone(),
            })
            .collect(),
    )
}

/// Error for a call whose discriminating class-typed argument no
/// arity-compatible overload accepts. Owner decision 2026-11-09 (no
/// last-definition fallback): the lowering lanes report the analogous
/// `AmbiguousCallable` at HIR time; this is the interpreter's counterpart.
/// The candidate count is deliberately omitted: the registered overload set
/// holds both a definition and its mangled `$dupN` twin, so a raw count
/// disagrees with the "N co-compiled definitions" collision warning.
fn no_matching_overload_error(name: &str, rejected_class: &str) -> CompileError {
    let ctx = ErrorContext::new()
        .with_code(codes::TYPE_MISMATCH)
        .with_help(
            "the argument's class is not the one any overload's parameter declares \
             (another module's same-named class is a different type); pass an argument \
             the overload accepts, or import the intended definition selectively",
        );
    CompileError::semantic_with_context(
        format!("ambiguous call to `{name}`: argument of class `{rejected_class}` selects none of the overloads"),
        ctx,
    )
}

fn select_overload(
    candidates: &[Arc<FunctionDef>],
    values: &[Value],
    class: Option<StaticOwner<'_>>,
) -> Option<Arc<FunctionDef>> {
    let mut best: Option<(usize, Arc<FunctionDef>)> = None;
    for func in candidates {
        if let Some(score) = overload_score(func, class, values) {
            match &best {
                // Exact tie: keep the existing first-registered candidate
                // UNLESS the new one is the candidate defined in the calling
                // function's own module and the current best is not — this
                // is the sole behavior change from the historical
                // "keep first on tie" rule, scoped to fix the cross-module
                // unqualified same-name/same-arity collision (see
                // doc/08_tracking/bug/interp_cross_module_struct_field_collision_2026-07-04.md).
                // When module ownership is unknown for either candidate,
                // `is_current_module_candidate` is false for both and this
                // arm is a no-op, so untagged call sites are unaffected.
                // Within the same module standing, the candidate with fewer
                // type parameters wins (`g(v)` over `g<T>(v: T)`), so a
                // generic/untyped tie does not depend on declaration order.
                Some((best_score, best_func)) if *best_score == score => {
                    let (best_cur, new_cur) = (is_current_module_candidate(best_func), is_current_module_candidate(func));
                    if (!best_cur && new_cur) || (best_cur == new_cur && fewer_type_params(func, best_func, class)) {
                        best = Some((score, Arc::clone(func)));
                    }
                }
                Some((best_score, _)) if *best_score > score => {}
                _ => best = Some((score, Arc::clone(func))),
            }
        }
    }
    best.map(|(_, func)| func)
}

pub(crate) fn select_named_static_overload<'a, I, F>(
    candidates: I,
    method_name: &str,
    values: &[Value],
) -> Option<Arc<FunctionDef>>
where
    I: IntoIterator<Item = &'a F>,
    F: Borrow<FunctionDef> + 'a,
{
    let named: Vec<Arc<FunctionDef>> = candidates
        .into_iter()
        .filter_map(|func| {
            let func = func.borrow();
            let is_static = func.is_static || !func.params.iter().any(|param| param.name == METHOD_SELF);
            if func.name == method_name && is_static {
                Some(Arc::new(func.clone()))
            } else {
                None
            }
        })
        .collect();

    if debug_overload_select() {
        if let Ok(mut file) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open("/tmp/simple_overload_debug.log")
        {
            let _ = writeln!(
                file,
                "method={method_name} candidates={} values={:?}",
                named.len(),
                values.iter().map(|v| v.type_name()).collect::<Vec<_>>()
            );
            for func in &named {
                let _ = writeln!(
                    file,
                    "  fn={} params={:?}",
                    func.name,
                    func.params.iter().map(|p| &p.ty).collect::<Vec<_>>()
                );
            }
        }
    }

    match named.len() {
        0 => None,
        1 => named.into_iter().next(),
        _ => select_overload(&named, values, None),
    }
}

/// Evaluate arguments and dispatch a matching static method overload while
/// enforcing static bool-literal admission before callee execution (and before
/// argument evaluation when there is a single matching-name static method).
#[allow(clippy::too_many_arguments)]
fn eval_and_exec_static_overload<'a, I, F>(
    candidates: I,
    method_name: &str,
    type_name: &str,
    args: &[Argument],
    track_new_guard: bool,
    warn_deprecated_new: bool,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError>
where
    I: IntoIterator<Item = &'a F> + Clone,
    F: Borrow<FunctionDef> + 'a,
{
    let mut static_matching = candidates.clone().into_iter().filter_map(|func| {
        let f = func.borrow();
        let is_static = f.is_static || !f.params.iter().any(|param| param.name == METHOD_SELF);
        (f.name == method_name && is_static).then_some(f)
    });
    let Some(first) = static_matching.next() else {
        return Ok(None);
    };
    if static_matching.next().is_none() {
        reject_accessor_args(&first.name, &first.params, args, env, functions, classes, enums)?;
        core::reject_typed_literal_args_for_slice(&first.params, args).map_err(|e| core::name_callee(e, first))?;
    }
    let (evaluated_args, arg_places) =
        core::evaluate_arguments_with_places(args, env, functions, classes, enums, impl_methods)?;
    let Some(func) = select_named_static_overload(candidates, method_name, &evaluated_args) else {
        return Ok(None);
    };
    core::reject_typed_literal_args_for_slice(&func.params, args).map_err(|e| core::name_callee(e, &func))?;
    let is_new_method = track_new_guard && method_name == "new";
    if is_new_method {
        if warn_deprecated_new {
            eprintln!(
                "[WARN] Deprecated: {}.new() should be replaced with {}(). Use direct construction instead.",
                type_name, type_name
            );
        }
        core::IN_NEW_METHOD.with(|set| set.borrow_mut().insert(type_name.to_string()));
    }
    let result = core::exec_function_with_values_and_writeback(
        &func,
        evaluated_args,
        arg_places,
        args,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    );
    if is_new_method {
        core::IN_NEW_METHOD.with(|set| set.borrow_mut().remove(type_name));
    }
    result.map(Some)
}

/// Dispatch an already-evaluated `Value` as a callable.
///
/// Returns `Ok(Some(result))` when `val` was callable and the call was made,
/// and `Ok(None)` when `val` is not callable so the caller can continue its own
/// resolution chain. This is the single place that knows which `Value` variants
/// are invocable; both the bare-identifier callee path and the field-access
/// callee path route through it so `f(x)`, `(self.f)(x)` and `(obj.f)(x)` agree.
pub(crate) fn call_value_as_callable(
    val: Value,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    call_value_as_callable_once(val, args, &mut None, env, functions, classes, enums, impl_methods)
}

/// `call_value_as_callable` that evaluates each argument expression AT MOST
/// ONCE across a whole resolution chain. `pre` holds the argument values when
/// an earlier stage already evaluated them (one per `args` entry); they are
/// used instead of re-evaluating `args`, which then only supply names and
/// write-back places. When this call evaluates the arguments itself and then
/// declines (`Ok(None)`, e.g. an object without `__call__`), the values are
/// left in `pre` so the caller's next stage reuses them.
/// Bug: seed_call_arg_double_eval_after_overload_probe_2026-11-28.
#[allow(clippy::too_many_arguments)] // reason: call_value_as_callable plus the shared pre-evaluated slot
pub(crate) fn call_value_as_callable_once(
    val: Value,
    args: &[Argument],
    pre: &mut Option<PreArgs>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // Callable objects use the `__call__` protocol and need `val` by reference,
    // so they are handled before the by-value match below takes ownership.
    if matches!(val, Value::Object { .. } | Value::ClassInstance(_)) {
        if pre.is_none() {
            // Keep the places: if `__call__` declines, a later arm reuses them
            // for `mut` write-back.
            *pre = Some(core::evaluate_arguments_with_places(args, env, functions, classes, enums, impl_methods)?);
        }
        let evaluated_args = pre.as_ref().map(|(values, _)| values.as_slice()).unwrap_or(&[]);
        return super::interpreter_control::call_method_if_exists(
            &val,
            "__call__",
            evaluated_args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        );
    }

    match val {
        Value::Function { name: fn_name, def, captured_env } => {
            let mut captured_env_clone = Env::clone(&captured_env);
            // letrec: bind the function under its OWN name before running the body.
            //
            // `captured_env` was cloned by `exec_block_closure_into` BEFORE the
            // closure was inserted into the block scope, so a nested `fn` cannot see
            // itself. That was invisible while Priority 5 answered every call from
            // the flat `functions` map; now that the closure wins (Priority 4.9), a
            // recursive nested `fn` would fail with `variable <name> not found`
            // unless it is bound here. Only fills a name the captured scope does not
            // already define, so an outer binding of the same name still wins.
            if !captured_env_clone.contains_key(&fn_name) {
                captured_env_clone.insert(
                    fn_name.clone(),
                    Value::Function {
                        name: fn_name.clone(),
                        def: Arc::clone(&def),
                        captured_env: Arc::clone(&captured_env),
                    },
                );
            }
            // Named closures are execution join points too. Lexical function
            // bindings take precedence over the flat table, so interception
            // only at flat-function dispatch misses nested functions entirely.
            let intercept = core::aop_runtime::has_advice();
            if intercept {
                if let Some(denial) =
                    core::aop_runtime::run_before(&def, env, functions, classes, enums, impl_methods)?
                {
                    return Ok(Some(denial));
                }
            }
            let result = match pre.take() {
                Some((values, places)) => core::exec_function_with_values_and_captured_env(
                    &def,
                    values,
                    places,
                    args,
                    env,
                    &captured_env_clone,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?,
                None => core::exec_function_with_captured_env(
                    &def,
                    args,
                    env,
                    &mut captured_env_clone,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?,
            };
            if intercept {
                core::aop_runtime::run_after(&def, &result, env, functions, classes, enums, impl_methods)?;
            }
            Ok(Some(result))
        }
        Value::Lambda {
            params,
            body,
            env: captured,
        } => {
            if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("pass arguments positionally to function values");
                return Err(CompileError::semantic_with_context(
                    crate::hir::named_arg_function_value_message("a lambda", named),
                    ctx,
                ));
            }
            let mut captured_clone = Env::clone(&captured);
            let result = match pre.take() {
                Some((values, _)) => core::exec_lambda_with_values(
                    &params,
                    &body,
                    args,
                    &values,
                    env,
                    &mut captured_clone,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?,
                None => core::exec_lambda(
                    &params,
                    &body,
                    args,
                    env,
                    &mut captured_clone,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?,
            };
            Ok(Some(result))
        }
        // `instantiate_class` has no pre-evaluated-values entry; a constructor
        // bound under a name that ALSO has module-fn overloads (the only way
        // `pre` is set here) fails closed instead of re-evaluating `args`.
        Value::Constructor { class_name } => {
            refuse_reevaluation(&class_name, "constructor value", pre)?;
            Ok(Some(core::instantiate_class(&class_name, args, env, functions, classes, enums, impl_methods)?))
        }
        // Calling a generator returns the next yielded value (or Nil if exhausted)
        Value::Generator(gen) => Ok(Some(gen.next().unwrap_or(Value::Nil))),
        Value::NativeFunction(native) => {
            if args.iter().any(|a| a.name.is_some()) {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("native functions do not support named arguments");
                return Err(CompileError::semantic_with_context(
                    "native function does not support named arguments".to_string(),
                    ctx,
                ));
            }
            let evaluated: Vec<Value> = match pre.take() {
                Some((values, _)) => values,
                None => args
                    .iter()
                    .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                    .collect::<Result<Vec<_>, _>>()?,
            };
            Ok(Some((native.func)(&evaluated)?))
        }
        _ => Ok(None),
    }
}

// NOTE: no #[allow] here. An attribute on a `thread_local!` invocation is
// applied to the macro call, not the items it expands to, so rustc ignores it
// and clippy reports `unused attribute `allow``, which is denied in CI.
thread_local! {
    /// Prelude names already reported by `warn_prelude_shadow_once`, so a
    /// shadowed builtin called in a loop warns once rather than per call.
    static PRELUDE_SHADOW_WARNED: std::cell::RefCell<std::collections::HashSet<String>> =
        std::cell::RefCell::new(std::collections::HashSet::new());
}

/// Priority-2 precedence: does the free-function builtin `name` win over a
/// same-named user definition?
///
/// A user-defined module-level `fn` wins, except for process-control names in
/// `PRELUDE_UNSHADOWABLE`.
/// See doc/08_tracking/bug/module_fn_shadowed_by_builtin_name_2026-08-21.md
pub fn builtin_wins_over_user_fn(name: &str, user_defined: bool) -> bool {
    !user_defined || super::interpreter_eval::PRELUDE_UNSHADOWABLE.contains(&name)
}

#[cfg(test)]
mod precedence_tests {
    use super::builtin_wins_over_user_fn;

    /// doc/08_tracking/bug/module_fn_shadowed_by_builtin_name_2026-08-21.md:
    /// a module-level `fn freeze`/`fn len` must beat the interpreter builtin.
    #[test]
    fn user_defined_function_wins_over_builtin() {
        assert!(builtin_wins_over_user_fn("freeze", false));
        assert!(builtin_wins_over_user_fn("len", false));
        assert!(!builtin_wins_over_user_fn("freeze", true));
        assert!(!builtin_wins_over_user_fn("len", true));
        for name in crate::interpreter::PRELUDE_UNSHADOWABLE {
            assert!(builtin_wins_over_user_fn(name, true));
        }
    }

    /// Owner decision 2026-11-11: `panic` is fenced like `exit`/`dprint`.
    #[test]
    fn panic_is_not_rebound_by_module_fn() {
        assert!(crate::interpreter::PRELUDE_UNSHADOWABLE.contains(&"panic"));
        assert!(builtin_wins_over_user_fn("panic", true));
    }
}

/// Report, once per name, that a user `fn` shadows a prelude builtin.
///
/// `fenced` distinguishes the two policies: a `PRELUDE_UNSHADOWABLE` name is
/// reported as *ignored* (the builtin still wins), any other prelude name is
/// reported as an *active* rebind so the hijack is at least visible.
///
/// Silenced by `SIMPLE_NO_PRELUDE_SHADOW_WARNING=1` for lanes that knowingly
/// ship shims; it is a diagnostic, not a gate.
fn warn_prelude_shadow_once(name: &str, functions: &HashMap<String, Arc<FunctionDef>>, fenced: bool) {
    if std::env::var("SIMPLE_NO_PRELUDE_SHADOW_WARNING").as_deref() == Ok("1") {
        return;
    }
    let first = PRELUDE_SHADOW_WARNED.with(|c| c.borrow_mut().insert(name.to_string()));
    if !first {
        return;
    }
    let where_ = functions
        .get(name)
        .map(|f| format!("line {}", f.span.line))
        .unwrap_or_else(|| "an overloaded definition".to_string());
    if fenced {
        eprintln!(
            "WARNING: `fn {name}` at {where_} shadows the prelude builtin `{name}`, \
             which is process-control and cannot be rebound -- the builtin is being used. \
             Rename the local function."
        );
    } else {
        eprintln!(
            "WARNING: `fn {name}` at {where_} shadows the prelude builtin `{name}` \
             and is being called INSTEAD of it. This applies to the whole program, \
             including modules that only imported this one transitively. Rename the \
             local function if that was not intended."
        );
    }
}

/// Adds the elapsed phase time to its counter on drop, so a phase that ends
/// in several `return`s is still accounted.
struct PhaseGuard(&'static std::sync::atomic::AtomicU64, Option<std::time::Instant>);

impl Drop for PhaseGuard {
    fn drop(&mut self) {
        crate::perf_counters::phase_end(self.0, self.1);
    }
}

/// Arguments the Priority-4 overload probe already evaluated (once, left to
/// right), with the caller place each one was read from for `mut` write-back.
pub(crate) type PreArgs = (Vec<Value>, Vec<Option<crate::interpreter::place::Place>>);

/// Fail closed when a dispatch arm that only takes unevaluated `args` is
/// reached after the Priority-4 overload probe already evaluated them:
/// running the arm would evaluate every argument expression a second time.
/// Bug: seed_call_arg_double_eval_after_overload_probe_2026-11-28.
fn refuse_reevaluation(name: &str, arm: &str, pre: &Option<PreArgs>) -> Result<(), CompileError> {
    debug_assert!(pre.is_none(), "call `{name}` reached the {arm} arm with pre-evaluated arguments");
    if pre.is_some() {
        return Err(CompileError::semantic(format!(
            "internal: call `{name}` reached the {arm} dispatch arm after its arguments were already evaluated; refusing to evaluate them twice [seed_call_arg_double_eval_after_overload_probe]"
        )));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_identifier_user_call(
    name: &String,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    use crate::perf_counters::{self as pc, phase_end, phase_start};
    let t = phase_start();
    // A pending `use lazy` of the calling module that binds `name` loads
    // before lookup, so a same-named function cannot answer for it.
    crate::interpreter::interpreter_module::force_lazy_import_bound_here(name, env, functions, classes)?;

    // `Opt__m(..)` where a block-local enum `Opt` is visible names its static
    // (`bind_block_enum_statics`), never a module `Opt`.
    if name.contains("__") {
        if let Some(enum_name) = crate::interpreter::block_enum_uninitialized_named(env, name) {
            return Err(crate::interpreter::block_enum_uninitialized_error(enum_name));
        }
        if let Some((def, mut frame)) = crate::interpreter::block_enum_static_frame_named(env, name) {
            return core::exec_function_with_captured_env(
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
        if let Some((enum_name, method)) = crate::interpreter::block_enum_masked_named(env, name) {
            return Err(crate::error::factory::unknown_enum_variant_or_method(method, enum_name));
        }
    }

    // `Opt__make(..)` where another module also declares an enum `Opt` and the
    // bare entry belongs to the first one loaded: follow the `Opt` the calling
    // module sees.
    if crate::interpreter::is_shared_enum_static(name) {
        let splits = name.match_indices("__").map(|(at, _)| (&name[..at], &name[at + 2..]));
        if let Some(scoped) = splits.filter(|(class, method)| !class.is_empty() && !method.is_empty()).find_map(|(class, method)| scoped_static_name(class, method, functions)) {
            return evaluate_identifier_user_call(&scoped, args, env, functions, classes, enums, impl_methods);
        }
    }

    // Priority 3.9: a LEXICAL local bound to a callable (`val resolve =
    // loader.resolve_fn`, a fn-typed parameter) shadows every module-level
    // and imported function of the same name. Priority 4's import binding
    // used to win here, so `resolve(..)` ran `std.path.resolve` instead of
    // the local closure. Only frame/block locals qualify, so module
    // functions mirrored into the env keep the overload/import selection.
    // Bug: seed_test_typed_fn_local_shadowed_by_global_2026-10-04.
    if env.is_local(name) && matches!(env.get(name), Some(Value::Function { .. } | Value::Lambda { .. })) {
        if let Some(val) = env.get(name).cloned() {
            if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                let is_fn_value = match &val {
                    Value::Lambda { .. } => true,
                    // A local/parameter holding a declared function (has a
                    // module owner) or an alias of a nested `fn` (called under
                    // a different name) is a function value per Decision 35.
                    // A nested `fn` called by its own name stays bound by name.
                    Value::Function { def, .. } => function_module_owner(def).is_some() || def.name != *name,
                    _ => false,
                };
                if is_fn_value {
                    let ctx = ErrorContext::new()
                        .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                        .with_help("pass arguments positionally to function values");
                    return Err(CompileError::semantic_with_context(
                        crate::hir::named_arg_function_value_message(&format!("`{name}`"), named),
                        ctx,
                    ));
                }
            }
            if let Some(result) = call_value_as_callable(val, args, env, functions, classes, enums, impl_methods)? {
                return Ok(result);
            }
        }
    }

    phase_end(&pc::EVALCALL_NS_P39_LOCAL, t);
    let t = phase_start();
    // Priority 4: Check overloaded regular functions before the flat map fallback.
    //
    // Every argument expression is evaluated AT MOST ONCE for this call. The
    // overload probe below has to evaluate the arguments to score candidates;
    // when it selects nothing (e.g. a `u8` value offered to an `i64` param
    // fails `value_matches_type`), the values are kept in `pre_evaluated` and
    // every later priority consumes them instead of evaluating `args` again.
    // Re-evaluating ran a side-effecting argument such as `reader.read_u8()`
    // twice. Bug: seed_call_arg_double_eval_after_overload_probe_2026-11-28.
    let mut pre_evaluated: Option<PreArgs> = None;
    let overloads = FUNCTION_OVERLOADS.with(|cell| cell.borrow().get(name).cloned());
    if let Some(overloads) = overloads {
        if overloads.len() > 1 {
            // One left-to-right pass: each argument is evaluated once and its
            // caller place recorded at that moment, for the `mut` write-back.
            let (evaluated_args, arg_places) =
                core::evaluate_arguments_with_places(args, env, functions, classes, enums, impl_methods)?;
            // An explicit `use m.{name}` in the calling module binds the
            // call to m's definition; only when no such binding resolves
            // does the historical score/tie selection below apply.
            if let Some(func) = import_bound_candidate(name, functions, &evaluated_args, args.iter().any(|a| a.name.is_some()), &overloads)? {
                // A glob import binds the name; it does not make it visible.
                // Judge the definition the binding resolved to (its own
                // name), not the call-site spelling.
                gate_private_call(&func.name, &func)?;
                let dsl = (!env.is_local(name)).then(|| bdd::begin_spec_dsl_def(&func)).flatten();
                let call_res = run_with_aop(&func, env, functions, classes, enums, impl_methods, |env, functions, classes| {
                    core::exec_function_with_values_and_writeback(
                        &func,
                        evaluated_args,
                        arg_places,
                        args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )
                });
                return bdd::finish_spec_dsl_def(args, dsl, call_res);
            }
            // Own-module definitions first: `FUNCTION_OVERLOADS` is keyed by
            // the bare name process-wide, so it also holds every OTHER
            // module's same-named fn. Scoring the whole set let another
            // module's private helper win a tie (first registered) or
            // outscore the caller's own (typed vs untyped parameter).
            // Bug: seed_private_fn_cross_module_collision_2026-11-24.
            let caller = lexical_caller_owner();
            let current_exec = CURRENT_EXEC_MODULE
                .with(|cell| cell.borrow().clone())
                .unwrap_or_else(|| Arc::clone(&caller));
            let own: Vec<Arc<FunctionDef>> = overloads
                .iter()
                .filter(|candidate| {
                    function_module_owner(candidate).is_some_and(|o| *o == *caller)
                })
                .cloned()
                .collect();
            let scoped_enum = crate::interpreter::shared_enum_statics_present()
                .then(|| scoped_static_enum(name))
                .flatten();
            let static_owner = mangled_static_owner(name, classes, enums, scoped_enum.as_deref());
            let local_callable_shadows = env.is_local(name)
                || matches!(
                    env.get(name),
                    Some(Value::Lambda { .. } | Value::NativeFunction(_))
                )
                || matches!(
                    env.get(name),
                    Some(Value::Function { def, .. }) if function_module_owner(def).is_none()
                );
            if own.is_empty()
                && static_owner.is_none()
                && !name.contains("__")
                && !local_callable_shadows
                && !caller_has_import_route_for(&current_exec, name, functions)
                && (*caller == *current_exec || !caller_has_import_route_for(&caller, name, functions))
            {
                let mut active_owners: Vec<String> = Vec::new();
                for candidate in &overloads {
                    if overload_score(candidate, static_owner, &evaluated_args).is_none() {
                        continue;
                    }
                    if let Some(owner) = function_module_owner(candidate) {
                        if crate::interpreter::is_active_eval_owner(&owner) {
                            let display = if &*owner == "<entry>" {
                                "<entry file>".to_string()
                            } else {
                                owner.to_string()
                            };
                            if !active_owners.contains(&display) {
                                active_owners.push(display);
                            }
                        }
                    }
                }
                active_owners.sort();
                if active_owners.len() > 1 {
                    let caller_display = if &*current_exec == "<entry>" {
                        "<entry file>"
                    } else {
                        &*current_exec
                    };
                    return Err(CompileError::semantic(format!(
                        "ambiguous call to `{name}`: {} co-compiled definitions ({}) and `{caller_display}` neither \
                         defines nor imports it, so no definition can be selected. Qualify the reference with \
                         a selective import (`use <module>.{{{name}}}`) naming the intended definition, or \
                         rename the duplicate definitions to unique names. \
                         [compiler_cross_module_private_symbol_collision]",
                        active_owners.len(),
                        active_owners.join(", "),
                    )));
                }
            }
            // When no candidate scores (untyped/erased argument values), the
            // flat map below is last-registration-wins across modules; the
            // calling module's own definition is what native lowering binds.
            // A class-typed argument rejected by every arity-compatible
            // candidate is a provable mismatch, not an erased/untyped value:
            // suppress the arity-only fallback below and report a type error
            // instead of letting the Priority-5 flat map (last registration,
            // no scoring) run some overload. Owner decision 2026-11-09 (no
            // last-definition fallback); interpreter lane of
            // interpreter_wrong_owner_arg_overload_fallthrough_2026_11_27.
            // A mangled `Class__m` static-method call scores the candidates the
            // class declares with the class's type parameters in scope.
            let mut rejected_class = provable_class_rejection(&overloads, &evaluated_args, static_owner);
            // `x.?` yields the present PAYLOAD (`T?`), which a `bool`
            // parameter binds as presence (`present_value_as_bool_arg`). When
            // that payload is a class instance no overload accepts, select as
            // if each `.?` argument were its presence bool -- the binder then
            // coerces exactly as it does for a single definition (JIT
            // agrees). Bug: seed_presence_operator_call_arg_typed_as_class_2026-12-16.
            // The rejection is dropped only when the presence view actually
            // selects a candidate: a `.?` payload no overload takes either way
            // keeps its error (no arity-only fall-through).
            let presence_selected = rejected_class
                .is_some()
                .then(|| presence_selection_values(args, &evaluated_args))
                .flatten()
                .and_then(|values| {
                    select_overload(&own, &values, static_owner)
                        .or_else(|| select_overload(&overloads, &values, static_owner))
                });
            if presence_selected.is_some() {
                rejected_class = None;
            }
            let selected = presence_selected
                .or_else(|| select_overload(&own, &evaluated_args, static_owner))
                .or_else(|| select_overload(&overloads, &evaluated_args, static_owner))
                .or_else(|| {
                    if rejected_class.is_some() {
                        return None;
                    }
                    candidate_declared_by(&caller, name, functions).filter(|own| {
                        let required = own.params.iter().filter(|p| p.default.is_none()).count();
                        (required..=own.params.len()).contains(&evaluated_args.len())
                    })
                });
            if let Some(rejected_class) = rejected_class {
                return Err(no_matching_overload_error(name, &rejected_class));
            }
            if let Some(func) = selected {
                gate_private_call(name, &func)?;
                if debug_dupdispatch() {
                    eprintln!(
                        "[dupdispatch] P4-overload name={name} owner={:?} current={:?}",
                        function_module_owner(&func),
                        CURRENT_EXEC_MODULE.with(|c| c.borrow().clone())
                    );
                }
                let dsl = (!env.is_local(name)).then(|| bdd::begin_spec_dsl_def(&func)).flatten();
                let call_res = run_with_aop(&func, env, functions, classes, enums, impl_methods, |env, functions, classes| {
                    core::exec_function_with_values_and_writeback(
                        &func,
                        evaluated_args,
                        arg_places,
                        args,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )
                });
                return bdd::finish_spec_dsl_def(args, dsl, call_res);
            }
            pre_evaluated = Some((evaluated_args, arg_places));
        }
    }

    phase_end(&pc::EVALCALL_NS_P4_OVERLOADS, t);
    let t = phase_start();
    // Priority 4.5: a function rebound by a user-defined decorator. The
    // decorated closure lives in `env` under `name`, but the undecorated
    // definition is still in `functions` (the original body needs it to
    // recurse), and Priority 5 below would therefore shadow the wrapper.
    // The sentinel is written by crate::decorator_apply and is scoped to
    // the same Env as the binding.
    // Only worth the key build + env cascade once a decorator has bound
    // anything in this process (see decorator_apply::DECORATED_FN_BOUND).
    if crate::decorator_apply::any_decorated_fn_bound()
        && env.get(&crate::decorator_apply::decorated_fn_key(name)).is_some()
    {
        if let Some(val) = env.get(name).cloned() {
            if let Some(result) = call_value_as_callable_once(val, args, &mut pre_evaluated, env, functions, classes, enums, impl_methods)? {
                return Ok(result);
            }
        }
    }

    phase_end(&pc::EVALCALL_NS_P45_DECORATED, t);
    let t = phase_start();
    // Priority 4.9: a nested `fn` declared inside a BLOCK CLOSURE (an `it`
    // block, or any lambda body) is registered TWICE by
    // `exec_block_closure_into`: once in `functions`, so the body can recurse,
    // and once in `env` as a `Value::Function` closing over the block's locals.
    // Priority 5 below finds the flat-map entry first and runs it against the
    // CALLER's env, which silently discards that capture -- the block's own
    // `val`s are simply not there, and the body dies with `variable ... not
    // found` (or, in the callback shape, reads zero). A `fn` nested in a plain
    // function body never hit this because that path (`node_exec.rs`) binds
    // only `env`, so Priority 6 handled it correctly.
    //
    // The test is simply: does the CURRENT SCOPE bind this name to a function?
    // If so it wins, because that is what lexical scoping means -- an inner
    // binding shadows an outer one, and the flat `functions` map is an outer
    // scope (plus a recursion aid), not a namespace that should outrank the
    // block you are standing in.
    //
    // This condition was originally `Arc::ptr_eq(env_def, flat_def)` -- the two
    // registrations had to be the SAME `Arc<FunctionDef>`. Pointer identity was
    // the right instinct (`CowEnv` is a copy-on-write overlay over a shared
    // base, so any "does the captured env look non-empty" heuristic says
    // nothing about what the closure can actually see), but it was too narrow:
    // it declines in exactly the case where two DIFFERENT nested `fn`s share a
    // name in different scopes. The flat map is keyed by the bare name, so the
    // second registration overwrites the first, the `Arc`s differ, and dispatch
    // fell through to Priority 5 and ran the OTHER scope's closure -- whose
    // block has already finished, so its locals are gone:
    //
    //     semantic: variable `base` not found
    //
    // Renaming one of the two, changing nothing else, made both work. See
    // doc/08_tracking/bug/nested_fn_name_collision_across_scopes_2026-09-19.md
    //
    // Recursion still resolves correctly under the wider rule: the letrec
    // binding puts the function under its own name in the captured env, so the
    // env lookup inside the body finds itself rather than a same-named
    // stranger.
    // See doc/08_tracking/bug/nested_fn_in_spec_block_loses_captured_local_2026-08-04.md
    let env_fn_binding_shadows_flat = matches!(env.get(name), Some(Value::Function { .. }));
    if env_fn_binding_shadows_flat {
        if let Some(val) = env.get(name).cloned() {
            // An env-bound import (notably `use m.{secret as s}`, which
            // never enters FUNCTION_OVERLOADS) is gated by the def's own
            // name; nested fns have no owner and pass.
            let mut dsl = None;
            if let Value::Function { def, .. } = &val {
                if !env.is_local(name)
                    && def.name != *name
                    && !functions.contains_key(name)
                    && aliased_function_target(name, functions).is_none()
                {
                    if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                        let ctx = ErrorContext::new()
                            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                            .with_help("pass arguments positionally to function values");
                        return Err(CompileError::semantic_with_context(
                            crate::hir::named_arg_function_value_message(&format!("`{name}`"), named),
                            ctx,
                        ));
                    }
                }
                gate_private_call(&def.name, def)?;
                if !env.is_local(name) {
                    dsl = bdd::begin_spec_dsl_def(def);
                }
            }
            match call_value_as_callable_once(val, args, &mut pre_evaluated, env, functions, classes, enums, impl_methods) {
                Ok(Some(result)) => return bdd::finish_spec_dsl_def(args, dsl, Ok(result)),
                Ok(None) => {}
                Err(err) => return bdd::finish_spec_dsl_def(args, dsl, Err(err)),
            }
        }
    }

    phase_end(&pc::EVALCALL_NS_P49_ENV_SHADOW, t);
    // Priority 5: Check regular functions (user-defined) — most common case
    if let Some(func) = functions.get(name).cloned() {
        gate_private_call(name, &func)?;
        let t = phase_start();
        let _flat_exec = PhaseGuard(&pc::EVALCALL_NS_P5_FLAT_EXEC, t);
        if debug_dupdispatch() {
            eprintln!(
                "[dupdispatch] P5-flat name={name} owner={:?} current={:?}",
                function_module_owner(&func),
                CURRENT_EXEC_MODULE.with(|c| c.borrow().clone())
            );
        }
        let dsl = (!env.is_local(name)).then(|| bdd::begin_spec_dsl_def(&func)).flatten();
        // AOP join point. `has_advice()` is a thread-local emptiness check,
        // so a program with no `on pc{...}` declaration pays nothing.
        // Arguments the Priority-4 overload probe already evaluated are reused,
        // never evaluated a second time (see `pre_evaluated`).
        let pre = pre_evaluated.take();
        let has_advice = core::aop_runtime::has_advice();
        if !has_advice && pre.is_none() && dsl.is_none() {
            if let core::fast_fn::FastCallOutcome::Executed(fast_res) =
                core::fast_fn::try_exec_fast_fn(&func, args, env, functions, classes, enums, impl_methods)?
            {
                return bdd::finish_spec_dsl_def(args, dsl, Ok(fast_res));
            }
        }
        let run = |env: &mut Env, functions: &mut HashMap<String, Arc<FunctionDef>>, classes: &mut HashMap<String, Arc<ClassDef>>| match pre {
            Some((values, places)) => core::exec_function_with_values_and_writeback(
                &func, values, places, args, env, functions, classes, enums, impl_methods,
            ),
            None => core::exec_function(&func, args, env, functions, classes, enums, impl_methods, None),
        };
        let call_res = run_with_aop(&func, env, functions, classes, enums, impl_methods, run);
        return bdd::finish_spec_dsl_def(args, dsl, call_res);
    }

    // `pre_evaluated` can still be set below only when `name` has module-fn
    // overloads but no flat-map entry; Priority 6 consumes it. The mock,
    // bitfield, class-constructor, context and aliased-extern arms take the
    // unevaluated `args`, so they fail closed if reached with it set rather
    // than evaluating the arguments a second time.

    // Try mock library
    if mock::MOCK_BUILTIN_NAMES.contains(&name.as_str()) {
        refuse_reevaluation(name, "mock builtin", &pre_evaluated)?;
    }
    if let Some(result) = mock::eval_mock_builtin(name, args, env, functions, classes, enums, impl_methods)? {
        return Ok(result);
    }

    // A class renamed to its owner-exact symbol (same-named classes of several
    // flattened modules) is constructed as the executing module sees it: its
    // own declaration, or the one its import binds. The flat env/`classes`
    // slot for the bare name holds whichever owner registered last, so module
    // b's own `W(..)` built module a's W when b only imported `a.{Maybe2}`
    // (todo 899). Same rule as an identifier read (`owner_qualified_class_symbol`
    // in interpreter/expr/literals.rs).
    if crate::interpreter::owner_qualified_classes_enabled() && !env.is_local(name) {
        if let Some(class_name) = crate::interpreter::owner_qualified_class_symbol(name) {
            refuse_reevaluation(name, "class constructor", &pre_evaluated)?;
            return core::instantiate_class(&class_name, args, env, functions, classes, enums, impl_methods);
        }
    }
    if crate::interpreter::class_name_is_shared(name)
        && !env.is_local(name)
        && !matches!(
            env.get(name),
            Some(Value::Lambda { .. } | Value::Function { .. } | Value::NativeFunction(_))
        )
    {
        let caller = lexical_caller_owner();
        if let Some(def) = crate::interpreter::scoped_shared_class_def(name, &caller) {
            refuse_reevaluation(name, "class constructor", &pre_evaluated)?;
            classes.entry(def.name.clone()).or_insert_with(|| Arc::clone(&def));
            return core::instantiate_class(&def.name, args, env, functions, classes, enums, impl_methods);
        }
        if let Some(owners) = crate::interpreter::ambiguous_shared_class_owners(name, &caller) {
            if !all_runtime_tier_identical_classes(name) {
                let current_exec = CURRENT_EXEC_MODULE
                    .with(|cell| cell.borrow().clone())
                    .unwrap_or_else(|| Arc::clone(&caller));
                let caller_display = if &*current_exec == "<entry>" {
                    "<entry file>"
                } else {
                    &*current_exec
                };
                return Err(CompileError::semantic(format!(
                    "ambiguous call to `{name}`: {} co-compiled definitions ({}) and `{caller_display}` neither \
                     defines nor imports it, so no definition can be selected. Qualify the reference with \
                     a selective import (`use <module>.{{{name}}}`) naming the intended definition, or \
                     rename the duplicate definitions to unique names. \
                     [compiler_cross_module_private_symbol_collision]",
                    owners.len(),
                    owners.join(", "),
                )));
            }
        }
    }

    // Priority 6: Check env for decorated functions and closures (decorators store
    // the decorated version in env while the original remains in functions)
    if let Some(val) = env.get(name).cloned() {
        if let Value::Function { def, .. } = &val {
            if !env.is_local(name)
                && def.name != *name
                && !functions.contains_key(name)
                && aliased_function_target(name, functions).is_none()
            {
                if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                    let ctx = ErrorContext::new()
                        .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                        .with_help("pass arguments positionally to function values");
                    return Err(CompileError::semantic_with_context(
                        crate::hir::named_arg_function_value_message(&format!("`{name}`"), named),
                        ctx,
                    ));
                }
            }
        }
        if debug_dupdispatch() {
            eprintln!(
                "[dupdispatch] P6-env name={name} current={:?}",
                CURRENT_EXEC_MODULE.with(|c| c.borrow().clone())
            );
        }
        if let Some(result) = call_value_as_callable_once(val, args, &mut pre_evaluated, env, functions, classes, enums, impl_methods)? {
            return Ok(result);
        }
    }

    // Check bitfield constructors (e.g., Flags(raw) instantiation)
    let is_bitfield = BITFIELDS.with(|cell| cell.borrow().contains_key(name));
    if is_bitfield {
        refuse_reevaluation(name, "bitfield constructor", &pre_evaluated)?;
        return core::bitfield_support::instantiate_bitfield_from_args(
            name,
            args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        );
    }

    // Check class constructors (e.g., MyClass() instantiation)
    if classes.contains_key(name) {
        refuse_reevaluation(name, "class constructor", &pre_evaluated)?;
        return core::instantiate_class(name, args, env, functions, classes, enums, impl_methods);
    }

    // Check context object
    let context_obj = CONTEXT_OBJECT.with(|cell| cell.borrow().clone());
    if let Some(ctx) = context_obj {
        refuse_reevaluation(name, "context method", &pre_evaluated)?;
        return dispatch_context_method(&ctx, name, args, env, functions, classes, enums, impl_methods);
    }

    // An aliased import of an `extern fn` (`use m.{rt_x as y}`): externs are
    // never module exports, so the alias bound nothing. Follow the calling
    // module's recorded import binding to the extern it names.
    // Bug: seed_interpreter_aliased_extern_import_not_found_2026_10_19.
    if let Some(target) = crate::interpreter::extern_link_target(name).or_else(|| aliased_extern_target(name)) {
        refuse_reevaluation(name, "aliased extern", &pre_evaluated)?;
        return crate::interpreter::interpreter_extern::call_runtime_symbol(&target, args, env, functions, classes, enums, impl_methods);
    }

    // First use of a name bound by a pending `use lazy`: load that module now
    // and dispatch again (interpreter_module/lazy_imports.rs). The re-dispatch
    // evaluates `args` afresh, so it must not follow an overload probe that
    // already evaluated them (each argument runs at most once).
    if crate::interpreter::interpreter_module::force_lazy_import_for(name, env, functions, classes)? {
        refuse_reevaluation(name, "lazy-import retry", &pre_evaluated)?;
        return evaluate_identifier_user_call(name, args, env, functions, classes, enums, impl_methods);
    }

    // An aliased import of a module FUNCTION (`use m.{f as g}`) called from
    // that module's flattened global initializer (`val x = g()`): the
    // initializer runs in the entry frame, so neither the frame env nor
    // `functions` holds `g`. Follow the lexical owner's import binding to the
    // declaration. Bug: interp_flattened_initializer_aliased_fn_import_not_found_2026-12-18.
    if let Some(def) = aliased_function_target(name, functions) {
        refuse_reevaluation(name, "aliased import", &pre_evaluated)?;
        let callee = Value::Function {
            name: name.clone(),
            def,
            captured_env: Env::shared_empty(),
        };
        if let Some(result) = call_value_as_callable_once(callee, args, &mut pre_evaluated, env, functions, classes, enums, impl_methods)? {
            return Ok(result);
        }
    }

    // `Box__make(..)` where several modules declare `class Box`: no bare
    // registration answered, so follow the `Box` the calling module sees.
    if let Some(def) = scoped_static_function(name, functions) {
        refuse_reevaluation(name, "owner-scoped static method", &pre_evaluated)?;
        let callee = Value::Function {
            name: name.clone(),
            def,
            captured_env: Env::shared_empty(),
        };
        if let Some(result) = call_value_as_callable_once(callee, args, &mut pre_evaluated, env, functions, classes, enums, impl_methods)? {
            return Ok(result);
        }
    }

    // `Box__make(..)` with no registration and no `Box` in scope while several
    // modules declare it: say so instead of "not found".
    if let Some(error) = ambiguous_static_reference(name, functions) {
        return Err(error);
    }

    // If we reach here with an identifier name, the function is not found
    // E1002 - Undefined Function
    let known_names: Vec<&str> = functions.keys().map(|s| s.as_str()).collect();

    let suggestion = crate::error::typo::suggest_name(name, known_names.clone());
    let mut ctx = ErrorContext::new()
        .with_code(codes::UNDEFINED_FUNCTION)
        .with_help("check that the function is defined and in scope");

    // Every definition of this function may have been an inactive
    // `@cfg(<arch>)` variant stripped for the host target -- say so
    // instead of leaving a bare not-found (see pipeline::cfg_strip).
    if let Some(hint) = crate::pipeline::cfg_strip::stripped_fn_hint(name) {
        ctx = ctx.with_help(hint);
    }

    if let Some(best_match) = suggestion {
        ctx = ctx.with_help(format!("did you mean `{}`?", best_match));
    }

    if !known_names.is_empty() && known_names.len() <= 5 {
        let names_list = known_names.join(", ");
        ctx = ctx.with_note(format!("available functions: {}", names_list));
    }

    Err(CompileError::semantic_with_context(
        format!("function `{}` not found", name),
        ctx,
    ))
}

pub(crate) fn evaluate_call(
    callee: &Box<Expr>,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    // Priority 1: Check extern functions first (before builtins)
    let (callee_expr, call_type_args) = match callee.as_ref() {
        Expr::GenericInst { expr, type_args } => (expr.as_ref(), Some(type_args.clone())),
        other => (other, None),
    };
    // Explicit type arguments on a value (the comparison chain
    // `a < xs[i] > (c)` parsed as a generic call on `a`) or on a declared
    // non-generic function: same E1003 verdict as HIR lowering (Fable ruling
    // 2026-12-11 item 1).
    if let (Some(_), Expr::Identifier(name)) = (&call_type_args, callee_expr) {
        if explicit_type_args_rejected(name, env, functions, classes, enums) {
            return Err(CompileError::Semantic(
                crate::hir::lower::explicit_type_args_on_value_message(name),
            ));
        }
    }
    if let Some(type_args) = &call_type_args {
        let is_value = |n: &str| {
            env.get(n).is_some_and(|v| !is_env_type_binding(v))
                && !functions.contains_key(n)
                && !classes.contains_key(n)
                && !enums.contains_key(n)
        };
        if let Some(n) = crate::hir::lower::value_named_type_arg(type_args, &is_value) {
            return Err(CompileError::Semantic(crate::hir::lower::type_arg_names_value_message(n)));
        }
    }
    let _pending_generics = crate::interpreter::PendingCallGenericsGuard::push(
        call_type_args.map(|fn_args| crate::interpreter::PendingCallGenerics {
            fn_args: Some(fn_args),
            class_args: None,
            class_name: match callee_expr {
                Expr::Identifier(n) => Some(n.clone()),
                _ => None,
            },
        }),
    );
    let _clear_expected_target = crate::interpreter::push_expected_target_type(None);

    if let Expr::Identifier(name) = callee_expr {
        if name.starts_with('_') && name.len() > 1 {
            let owner = crate::interpreter::lexical_exec_owner(env);
            if candidate_declared_by(&owner, name, functions).is_none() {
                crate::interpreter::interpreter_module::force_all_lazy_imports_for_private_global(
                    name, env, functions, classes,
                )?;
                crate::interpreter::check_ambiguous_private_global(name, env)?;
            }
        }
        use crate::perf_counters::{self as pc, phase_end, phase_start};
        pc::bump(&pc::EVALCALL_IDENT_CALLS, 1);
        let t = phase_start();
        let is_extern = EXTERN_FUNCTIONS.with(|cell| {
            let externs = cell.borrow();
            let contains = externs.contains(name);
            if crate::is_debug_mode() && !contains && name.contains("_box_") {
                eprintln!("[DEBUG] Looking for '{}' in EXTERN_FUNCTIONS: {}", name, contains);
                eprintln!("[DEBUG] EXTERN_FUNCTIONS contains {} functions", externs.len());
                if externs.len() < 50 {
                    eprintln!("[DEBUG] Functions: {:?}", externs.iter().take(10).collect::<Vec<_>>());
                }
            }
            contains
        });
        // `EXTERN_FUNCTIONS` is seeded in bulk from the runtime's full symbol
        // manifest (`RUNTIME_SYMBOL_NAMES`, see interpreter_eval.rs), not just
        // from `extern fn` declarations actually parsed out of the running
        // program. That means a name can land in `EXTERN_FUNCTIONS` purely by
        // coincidentally matching a runtime symbol (e.g. `rt_array_len_safe`,
        // a local pure-Simple generic helper in lexer.spl/parser.spl that
        // happens to share its name with an unrelated Rust runtime export).
        // A local (possibly generic) function definition in scope must win
        // over that coincidental extern registration — only fall back to
        // extern dispatch when no local definition exists. See
        // doc/08_tracking/bug/seed_native_build_unknown_extern_rt_array_len_safe_2026-07-12.md.
        //
        // HOWEVER: `PRELUDE_EXTERN_FUNCTIONS` (print/exit/abs/...) lands in the
        // same `EXTERN_FUNCTIONS` set as those coincidental runtime symbols, so
        // this hatch used to apply to prelude builtins too -- a top-level
        // `fn exit` anywhere in the *transitive* import closure silently rebound
        // `exit` for the whole program. Two fences now apply:
        //   1. `PRELUDE_UNSHADOWABLE` names (process control) ignore the hatch
        //      entirely and always reach the builtin.
        //   2. Any other user-facing prelude name that IS shadowed warns once,
        //      naming the builtin and the shadowing definition's line.
        // See doc/08_tracking/bug/prelude_builtins_rebindable_by_transitive_import_2026-08-10.md
        let mut has_local_def = is_extern
            && (functions.contains_key(name.as_str())
                || FUNCTION_OVERLOADS.with(|cell| cell.borrow().contains_key(name.as_str())));
        if has_local_def && super::interpreter_eval::is_user_facing_prelude(name.as_str()) {
            if super::interpreter_eval::PRELUDE_UNSHADOWABLE.contains(&name.as_str()) {
                // Fence: the builtin always wins for process-control names.
                has_local_def = false;
                warn_prelude_shadow_once(name.as_str(), functions, true);
            } else {
                warn_prelude_shadow_once(name.as_str(), functions, false);
            }
        }
        // A fn-typed local/parameter named like a prelude builtin (`fn f(str: fn(i64) -> text)`)
        // is a value call and must win over the extern/builtin of the same name.
        // Evaluated only on the two branches that read it: the `env.get`
        // cascade it runs costs ~300 ns on an owned frame, and the common
        // user-function call (Priority 5) never needs the answer.
        let local_callable_shadows = |env: &Env| {
            !super::interpreter_eval::PRELUDE_UNSHADOWABLE.contains(&name.as_str())
                && matches!(
                    env.get(name.as_str()),
                    Some(Value::Function { .. }) | Some(Value::Lambda { .. }) | Some(Value::NativeFunction(_))
                )
        };
        phase_end(&pc::EVALCALL_NS_P1_EXTERN_CHECK, t);
        // A body-less extern alias the calling module binds (its own, or the
        // one its import names) beats an UNRELATED module's bodied function
        // of the same name; the caller's own bodied function still wins
        // inside `extern_link_target` (todo 1138).
        if is_extern && has_local_def && !local_callable_shadows(env) {
            if let Some(target) = crate::interpreter::extern_link_target(name) {
                return crate::interpreter::interpreter_extern::call_runtime_symbol(&target, args, env, functions, classes, enums, impl_methods);
            }
        }
        if is_extern && !has_local_def && !local_callable_shadows(env) {
            if runtime_profile::is_profiling_active() {
                runtime_profile::record_full_call(name, None, vec![], runtime_profile::CallType::Ffi);
            }
            let t = phase_start();
            let result = call_extern_function(name, args, env, functions, classes, enums, impl_methods);
            phase_end(&pc::EVALCALL_NS_P1_EXTERN_CALL, t);
            if runtime_profile::is_profiling_active() {
                runtime_profile::record_full_return(None);
            }
            return result;
        }
        let t = phase_start();

        // Priority 2: Try built-ins.
        //
        // NOTE: this used to claim "so builtins can't be shadowed". That was
        // FALSE for every prelude name the Priority-1 hatch above reaches: when
        // `has_local_def` was true the extern/builtin dispatch was skipped and
        // control fell through to the user function at Priority 4. Measured
        // 2026-08-10: 50 of the 51 user-facing prelude names were rebindable by
        // a transitively-imported top-level `fn` in the interpreter lane (43 of
        // 51 in the JIT lane). The fences added at Priority 1 are what actually
        // protects the names listed in `PRELUDE_UNSHADOWABLE`; every other
        // prelude name remains shadowable *by design*, but now warns.
        //
        // 2026-08-21: a user-defined module-level `fn` of the same name now
        // wins over a free-function builtin (`freeze`, `len`, ...), except for
        // process-control names in `PRELUDE_UNSHADOWABLE`. The gate is on the
        // CALL, not on its result: several `eval_builtin` arms evaluate their
        // arguments and have side effects. Warn once so it is never silent.
        // See doc/08_tracking/bug/module_fn_shadowed_by_builtin_name_2026-08-21.md
        let user_defined = functions.contains_key(name.as_str())
            || FUNCTION_OVERLOADS.with(|cell| cell.borrow().contains_key(name.as_str()));
        let builtin_wins = builtin_wins_over_user_fn(name.as_str(), user_defined);
        if user_defined && !builtin_wins && super::interpreter_eval::is_user_facing_prelude(name.as_str()) {
            warn_prelude_shadow_once(name.as_str(), functions, false);
        }
        if let Some(target_builtin) = super::interpreter_state::resolve_builtin_function_alias(name) {
            if let Some(result) = builtins::eval_builtin(&target_builtin, args, env, functions, classes, enums, impl_methods)? {
                return Ok(result);
            }
        }
        if builtin_wins && !local_callable_shadows(env) {
            if let Some(result) = builtins::eval_builtin(name, args, env, functions, classes, enums, impl_methods)? {
                return Ok(result);
            }
        }
        phase_end(&pc::EVALCALL_NS_P2_BUILTIN, t);
        let t = phase_start();

        // Priority 3: Try BDD framework for spec DSL names (describe/it/before_each/…).
        //
        // This MUST run before `functions.get(name)` below because the spec DSL in
        // `std/spec/dsl.spl` defines overloaded functions (e.g. `fn it(desc, block)` and
        // `fn it(desc, enabled, block)`) and the interpreter's function registry is a
        // flat `HashMap<String, Arc<FunctionDef>>` that overwrites prior entries on
        // name collision. That makes the 2-arg variants unreachable via
        // `functions.get`, causing `bind_args` to fail with
        // "function expects argument for parameter 'block'" whenever a system spec
        // reaches the interpreter via `run_file_interpreted`. The BDD builtin path
        // short-circuits this by handling the DSL names directly and only returns
        // `Some` for names it actually recognizes, so non-DSL calls still fall
        // through to the user-function lookup unchanged.
        // A spec-DSL name the CALLING module declares itself (`fn context(v)`
        // in a spec file) is that module's function, not the framework's: the
        // DSL arm used to intercept it and evaluate to nil. `std.spec` defines
        // the DSL names as real functions too, so "is user-defined" cannot be
        // the test -- only the lexical caller's own declaration shadows.
        // Bug: seed_same_name_fn_binding_2026-11-27 (form 2).
        let caller_shadows_dsl = bdd::is_bdd_dsl_name(name) && {
            let caller = lexical_caller_owner();
            !bdd::is_spec_framework_owner(&caller) && candidate_declared_by(&caller, name, functions).is_some()
        };
        if !caller_shadows_dsl {
            if let Some(result) = bdd::eval_bdd_builtin(name, args, env, functions, classes, enums, impl_methods)? {
                return Ok(result);
            }
        }
        phase_end(&pc::EVALCALL_NS_P3_BDD, t);
        return evaluate_identifier_user_call(name, args, env, functions, classes, enums, impl_methods);
    }

    // Handle module-style calls: module.function()
    if let Expr::FieldAccess { receiver, field } = callee.as_ref() {
        if let Expr::Identifier(module_name) = receiver.as_ref() {
            // First, check if the receiver is a module dict in env
            if let Some(Value::Dict(module_dict)) = env.get(module_name).cloned() {
                // Look up function in the module's exports
                if let Some(func_val) = crate::interpreter::module_dict_get(&module_dict, field) {
                    if let Value::Function { def, captured_env, .. } = func_val {
                        // Qualifying a private fn does not make it visible.
                        gate_private_call(&def.name, &def)?;
                        let mut captured_env_clone = Env::clone(&captured_env);
                        return run_with_aop(&def, env, functions, classes, enums, impl_methods, |env, functions, classes| {
                            core::exec_function_with_captured_env(
                                &def,
                                args,
                                env,
                                &mut captured_env_clone,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )
                        });
                    }
                    if let Value::Constructor { class_name } = func_val {
                        if let Some(ns_class_def) =
                            crate::interpreter::resolve_namespace_class(module_name, &module_dict, field)
                        {
                            return core::instantiate_class_with_def(
                                &class_name,
                                ns_class_def,
                                args,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            );
                        }
                        return core::instantiate_class(
                            &class_name,
                            args,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        );
                    }
                }
            }
            // Map.new()/Dict.new() parse as FieldAccess rather than Path. Treat
            // the public aliases like the existing HashMap/BTreeMap builtins so
            // bootstrap code receives a genuinely empty dictionary instead of
            // falling through to receiver lookup or a synthetic `__type__` row.
            // A user-defined class/struct registered under the same name takes
            // precedence: `use std.nogc_async_mut.src.map.{Map}` must get the
            // imported Map struct from `Map.new()`, not a builtin dict shadow
            // (doc/08_tracking/bug/map_insert_if_absent_missing_and_map_new_resolves_to_dict_2026-07-20.md).
            if field == "new"
                && matches!(module_name.as_str(), "Map" | "Dict" | "HashMap" | "BTreeMap")
                && !classes.contains_key(module_name.as_str())
            {
                return Ok(Value::Dict(std::sync::Arc::new(crate::value::DictMap::new())));
            }
            // Check for static method call on a type: Type.method()
            // This handles calls like Set.new() or Set.from_array()
            if field == "new" {
                let mut values = Vec::new();
                for arg in args {
                    values.push(evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?);
                }
                if let Ok(value) = crate::interpreter::instantiate_bitfield(module_name, &values) {
                    return Ok(value);
                }
            }
            // Class static methods, module-qualified: the class this source
            // module declares or imports under the name. This must run BEFORE
            // the impl-method tables below, which are merged by BARE type name
            // across every loaded module (`Config.default()` from a module that
            // imported A's `Config` used to run B's `impl Config: default`).
            let scoped_fa_class = crate::interpreter::resolve_class_in_scope(classes, module_name)?;
            if let Some(class_def) = scoped_fa_class.clone() {
                if let Some(result) = eval_and_exec_static_overload(
                    class_def.methods.iter(),
                    field,
                    module_name,
                    args,
                    true,
                    true,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(result);
                }
            }
            // Try local impl_methods first, then GLOBAL_IMPL_METHODS fallback
            let impl_methods_for_type = impl_methods
                .get(module_name)
                .cloned()
                .or_else(|| GLOBAL_IMPL_METHODS.with(|cell| cell.borrow().get(module_name).cloned()));
            if let Some(methods) = impl_methods_for_type {
                if let Some(result) = eval_and_exec_static_overload(
                    methods.iter(),
                    field,
                    module_name,
                    args,
                    true,
                    true,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(result);
                }
            }

            // Check for enum variant constructor: EnumName.Variant(args)
            // This handles calls like Result.Ok(42), Option.Some(x), etc.

            // Try local enums first, then GLOBAL_ENUMS fallback
            let enum_def_opt = crate::interpreter::owner_module_enum(module_name).or_else(|| enums.get(module_name).cloned())
                .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(module_name).cloned()));
            if std::env::var("SCRATCH_WALL2_TRACE").is_ok() {
                eprintln!(
                    "[SCRATCH] module_name={} field={} local_enums_has={} global_enums_has={} enum_def_found={} variants={:?}",
                    module_name,
                    field,
                    enums.contains_key(module_name),
                    GLOBAL_ENUMS.with(|cell| cell.borrow().contains_key(module_name)),
                    enum_def_opt.is_some(),
                    enum_def_opt.as_ref().map(|d| d.variants.iter().map(|v| v.name.clone()).collect::<Vec<_>>())
                );
            }
            if let Some(enum_def) = enum_def_opt {
                if enum_def.variants.iter().any(|v| &v.name == field) {
                    validate_enum_variant_arity(&enum_def, field, args.len())?;
                    reject_accessor_payload(&enum_def, field, args, env, functions, classes, enums)?;
                    let payload = if args.is_empty() {
                        None
                    } else if args.len() == 1 {
                        Some(Box::new(evaluate_expr(
                            &args[0].value,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?))
                    } else {
                        let mut values = Vec::new();
                        for arg in args {
                            values.push(evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?);
                        }
                        Some(Box::new(Value::Tuple(bind_enum_payload(&enum_def, field, args, values)?)))
                    };
                    // WRITE side of the enum-payload provenance diagnostic
                    // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1): the generic
                    // `EnumName.Variant(args)` construction path.
                    crate::interpreter::note_enum_payload_function_opt(
                        "variant-construction",
                        &(module_name.clone()),
                        &(field.clone()),
                        &payload,
                    );
                    return Ok(Value::Enum {
                        enum_name: module_name.clone(),
                        variant: field.clone(),
                        payload,
                    });
                }
            }

            // Try block-scoped enums (defined in test blocks)
            if let Some(enum_def) =
                crate::interpreter::BLOCK_SCOPED_ENUMS.with(|cell| cell.borrow().get(module_name).cloned())
            {
                if enum_def.variants.iter().any(|v| &v.name == field) {
                    validate_enum_variant_arity(&enum_def, field, args.len())?;
                    reject_accessor_payload(&enum_def, field, args, env, functions, classes, enums)?;
                    let payload = if args.is_empty() {
                        None
                    } else if args.len() == 1 {
                        Some(Box::new(evaluate_expr(
                            &args[0].value,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?))
                    } else {
                        let mut values = Vec::new();
                        for arg in args {
                            values.push(evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?);
                        }
                        Some(Box::new(Value::Tuple(bind_enum_payload(&enum_def, field, args, values)?)))
                    };
                    // WRITE side of the enum-payload provenance diagnostic
                    // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1): the generic
                    // `EnumName.Variant(args)` construction path.
                    crate::interpreter::note_enum_payload_function_opt(
                        "variant-construction",
                        &(module_name.clone()),
                        &(field.clone()),
                        &payload,
                    );
                    return Ok(Value::Enum {
                        enum_name: module_name.clone(),
                        variant: field.clone(),
                        payload,
                    });
                }
            }

            // Fall back to global functions if module lookup failed
            if env.get(module_name).is_none() {
                if let Some(result) =
                    call_module_function(module_name, field, args, env, functions, classes, enums, impl_methods)?
                {
                    return Ok(result);
                }
            }
            if let Some(func) = caller_bound_function(field, functions) {
                // A bare-name call spelled `m.f()`: same visibility rule.
                gate_private_call(&func.name, &func)?;
                return run_with_aop(&func, env, functions, classes, enums, impl_methods, |env, functions, classes| {
                    core::exec_function(&func, args, env, functions, classes, enums, impl_methods, None)
                });
            } else if classes.contains_key(field) {
                return core::instantiate_class(field, args, env, functions, classes, enums, impl_methods);
            } else if let Some(Value::Function { def, captured_env, .. }) = env.get(field).cloned() {
                let mut captured_env_clone = Env::clone(&captured_env);
                return run_with_aop(&def, env, functions, classes, enums, impl_methods, |env, functions, classes| {
                    core::exec_function_with_captured_env(
                        &def,
                        args,
                        env,
                        &mut captured_env_clone,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )
                });
            }

            // Cross-module fallback for FieldAccess: the module-qualified class
            // resolved above (it may not be in the local classes map). This
            // used to take the first MODULE_CLASSES_CACHE entry in hash order
            // that had the bare name.
            if let Some(class_def) = scoped_fa_class {
                classes.entry(module_name.clone()).or_insert_with(|| class_def.clone());
                if let Some(func) = class_def.methods.iter().find(|m| &m.name == field) {
                    let is_new_method = field == "new";
                    if is_new_method {
                        core::IN_NEW_METHOD.with(|set| set.borrow_mut().insert(module_name.to_string()));
                    }
                    let result = core::exec_function(func, args, env, functions, classes, enums, impl_methods, None);
                    if is_new_method {
                        core::IN_NEW_METHOD.with(|set| set.borrow_mut().remove(module_name));
                    }
                    return result;
                }
            }

            // Last resort: try GLOBAL_IMPL_METHODS for impl methods that weren't
            // merged into the class definition (e.g., cross-module impl blocks,
            // or impl methods added after the class was cached)
            let global_impl_method: Option<Arc<FunctionDef>> = GLOBAL_IMPL_METHODS.with(|cell| {
                cell.borrow()
                    .get(module_name)
                    .and_then(|methods| methods.iter().find(|m| &m.name == field).cloned())
            });
            if let Some(func) = global_impl_method {
                let is_new_method = field == "new";
                if is_new_method {
                    core::IN_NEW_METHOD.with(|set| set.borrow_mut().insert(module_name.to_string()));
                }
                let result = core::exec_function(&func, args, env, functions, classes, enums, impl_methods, None);
                if is_new_method {
                    core::IN_NEW_METHOD.with(|set| set.borrow_mut().remove(module_name));
                }
                return result;
            }

            // Try the mangled free function name as a final fallback
            // (ClassName__method is registered when impl blocks are processed)
            let mangled_name = format!("{}__{}", module_name, field);
            if let Some(func) = functions.get(&mangled_name).cloned() {
                return core::exec_function(&func, args, env, functions, classes, enums, impl_methods, None);
            }

            // Grouped field access used as a callee: `(self.cb)(x)` / `(obj.cb)(x)`.
            // The whole chain above assumes `module_name` names a module or class,
            // because that is how `module.function()` reaches here. But a
            // parenthesized call on a function-typed FIELD also lands here, and for
            // those the receiver is an ordinary in-scope value, not a module. The
            // unparenthesized `self.cb(x)` parses as a MethodCall and never reaches
            // this branch, which is why only the grouped form failed to resolve.
            // Evaluate the field and dispatch it through the same callable path a
            // bare `f(x)` uses; fall through to the error if it is not callable.
            if let Ok(field_val) = evaluate_expr(callee.as_ref(), env, functions, classes, enums, impl_methods) {
                if matches!(field_val, Value::Lambda { .. } | Value::Function { .. }) {
                    if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                        let ctx = ErrorContext::new()
                            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                            .with_help("pass arguments positionally to function values");
                        return Err(CompileError::semantic_with_context(
                            crate::hir::named_arg_function_value_message(&format!("the field `{field}`"), named),
                            ctx,
                        ));
                    }
                }
                if let Some(result) =
                    call_value_as_callable(field_val, args, env, functions, classes, enums, impl_methods)?
                {
                    return Ok(result);
                }
            }

            let ctx = ErrorContext::new()
                .with_code(codes::UNDEFINED_VARIABLE)
                .with_help("check that the symbol exists in the module");
            return Err(CompileError::semantic_with_context(
                format!("unknown symbol {}.{}", module_name, field),
                ctx,
            ));
        }
    }

    // Handle path calls: Type::method(args) or Type::Variant(args)
    if let Expr::Path(segments) = callee.as_ref() {
        if segments.len() == 2 {
            let type_name = &segments[0];
            let method_name = &segments[1];

            // Check bitfield constructor paths (e.g., Flags.new(raw))
            if method_name == "new" && BITFIELDS.with(|cell| cell.borrow().contains_key(type_name)) {
                return core::bitfield_support::instantiate_bitfield_from_args(
                    type_name,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                );
            }

            // Check if it's an enum variant constructor (local enums + GLOBAL_ENUMS fallback)
            let path_enum_def = crate::interpreter::owner_module_enum(type_name).or_else(|| enums.get(type_name).cloned())
                .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(type_name).cloned()));
            if let Some(enum_def) = path_enum_def.as_ref() {
                if enum_def.variants.iter().any(|v| &v.name == method_name) {
                    validate_enum_variant_arity(enum_def, method_name, args.len())?;
                    reject_accessor_payload(enum_def, method_name, args, env, functions, classes, enums)?;
                    let payload = if args.is_empty() {
                        None
                    } else if args.len() == 1 {
                        Some(Box::new(evaluate_expr(
                            &args[0].value,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?))
                    } else {
                        let mut values = Vec::new();
                        for arg in args {
                            values.push(evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?);
                        }
                        Some(Box::new(Value::Tuple(bind_enum_payload(enum_def, method_name, args, values)?)))
                    };
                    // WRITE side of the enum-payload provenance diagnostic
                    // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1): the generic
                    // `EnumName.Variant(args)` construction path.
                    crate::interpreter::note_enum_payload_function_opt(
                        "variant-construction",
                        &(type_name.clone()),
                        &(method_name.clone()),
                        &payload,
                    );
                    return Ok(Value::Enum {
                        enum_name: type_name.clone(),
                        variant: method_name.clone(),
                        payload,
                    });
                }
            }

            // Module-qualified resolution first: the class the SOURCE module
            // declares or imports under `type_name`. This runs before the
            // impl-method tables, which are merged by BARE type name across
            // every loaded module and used to hand `physics/config.spl`'s
            // `Vec3` methods to code that imported `math3d.Vec3`. An
            // ambiguous bare name (two owned definitions, none in scope) is
            // an error here instead of a last-registration-wins pick.
            let scoped_class = crate::interpreter::resolve_class_in_scope(classes, type_name)?;
            if let Some(class_def) = scoped_class.as_ref() {
                if let Some(result) = eval_and_exec_static_overload(
                    class_def.methods.iter(),
                    method_name,
                    type_name,
                    args,
                    true,
                    false,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(result);
                }
            }

            // Check for associated function call
            // Try local impl_methods first, then GLOBAL_IMPL_METHODS fallback
            let path_impl_methods = impl_methods
                .get(type_name)
                .cloned()
                .or_else(|| GLOBAL_IMPL_METHODS.with(|cell| cell.borrow().get(type_name).cloned()));
            if let Some(methods) = path_impl_methods {
                if let Some(result) = eval_and_exec_static_overload(
                    methods.iter(),
                    method_name,
                    type_name,
                    args,
                    true,
                    false,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(result);
                }
            }

            // The flat class registry is last-write-wins. If its same-named
            // type does not define this method, search the preserved class
            // definitions before any legacy bare-function fallback.
            let flat_class_has_method = classes
                .get(type_name)
                .map(|class_def| class_def.methods.iter().any(|method| method.name == *method_name))
                .unwrap_or(false);
            let path_overloaded_classes = CLASS_OVERLOADS.with(|cell| cell.borrow().get(type_name).cloned());
            if !flat_class_has_method {
                if let Some(class_defs) = path_overloaded_classes.as_ref() {
                    if let Some(result) = eval_and_exec_static_overload(
                        class_defs.iter().flat_map(|class_def| class_def.methods.iter()),
                        method_name,
                        type_name,
                        args,
                        false,
                        false,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )? {
                        return Ok(result);
                    }
                }
            }

            // Check for class associated function (static method)
            if let Some(class_def) = classes.get(type_name).cloned() {
                if let Some(result) = eval_and_exec_static_overload(
                    class_def.methods.iter(),
                    method_name,
                    type_name,
                    args,
                    true,
                    false,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(result);
                }
            }

            // A known type must not degrade `Span.empty()` into an unrelated
            // global `empty(shape)` call. Keep the legacy fallback only for
            // unresolved module-style receivers.
            let path_receiver_is_type = classes.contains_key(type_name)
                || path_overloaded_classes.is_some()
                || enums.contains_key(type_name)
                || GLOBAL_ENUMS.with(|cell| cell.borrow().contains_key(type_name))
                || BITFIELDS.with(|cell| cell.borrow().contains_key(type_name));
            if !path_receiver_is_type {
                if let Some(func) = caller_bound_function(method_name, functions) {
                    // A bare-name call spelled `m::f()`: same visibility rule.
                    gate_private_call(&func.name, &func)?;
                    return core::exec_function(&func, args, env, functions, classes, enums, impl_methods, None);
                } else if classes.contains_key(method_name) {
                    return core::instantiate_class(method_name, args, env, functions, classes, enums, impl_methods);
                }
            }

            // Special handling for built-in Option and Result types
            if type_name == "Option" && (method_name == "Some" || method_name == "None") {
                let expected = usize::from(method_name == "Some");
                if args.len() != expected {
                    return Err(enum_variant_arity_error(type_name, method_name, expected, args.len()));
                }
                let payload = if method_name == "Some" {
                    Some(Box::new(evaluate_expr(
                        &args[0].value,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?))
                } else {
                    None
                };
                // WRITE side of the enum-payload provenance diagnostic
                // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1): the generic
                // `EnumName.Variant(args)` construction path.
                crate::interpreter::note_enum_payload_function_opt(
                    "variant-construction",
                    &("Option".to_string()),
                    &(method_name.clone()),
                    &payload,
                );
                return Ok(Value::Enum {
                    enum_name: "Option".to_string(),
                    variant: method_name.clone(),
                    payload,
                });
            }

            if type_name == "Result" && (method_name == "Ok" || method_name == "Err") {
                if args.len() != 1 {
                    return Err(enum_variant_arity_error(type_name, method_name, 1, args.len()));
                }
                let payload = Some(Box::new(evaluate_expr(
                    &args[0].value,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?));
                // WRITE side of the enum-payload provenance diagnostic
                // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1): the generic
                // `EnumName.Variant(args)` construction path.
                crate::interpreter::note_enum_payload_function_opt(
                    "variant-construction",
                    &("Result".to_string()),
                    &(method_name.clone()),
                    &payload,
                );
                return Ok(Value::Enum {
                    enum_name: "Result".to_string(),
                    variant: method_name.clone(),
                    payload,
                });
            }

            // Handle ClassName.new() - deprecated, delegate to ClassName() constructor with warning
            if method_name == "new" {
                eprintln!(
                    "\x1b[33mwarning\x1b[0m: {}.new() is deprecated, use {}() instead",
                    type_name, type_name
                );
                // Special builtin types
                match type_name.as_str() {
                    // Bug #185: "Map"/"Dict" fell through to the generic
                    // unknown-type fallback below, which stamps a phantom
                    // `__type__` string field onto the result — so
                    // `Map.new()`/`Dict.new()` returned a dict pre-loaded with
                    // one bogus entry instead of a genuinely empty one. Join
                    // them into the same empty-`Value::Dict` arm as
                    // `HashMap`/`BTreeMap`. The builtin alias yields to a
                    // user-defined class of the same name (see the FieldAccess
                    // site above): an imported `struct Map` must construct via
                    // its own statics, not be shadowed into a builtin dict.
                    "HashMap" | "BTreeMap" => {
                        return Ok(Value::Dict(std::sync::Arc::new(crate::value::DictMap::new())))
                    }
                    "Map" | "Dict" if !classes.contains_key(type_name.as_str()) => {
                        return Ok(Value::Dict(std::sync::Arc::new(crate::value::DictMap::new())))
                    }
                    "HashSet" | "BTreeSet" => return Ok(Value::array(Vec::new())),
                    "Device" => {
                        return Ok(Value::Enum {
                            enum_name: "Device".to_string(),
                            variant: "CPU".to_string(),
                            payload: None,
                        })
                    }
                    _ => {
                        // Delegate to regular constructor ClassName(args...)
                        if classes.contains_key(type_name) {
                            return core::instantiate_class(
                                type_name,
                                args,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            );
                        }
                        // Fallback for unknown types: return typed dict
                        let mut fields = crate::value::DictMap::new();
                        fields.insert("__type__".to_string(), Value::text(type_name.to_string()));
                        for arg in args {
                            let val = evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?;
                            if let Some(name) = &arg.name {
                                fields.insert(name.clone(), val);
                            }
                        }
                        return Ok(Value::Dict(std::sync::Arc::new(fields)));
                    }
                }
            }
        }
        // Try static method dispatch for ClassName.method() calls
        if segments.len() == 2 {
            let type_name = &segments[0];
            let method_name = &segments[1];

            // Check class methods for static methods (module-qualified: the
            // class this source module declares or imports under the name).
            let scoped_class = crate::interpreter::resolve_class_in_scope(classes, type_name.as_str())?;
            if let Some(class_def) = scoped_class.clone() {
                if let Some(result) = eval_and_exec_static_overload(
                    class_def.methods.iter(),
                    method_name,
                    type_name.as_str(),
                    args,
                    false,
                    false,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(result);
                }
            }

            // Check impl_methods for static methods (local first, then GLOBAL_IMPL_METHODS fallback)
            let path_static_impl_methods = impl_methods
                .get(type_name.as_str())
                .cloned()
                .or_else(|| GLOBAL_IMPL_METHODS.with(|cell| cell.borrow().get(type_name.as_str()).cloned()));
            if let Some(methods) = path_static_impl_methods {
                if let Some(result) = eval_and_exec_static_overload(
                    methods.iter(),
                    method_name,
                    type_name.as_str(),
                    args,
                    false,
                    false,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(result);
                }
            }

            // Try as enum variant constructor (for user-defined enums + GLOBAL_ENUMS fallback)
            let tail_enum_def = crate::interpreter::owner_module_enum(type_name.as_str()).or_else(|| enums.get(type_name.as_str()).cloned())
                .or_else(|| GLOBAL_ENUMS.with(|cell| cell.borrow().get(type_name.as_str()).cloned()));
            if let Some(enum_def) = tail_enum_def.as_ref() {
                if enum_def.variants.iter().any(|v| v.name == *method_name) {
                    validate_enum_variant_arity(enum_def, method_name, args.len())?;
                    reject_accessor_payload(enum_def, method_name, args, env, functions, classes, enums)?;
                    let payload = if args.is_empty() {
                        None
                    } else if args.len() == 1 {
                        Some(Box::new(evaluate_expr(
                            &args[0].value,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )?))
                    } else {
                        let vals: Result<Vec<Value>, _> = args
                            .iter()
                            .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                            .collect();
                        Some(Box::new(Value::Tuple(bind_enum_payload(enum_def, method_name, args, vals?)?)))
                    };
                    // WRITE side of the enum-payload provenance diagnostic
                    // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1): the generic
                    // `EnumName.Variant(args)` construction path.
                    crate::interpreter::note_enum_payload_function_opt(
                        "variant-construction",
                        &(type_name.clone()),
                        &(method_name.clone()),
                        &payload,
                    );
                    return Ok(Value::Enum {
                        enum_name: type_name.clone(),
                        variant: method_name.clone(),
                        payload,
                    });
                }
            }

            // Cross-module fallback: the module-qualified class resolved above
            // (its ClassDef may not be in the local `classes` map if the import
            // path didn't fully merge definitions). This used to scan
            // MODULE_CLASSES_CACHE in hash order and take the FIRST module that
            // had the bare name.
            if let Some(class_def) = scoped_class.clone() {
                // Make the flat map see this class too, without displacing a
                // definition that is already there.
                classes.entry(type_name.clone()).or_insert_with(|| class_def.clone());

                // Try any method (static or instance-as-static)
                if let Some(method) = class_def.methods.iter().find(|m| m.name == *method_name) {
                    let is_new_method = method_name == "new";
                    if is_new_method {
                        core::IN_NEW_METHOD.with(|set| set.borrow_mut().insert(type_name.to_string()));
                    }
                    let result = core::exec_function(method, args, env, functions, classes, enums, impl_methods, None);
                    if is_new_method {
                        core::IN_NEW_METHOD.with(|set| set.borrow_mut().remove(type_name));
                    }
                    return result;
                }
            }

            // Last resort: try GLOBAL_IMPL_METHODS for impl methods that weren't
            // merged into the class definition
            let global_path_impl_method: Option<Arc<FunctionDef>> = GLOBAL_IMPL_METHODS.with(|cell| {
                cell.borrow()
                    .get(type_name.as_str())
                    .and_then(|methods| methods.iter().find(|m| m.name == *method_name).cloned())
            });
            if let Some(func) = global_path_impl_method {
                let is_new_method = method_name == "new";
                if is_new_method {
                    core::IN_NEW_METHOD.with(|set| set.borrow_mut().insert(type_name.to_string()));
                }
                let result = core::exec_function(&func, args, env, functions, classes, enums, impl_methods, None);
                if is_new_method {
                    core::IN_NEW_METHOD.with(|set| set.borrow_mut().remove(type_name));
                }
                return result;
            }

            // Try the mangled free function name as a final fallback
            if let Some(mangled) = mangled_static_name(type_name, method_name, functions) {
                return evaluate_identifier_user_call(&mangled, args, env, functions, classes, enums, impl_methods);
            }

            // Builtin text static methods
            // ADR-005: `char.from_code(n)` inverts `.ord()`. A non-scalar code
            // point (surrogate, > U+10FFFF) is an error, never a silent NUL.
            // The value is a 1-char text until the char value type lands.
            if type_name == "char" && method_name == "from_code" {
                let evaluated_args: Vec<Value> = args
                    .iter()
                    .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                    .collect::<Result<Vec<_>, _>>()?;
                return super::interpreter_method::char_from_code(&evaluated_args);
            }

            if type_name == "text" && method_name == "from_char_code" {
                let evaluated_args: Vec<Value> = args
                    .iter()
                    .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                    .collect::<Result<Vec<_>, _>>()?;
                // `as_int` admits every integer carrier (a `u8` from `x as u8`
                // is `Value::UInt`). Matching only `Value::Int` silently turned
                // those into code point 0.
                let code = match evaluated_args.first() {
                    Some(v) => v.as_int()?,
                    None => {
                        return Err(CompileError::semantic(
                            "text.from_char_code expects one integer code point",
                        ))
                    }
                };
                let ch = char::from_u32(code as u32).unwrap_or('\0');
                return Ok(Value::text(ch.to_string()));
            }

            // Fallback: if segments[0] is bound as a value (e.g. a module-level
            // `var POS_AGENTS: [...] = ...`), the parser produces a Path expression
            // because the identifier is uppercase, even though the user wrote
            // `POS_AGENTS.len()` (an instance method call). Reconstruct as a
            // MethodCall and dispatch through the value-receiver path so builtins
            // like .len(), .push(), etc. work on module-level vars.
            let is_value = env.get(type_name).is_some()
                || crate::interpreter::MODULE_GLOBALS.with(|cell| cell.borrow().contains_key(type_name));
            if is_value {
                let receiver = Box::new(Expr::Identifier(type_name.clone()));
                return crate::interpreter::interpreter_method::evaluate_method_call(
                    &receiver,
                    method_name,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                );
            }
        }

        let ctx = ErrorContext::new()
            .with_code(codes::INVALID_OPERATION)
            .with_help("path calls must be Type::method() or Type::Variant()");
        return Err(CompileError::semantic_with_context(
            format!("unsupported path call: {:?}", segments),
            ctx,
        ));
    }

    // Handle generic type constructors like Channel[int]() and sizeof<T>()
    if let Expr::Index { receiver, index } = callee.as_ref() {
        if let Expr::Identifier(name) = receiver.as_ref() {
            // sizeof<T>() / size_of<T>() — returns byte size of type T
            if name == "sizeof" || name == "size_of" {
                let type_name = match index.as_ref() {
                    Expr::Identifier(t) => t.as_str(),
                    _ => "unknown",
                };
                let size: i64 = match type_name {
                    "f32" => 4,
                    "i32" | "u32" => 4,
                    "f64" => 8,
                    "i64" | "u64" => 8,
                    "i16" | "u16" => 2,
                    "i8" | "u8" | "bool" => 1,
                    "i128" | "u128" => 16,
                    _ => 8, // default pointer/word size
                };
                return Ok(Value::Int(size));
            }
            if name == BUILTIN_CHANNEL {
                let buffer_size = args.iter().find_map(|arg| {
                    if arg.name.as_deref() == Some("buffer") {
                        evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)
                            .ok()
                            .and_then(|v| v.as_int().ok())
                            .map(|n| n as usize)
                    } else {
                        None
                    }
                });

                let channel = if let Some(size) = buffer_size {
                    ChannelValue::with_buffer(size)
                } else {
                    ChannelValue::new()
                };
                return Ok(Value::Channel(channel));
            }
        }
    }

    // Evaluate callee and dispatch based on value type
    let callee_val = evaluate_expr(callee, env, functions, classes, enums, impl_methods)?;
    match callee_val {
        Value::Lambda {
            params,
            body,
            env: captured,
        } => {
            if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                let what = match callee.as_ref() {
                    Expr::Lambda { .. } => "a lambda".to_string(),
                    Expr::Index { .. } => "an element".to_string(),
                    Expr::FieldAccess { field, .. } => format!("the field `{field}`"),
                    Expr::Call { .. } | Expr::MethodCall { .. } => "a call result".to_string(),
                    _ => "the function value".to_string(),
                };
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("pass arguments positionally to function values");
                return Err(CompileError::semantic_with_context(
                    crate::hir::named_arg_function_value_message(&what, named),
                    ctx,
                ));
            }
            let mut captured_clone = Env::clone(&captured);
            core::exec_lambda(
                &params,
                &body,
                args,
                env,
                &mut captured_clone,
                functions,
                classes,
                enums,
                impl_methods,
            )
        }
        Value::BlockClosure { nodes, env: captured } => {
            let closure_origin =
                crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
            core::publish_and_repoint(env);
            let mut local_env = Env::clone(&captured);
            core::refresh_live_bound_globals(&mut local_env);
            env.release_scope();
            core::mark_nodes_locals(&nodes, &mut local_env);
            let result = match block_execution::exec_block_closure_into(
                &nodes,
                &mut local_env,
                functions,
                classes,
                enums,
                impl_methods,
            ) {
                Err(CompileError::BlockReturn(value)) => Ok(value),
                Err(CompileError::ArmReturn(value)) => Ok(*value),
                other => other,
            };
            drop(closure_origin);
            local_env.release_scope();
            core::sync_live_bound_globals(&local_env, env);
            result
        }
        Value::Function { def, captured_env, .. } => {
            if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                let what = match callee.as_ref() {
                    Expr::Index { .. } => "an element".to_string(),
                    Expr::FieldAccess { field, .. } => format!("the field `{field}`"),
                    Expr::Call { .. } | Expr::MethodCall { .. } => "a call result".to_string(),
                    _ => "the function value".to_string(),
                };
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("pass arguments positionally to function values");
                return Err(CompileError::semantic_with_context(
                    crate::hir::named_arg_function_value_message(&what, named),
                    ctx,
                ));
            }
            let mut captured_env_clone = Env::clone(&captured_env);
            core::exec_function_with_captured_env(
                &def,
                args,
                env,
                &mut captured_env_clone,
                functions,
                classes,
                enums,
                impl_methods,
            )
        }
        Value::NativeFunction(native) => {
            let evaluated: Vec<Value> = args
                .iter()
                .map(|a| {
                    if a.name.is_some() {
                        let ctx = ErrorContext::new()
                            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                            .with_help("native functions do not support named arguments");
                        return Err(CompileError::semantic_with_context(
                            "native function does not support named arguments".to_string(),
                            ctx,
                        ));
                    }
                    evaluate_expr(&a.value, env, functions, classes, enums, impl_methods)
                })
                .collect::<Result<Vec<_>, _>>()?;
            (native.func)(&evaluated)
        }
        Value::Constructor { class_name } => {
            core::instantiate_class(&class_name, args, env, functions, classes, enums, impl_methods)
        }
        Value::EnumVariantConstructor {
            enum_name,
            variant_name,
        } => construct_enum_variant(enum_name, variant_name, args, env, functions, classes, enums, impl_methods),
        Value::Object { ref class, ref fields } => {
            // Support __call__ protocol: objects with __call__ method are callable
            let evaluated_args: Vec<Value> = args
                .iter()
                .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
                .collect::<Result<Vec<_>, _>>()?;
            if let Some(result) = super::interpreter_control::call_method_if_exists(
                &callee_val,
                "__call__",
                &evaluated_args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                Ok(result)
            } else {
                let ctx = ErrorContext::new()
                    .with_code(codes::NOT_CALLABLE)
                    .with_help(format!("type '{}' does not implement __call__", class));
                Err(CompileError::semantic_with_context(
                    format!("object of type '{}' is not callable", class),
                    ctx,
                ))
            }
        }
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::NOT_CALLABLE)
                .with_help("value must be a function, lambda, constructor, or other callable type");
            Err(CompileError::semantic_with_context(
                "value is not callable".to_string(),
                ctx,
            ))
        }
    }
}

#[cfg(test)]
mod deprecated_new_dispatch_tests {
    use super::*;

    /// Bug #185: the deprecated `ClassName.new()` dispatch's builtin-type match
    /// special-cased only `"HashMap" | "BTreeMap"` to return a genuinely empty
    /// `Value::Dict`. `"Map"`/`"Dict"` (not registered in `classes`) fell
    /// through to the generic unknown-type fallback, which stamps a phantom
    /// `__type__` string field onto the result — so `Map.new()`/`Dict.new()`
    /// returned a dict pre-loaded with one bogus entry instead of an empty one.
    /// This broke native-build whenever compiler frontend `.spl` files used
    /// `Map.new()` (interpreted live by the seed).
    #[test]
    fn dict_new_returns_genuinely_empty_dict() {
        let callee: Box<Expr> = Box::new(Expr::Path(vec!["Dict".to_string(), "new".to_string()]));
        let mut env = Env::new();
        let result = evaluate_call(
            &callee,
            &[],
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("evaluate_call Dict.new()");
        match result {
            Value::Dict(map) => assert_eq!(map.len(), 0, "Dict.new() must not contain a phantom __type__ entry"),
            other => panic!("Dict.new() must return a Value::Dict, got {:?}", other),
        }
    }

    #[test]
    fn map_new_returns_genuinely_empty_dict() {
        let callee: Box<Expr> = Box::new(Expr::Path(vec!["Map".to_string(), "new".to_string()]));
        let mut env = Env::new();
        let result = evaluate_call(
            &callee,
            &[],
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("evaluate_call Map.new()");
        match result {
            Value::Dict(map) => assert_eq!(map.len(), 0, "Map.new() must not contain a phantom __type__ entry"),
            other => panic!("Map.new() must return a Value::Dict, got {:?}", other),
        }
    }
}

#[cfg(test)]
mod cross_module_free_fn_collision_tests {
    //! seed_interp_cross_module_free_fn_collision_2026_11_06: two co-loaded
    //! modules each declare `render`, over different classes. Each module's
    //! unqualified call must run its OWN `render`, not the last-registered one.
    use crate::interpreter::{evaluate_module, tag_function_module_owner};
    use simple_parser::ast::Node;
    use simple_parser::Parser;

    fn owned_items(src: &str, owner: &str) -> Vec<Node> {
        let module = Parser::new(src).parse().expect("parse fixture");
        module
            .items
            .into_iter()
            .map(|node| match node {
                Node::Function(mut f) => {
                    tag_function_module_owner(&mut f, owner);
                    Node::Function(f)
                }
                other => other,
            })
            .collect()
    }

    #[test]
    fn same_named_free_fn_resolves_to_the_calling_modules_definition() {
        let a = "class RespA:\n    code: i64\n\nfn render(r: RespA) -> i64:\n    r.code\n\nfn a_entry() -> i64:\n    render(RespA(code: 1))\n";
        let b = "class RespB:\n    code: i64\n    reason: text\n\nfn render(r: RespB) -> i64:\n    r.code + r.reason.len()\n\nfn b_entry() -> i64:\n    render(RespB(code: 2, reason: \"!\"))\n";
        let mut items = owned_items(a, "/probe/collision_a.spl");
        items.extend(owned_items(b, "/probe/collision_b.spl"));
        items.extend(Parser::new("main = a_entry() * 10 + b_entry()\n").parse().expect("parse main").items);
        assert_eq!(evaluate_module(&items).expect("evaluate"), 13);
    }
}

#[cfg(test)]
mod class_typed_overload_scoring_tests {
    //! seed_interp_cross_module_free_fn_collision_2026_11_06: a class argument
    //! (`Value::ClassInstance`) must score against a parameter typed with its
    //! class, so an entry-level call picks the matching same-named overload.
    use crate::interpreter::{evaluate_module, tag_function_module_owner};
    use simple_parser::ast::Node;
    use simple_parser::Parser;

    #[test]
    fn class_argument_selects_the_overload_typed_with_its_class() {
        let mut items = Vec::new();
        for (src, owner) in [
            ("class RespA:\n    code: i64\n\nfn render(r: RespA) -> i64:\n    r.code\n", "/probe/score_a.spl"),
            (
                "class RespB:\n    code: i64\n    reason: text\n\nfn render(r: RespB) -> i64:\n    r.code + r.reason.len()\n",
                "/probe/score_b.spl",
            ),
        ] {
            for node in Parser::new(src).parse().expect("parse").items {
                items.push(match node {
                    Node::Function(mut f) => {
                        tag_function_module_owner(&mut f, owner);
                        Node::Function(f)
                    }
                    other => other,
                });
            }
        }
        items.extend(Parser::new("main = render(RespA(code: 7))\n").parse().expect("parse main").items);
        assert_eq!(evaluate_module(&items).expect("evaluate"), 7);
    }

    #[test]
    fn unimported_same_signature_co_compiled_free_fn_fails_closed() {
        let mut items = Vec::new();
        for (src, owner) in [
            ("fn normalize_probe(s: text) -> i64:\n    11\n", "/probe/ambig_a.spl"),
            ("fn normalize_probe(path: text) -> i64:\n    22\n", "/probe/ambig_b.spl"),
        ] {
            for node in Parser::new(src).parse().expect("parse").items {
                items.push(match node {
                    Node::Function(mut f) => {
                        tag_function_module_owner(&mut f, owner);
                        Node::Function(f)
                    }
                    other => other,
                });
            }
        }
        items.extend(Parser::new("main = normalize_probe(\"hello\")\n").parse().expect("parse main").items);
        let err = evaluate_module(&items).expect_err("unimported co-compiled call must fail closed");
        let msg = err.to_string();
        assert!(msg.contains("ambiguous call to `normalize_probe`"), "got: {msg}");
        assert!(msg.contains("/probe/ambig_a.spl"), "got: {msg}");
        assert!(msg.contains("/probe/ambig_b.spl"), "got: {msg}");
        assert!(msg.contains("compiler_cross_module_private_symbol_collision"), "got: {msg}");
    }
}

#[cfg(test)]
mod aliased_extern_import_tests {
    //! seed_interpreter_aliased_extern_import_not_found_2026_10_19: a call
    //! through `use m.{rt_x as y}` must reach the extern `rt_x`.
    use crate::interpreter::{evaluate_module, record_owner_binding};
    use simple_parser::Parser;
    use std::sync::Arc;

    #[test]
    fn aliased_import_of_an_extern_calls_the_extern() {
        record_owner_binding(
            Arc::from("<entry>"),
            "probe_alias_to_bytes".to_string(),
            (Arc::from("/probe/alias_ext.spl"), "rt_text_to_bytes".to_string()),
        );
        let src = "extern fn rt_text_to_bytes(s: text) -> [u8]\nmain = probe_alias_to_bytes(\"abc\").len()\n";
        let items = Parser::new(src).parse().expect("parse").items;
        assert_eq!(evaluate_module(&items).expect("evaluate"), 3);
    }
}

#[cfg(test)]
mod local_callable_shadows_import_tests {
    //! seed_test_typed_fn_local_shadowed_by_global_2026-10-04: a fn-valued
    //! LOCAL must win over a same-named function the module imports.
    use crate::interpreter::{evaluate_module, record_owner_binding, tag_function_module_owner};
    use simple_parser::ast::Node;
    use simple_parser::Parser;
    use std::sync::Arc;

    #[test]
    fn fn_valued_local_wins_over_an_import_bound_function() {
        let mut items = Vec::new();
        // Two co-loaded `pick` definitions, so the call reaches the overload /
        // import-binding selection (Priority 4).
        for (src, owner) in [
            ("fn pick(a: i64, b: i64) -> i64:\n    a * 100 + b\n", "/probe/shadow_lib_a.spl"),
            ("fn pick(a: i64, b: i64) -> i64:\n    a * 1000 + b\n", "/probe/shadow_lib_b.spl"),
        ] {
            for node in Parser::new(src).parse().expect("parse").items {
                items.push(match node {
                    Node::Function(mut f) => {
                        tag_function_module_owner(&mut f, owner);
                        Node::Function(f)
                    }
                    other => other,
                });
            }
        }
        record_owner_binding(
            Arc::from("<entry>"),
            "pick".to_string(),
            (Arc::from("/probe/shadow_lib_a.spl"), "pick".to_string()),
        );
        let entry = "fn second(a: i64, b: i64) -> i64:\n    b\nfn probe() -> i64:\n    val pick = second\n    pick(7, 3)\nmain = probe()\n";
        items.extend(Parser::new(entry).parse().expect("parse entry").items);
        assert_eq!(evaluate_module(&items).expect("evaluate"), 3);
    }

    #[test]
    fn selective_import_uses_declaring_owner_when_exporter_has_circular_glob() {
        let mut items = Vec::new();
        for (src, owner) in [
            ("pub fn pick(a: i64) -> i64:\n    a + 1\n", "/probe/circ_exporter.spl"),
            ("pub fn pick(a: i64) -> i64:\n    a + 2\n", "/probe/circ_twin.spl"),
        ] {
            for node in Parser::new(src).parse().expect("parse").items {
                items.push(match node {
                    Node::Function(mut f) => {
                        tag_function_module_owner(&mut f, owner);
                        Node::Function(f)
                    }
                    other => other,
                });
            }
        }
        // Circular `export use circ_reexporter.*` puts an indirect glob-only entry on the
        // exporter's own binding table; binding directly to `decl_owner` resolves unambiguously.
        record_owner_binding(
            Arc::from("/probe/circ_exporter.spl"),
            "pick".to_string(),
            (Arc::from("/probe/circ_reexporter.spl"), "pick".to_string()),
        );
        let decl_owner = Arc::from("/probe/circ_exporter.spl");
        record_owner_binding(Arc::from("<entry>"), "pick".to_string(), (decl_owner, "pick".to_string()));
        let entry = "fn probe() -> i64:\n    pick(41)\nmain = probe()\n";
        items.extend(Parser::new(entry).parse().expect("parse entry").items);
        assert_eq!(evaluate_module(&items).expect("evaluate"), 42);
    }
}

#[cfg(test)]
mod qualified_namespace_constructor_tests {
    //! p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30:
    //! `checker.CheckResult(file_results: ...)` through a module-namespace dict
    //! must construct the namespace owner's `CheckResult` even when a same-named
    //! Lean `CheckResult(errors, warnings)` occupies the flat `classes` table.
    use super::*;
    use crate::interpreter::module_cache::{cache_module_definitions, cache_module_export_table, clear_module_cache};
    use simple_parser::ast::Node;
    use simple_parser::Parser;
    use std::path::Path;

    fn parse_class(src: &str) -> Arc<ClassDef> {
        let module = Parser::new(src).parse().expect("parse class");
        module
            .items
            .into_iter()
            .find_map(|n| match n {
                Node::Class(c) => Some(Arc::new(c)),
                _ => None,
            })
            .expect("fixture defines a class")
    }

    #[test]
    fn namespace_dict_constructor_ignores_flat_same_name_collision() {
        clear_module_cache();
        let checker_owner = "/probe/ns_ctor/checker.spl";
        let lean_owner = "/probe/ns_ctor/verification_checker.spl";
        let compiler_cr = parse_class("class CheckResult:\n    file_results: i64\n");
        let lean_cr = parse_class("class CheckResult:\n    errors: i64\n    warnings: i64\n");

        let mut checker_classes = HashMap::new();
        checker_classes.insert("CheckResult".to_string(), Arc::clone(&compiler_cr));
        cache_module_definitions(
            Path::new(checker_owner),
            &checker_classes,
            &HashMap::new(),
            &HashMap::new(),
            |name| name == "CheckResult",
        );

        let mut lean_classes = HashMap::new();
        lean_classes.insert("CheckResult".to_string(), Arc::clone(&lean_cr));
        cache_module_definitions(
            Path::new(lean_owner),
            &lean_classes,
            &HashMap::new(),
            &HashMap::new(),
            |name| name == "CheckResult",
        );

        let mut raw_exports = DictMap::new();
        raw_exports.insert(
            "CheckResult".to_string(),
            Value::Constructor {
                class_name: "CheckResult".to_string(),
            },
        );
        let table = Arc::new(ModuleTable::leaf(Arc::new(raw_exports)));
        let dict = Arc::clone(table.own());
        cache_module_export_table(Path::new(checker_owner), table);

        let mut env = Env::new();
        env.insert("checker".to_string(), Value::Dict(dict));
        let mut functions = HashMap::new();
        // Flat `classes` table carries Lean's CheckResult (last-write-wins).
        let mut classes = HashMap::new();
        classes.insert("CheckResult".to_string(), Arc::clone(&lean_cr));
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let parsed_expr = match &Parser::new("main = checker.CheckResult(file_results: 42)\n")
            .parse()
            .expect("parse call")
            .items[0]
        {
            Node::Assignment(a) => a.value.clone(),
            other => panic!("expected assignment, got {other:?}"),
        };
        let result = crate::interpreter::evaluate_expr(
            &parsed_expr,
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("checker.CheckResult via MethodCall should construct compiler CheckResult");
        match result {
            Value::Object { fields, .. } => {
                assert_eq!(fields.get("file_results").and_then(|v| v.as_int().ok()), Some(42));
            }
            Value::ClassInstance(inst) => {
                assert_eq!(inst.field("file_results").and_then(|v| v.as_int().ok()), Some(42));
            }
            other => panic!("expected Object/ClassInstance, got {other:?}"),
        }
        // Also exercise the Expr::Call { callee: FieldAccess } path directly.
        if let Expr::MethodCall { receiver, method, args, .. } = parsed_expr {
            let field_callee = Box::new(Expr::FieldAccess {
                receiver,
                field: method,
            });
            let call_res = evaluate_call(
                &field_callee,
                &args,
                &mut env,
                &mut functions,
                &mut classes,
                &enums,
                &impl_methods,
            )
            .expect("checker.CheckResult via Call(FieldAccess) should construct compiler CheckResult");
            match call_res {
                Value::Object { fields, .. } => {
                    assert_eq!(fields.get("file_results").and_then(|v| v.as_int().ok()), Some(42));
                }
                Value::ClassInstance(inst) => {
                    assert_eq!(inst.field("file_results").and_then(|v| v.as_int().ok()), Some(42));
                }
                other => panic!("expected Object/ClassInstance, got {other:?}"),
            }
        }
        clear_module_cache();
    }

    #[test]
    fn evaluate_call_accepts_builtin_and_imported_type_bindings_as_generic_args() {
        use simple_parser::Parser;

        let mut env = Env::new();
        for builtin in ["Dict", "List", "Set", "Array", "Tuple", "Option", "Result"] {
            env.insert(
                builtin.to_string(),
                Value::Constructor {
                    class_name: builtin.to_string(),
                },
            );
        }
        env.insert(
            "MyTrait".to_string(),
            Value::TraitType {
                trait_name: "MyTrait".to_string(),
            },
        );
        env.insert(
            "AliasedStruct".to_string(),
            Value::Constructor {
                class_name: "OriginalStruct".to_string(),
            },
        );
        env.insert(
            "AliasedEnum".to_string(),
            Value::EnumType {
                enum_name: "OriginalEnum".to_string(),
            },
        );

        let fn_item = Parser::new("fn id<T>(x: T) -> T:\n    x\n")
            .parse()
            .expect("parse generic fn")
            .items
            .into_iter()
            .next()
            .expect("fn item");
        let fn_def = match fn_item {
            Node::Function(f) => Arc::new(f),
            other => panic!("expected Function, got {other:?}"),
        };
        let mut functions = HashMap::new();
        functions.insert("id".to_string(), fn_def);
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        for call_src in [
            "res = id<Dict<text, text>>(42)\n",
            "res = id<List<i64>>(42)\n",
            "res = id<Set<i64>>(42)\n",
            "res = id<Option<i64>>(42)\n",
            "res = id<Result<i64, text>>(42)\n",
            "res = id<MyTrait>(42)\n",
            "res = id<AliasedStruct>(42)\n",
            "res = id<AliasedEnum>(42)\n",
        ] {
            let expr = match &Parser::new(call_src).parse().expect(call_src).items[0] {
                Node::Assignment(a) => a.value.clone(),
                other => panic!("expected assignment, got {other:?}"),
            };
            let result = crate::interpreter::evaluate_expr(
                &expr,
                &mut env,
                &mut functions,
                &mut classes,
                &enums,
                &impl_methods,
            )
            .unwrap_or_else(|e| panic!("expected {call_src:?} to succeed, got {e:?}"));
            assert_eq!(result.as_int().ok(), Some(42), "call: {call_src}");
        }
    }

    #[test]
    fn evaluate_call_rejects_value_and_shadowed_type_args_with_e1003() {
        use simple_parser::Parser;

        let mut env = Env::new();
        env.insert("xs".to_string(), Value::array(vec![Value::Int(1)]));
        // Runtime value shadowing builtin type name Dict must still be rejected.
        env.insert("Dict".to_string(), Value::Int(1));
        env.insert(
            "List".to_string(),
            Value::Constructor {
                class_name: "List".to_string(),
            },
        );
        env.insert("v".to_string(), Value::Int(7));

        let fn_item = Parser::new("fn id<T>(x: T) -> T:\n    x\n")
            .parse()
            .expect("parse generic fn")
            .items
            .into_iter()
            .next()
            .expect("fn item");
        let fn_def = match fn_item {
            Node::Function(f) => Arc::new(f),
            other => panic!("expected Function, got {other:?}"),
        };
        let mut functions = HashMap::new();
        functions.insert("id".to_string(), fn_def);
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        for (call_src, expected_name) in [
            ("res = id<xs>(1)\n", "xs"),
            ("res = id<Dict>(1)\n", "Dict"),
            ("res = id<List<v>>(1)\n", "v"),
        ] {
            let expr = match &Parser::new(call_src).parse().expect(call_src).items[0] {
                Node::Assignment(a) => a.value.clone(),
                other => panic!("expected assignment, got {other:?}"),
            };
            let err = crate::interpreter::evaluate_expr(
                &expr,
                &mut env,
                &mut functions,
                &mut classes,
                &enums,
                &impl_methods,
            )
            .expect_err(&format!("expected E1003 for {call_src:?}"));
            let msg = format!("{err}");
            assert!(msg.contains("E1003"), "expected E1003 for {call_src:?}, got: {msg}");
            assert!(
                msg.contains(&format!("type argument `{expected_name}` names a value")),
                "unexpected message for {call_src:?}: {msg}"
            );
        }
    }

    #[test]
    fn explicit_type_args_rejected_allows_type_bindings_and_rejects_values() {
        use simple_parser::Parser;

        let mut env = Env::new();
        env.insert(
            "Dict".to_string(),
            Value::Constructor {
                class_name: "Dict".to_string(),
            },
        );
        env.insert(
            "AliasedEnum".to_string(),
            Value::EnumType {
                enum_name: "Color".to_string(),
            },
        );
        env.insert(
            "MyTrait".to_string(),
            Value::TraitType {
                trait_name: "MyTrait".to_string(),
            },
        );
        env.insert("local_val".to_string(), Value::Int(5));

        let plain_fn = match Parser::new("fn plain(x: i64) -> i64:\n    x\n")
            .parse()
            .expect("parse plain fn")
            .items
            .into_iter()
            .next()
            .expect("fn")
        {
            Node::Function(f) => Arc::new(f),
            other => panic!("expected Function, got {other:?}"),
        };
        env.insert(
            "env_plain".to_string(),
            Value::Function {
                name: "env_plain".to_string(),
                def: Arc::clone(&plain_fn),
                captured_env: Arc::new(Env::new()),
            },
        );

        let mut functions = HashMap::new();
        functions.insert("plain".to_string(), plain_fn);
        let classes = HashMap::new();
        let enums = HashMap::new();

        assert!(!explicit_type_args_rejected("Dict", &env, &functions, &classes, &enums));
        assert!(!explicit_type_args_rejected("AliasedEnum", &env, &functions, &classes, &enums));
        assert!(!explicit_type_args_rejected("MyTrait", &env, &functions, &classes, &enums));
        assert!(explicit_type_args_rejected("local_val", &env, &functions, &classes, &enums));
        assert!(explicit_type_args_rejected("plain", &env, &functions, &classes, &enums));
        assert!(explicit_type_args_rejected("env_plain", &env, &functions, &classes, &enums));

        // Shadowing Dict with a runtime value must reject explicit type arguments.
        env.insert("Dict".to_string(), Value::Int(1));
        assert!(explicit_type_args_rejected("Dict", &env, &functions, &classes, &enums));
    }
}

/// Whether an `env` binding names a type or type constructor (class/struct
/// constructor, enum type, or trait type) rather than a runtime value.
/// Builtin types (`Dict`, `List`, `Set`, `Array`, `Tuple`, `Option`, `Result`),
/// traits, and imported/aliased types live in `env` without entries in the
/// local `classes`/`enums` tables.
fn is_env_type_binding(value: &Value) -> bool {
    matches!(
        value,
        Value::Constructor { .. } | Value::EnumType { .. } | Value::TraitType { .. }
    )
}

/// Whether explicit type arguments on the callee `name` are an E1003 error:
/// `name` is a local value (any env binding that is not a function, class,
/// enum, trait, or type constructor), or a declared function with no type
/// parameters. Shared by the call and value-position (`a<b>`) checks (Fable
/// ruling 2026-12-11 item 1).
pub(crate) fn explicit_type_args_rejected(
    name: &str,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    enums: &HashMap<String, Arc<simple_parser::ast::EnumDef>>,
) -> bool {
    if classes.contains_key(name) || enums.contains_key(name) {
        return false;
    }
    match functions.get(name) {
        Some(f) => f.generic_params.is_empty(),
        None => match env.get(name) {
            Some(Value::Function { def, .. }) => def.generic_params.is_empty(),
            Some(v) if is_env_type_binding(v) => false,
            Some(_) => true,
            None => false,
        },
    }
}
