use simple_parser::Span;
use thiserror::Error;

use super::super::lifetime::LifetimeViolation;
use super::super::types::TypeId;
use super::memory_warning::{MemoryWarningCode, MemoryWarningCollector};

/// Prefix on a lowering verdict that is a TYPE error (declared return type,
/// float->int slot), not a JIT capability gap. The run driver refuses to
/// demote such a module to the interpreter (exec_core.rs
/// `jit_failure_must_propagate`), so `simple run` exits non-zero.
pub const LOWERING_TYPE_ERROR_TAG: &str = "error[E1003]";

/// Shared diagnostic text for unresolved `.is_nil()` calls on ordinary
/// receivers. Matches pure-Simple `35.semantics/resolve_strategies.spl` and
/// `50.mir/_MirLoweringExpr/method_calls_literals.spl`.
pub const IS_NIL_BUILTIN_DIAGNOSTIC: &str =
    "'is_nil' is not a language builtin; use '== nil' or '.?' instead";

/// Format the compile-time/pre-check error for an unresolved `.is_nil()` call.
pub fn is_nil_method_error_message(type_name: Option<&str>) -> String {
    match type_name {
        Some(ty) => format!(
            "{LOWERING_TYPE_ERROR_TAG}: unresolved method call: is_nil for type '{ty}' ({IS_NIL_BUILTIN_DIAGNOSTIC})"
        ),
        None => format!(
            "{LOWERING_TYPE_ERROR_TAG}: unresolved method call: is_nil ({IS_NIL_BUILTIN_DIAGNOSTIC})"
        ),
    }
}

/// Explicit type arguments on a value callee: `IDENT<types>(` is always a
/// generic call, so a comparison chain `a < xs[i] > (c)` reaches the call
/// path as a generic call on `a`. Shared by HIR lowering and the interpreter
/// (Fable ruling 2026-12-11 item 1).
pub fn explicit_type_args_on_value_message(name: &str) -> String {
    format!(
        "{} explicit type arguments on `{}`, which is not a generic function or constructor; comparison chain? write `a < xs[i] and xs[i] > c` or drop the parentheses",
        LOWERING_TYPE_ERROR_TAG, name
    )
}

/// A type argument that names a value (`ident<n>(4)` with `n` a local, or the
/// `xs` of `a < xs[i] > (c)`) is not a type (Fable ruling 2026-12-11 item 1).
pub fn type_arg_names_value_message(name: &str) -> String {
    format!(
        "{} type argument `{}` names a value, not a type; comparison chain? write `a < xs[i] and xs[i] > c` or drop the parentheses",
        LOWERING_TYPE_ERROR_TAG, name
    )
}

/// First name in `args` (a simple type, or a generic head or argument) that
/// `is_value` reports as a value binding.
pub fn value_named_type_arg<'a>(args: &'a [simple_parser::ast::Type], is_value: &dyn Fn(&str) -> bool) -> Option<&'a str> {
    use simple_parser::ast::Type;
    for t in args {
        match t {
            Type::Simple(n) if is_value(n) => return Some(n),
            Type::Generic { name, args } => {
                if is_value(name) {
                    return Some(name);
                }
                if let Some(n) = value_named_type_arg(args, is_value) {
                    return Some(n);
                }
            }
            _ => {}
        }
    }
    None
}

/// Text of the E1003 Optional-vs-bare equality verdict (`T? == T`, owner
/// decision 2026-12-09). The run driver looks for it when it type-checks the
/// statements that only the interpreter runs (exec_core.rs
/// `reject_option_vs_bare_eq_in_interpreted_code`).
pub const OPTION_VS_BARE_EQ_MARKER: &str = "cannot compare an optional `";

/// Marker on the E1003 diagnostic when a primitive scalar value is bound to a
/// class or struct slot. Shared with `driver/src/exec_core.rs` so the
/// interpreter pre-check rejects the exact same calls and bindings as the JIT.
pub const SCALAR_FOR_STRUCT_SLOT_MARKER: &str = "E-SCALAR-FOR-CLASS-ARG";

/// Decision 35 diagnostic code when a call passes named arguments to a function
/// value (lambda, `fn(..)` literal, alias, callback parameter, field, element,
/// or call result). Mirrors self-hosted `call_arity.spl` so every seed lane
/// refuses named arguments on function values at compile time.
pub const NAMED_ARG_FUNCTION_VALUE_MARKER: &str = "[E-NAMED-ARG-FUNCTION-VALUE]";

/// Format the compile-time diagnostic for named arguments on a function value.
pub fn named_arg_function_value_message(what: &str, named: &str) -> String {
    format!(
        "{LOWERING_TYPE_ERROR_TAG} {NAMED_ARG_FUNCTION_VALUE_MARKER} argument names need a declared function; \
         {what} is a function value whose type carries no parameter names, so `{named}:` is not allowed; \
         pass arguments positionally"
    )
}

/// Render the declared-field hint for `CannotInferFieldType`.
///
/// Returns the empty string when nothing is known, so the field-ACCESS path
/// (which never populates `available_fields`) keeps its historical message.
fn fmt_available_fields(available_fields: &[String]) -> String {
    if available_fields.is_empty() {
        String::new()
    } else {
        format!(" (declared fields: {})", available_fields.join(", "))
    }
}

#[derive(Error, Debug)]
pub enum LowerError {
    #[error("Unknown type: {type_name}")]
    UnknownType {
        type_name: String,
        /// Available type names for suggestions
        available_types: Vec<String>,
    },

    #[error("Unknown variable: {0}")]
    UnknownVariable(String),

    /// E1032: self used in static method
    #[error("cannot use `self` in static method")]
    SelfInStatic,

    /// E1016: let binding failed - complex pattern not supported
    #[error("let binding failed: {pattern} - complex patterns are not yet supported in let bindings")]
    LetBindingFailed { pattern: String },

    #[error("Type mismatch: expected {expected:?}, found {found:?}")]
    TypeMismatch { expected: TypeId, found: TypeId },

    #[error("Cannot infer type")]
    CannotInferType,

    #[error("Cannot infer type: {0}")]
    CannotInferTypeFor(String),

    #[error("Parameter '{param}' in function '{function}' requires explicit type annotation")]
    MissingParameterType { param: String, function: String },

    /// `T? as <numeric>` outside `unsafe`. The `SIMPLE_JIT_STRICT:` marker
    /// is load-bearing: the driver's JIT catch site propagates only errors
    /// carrying it and demotes everything else to the interpreter, which
    /// would silently run the cast that this error exists to forbid.
    #[error(
        "SIMPLE_JIT_STRICT: cannot cast an optional `T?` to `{target}` with `as` outside `unsafe` \
         (nil-only-in-unsafe, ERR-01); narrow it first with `?? <default>`, `if val x = ...`, or `match`"
    )]
    OptionalCast { target: String },

    /// A method call on a `Result<T, E>` value naming a method that neither
    /// `Result` nor any user `impl`/trait declares. Without this the call
    /// resolved to nothing and yielded the `<value:0xffffffffffffffff>`
    /// sentinel at runtime. The strict marker keeps the JIT catch site from
    /// demoting it to the interpreter.
    /// doc/08_tracking/bug/method_call_on_result_returns_garbage_sentinel_2026-09-06.md
    #[error(
        "SIMPLE_JIT_STRICT: no method `{method}` on `Result<..>`; unwrap or match the Result first (e.g. `r.unwrap().{method}(..)` or `match r: Ok(v): ... Err(e): ...`)"
    )]
    ResultMethodNotFound { method: String },

    /// `len(o)` / `o.len()` / `o.length()` directly on an optional `T?` or
    /// `Option<T>` receiver. Without this check compiled lowering yields silent
    /// wrong values (raw counts decoded as tagged words or `-1`).
    /// doc/08_tracking/bug/compiled_optional_len_wrong_value_2026-12-22.md
    #[error(
        "SIMPLE_JIT_STRICT: no method `{method}` on `Option<..>`; unwrap or match the Option first (e.g. `o.unwrap().{method}(..)` or `o!.{method}(..)`)"
    )]
    OptionMethodNotFound { method: String },

    /// An untyped value (unannotated parameter or return) reached a typed use
    /// outside `unsafe` / script mode. A warning by default; an error under
    /// `SIMPLE_STRICT_ANY=1`, where the strict marker keeps the JIT catch site
    /// from demoting it to the interpreter.
    #[error(
        "SIMPLE_JIT_STRICT: {location}: in `{function}`: cannot infer a type for {origin} used in {usage}; add a type annotation. `any` is allowed only inside `unsafe` and in script mode"
    )]
    UninferredType {
        origin: String,
        usage: String,
        function: String,
        location: String,
    },

    #[error("Cannot infer element type of empty array - use explicit annotation")]
    EmptyArrayNeedsType,

    // The `available_fields` tail is what makes this diagnosable: when the error
    // comes from a struct LITERAL naming a field the declaration does not have
    // (hir/lower/expr/collections.rs), the declared set is known and printing it
    // turns an unlocatable fleet-wide JIT de-optimisation into an obvious typo
    // report. Empty vec (field-ACCESS path) prints nothing, preserving the old
    // message byte-for-byte. See
    // doc/08_tracking/bug/test_runner_jit_fallback_functionoutline_type_params_2026-08-17.md
    #[error(
        "Cannot infer field type: struct '{}' field '{field}'{}",
        crate::interpreter::flatten_owner_source_name(struct_name),
        fmt_available_fields(available_fields)
    )]
    CannotInferFieldType {
        struct_name: String,
        field: String,
        /// Available field names for suggestions
        available_fields: Vec<String>,
    },

    #[error("Cannot infer element type for index into '{0}'")]
    CannotInferIndexType(String),

    #[error("Cannot infer deref type for '{0}'")]
    CannotInferDerefType(String),

    #[error("Unsupported feature: {0}")]
    Unsupported(String),

    /// A value path failed the result contract of a concrete callable slot.
    #[error("Unsupported feature: {0}")]
    CallableResultMismatch(String),

    /// A bare free-function reference that several co-compiled modules define
    /// and that the referencing module neither defines nor imports. Owner
    /// decision 2026-11-09 (`jit_co_compiled_definition_ambiguity_debt_2026-09-15`):
    /// a compile error requiring qualification, never a last-definition fallback.
    #[error("{0}")]
    AmbiguousCallable(String),

    /// `impl Trait for Type:` leaves an abstract trait method undefined in the
    /// impl block (a same-named class-body method does not count). Same
    /// message and rule as the interpreter; see
    /// `module_lowering/trait_impl_conformance.rs`.
    #[error("{0}")]
    TraitConformance(String),

    /// E1034: a `use` names a module that does not exist anywhere on the
    /// resolution path.
    ///
    /// This was a `[WARN]` until 2026-08-17. Demoting it let six stdlib files
    /// ship `use string.{char_from_code}` -- a module path that has never
    /// existed in this tree. They compiled clean; every call died at runtime
    /// with `semantic: function char_from_code not found`, silently breaking
    /// DNS label/TXT rdata decoding and SMTP base64/quoted-printable. A
    /// nonexistent import can never be satisfied later, so there is no
    /// recovery worth attempting: fail the compile at the `use`.
    #[error("cannot resolve import `{path}`: {reason}")]
    UnresolvedImport { path: String, reason: String },

    /// E1050: Use Python-style constructor instead of .new()
    #[error("Use Python-style constructor `{class_name}(...)` instead of `{class_name}.new(...)`")]
    UseConstructorNotNew { class_name: String },

    /// E1052: Attempted to mutate self in an immutable fn method
    #[error(
        "cannot modify self in immutable fn method '{func_name}'. Use `me` instead of `fn` to allow self mutation"
    )]
    SelfMutationInImmutableMethod { func_name: String },

    /// A bare `field = value` (no `self.`) inside a method body, where `field`
    /// is a declared field of the receiver's class. Without this the HIR
    /// lowering minted a *fresh local* that shadows the field, so the write was
    /// silently discarded and `self.field` kept its old value — the JIT half of
    /// doc/08_tracking/bug/interp_implicit_self_field_assignment_silent_noop_2026-07-17.md.
    /// The AST interpreter already rejects this shape
    /// (interpreter/node_exec.rs); this variant makes the lowering-based
    /// engines (Cranelift JIT, LLVM/native) agree instead of losing the write.
    /// Wording is deliberately kept in lockstep with the interpreter's message.
    #[error(
        "invalid assignment: `{field}` is a field of `{class}`; a bare `{field} = ...` creates a new local and leaves `self.{field}` unchanged. Write `self.{field} = ...` to assign the field; `self` is implicit only in the parameter list, not in field access"
    )]
    ImplicitSelfFieldAssignment { field: String, class: String },

    /// CTR-032: Impure function call in contract expression
    #[error(
        "Impure function call '{func_name}' in contract expression. Only #[pure] functions can be called in contracts"
    )]
    ImpureFunctionInContract { func_name: String },

    /// CTR-060-062: Non-snapshot-safe type in old() expression
    #[error(
        "Type is not snapshot-safe for old() expression. Only primitives, enums, and immutable structs can be captured"
    )]
    NotSnapshotSafe,

    /// Capability error (aliasing, conversion, mode compatibility)
    #[error("Capability error: {0}")]
    Capability(#[from] super::super::capability::CapabilityError),

    /// Module resolution error (cannot find or load imported module)
    #[error("Module resolution error: {0}")]
    ModuleResolution(String),

    /// Lifetime violation errors (E2001-E2006)
    #[error("{}", .0.description())]
    LifetimeViolation(LifetimeViolation),

    /// Multiple lifetime violations
    #[error("Multiple lifetime violations detected ({} errors)", .0.len())]
    LifetimeViolations(Vec<LifetimeViolation>),

    /// Memory safety violation (strict mode - Rust-level safety)
    /// W1001-W1006 become compile errors in strict mode
    #[error("Memory safety error [{code}]: {message}")]
    MemorySafetyViolation {
        /// The warning code that became an error
        code: MemoryWarningCode,
        /// Human-readable error message
        message: String,
        /// Source location
        span: Span,
        /// All collected warnings (for detailed diagnostics)
        all_warnings: MemoryWarningCollector,
    },

    /// Declaring a user type (`struct`, `class`, `enum`, `trait`, `type` alias,
    /// etc.) with a built-in type name (owner decision 2026-11-29).
    #[error("SIMPLE_JIT_STRICT: cannot declare {kind} `{name}`: `{name}` is a built-in type name and cannot be shadowed")]
    BuiltinTypeRedeclaration {
        kind: &'static str,
        name: String,
    },
}

pub type LowerResult<T> = Result<T, LowerError>;
