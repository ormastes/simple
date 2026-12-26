//! Runtime execution of `before` / `after_success` / `after_error` AOP advice
//! on the interpreter path.
//!
//! Before this module existed, `on pc{...} use advice before priority N` was
//! parsed into `Node::AopAdvice` and then DROPPED: the module-level statement
//! executor listed `Node::AopAdvice(_)` in its no-op arm
//! (`interpreter_eval.rs`), the block-level executor never looked at it at
//! all, and the only weaver in the tree (`crate::weaving`) operates on MIR and
//! has no caller outside its own unit tests. So every advice-execution
//! assertion in `test/feature/usage/aop_spec.spl` and
//! `test/feature/usage/aop_pointcut_spec.spl` observed `false`.
//!
//! Design: a thread-local registry plus call-site interception, NOT weaving.
//! `on ...` is an executable statement whose effect starts when it runs, and
//! a wildcard pointcut (`execution(* calc*(..))`) applies to several functions
//! that are not known at declaration time, so wrapping a single definition at
//! declaration time (the `crate::decorator_apply` strategy) cannot express it.
//!
//! Pointcut matching reuses `crate::predicate` — the same `Predicate`,
//! `Selector` and glob engine the DI/`AopConfig` path already uses. The parser
//! stores the whole `pc{...}` body verbatim as a single selector name
//! (`stmt_parsing/aop.rs::parse_predicate_from_string`), so the registry
//! re-parses that text with `crate::predicate_parser::parse_predicate`, which
//! implements the full `& | !` grammar.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

use simple_parser::ast::{AopAdvice, AdviceType, ClassDef, Decorator, EnumDef, Expr, FunctionDef};

use crate::error::{codes, CompileError, ErrorContext};
use crate::predicate::{MatchContext, Predicate};
use crate::value::{Env, Value};

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

#[derive(Debug, Clone)]
struct AdviceRule {
    predicate: Predicate,
    advice: String,
    advice_type: AdviceType,
    priority: i64,
    order: usize,
    /// `closure_created_in_test()` where the `on pc{...}` declaration ran,
    /// with the advice definition it resolved to. An owner-less advice fn
    /// (one nested in a block) is written there, so its body is judged from
    /// there by the private-fn call rule, not from the join point's frame
    /// (test_private_access_closure_attribution_2026-11-14). The origin only
    /// applies to that exact definition: the join point looks the advice up
    /// by NAME, which may find a different same-named fn.
    declared: Arc<FunctionDef>,
    origin_in_test: bool,
    /// Module that declared the advice (`private_call_caller()` then), its
    /// caller for the private-fn rule when the pinned definition runs.
    origin_caller: Arc<str>,
    /// True for top-level module `on pc{...}` declarations (which remain active
    /// when called from other modules that did not import the advice fn).
    /// False for block-scoped declarations inside functions/specs.
    module_level: bool,
    /// Raw rendered pointcut text for deduplicating module-level rules.
    predicate_text: String,
}

thread_local! {
    static ADVICE: RefCell<Vec<AdviceRule>> = const { RefCell::new(Vec::new()) };
    /// Re-entrancy guard. A pointcut such as `execution(* *(..))` matches the
    /// advice function itself; without this, running the advice would match
    /// again and recurse forever.
    static IN_ADVICE: RefCell<bool> = const { RefCell::new(false) };
}

/// Clear all registered AOP advice rules and reset the re-entrancy guard.
pub(crate) fn clear_advice() {
    ADVICE.with(|cell| cell.borrow_mut().clear());
    IN_ADVICE.with(|cell| *cell.borrow_mut() = false);
}

/// Register a block-scoped `on pc{...} use <advice> <kind> priority <n>` declaration.
///
/// The advice name is resolved eagerly against `functions` so a typo is a hard
/// error HERE, at the declaration. That is what lets the join point treat a
/// later "advice not found" as an out-of-scope rule and skip it (see
/// `run_kind`) instead of failing the call.
pub(crate) fn register_advice(
    decl: &AopAdvice,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Result<(), CompileError> {
    register_advice_inner(decl, functions, false)
}

/// Register a module-level `on pc{...} use <advice> <kind> priority <n>` declaration.
///
/// Unlike block-scoped advice, a module-level rule applies across all modules
/// in the program and executes its pinned `declared` function directly even
/// when the calling module did not import the advice function by name.
pub(crate) fn register_module_advice(
    decl: &AopAdvice,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Result<(), CompileError> {
    register_advice_inner(decl, functions, true)
}

/// Register a module-level `on pc{...}` rule with an already-resolved advice
/// function (e.g., resolved against the declaring module's owner/bindings).
pub(crate) fn register_module_advice_fn(
    decl: &AopAdvice,
    declared: Arc<FunctionDef>,
) -> Result<(), CompileError> {
    register_advice_with_fn(decl, declared, true)
}

fn register_advice_inner(
    decl: &AopAdvice,
    functions: &HashMap<String, Arc<FunctionDef>>,
    module_level: bool,
) -> Result<(), CompileError> {
    let Some(declared) = functions.get(&decl.interceptor).cloned() else {
        return Err(CompileError::semantic_with_context(
            format!("advice function `{}` not found", decl.interceptor),
            ErrorContext::new()
                .with_span(decl.span)
                .with_code(codes::UNDEFINED_FUNCTION)
                .with_help("define the advice function before the `on pc{...} use ...` declaration"),
        ));
    };
    register_advice_with_fn(decl, declared, module_level)
}

fn register_advice_with_fn(
    decl: &AopAdvice,
    declared: Arc<FunctionDef>,
    module_level: bool,
) -> Result<(), CompileError> {
    let text = pointcut_text(decl);
    let predicate = crate::predicate_parser::parse_predicate(&text).map_err(|e| {
        CompileError::semantic_with_context(
            format!("invalid pointcut `pc{{{}}}`: {}", text, e),
            ErrorContext::new()
                .with_span(decl.span)
                .with_code(codes::INVALID_POINTCUT_SELECTOR)
                .with_help("supported selectors here are execution(...), attr(...), within(...) combined with & | !"),
        )
    })?;
    let origin_in_test = crate::interpreter::interpreter_module::closure_created_in_test();
    let origin_caller = crate::interpreter::interpreter_module::private_call_caller();
    let priority = decl.priority.unwrap_or(0);
    ADVICE.with(|cell| {
        let mut rules = cell.borrow_mut();
        if module_level
            && rules.iter().any(|r| {
                r.module_level
                    && Arc::ptr_eq(&r.declared, &declared)
                    && r.origin_caller == origin_caller
                    && r.advice_type == decl.advice_type
                    && r.predicate_text == text
                    && r.priority == priority
            })
        {
            return;
        }
        let order = rules.len();
        rules.push(AdviceRule {
            predicate,
            advice: decl.interceptor.clone(),
            advice_type: decl.advice_type,
            priority,
            order,
            declared,
            origin_in_test,
            origin_caller,
            module_level,
            predicate_text: text,
        });
    });
    Ok(())
}

/// Recover the raw `pc{...}` body. The parser keeps it verbatim in the
/// selector name with no args; the `Not`/`And`/`Or` arms are handled for
/// robustness should the parser ever build a real tree.
fn pointcut_text(decl: &AopAdvice) -> String {
    use simple_parser::ast::PredicateKind;
    fn render(kind: &PredicateKind) -> String {
        match kind {
            PredicateKind::Selector { name, args } => {
                if args.is_empty() {
                    name.clone()
                } else {
                    format!("{}({})", name, args.join(", "))
                }
            }
            PredicateKind::Not(inner) => format!("!({})", render(&inner.kind)),
            PredicateKind::And(a, b) => format!("({}) & ({})", render(&a.kind), render(&b.kind)),
            PredicateKind::Or(a, b) => format!("({}) | ({})", render(&a.kind), render(&b.kind)),
        }
    }
    render(&decl.pointcut.kind)
}

/// True when at least one advice is registered. Kept cheap so the hot call
/// path pays nothing when AOP is unused ("zero overhead when AOP is not
/// enabled", aop_spec.spl Behaviors).
pub(crate) fn has_advice() -> bool {
    ADVICE.with(|cell| !cell.borrow().is_empty())
}

fn decorator_name(d: &Decorator) -> Option<String> {
    match &d.name {
        Expr::Identifier(name) => Some(name.clone()),
        _ => None,
    }
}

/// Attribute names visible to `attr(...)`. `@logged` on a nested `fn` survives
/// as a non-directive decorator (see `crate::decorator_apply`), and `#[...]`
/// attributes land in `FunctionDef::attributes`; both are user-visible
/// annotations, so both feed the selector.
fn function_attrs(func: &FunctionDef) -> Vec<String> {
    let mut attrs: Vec<String> = func.decorators.iter().filter_map(decorator_name).collect();
    attrs.extend(func.attributes.iter().map(|a| a.name.clone()));
    attrs
}

/// `* name(Any, Any)` — the same shape `weaving::matcher::build_signature`
/// produces, so one pointcut text means the same thing on both paths.
fn function_signature(func: &FunctionDef) -> String {
    let params = func
        .params
        .iter()
        .map(|_| "Any".to_string())
        .collect::<Vec<_>>()
        .join(", ");
    format!("* {}({})", func.name, params)
}

/// Advice names (with their declared definition and its origin) matching
/// `func`, highest priority first. `before` runs highest-priority-first;
/// `after_*` runs highest-priority-LAST (aop_spec.spl Behaviors), so the
/// caller reverses for the after kinds.
fn matching_advice(func: &FunctionDef, kind: AdviceType) -> Vec<(String, Arc<FunctionDef>, bool, Arc<str>, bool)> {
    let signature = function_signature(func);
    let attrs = function_attrs(func);
    let ctx = MatchContext::new()
        .with_type_name(&func.name)
        .with_module_path(&func.name)
        .with_attrs(&attrs)
        .with_signature(&signature);
    ADVICE.with(|cell| {
        let rules = cell.borrow();
        let mut matched: Vec<&AdviceRule> = rules
            .iter()
            .filter(|r| {
                r.advice_type == kind
                    && !std::ptr::eq(r.declared.as_ref(), func)
                    && r.predicate.matches(&ctx)
            })
            .collect();
        matched.sort_by(|a, b| b.priority.cmp(&a.priority).then_with(|| a.order.cmp(&b.order)));
        matched
            .into_iter()
            .map(|r| {
                (
                    r.advice.clone(),
                    Arc::clone(&r.declared),
                    r.origin_in_test,
                    Arc::clone(&r.origin_caller),
                    r.module_level,
                )
            })
            .collect()
    })
}

fn is_err_result(value: &Value) -> bool {
    matches!(value, Value::Enum { enum_name, variant, .. } if &**enum_name == "Result" && &**variant == "Err")
}

fn returns_result(func: &FunctionDef) -> bool {
    match func.return_type.as_ref() {
        Some(simple_parser::ast::Type::Generic { name, .. }) => name == "Result",
        Some(simple_parser::ast::Type::Simple(name)) => name == "Result",
        None => true,
        Some(_) => false,
    }
}

fn err_payload_text(value: &Value) -> String {
    match value {
        Value::Enum {
            payload: Some(inner), ..
        } => inner.to_display_string(),
        other => other.to_display_string(),
    }
}

/// Run every `before` advice matching `func`.
///
/// If a `before` advice returns `Result::Err(_)`, remaining advice rules and
/// the target function are skipped: `Result`-returning targets return that
/// `Err` directly; targets declared with a non-`Result` return type fail with
/// a denial error.
pub(crate) fn run_before(
    func: &FunctionDef,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    run_kind(
        AdviceType::Before,
        false,
        func,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )
}

/// Run `after_success` or `after_error` advice, chosen by the target's result.
pub(crate) fn run_after(
    func: &FunctionDef,
    result: &Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(), CompileError> {
    let kind = if is_err_result(result) {
        AdviceType::AfterError
    } else {
        AdviceType::AfterSuccess
    };
    let _ = run_kind(kind, true, func, env, functions, classes, enums, impl_methods)?;
    Ok(())
}

#[allow(clippy::too_many_arguments)] // reason: mirrors the interpreter's function-execution entrypoints
fn run_kind(
    kind: AdviceType,
    reverse: bool,
    func: &FunctionDef,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if IN_ADVICE.with(|c| *c.borrow()) {
        return Ok(None);
    }
    let mut names = matching_advice(func, kind);
    if names.is_empty() {
        return Ok(None);
    }
    if reverse {
        names.reverse();
    }
    for (name, declared, declared_in_test, declared_caller, module_level) in names {
        let advice_fn = if module_level {
            // Module-level rules run the exact advice definition they bound,
            // even when another module did not import that function or shadows
            // the same bare name.
            Arc::clone(&declared)
        } else {
            // The rule outlived the scope its advice was declared in — the
            // registry is process-wide but `on ...` is a scoped statement, and a
            // nested advice function is gone once its block ends. `register_advice`
            // already rejected an undefined name, so this can only be an
            // out-of-scope rule: skip it rather than failing an unrelated call.
            let Some(found) = functions.get(&name).cloned() else {
                continue;
            };
            found
        };
        // A same-named fn other than the declared one gets no test origin.
        let pinned = Arc::ptr_eq(&declared, &advice_fn);
        let origin_in_test = declared_in_test && pinned;
        let origin_caller = pinned.then_some(declared_caller);
        let use_owned_call =
            module_level && super::function_exec::function_module_owner(&advice_fn).is_some();
        struct InAdviceGuard;
        impl Drop for InAdviceGuard {
            fn drop(&mut self) {
                IN_ADVICE.with(|c| *c.borrow_mut() = false);
            }
        }
        IN_ADVICE.with(|c| *c.borrow_mut() = true);
        let _in_advice = InAdviceGuard;
        let outcome = if use_owned_call {
            super::function_exec::exec_function_with_values(
                &advice_fn,
                &[],
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )
        } else {
            exec_advice_in_join_point_scope(
                &advice_fn,
                origin_in_test,
                origin_caller,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )
        };
        drop(_in_advice);
        let advice_value = outcome?;
        if kind == AdviceType::Before && is_err_result(&advice_value) {
            if returns_result(func) {
                return Ok(Some(advice_value));
            }
            return Err(CompileError::semantic(format!(
                "advice `{}` denied `{}`: {}",
                name,
                func.name,
                err_payload_text(&advice_value)
            )));
        }
    }
    Ok(None)
}

/// Execute a zero-argument advice body against the join point's scope and write
/// back the bindings it changed.
///
/// Advice observes and records state (`advice_called = true`, `count = count +
/// 1`), so it must see the scope its declaration sits in. A plain call cannot
/// deliver that: `exec_function_inner` builds the callee env from
/// `captured_env_with_live_globals(func, &Env::new())` — an EMPTY captured env
/// — so an assignment inside the callee lands on a local that
/// `sync_owned_captured_globals` then skips (`local_env.is_local(name)`), and
/// the caller never sees it. That gap is general to nested `fn`s and closures
/// and is NOT fixed here (see the PR notes); this function confines the
/// woven-in-place semantics to advice, where "the advice body runs at the join
/// point" is the specified behaviour.
///
/// Only names that ALREADY existed at the join point are copied back, so
/// advice-local variables do not leak into the caller.
fn exec_advice_in_join_point_scope(
    advice_fn: &FunctionDef,
    origin_in_test: bool,
    origin_caller: Option<Arc<str>>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let mut advice_env = env.clone();
    // The clone carries the join point's closure stamp; an owner-less advice
    // body reads its origin from this env (execute_function_body), so give it
    // the declaration's own. An owned advice fn ignores the stamp.
    advice_env.set_closure_in_test(origin_in_test);
    advice_env.set_closure_caller(origin_caller);
    let value = super::function_exec::execute_function_body(
        advice_fn,
        HashMap::new(),
        &mut advice_env,
        functions,
        classes,
        enums,
        impl_methods,
        false,
    )?;
    // Publish advice writes before another named call refreshes its globals.
    // Advice executes the body directly and otherwise misses call-exit sync.
    super::function_exec::sync_owned_captured_globals(advice_fn, &advice_env, env);
    let names: Vec<String> = env.keys().cloned().collect();
    for name in names {
        if advice_fn.params.iter().any(|p| p.name == name) {
            continue;
        }
        if let Some(new_value) = advice_env.get(&name).cloned() {
            if env.get(&name) != Some(&new_value) {
                env.insert(name, new_value);
            }
        }
    }
    Ok(value)
}

/// Lexical scope for advice declared inside a block.
///
/// `on pc{...}` is an executable statement, so a declaration inside an `it`
/// body (or any other block) must stop applying when that block ends — exactly
/// like the `CONST_NAMES` / `IMMUTABLE_VARS` save-and-restore the block
/// executor already does. Without this, `aop_pointcut_spec.spl` counted 7
/// invocations where 2 were expected: every earlier example's rule was still
/// live and its advice function name (`counter`, `marker`) was re-used by the
/// next example, so the stale rules resolved and fired again.
///
/// Registrations are append-only within a scope, so restoring is a truncate.
pub(crate) struct AdviceScope(usize);

impl AdviceScope {
    pub(crate) fn enter() -> Self {
        AdviceScope(ADVICE.with(|cell| cell.borrow().len()))
    }
}

impl Drop for AdviceScope {
    fn drop(&mut self) {
        ADVICE.with(|cell| cell.borrow_mut().truncate(self.0));
    }
}
