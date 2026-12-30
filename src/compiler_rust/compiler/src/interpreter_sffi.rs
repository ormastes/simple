//! SFFI interface for the interpreter.
//!
//! This module provides C-compatible entry points for calling the interpreter
//! from compiled code. It enables the hybrid execution model where compiled
//! code can fall back to the interpreter for unsupported features.

use std::sync::Arc;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::{c_char, CStr};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::RwLock;

use simple_parser::ast::{ClassDef, EnumDef, Expr, FunctionDef, Node, Type, Visibility};
use simple_parser::token::Span;
use simple_runtime::value::diagram_sffi;

use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::{evaluate_expr, evaluate_module, Enums, ImplMethods};
use crate::value::{Env, Value};
use crate::value_bridge::BridgeValue;

// ============================================================================
// Thread-local interpreter state
// ============================================================================

thread_local! {
    /// Environment for interpreted code
    static INTERP_ENV: RefCell<Env> = RefCell::new(Env::new());

    /// Function definitions
    static INTERP_FUNCTIONS: RefCell<HashMap<String, Arc<FunctionDef>>> = RefCell::new(HashMap::new());

    /// Class definitions
    static INTERP_CLASSES: RefCell<HashMap<String, Arc<ClassDef>>> = RefCell::new(HashMap::new());

    /// Enum definitions
    static INTERP_ENUMS: RefCell<Enums> = RefCell::new(HashMap::new());

    /// Type aliases (from `type Alias = Target` and `alias Alias = Target`)
    static INTERP_TYPE_ALIASES: RefCell<HashMap<String, Type>> = RefCell::new(HashMap::new());

    /// Impl block methods
    static INTERP_IMPL_METHODS: RefCell<ImplMethods> = RefCell::new(HashMap::new());

    /// Names of `INTERP_ENUMS` by runtime identity, built on first use for
    /// the definition generation it carries.
    static INTERP_ENUM_NAMES: RefCell<(u64, HashMap<u32, String>)> = RefCell::new((0, HashMap::new()));

    /// Generation of the definition maps currently installed on this thread.
    static INTERP_STATE_GENERATION: RefCell<u64> = const { RefCell::new(0) };
}

#[derive(Clone)]
struct InterpDefinitionsSnapshot {
    generation: u64,
    functions: HashMap<String, Arc<FunctionDef>>,
    classes: HashMap<String, Arc<ClassDef>>,
    enums: Enums,
    type_aliases: HashMap<String, Type>,
    impl_methods: ImplMethods,
}

static INTERP_DEFINITIONS_GENERATION: AtomicU64 = AtomicU64::new(0);

lazy_static::lazy_static! {
    /// Latest immutable interpreter definitions copied into native worker threads.
    static ref INTERP_DEFINITIONS_SNAPSHOT: RwLock<Option<InterpDefinitionsSnapshot>> = RwLock::new(None);
}

// ============================================================================
// Global registry for compiled functions
// ============================================================================

/// Signature of a compiled function
#[derive(Clone)]
pub struct CompiledFnSignature {
    /// Number of parameters
    pub param_count: usize,
    /// Whether the function returns a value
    pub has_return: bool,
}

/// A compiled function entry
pub struct CompiledFn {
    /// Pointer to the compiled function
    pub ptr: *const u8,
    /// Function signature
    pub signature: CompiledFnSignature,
}

// Safety: We manage the lifetime of compiled function pointers carefully
unsafe impl Send for CompiledFn {}
unsafe impl Sync for CompiledFn {}

lazy_static::lazy_static! {
    /// Registry of compiled functions accessible from the interpreter
    static ref COMPILED_FUNCTIONS: RwLock<HashMap<String, CompiledFn>> = RwLock::new(HashMap::new());
}

/// Register a compiled function for interpreter access
pub fn register_compiled_fn(name: &str, ptr: *const u8, signature: CompiledFnSignature) {
    COMPILED_FUNCTIONS
        .write()
        .unwrap()
        .insert(name.to_string(), CompiledFn { ptr, signature });
}

/// Unregister a compiled function
pub fn unregister_compiled_fn(name: &str) {
    COMPILED_FUNCTIONS.write().unwrap().remove(name);
}

/// Check if a function is compiled
pub fn is_function_compiled(name: &str) -> bool {
    COMPILED_FUNCTIONS.read().unwrap().contains_key(name)
}

// ============================================================================
// Interpreter initialization
// ============================================================================

/// Initialize the interpreter with a module's AST.
///
/// This extracts function definitions, class definitions, etc. from the AST
/// and stores them in thread-local storage for later use.
pub fn init_interpreter_state(items: &[Node]) {
    INTERP_FUNCTIONS.with(|funcs| {
        let mut funcs = funcs.borrow_mut();
        funcs.clear();
        for item in items {
            if let Node::Function(f) = item {
                funcs.insert(f.name.clone(), Arc::new(f.clone()));
            }
        }
    });

    INTERP_CLASSES.with(|classes| {
        let mut classes = classes.borrow_mut();
        classes.clear();
        for item in items {
            if let Node::Class(c) = item {
                classes.insert(c.name.clone(), Arc::new(c.clone()));
            } else if let Node::Struct(s) = item {
                // Struct is treated as class for now
                classes.insert(
                    s.name.clone(),
                    Arc::new(ClassDef {
                        span: Span::new(0, 0, 0, 0),
                        name: s.name.clone(),
                        generic_params: s.generic_params.clone(),
                        where_clause: vec![],
                        fields: s.fields.clone(),
                        methods: s.methods.clone(),
                        parent: None,
                        visibility: Visibility::Public,
                        effects: vec![],
                        attributes: vec![],
                        doc_comment: None,
                        invariant: None,
                        macro_invocations: Vec::new(),
                        mixins: vec![],
                        is_generic_template: s.is_generic_template,
                        specialization_of: s.specialization_of.clone(),
                        type_bindings: s.type_bindings.clone(),
                        is_value_type: true,
                    }),
                );
            }
        }
    });

    INTERP_ENUMS.with(|enums| {
        let mut enums = enums.borrow_mut();
        enums.clear();
        for item in items {
            if let Node::Enum(e) = item {
                simple_runtime::value::register_enum_variants(e.variants.iter().map(|v| v.name.as_str()));
                enums.insert(e.name.clone(), Arc::new(e.clone()));
            }
        }
    });

    INTERP_TYPE_ALIASES.with(|aliases| {
        let mut aliases = aliases.borrow_mut();
        aliases.clear();
        for item in items {
            match item {
                Node::TypeAlias(alias) => {
                    aliases.insert(alias.name.clone(), alias.ty.clone());
                }
                Node::ClassAlias(alias) => {
                    let target = alias
                        .target_type
                        .clone()
                        .unwrap_or_else(|| Type::Simple(alias.target.clone()));
                    aliases.insert(alias.name.clone(), target);
                }
                _ => {}
            }
        }
    });

    INTERP_IMPL_METHODS.with(|impl_methods| {
        let mut impl_methods = impl_methods.borrow_mut();
        impl_methods.clear();
        for item in items {
            if let Node::Impl(impl_block) = item {
                // Extract type name from the target_type (must match get_type_name in interpreter.rs)
                let type_name = match &impl_block.target_type {
                    Type::Simple(name) => name.clone(),
                    Type::Generic { name, .. } => name.clone(),
                    _ => "unknown".to_string(),
                };
                let methods = impl_methods.entry(type_name).or_insert_with(Vec::new);
                methods.extend(impl_block.methods.iter().map(|m| Arc::new(m.clone())));
            }
        }
    });

    INTERP_ENV.with(|env| {
        env.borrow_mut().clear();
    });

    publish_interp_definitions_snapshot();
}

/// Declared index of `variant` in the enum the hybrid interpreter knows as `name`.
pub(crate) fn interp_enum_variant_index(name: &str, variant: &str) -> Option<u32> {
    INTERP_ENUMS.with(|enums| {
        enums.borrow().get(name).and_then(|def| {
            simple_runtime::value::declared_variant_discriminant(def.variants.iter().map(|v| v.name.as_str()), variant)
        })
    })
}

/// The enum the hybrid interpreter knows as `name`.
pub(crate) fn interp_enum_definition(name: &str) -> Option<Arc<EnumDef>> {
    INTERP_ENUMS.with(|enums| enums.borrow().get(name).cloned())
}

/// The class or struct the hybrid interpreter knows as `name`.
pub(crate) fn interp_class_definition(name: &str) -> Option<Arc<ClassDef>> {
    let tail = name.rsplit(['.', ':']).next().unwrap_or(name);
    let short = crate::interpreter::flatten_owner_source_name(tail);
    INTERP_CLASSES.with(|classes| {
        let classes = classes.borrow();
        classes
            .get(name)
            .or_else(|| classes.get(tail))
            .or_else(|| classes.get(short))
            .cloned()
    })
}

/// The target type of a `type Alias = Target` or `alias Alias = Target`
/// declaration known to the hybrid interpreter.
pub(crate) fn interp_type_alias(name: &str) -> Option<Type> {
    let tail = name.rsplit(['.', ':']).next().unwrap_or(name);
    let short = crate::interpreter::flatten_owner_source_name(tail);
    INTERP_TYPE_ALIASES.with(|aliases| {
        let aliases = aliases.borrow();
        aliases
            .get(name)
            .or_else(|| aliases.get(tail))
            .or_else(|| aliases.get(short))
            .cloned()
    })
}

/// The enum the hybrid interpreter knows under this runtime identity.
pub(crate) fn interp_enum_by_runtime_id(enum_id: u32) -> Option<(String, Arc<EnumDef>)> {
    let generation = INTERP_STATE_GENERATION.with(|g| *g.borrow());
    let name = INTERP_ENUM_NAMES.with(|names| {
        let mut names = names.borrow_mut();
        if names.0 != generation {
            let mut sorted: Vec<String> = INTERP_ENUMS.with(|enums| enums.borrow().keys().cloned().collect());
            // Two names with one identity: the first one wins, as in `rt_enum_new_fn`.
            sorted.sort_by(|a, b| b.cmp(a));
            *names = (
                generation,
                sorted
                    .into_iter()
                    .map(|name| (crate::codegen::shared::enum_runtime_type_id(&name), name))
                    .collect(),
            );
        }
        names.1.get(&enum_id).cloned()
    })?;
    let def = interp_enum_definition(&name)?;
    Some((name, def))
}

/// Clear interpreter state
pub fn clear_interpreter_state() {
    INTERP_FUNCTIONS.with(|f| f.borrow_mut().clear());
    INTERP_CLASSES.with(|c| c.borrow_mut().clear());
    INTERP_ENUMS.with(|e| e.borrow_mut().clear());
    INTERP_TYPE_ALIASES.with(|a| a.borrow_mut().clear());
    INTERP_IMPL_METHODS.with(|i| i.borrow_mut().clear());
    INTERP_ENV.with(|e| e.borrow_mut().clear());
    INTERP_STATE_GENERATION.with(|g| *g.borrow_mut() = 0);
    *INTERP_DEFINITIONS_SNAPSHOT.write().unwrap() = None;
}

/// Clear the global compiled functions registry.
///
/// This removes all entries from the `COMPILED_FUNCTIONS` map, allowing
/// memory to be reclaimed between test runs or interpreter resets.
pub fn clear_compiled_functions() {
    COMPILED_FUNCTIONS.write().unwrap().clear();
}

// ============================================================================
// Helper to access all thread-local state
// ============================================================================

/// Execute a closure with access to all interpreter thread-local state.
/// This eliminates the deeply nested `.with()` calls throughout the module.
fn with_interp_state<F, R>(f: F) -> R
where
    F: FnOnce(
        &mut Env,
        &mut HashMap<String, Arc<FunctionDef>>,
        &mut HashMap<String, Arc<ClassDef>>,
        &Enums,
        &ImplMethods,
    ) -> R,
{
    INTERP_ENV.with(|env| {
        let mut env = env.borrow_mut();
        INTERP_FUNCTIONS.with(|funcs| {
            let mut funcs = funcs.borrow_mut();
            INTERP_CLASSES.with(|classes| {
                let mut classes = classes.borrow_mut();
                INTERP_ENUMS.with(|enums| {
                    let enums = enums.borrow();
                    INTERP_IMPL_METHODS.with(|impl_methods| {
                        let impl_methods = impl_methods.borrow();
                        f(&mut env, &mut funcs, &mut classes, &enums, &impl_methods)
                    })
                })
            })
        })
    })
}

fn publish_interp_definitions_snapshot() {
    let generation = INTERP_DEFINITIONS_GENERATION.fetch_add(1, Ordering::SeqCst) + 1;
    let snapshot = INTERP_FUNCTIONS.with(|funcs| {
        INTERP_CLASSES.with(|classes| {
            INTERP_ENUMS.with(|enums| {
                INTERP_TYPE_ALIASES.with(|aliases| {
                    INTERP_IMPL_METHODS.with(|impl_methods| InterpDefinitionsSnapshot {
                        generation,
                        functions: funcs.borrow().clone(),
                        classes: classes.borrow().clone(),
                        enums: enums.borrow().clone(),
                        type_aliases: aliases.borrow().clone(),
                        impl_methods: impl_methods.borrow().clone(),
                    })
                })
            })
        })
    });

    *INTERP_DEFINITIONS_SNAPSHOT.write().unwrap() = Some(snapshot);
    INTERP_STATE_GENERATION.with(|g| *g.borrow_mut() = generation);
}

fn seed_interp_definitions_for_current_thread() {
    let snapshot = INTERP_DEFINITIONS_SNAPSHOT.read().unwrap().clone();
    match snapshot {
        Some(snapshot) => {
            let current_generation = INTERP_STATE_GENERATION.with(|g| *g.borrow());
            if current_generation == snapshot.generation {
                return;
            }

            INTERP_FUNCTIONS.with(|f| *f.borrow_mut() = snapshot.functions.clone());
            INTERP_CLASSES.with(|c| *c.borrow_mut() = snapshot.classes.clone());
            INTERP_ENUMS.with(|e| *e.borrow_mut() = snapshot.enums.clone());
            INTERP_TYPE_ALIASES.with(|a| *a.borrow_mut() = snapshot.type_aliases.clone());
            INTERP_IMPL_METHODS.with(|i| *i.borrow_mut() = snapshot.impl_methods.clone());
            INTERP_STATE_GENERATION.with(|g| *g.borrow_mut() = snapshot.generation);
        }
        None => {
            let current_generation = INTERP_STATE_GENERATION.with(|g| *g.borrow());
            if current_generation == 0 {
                return;
            }

            INTERP_FUNCTIONS.with(|f| f.borrow_mut().clear());
            INTERP_CLASSES.with(|c| c.borrow_mut().clear());
            INTERP_ENUMS.with(|e| e.borrow_mut().clear());
            INTERP_TYPE_ALIASES.with(|a| a.borrow_mut().clear());
            INTERP_IMPL_METHODS.with(|i| i.borrow_mut().clear());
            INTERP_STATE_GENERATION.with(|g| *g.borrow_mut() = 0);
        }
    }
}

// ============================================================================
// SFFI entry points
// ============================================================================

/// Initialize interpreter state from AST (SFFI-safe wrapper).
///
/// # Safety
/// The `items_ptr` must point to a valid slice of `Node` items.
#[no_mangle]
pub unsafe extern "C" fn simple_interp_init(items_ptr: *const Node, items_len: usize) {
    if items_ptr.is_null() {
        return;
    }
    let items = std::slice::from_raw_parts(items_ptr, items_len);
    init_interpreter_state(items);
}

/// Call an interpreted function from compiled code.
///
/// # Arguments
/// * `func_name` - Null-terminated function name
/// * `argc` - Number of arguments
/// * `argv` - Array of BridgeValue pointers
///
/// # Returns
/// BridgeValue containing the result (or error)
///
/// # Safety
/// All pointers must be valid.
#[no_mangle]
pub unsafe extern "C" fn simple_interp_call(
    func_name: *const c_char,
    argc: usize,
    argv: *const BridgeValue,
) -> BridgeValue {
    seed_interp_definitions_for_current_thread();

    // Parse function name
    if func_name.is_null() {
        return BridgeValue::error("null function name");
    }
    let name = match CStr::from_ptr(func_name).to_str() {
        Ok(s) => s,
        Err(_) => return BridgeValue::error("invalid function name encoding"),
    };

    // Convert arguments
    let args: Vec<Value> = if argc > 0 && !argv.is_null() {
        let arg_slice = std::slice::from_raw_parts(argv, argc);
        arg_slice.iter().map(|bv| bv.to_value()).collect()
    } else {
        vec![]
    };

    // Look up and call the function
    let result = with_interp_state(|mut env, funcs, classes, enums, impl_methods| {
        if let Some(func) = funcs.get(name).cloned() {
            call_interpreted_function(&func, args.clone(), env, funcs, classes, enums, impl_methods)
        } else {
            // E3008 - Function Not Found
            let ctx = ErrorContext::new()
                .with_code(codes::FUNCTION_NOT_FOUND)
                .with_help("check that the function is defined and in scope")
                .with_note("ensure the function name is spelled correctly");
            Err(CompileError::semantic_with_context(
                format!("function `{}` not found", name),
                ctx,
            ))
        }
    });

    match result {
        Ok(value) => BridgeValue::from(&value),
        Err(e) => BridgeValue::error(&format!("{:?}", e)),
    }
}

/// Call an interpreted function with the given arguments.
fn call_interpreted_function(
    func: &FunctionDef,
    args: Vec<Value>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    // Diagram tracing for interpreted function call via SFFI bridge
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_call(&func.name);
    }

    // The canonical pre-evaluated-args entry point (parameter binding,
    // defaults, effect check, and the implicit last-expression return). The
    // hand-rolled `exec_block` + `control_to_value` this replaces answered
    // NIL for a body whose value is its last expression (`if c: 7 else: 3`),
    // so an SMF/native caller decoded every such routed call as garbage.
    crate::interpreter::exec_function_with_value_args(func, &args, env, functions, classes, enums, impl_methods)
}

/// Evaluate a single expression via the interpreter.
///
/// # Safety
/// The `expr_ptr` must point to a valid `Expr`.
#[no_mangle]
pub unsafe extern "C" fn simple_interp_eval_expr(expr_ptr: *const Expr) -> BridgeValue {
    seed_interp_definitions_for_current_thread();

    if expr_ptr.is_null() {
        return BridgeValue::error("null expression");
    }
    let expr = &*expr_ptr;

    let result = with_interp_state(|mut env, funcs, classes, enums, impl_methods| {
        evaluate_expr(expr, env, funcs, classes, enums, impl_methods)
    });

    match result {
        Ok(value) => BridgeValue::from(&value),
        Err(e) => BridgeValue::error(&format!("{:?}", e)),
    }
}

/// Run a complete module through the interpreter.
///
/// # Safety
/// The `items_ptr` must point to a valid slice of `Node` items.
#[no_mangle]
pub unsafe extern "C" fn simple_interp_run_module(items_ptr: *const Node, items_len: usize) -> i32 {
    if items_ptr.is_null() {
        return -1;
    }
    let items = std::slice::from_raw_parts(items_ptr, items_len);

    evaluate_module(items).unwrap_or(-1)
}

/// Set a variable in the interpreter environment.
///
/// # Safety
/// All pointers must be valid.
#[no_mangle]
pub unsafe extern "C" fn simple_interp_set_var(name: *const c_char, value: BridgeValue) -> bool {
    if name.is_null() {
        return false;
    }
    let name_str = match CStr::from_ptr(name).to_str() {
        Ok(s) => s.to_string(),
        Err(_) => return false,
    };

    let val = value.to_value();
    INTERP_ENV.with(|env| {
        env.borrow_mut().insert(name_str, val);
    });
    true
}

/// Get a variable from the interpreter environment.
///
/// # Safety
/// The `name` pointer must be valid.
#[no_mangle]
pub unsafe extern "C" fn simple_interp_get_var(name: *const c_char) -> BridgeValue {
    if name.is_null() {
        return BridgeValue::nil();
    }
    let name_str = match CStr::from_ptr(name).to_str() {
        Ok(s) => s,
        Err(_) => return BridgeValue::nil(),
    };

    INTERP_ENV.with(|env| {
        let env = env.borrow();
        if let Some(value) = env.get(name_str) {
            BridgeValue::from(value)
        } else {
            BridgeValue::nil()
        }
    })
}

// ============================================================================
// Rust-friendly API (for use within the compiler)
// ============================================================================

/// Call an interpreted function by name with Value arguments.
pub fn call_interp_function(name: &str, args: Vec<Value>) -> Result<Value, CompileError> {
    seed_interp_definitions_for_current_thread();

    with_interp_state(|mut env, funcs, classes, enums, impl_methods| {
        if let Some(func) = funcs.get(name).cloned() {
            call_interpreted_function(&func, args, env, funcs, classes, enums, impl_methods)
        } else {
            // E3008 - Function Not Found
            let ctx = ErrorContext::new()
                .with_code(codes::FUNCTION_NOT_FOUND)
                .with_help("check that the function is defined and in scope")
                .with_note("ensure the function name is spelled correctly");
            Err(CompileError::semantic_with_context(
                format!("function `{}` not found", name),
                ctx,
            ))
        }
    })
}

/// Call an interpreted function from a sandbox host callback when `INTERP_ENV`
/// is not already mutably borrowed on this thread. Returns `None` if `name` is
/// not an interpreted function in `INTERP_FUNCTIONS` or if the thread-local
/// interpreter state is currently borrowed by an enclosing interpreter frame.
pub fn try_call_spliced_interp_function(
    name: &str,
    args: &[Value],
) -> Option<Result<Value, CompileError>> {
    let can_seed = INTERP_FUNCTIONS.with(|f| f.try_borrow_mut().is_ok());
    if can_seed {
        seed_interp_definitions_for_current_thread();
    }
    let func = INTERP_FUNCTIONS.with(|f| f.try_borrow().ok().and_then(|m| m.get(name).cloned()))?;
    INTERP_ENV.with(|env_cell| {
        let Ok(mut env) = env_cell.try_borrow_mut() else {
            return None;
        };
        INTERP_FUNCTIONS.with(|funcs_cell| {
            let Ok(mut funcs) = funcs_cell.try_borrow_mut() else {
                return None;
            };
            INTERP_CLASSES.with(|classes_cell| {
                let Ok(mut classes) = classes_cell.try_borrow_mut() else {
                    return None;
                };
                INTERP_ENUMS.with(|enums_cell| {
                    let Ok(enums) = enums_cell.try_borrow() else {
                        return None;
                    };
                    INTERP_IMPL_METHODS.with(|impl_cell| {
                        let Ok(impl_methods) = impl_cell.try_borrow() else {
                            return None;
                        };
                        Some(call_interpreted_function(
                            &func,
                            args.to_vec(),
                            &mut env,
                            &mut funcs,
                            &mut classes,
                            &enums,
                            &impl_methods,
                        ))
                    })
                })
            })
        })
    })
}

/// Evaluate an expression using interpreter state.
pub fn eval_expr_with_state(expr: &Expr) -> Result<Value, CompileError> {
    seed_interp_definitions_for_current_thread();

    with_interp_state(|mut env, funcs, classes, enums, impl_methods| {
        evaluate_expr(expr, env, funcs, classes, enums, impl_methods)
    })
}

/// Set a variable in the interpreter environment (Rust API).
pub fn set_interp_var(name: &str, value: Value) {
    INTERP_ENV.with(|env| {
        env.borrow_mut().insert(name.to_string(), value);
    });
}

/// Get a variable from the interpreter environment (Rust API).
pub fn get_interp_var(name: &str) -> Option<Value> {
    INTERP_ENV.with(|env| env.borrow().get(name).cloned())
}

// ============================================================================
// RuntimeValue SFFI bridge (for hybrid execution)
// ============================================================================

thread_local! {
    /// Registry of expressions for rt_interp_eval.
    /// Expressions are stored by index for efficient lookup from compiled code.
    static EXPR_REGISTRY: RefCell<Vec<Expr>> = const { RefCell::new(Vec::new()) };
}

/// Register an expression for later evaluation via rt_interp_eval.
/// Returns the expression index.
pub fn register_expr_for_eval(expr: Expr) -> u32 {
    EXPR_REGISTRY.with(|registry| {
        let mut registry = registry.borrow_mut();
        let index = registry.len() as u32;
        registry.push(expr);
        index
    })
}

/// Clear the expression registry.
pub fn clear_expr_registry() {
    EXPR_REGISTRY.with(|registry| {
        registry.borrow_mut().clear();
    });
}

/// Plain interpreter extern names that may be routed through rt_interp_call.
fn interp_call_uses_extern_dispatch(name: &str) -> bool {
    // Direct Win64 ABI externs (GetProcessHeap, CreateProcessW, ...) carry no
    // rt_/spl_ prefix but ARE implemented by the interpreter's extern
    // dispatch (windows_abi); admit them so rt_interp_call reaches the real
    // FFI instead of the terminal "function not found" arm.
    #[cfg(windows)]
    if crate::interpreter::interpreter_extern::windows_abi::is_supported_name(name) {
        return true;
    }
    matches!(
        name,
        "print" | "print_raw" | "eprint" | "eprint_raw" | "dprint" | "println" | "eprintln"
    )
}

fn interp_error_diag_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("SIMPLE_BOOTSTRAP_DIAG").is_some())
}

thread_local! {
    /// Set by `interp_call_handler` when a name reached the terminal
    /// "not found" branch, i.e. the extern is declared in Simple but backed by
    /// no implementation anywhere. Read immediately afterwards by the error
    /// arm, which otherwise cannot tell an unbacked extern apart from a real
    /// runtime error raised *inside* a backed extern.
    static UNBACKED_EXTERN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Refuse a call to an extern that no implementation backs.
///
/// Returning a fabricated nil here made the JIT lane exit zero with a wrong
/// value. An extern declaration is a promise that an implementation exists;
/// optional capabilities must expose that absence through a real, implemented
/// provider instead of relying on an unresolved symbol. Exit cleanly rather
/// than aborting so crash tooling does not misclassify this diagnosed error.
fn report_unbacked_extern(name: &str, argc: usize) -> ! {
    use std::io::Write;
    let mut err = std::io::stderr().lock();
    let _ = writeln!(
        err,
        "error: extern `{name}` (argc={argc}) is declared in Simple but backed by no \
         implementation; refusing to substitute nil for an unresolved extern."
    );
    let _ = err.flush();
    drop(err);
    let _ = std::io::stdout().flush();
    std::process::exit(1);
}

/// End the program for an error of an interpreted Simple function that compiled
/// code called.
///
/// The call has no error channel back into compiled code. Answering nil let the
/// program go on with a wrong value and exit 0 after a failed `assert`, a
/// division by zero or an index out of range. The text and the exit code are
/// those of the interpreter lane.
fn end_program_with_interpreted_error(error: &CompileError) -> ! {
    use std::io::Write;
    let _ = std::io::stdout().flush();
    let mut err = std::io::stderr().lock();
    let _ = writeln!(err, "error: {error}");
    let _ = err.flush();
    drop(err);
    // Leaves only the sandboxed call, not the host, when that is what runs.
    simple_runtime::sandbox_exit::before_fatal();
    std::process::exit(1);
}

/// End the program when an argument or the result of the call of `name` has no
/// form on the other side of the bridge.
fn end_program_on_bridge_error(name: &str) {
    if let Some(message) = crate::runtime_bridge::take_bridge_error() {
        end_program_with_interpreted_error(&CompileError::semantic(format!("call of `{name}`: {message}")));
    }
}

/// Internal handler for rt_interp_call.
///
/// This is registered with the runtime via `init_interpreter_handlers()`.
///
/// # Safety
/// All pointers must be valid.
unsafe extern "C" fn interp_call_handler(
    func_name_ptr: *const u8,
    func_name_len: u64,
    argc: u64,
    argv: *const simple_runtime::RuntimeValue,
) -> simple_runtime::RuntimeValue {
    use crate::value_bridge::{runtime_to_value, value_to_runtime};

    // Parse function name
    if func_name_ptr.is_null() {
        tracing::error!("rt_interp_call: null function name");
        return simple_runtime::RuntimeValue::NIL;
    }

    let name_bytes = std::slice::from_raw_parts(func_name_ptr, func_name_len as usize);
    let name = match std::str::from_utf8(name_bytes) {
        Ok(s) => s,
        Err(_) => {
            tracing::error!("rt_interp_call: invalid function name encoding");
            return simple_runtime::RuntimeValue::NIL;
        }
    };

    let runtime_only = name.strip_prefix(crate::mir::hybrid::RUNTIME_ONLY_BRIDGE_PREFIX);
    let name = runtime_only.unwrap_or(name);
    // Diagram tracing for native interop call
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_call(name);
    }

    // Convert arguments from RuntimeValue to interpreter Value
    crate::runtime_bridge::take_bridge_error();
    let args: Vec<Value> = if argc > 0 && !argv.is_null() {
        let arg_slice = std::slice::from_raw_parts(argv, argc as usize);
        arg_slice.iter().map(|rv| runtime_to_value(*rv)).collect()
    } else {
        vec![]
    };
    end_program_on_bridge_error(name);

    // Dispatch JIT sandbox / JIR externs without borrowing INTERP_ENV so a
    // compiled host callback (`host:<name>`) can re-enter `rt_interp_call`
    // freely without double-borrowing the thread-local RefCells.
    let direct_sandbox = if runtime_only.is_none() {
        crate::interpreter::interpreter_extern::jit_sandbox_native::dispatch_interp_call(name, &args)
    } else {
        None
    };

    // Look up and call the function
    let is_interpreted_function = std::cell::Cell::new(false);
    let mut expected_return_type: Option<Type> = None;
    let result = if let Some(res) = direct_sandbox {
        res
    } else {
        seed_interp_definitions_for_current_thread();
        with_interp_state(|mut env, funcs, classes, enums, impl_methods| {
        if runtime_only.is_some() {
            crate::interpreter::interpreter_extern::call_runtime_symbol_with_values(
                name, &args, env, funcs, classes, enums, impl_methods,
            )
        } else if let Some(func) = funcs.get(name).cloned() {
            is_interpreted_function.set(true);
            expected_return_type = func.return_type.clone();
            call_interpreted_function(&func, args.clone(), env, funcs, classes, enums, impl_methods)
        } else if name.starts_with("rt_host_gpu_lane_") {
            match name {
                "rt_host_gpu_lane_event" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_lane_event(&args)
                }
                "rt_host_gpu_lane_reset" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_lane_reset(&args)
                }
                "rt_host_gpu_lane_event_count" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_lane_event_count(&args)
                }
                "rt_host_gpu_lane_begin_count" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_lane_begin_count(&args)
                }
                "rt_host_gpu_lane_end_count" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_lane_end_count(&args)
                }
                "rt_host_gpu_lane_last_lane" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_lane_last_lane(&args)
                }
                "rt_host_gpu_lane_last_phase" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_lane_last_phase(&args)
                }
                _ => crate::interpreter::interpreter_extern::call_extern_function_with_values(
                    name,
                    &args,
                    env,
                    funcs,
                    classes,
                    enums,
                    impl_methods,
                ),
            }
        } else if name.starts_with("rt_host_gpu_queue_") {
            match name {
                "rt_host_gpu_queue_reset" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_reset(&args)
                }
                "rt_host_gpu_queue_emit" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_emit(&args)
                }
                "rt_host_gpu_queue_drain" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_drain(&args)
                }
                "rt_host_gpu_queue_submit" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_submit(&args)
                }
                "rt_host_gpu_queue_complete" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_complete(&args)
                }
                "rt_host_gpu_queue_packet_count" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_packet_count(&args)
                }
                "rt_host_gpu_queue_submitted_count" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_submitted_count(&args)
                }
                "rt_host_gpu_queue_completed_count" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_completed_count(&args)
                }
                "rt_host_gpu_queue_in_flight_count" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_in_flight_count(&args)
                }
                "rt_host_gpu_queue_last_status" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_last_status(&args)
                }
                "rt_host_gpu_queue_last_backend_handle" => {
                    crate::interpreter::interpreter_extern::host_gpu_lane::rt_host_gpu_queue_last_backend_handle(&args)
                }
                _ => crate::interpreter::interpreter_extern::call_extern_function_with_values(
                    name,
                    &args,
                    env,
                    funcs,
                    classes,
                    enums,
                    impl_methods,
                ),
            }
        } else if name.starts_with("rt_")
            || name.starts_with("spl_")
            || interp_call_uses_extern_dispatch(name)
            || crate::interpreter::interpreter_extern::dynamic_sffi::has_linked_library_symbol(name)
        {
            // Extern declarations routed through InterpCall by the hybrid
            // transform (e.g. JIT-unresolvable rt_torch_* in torch-less
            // builds) dispatch to the interpreter's extern handlers.
            crate::interpreter::interpreter_extern::call_extern_function_with_values(
                name,
                &args,
                env,
                funcs,
                classes,
                enums,
                impl_methods,
            )
        } else {
            tracing::error!("rt_interp_call: function not found: {}", name);
            // Nothing backs this name: not an interpreted function, not an
            // rt_/spl_ extern handler. Flag it so the error arm below can warn
            // about the nil substitution instead of silently performing it.
            UNBACKED_EXTERN.with(|f| f.set(true));
            // E3008 - Function Not Found
            let ctx = ErrorContext::new()
                .with_code(codes::FUNCTION_NOT_FOUND)
                .with_help("check that the function is defined and in scope")
                .with_note("ensure the function name is spelled correctly");
            Err(CompileError::semantic_with_context(
                format!("function `{}` not found", name),
                ctx,
            ))
        }
        })
    };

    match result {
        Ok(value) => {
            UNBACKED_EXTERN.with(|f| f.set(false));
            crate::runtime_bridge::take_bridge_error();
            let result = crate::runtime_bridge::value_to_runtime_with_type(&value, expected_return_type.as_ref());
            end_program_on_bridge_error(name);
            result
        }
        Err(e) => {
            tracing::error!("rt_interp_call error: {:?}", e);
            if interp_error_diag_enabled() {
                eprintln!("[interp-call-error] name={name} argc={} error={e:?}", args.len());
            }
            // Distinguish "no implementation exists" from a genuine error
            // raised inside a real extern. Only the former is the silent-nil
            // defect this diagnostic targets.
            //
            // TWO terminal "nothing backs this name" shapes exist, not one:
            //
            //   1. The `else` arm above sets UNBACKED_EXTERN directly. It is
            //      reached ONLY by names that are neither `rt_`- nor `spl_`-
            //      prefixed nor in `interp_call_uses_extern_dispatch`.
            //   2. An `rt_`/`spl_`-prefixed name goes to
            //      `call_extern_function_with_values`, whose own terminal
            //      fall-through returns `error_utils::unknown_function(name)`
            //      -- `unknown extern function: <name>` (E1002). That arm
            //      never touched UNBACKED_EXTERN.
            //
            // Shape 2 is the MAJORITY of this tree's externs (measured
            // 2026-08-18: 3,206 of 3,952 distinct declared symbols are
            // `rt_`/`spl_`-prefixed), so both shapes must reach the same fatal
            // refusal rather than silently substituting nil. Measured before
            // the fix:
            //
            //   extern fn rt_lane_absent_probe_xyz(x: i64) -> i64
            //   $ bin/simple run probe.spl
            //   got 0        # rc=0, no warning, no refusal
            //
            // Detecting shape 2 by its exact
            // message is deliberate: `CompileError` carries no dedicated
            // "unbacked extern" variant, and E1002/UNDEFINED_FUNCTION is also
            // raised for ordinary undefined calls, so the code alone would
            // over-report. The needle is anchored to THIS name so an E1002
            // about some other symbol raised *inside* a real extern body is
            // not misattributed to `name`.
            let unbacked = UNBACKED_EXTERN.with(|f| f.replace(false))
                || format!("{e:?}").contains(&format!("unknown extern function: {name}\""));
            if unbacked {
                report_unbacked_extern(name, args.len());
            }
            if is_interpreted_function.get() {
                end_program_with_interpreted_error(&e);
            }
            simple_runtime::RuntimeValue::NIL
        }
    }
}

/// Internal handler for rt_interp_eval.
///
/// This is registered with the runtime via `init_interpreter_handlers()`.
extern "C" fn interp_eval_handler(expr_index: i64) -> simple_runtime::RuntimeValue {
    use crate::value_bridge::value_to_runtime;

    seed_interp_definitions_for_current_thread();

    // Diagram tracing for native expression evaluation
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_call(&format!("<expr:{}>", expr_index));
    }

    let result = EXPR_REGISTRY.with(|registry| {
        let registry = registry.borrow();
        if let Some(expr) = registry.get(expr_index as usize) {
            with_interp_state(|mut env, funcs, classes, enums, impl_methods| {
                evaluate_expr(expr, env, funcs, classes, enums, impl_methods)
            })
        } else {
            tracing::error!("rt_interp_eval: invalid expression index: {}", expr_index);
            Err(crate::error::factory::invalid_expression_index(expr_index as usize))
        }
    });

    match result {
        Ok(value) => value_to_runtime(&value),
        Err(e) => {
            tracing::error!("rt_interp_eval error: {:?}", e);
            simple_runtime::RuntimeValue::NIL
        }
    }
}

/// Initialize the interpreter handlers in the runtime.
///
/// This must be called before executing any compiled code that might
/// fall back to the interpreter. Typically called during driver initialization.
///
/// # Safety
/// Must be called from a single thread before any compiled code runs.
pub fn init_interpreter_handlers() {
    unsafe {
        simple_runtime::value::set_interp_call_handler(interp_call_handler);
        simple_runtime::value::set_interp_eval_handler(interp_eval_handler);
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_init_clear_state() {
        init_interpreter_state(&[]);
        INTERP_FUNCTIONS.with(|f| assert!(f.borrow().is_empty()));

        clear_interpreter_state();
        INTERP_ENV.with(|e| assert!(e.borrow().is_empty()));
    }

    #[test]
    fn test_set_get_var() {
        clear_interpreter_state();

        set_interp_var("x", Value::Int(42));
        let val = get_interp_var("x");
        assert_eq!(val, Some(Value::Int(42)));

        let missing = get_interp_var("missing");
        assert_eq!(missing, None);
    }

    #[test]
    fn test_compiled_fn_registry() {
        let sig = CompiledFnSignature {
            param_count: 1,
            has_return: true,
        };

        register_compiled_fn("test_fn", std::ptr::null(), sig);
        assert!(is_function_compiled("test_fn"));

        unregister_compiled_fn("test_fn");
        assert!(!is_function_compiled("test_fn"));
    }

    #[test]
    fn interp_call_dispatches_plain_io_externs() {
        for name in [
            "print",
            "print_raw",
            "eprint",
            "eprint_raw",
            "dprint",
            "println",
            "eprintln",
        ] {
            assert!(interp_call_uses_extern_dispatch(name), "{name}");
        }
        assert!(!interp_call_uses_extern_dispatch("user_function"));
        assert!(!interp_call_uses_extern_dispatch("rt_env_get"));
    }

    #[test]
    fn interp_error_diag_follows_bootstrap_diag_env() {
        assert_eq!(
            interp_error_diag_enabled(),
            std::env::var_os("SIMPLE_BOOTSTRAP_DIAG").is_some()
        );
    }

    #[test]
    fn unbacked_extern_exits_nonzero_instead_of_returning_a_fabricated_value() {
        let reporter: fn(&str, usize) -> ! = report_unbacked_extern;
        const CHILD_ENV: &str = "SIMPLE_TEST_UNBACKED_EXTERN_CHILD";
        if std::env::var_os(CHILD_ENV).is_some() {
            reporter("rt_missing_regression_probe", 2);
        }

        let output = std::process::Command::new(std::env::current_exe().expect("current test executable"))
            .args([
                "--exact",
                "interpreter_sffi::tests::unbacked_extern_exits_nonzero_instead_of_returning_a_fabricated_value",
                "--nocapture",
            ])
            .env(CHILD_ENV, "1")
            .output()
            .expect("run unbacked-extern child");

        assert_eq!(output.status.code(), Some(1), "child output: {output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("rt_missing_regression_probe"), "stderr: {stderr}");
        assert!(stderr.contains("refusing to substitute nil"), "stderr: {stderr}");
    }

    #[test]
    fn test_definition_snapshot_seeds_worker_thread() {
        // Other compiler tests publish or clear the process-wide snapshot.
        // Keep the worker and publisher together in an isolated test process.
        const CHILD: &str = "SIMPLE_TEST_DEFINITION_SNAPSHOT_CHILD";
        if std::env::var_os(CHILD).is_none() {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "interpreter_sffi::tests::test_definition_snapshot_seeds_worker_thread", "--nocapture"])
                .env(CHILD, "1")
                .output()
                .expect("run snapshot child");
            assert!(output.status.success(), "{output:?}");
            assert!(String::from_utf8_lossy(&output.stdout).contains("snapshot worker returned 7"), "{output:?}");
            return;
        }
        clear_interpreter_state();

        let mut parser = simple_parser::Parser::new("fn spawn_worker() -> i64: 7");
        let ast = parser.parse().expect("parse test function");
        init_interpreter_state(&ast.items);

        let result = std::thread::spawn(|| call_interp_function("spawn_worker", vec![]))
            .join()
            .expect("worker thread completes")
            .expect("worker can call the published definition");
        assert_eq!(result, Value::Int(7));
        clear_interpreter_state();
        println!("snapshot worker returned 7");
    }
}
