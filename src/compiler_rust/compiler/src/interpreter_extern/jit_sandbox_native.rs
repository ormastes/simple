//! Sandboxed in-process JIT externs (`rt_jit_sandbox_*`) for hostile source.
//!
//! Same pipeline as `rt_jit_compile_source` (parse -> HIR -> MIR -> Cranelift)
//! plus, per instance:
//! - the type checker, with every error fatal;
//! - an import allow-list: a module links only the language runtime subset,
//!   the native symbols the host named and the host functions the host named.
//!   Any other `extern fn` is a compile error and any other import is bound
//!   to a stub that leaves the sandbox;
//! - a step, deadline and heap-growth budget charged by the compiled code,
//!   and a stack limit (codegen/jit_sandbox.rs);
//! - traps (budget, divide by zero, stack overflow, codegen trap, runtime
//!   panic, denied import, host error) returned as a status code, never a
//!   process signal;
//! - i64 / bool / text marshalling in both directions and host functions
//!   callable from compiled code.
//!
//! The plain `rt_jit_*` externs in jit_native.rs are unchanged.
//!
//! Design: doc/05_design/ui/web/simple_page_script_shared_execution.md

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, LazyLock, Mutex};

use simple_parser::ast::{ClassDef, EnumDef, FunctionDef};
use simple_parser::Parser;

use crate::codegen::jit::{default_runtime_provider, JitCompiler};
use crate::codegen::jit_sandbox::{
    sandbox_denied_import, sandbox_raise, SandboxState, TRAP_CODE, TRAP_DEADLINE, TRAP_DENIED_IMPORT, TRAP_DIV_ZERO,
    TRAP_HOST, TRAP_MEMORY, TRAP_STACK, TRAP_STEPS,
};
use crate::error::CompileError;
use crate::hir::{self, TypeId};
use crate::mir::{lower_to_mir, MirInst, MirModule};
use crate::runtime_bridge::{runtime_to_value_bounded, value_to_runtime};
use crate::value::{Env, Value};
use simple_runtime::RuntimeValue;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

/// Status of `rt_jit_sandbox_invoke` when the call could not be made at all
/// (unknown function, argument mismatch, module not compiled).
pub const STATUS_CALL_ERROR: i64 = 9;

/// Host functions one module may import.
const MAX_HOST_FUNCTIONS: usize = 64;
/// Arguments of one host function or one invoked function.
const MAX_ARGS: usize = 6;
/// Step budget of an instance until the host sets one.
const DEFAULT_STEPS: i64 = 20_000_000;
/// Heap growth one task may cause until the host sets a budget.
const DEFAULT_MEMORY_BYTES: i64 = 256 * 1024 * 1024;
/// Stack compiled code may use below the entry point.
const SANDBOX_STACK_BYTES: u64 = 1024 * 1024;
/// Stack kept free below the limit for runtime functions and host calls.
const STACK_RESERVE_BYTES: u64 = 512 * 1024;
/// Parameters plus locals of one sandboxed function; bounds its frame, which
/// is entered before the stack-limit check runs.
const MAX_FUNCTION_SLOTS: usize = 4096;
/// Source one instance may compile. Bounds the depth the parser and the
/// lowering passes can recurse to on one expression.
const MAX_SOURCE_BYTES: usize = 256 * 1024;
/// Heap growth all sandboxed tasks of the process may cause together until the
/// host sets another limit. The seed runtime never returns that memory.
const DEFAULT_PROCESS_MEMORY_BYTES: i64 = 1024 * 1024 * 1024;

/// How one value crosses the sandbox boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Int,
    Bool,
    Text,
    Void,
    /// A tagged `RuntimeValue` (declared `any`).
    Any,
    Unsupported,
}

fn kind_of(ty: TypeId) -> Kind {
    match ty {
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 => {
            Kind::Int
        }
        TypeId::BOOL => Kind::Bool,
        TypeId::STRING => Kind::Text,
        TypeId::VOID | TypeId::NIL => Kind::Void,
        TypeId::ANY => Kind::Any,
        _ => Kind::Unsupported,
    }
}

/// Boundary kind of a declared type in an `extern fn` signature.
fn kind_of_declared(ty: Option<&simple_parser::ast::Type>) -> Kind {
    match ty {
        None => Kind::Void,
        Some(simple_parser::ast::Type::Simple(name)) => match name.as_str() {
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" => Kind::Int,
            "bool" => Kind::Bool,
            "text" | "str" | "String" => Kind::Text,
            "any" => Kind::Any,
            _ => Kind::Unsupported,
        },
        Some(_) => Kind::Unsupported,
    }
}

#[derive(Clone)]
struct Signature {
    params: Vec<Kind>,
    ret: Kind,
}

/// Signatures of the module's `extern fn` declarations, by name.
fn extern_signatures(ast: &simple_parser::ast::Module) -> HashMap<String, Signature> {
    let mut signatures = HashMap::new();
    for item in &ast.items {
        if let simple_parser::ast::Node::Extern(decl) = item {
            signatures.insert(
                decl.name.clone(),
                Signature {
                    params: decl.params.iter().map(|p| kind_of_declared(p.ty.as_ref())).collect(),
                    ret: kind_of_declared(decl.return_type.as_ref()),
                },
            );
        }
    }
    signatures
}

#[derive(Clone)]
struct CompiledFn {
    ptr: usize,
    sig: Signature,
}

#[derive(Clone)]
enum StagedArg {
    Int(i64),
    Text(String),
}

#[derive(Default)]
struct Inner {
    jit: Option<JitCompiler>,
    compiled: bool,
    functions: HashMap<String, CompiledFn>,
    /// Signature of each host function the module declares, by slot.
    host_sigs: Vec<Option<Signature>>,
    module_init: Option<usize>,
    module_init_ran: bool,
    steps: i64,
    task_micros: i64,
    memory_bytes: i64,
    /// Heap growth charged to this instance so far.
    memory_charged: i64,
    staged: Vec<StagedArg>,
    result_int: i64,
    result_text: String,
    error: String,
    depth: usize,
    owner: Option<std::thread::ThreadId>,
    /// Objects the module allocated, while no call of it runs (a running call
    /// holds them as this thread's session heap).
    heap: Option<simple_runtime::value::SandboxHeap>,
}

struct Sandbox {
    /// Budget cell whose address is baked into the compiled code.
    state: Box<std::cell::UnsafeCell<SandboxState>>,
    native_allowed: HashSet<String>,
    host_names: Vec<String>,
    inner: Mutex<Inner>,
}

// SAFETY: `state` is touched only by the thread that owns the running call
// (`Inner::owner`), and the JIT compiler lives behind `inner`.
unsafe impl Send for Sandbox {}
unsafe impl Sync for Sandbox {}

static SANDBOXES: LazyLock<Mutex<HashMap<i64, Arc<Sandbox>>>> = LazyLock::new(|| Mutex::new(HashMap::new()));
static NEXT_HANDLE: LazyLock<Mutex<i64>> = LazyLock::new(|| Mutex::new(1));
/// Heap growth charged to sandboxed tasks of this process, and its limit
/// (0 = unbounded).
static PROCESS_MEMORY_CHARGED: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(0);
static PROCESS_MEMORY_LIMIT: std::sync::atomic::AtomicI64 =
    std::sync::atomic::AtomicI64::new(DEFAULT_PROCESS_MEMORY_BYTES);

/// Interpreter state of the extern call that entered the sandbox; host
/// functions called from compiled code run against it.
struct HostContext {
    env: *mut Env,
    functions: *mut HashMap<String, Arc<FunctionDef>>,
    classes: *mut HashMap<String, Arc<ClassDef>>,
    enums: *const Enums,
    impl_methods: *const ImplMethods,
}

thread_local! {
    static CURRENT: RefCell<Vec<Arc<Sandbox>>> = const { RefCell::new(Vec::new()) };
    static HOST_CONTEXT: Cell<*const HostContext> = const { Cell::new(std::ptr::null()) };
    /// For each `invoke` running on this thread, innermost last: the session
    /// heap its instance heap replaced (the host's, or an outer instance's).
    static OUTER_HEAPS: RefCell<Vec<Option<simple_runtime::value::SandboxHeap>>> = const { RefCell::new(Vec::new()) };
}

extern "C" {
    fn spl_jit_sandbox_enter(function: *const u8, argc: i64, argv: *const i64, trap_out: *mut i64) -> i64;
}

// ---------------------------------------------------------------------------
// Language runtime subset
// ---------------------------------------------------------------------------

/// Runtime symbols a sandboxed module may link without the host naming them:
/// value construction and inspection, text, arrays, dicts, tuples, options,
/// enums, structs and closures. Derived from the imports of the benign corpus
/// in the tests; nothing here touches the file system, environment, process,
/// network, threads or the interpreter bridge. It does include allocation and
/// raw-pointer helpers codegen calls itself (`rt_alloc`, `rt_cstring_to_text`,
/// `rt_string_data`, `rt_array_data_ptr_text`, the `*_free` names): source
/// cannot name them, and whether a language construct can steer codegen into
/// one with guest-chosen arguments has not been audited.
#[rustfmt::skip]
const LANGUAGE_RUNTIME: &[&str] = &[
    "rt_alloc", "rt_any_add", "rt_any_cast_int", "rt_any_div", "rt_any_ge", "rt_any_gt", "rt_any_le", "rt_any_lt",
    "rt_any_mod", "rt_any_mul", "rt_any_sub", "rt_any_to_int", "rt_array_all", "rt_array_all_truthy", "rt_array_any",
    "rt_array_any_truthy", "rt_array_at", "rt_array_clear", "rt_array_concat", "rt_array_copy", "rt_array_count",
    "rt_array_data_ptr_text", "rt_array_each", "rt_array_enumerate", "rt_array_extend_i64", "rt_array_fill",
    "rt_array_filter", "rt_array_find", "rt_array_first", "rt_array_flatten", "rt_array_free", "rt_array_free_deep",
    "rt_array_get", "rt_array_get_text", "rt_array_index_of", "rt_array_join", "rt_array_last",
    "rt_array_last_index_of", "rt_array_len", "rt_array_len_safe", "rt_array_map", "rt_array_max", "rt_array_min",
    "rt_array_new", "rt_array_new_with_cap", "rt_array_new_with_cap_bool", "rt_array_new_with_cap_f64", "rt_array_new_with_cap_i64",
    "rt_array_new_with_cap_text", "rt_array_new_with_cap_u64", "rt_array_pop", "rt_array_push", "rt_array_push_grow",
    "rt_array_range", "rt_array_reduce", "rt_array_remove", "rt_array_repeat", "rt_array_reverse",
    "rt_array_reversed", "rt_array_set", "rt_array_set_len_known_text", "rt_array_set_text", "rt_array_sort",
    "rt_array_sort_desc", "rt_array_sorted", "rt_array_sum", "rt_array_take", "rt_array_unique", "rt_array_zip",
    "rt_byte_array_new", "rt_char_from_code", "rt_closure_func_ptr", "rt_closure_get_capture", "rt_closure_new",
    "rt_closure_set_capture", "rt_contains", "rt_cstring_to_text", "rt_dict_clear", "rt_dict_contains",
    "rt_dict_entries", "rt_dict_free", "rt_dict_get", "rt_dict_get_i64_raw", "rt_dict_insert", "rt_dict_keys",
    "rt_dict_len", "rt_dict_new", "rt_dict_remove", "rt_dict_set", "rt_dict_set_i64_raw", "rt_dict_values",
    "rt_enum_check_discriminant", "rt_enum_check_variant", "rt_enum_discriminant", "rt_enum_id", "rt_enum_new",
    "rt_enum_new_none", "rt_enum_payload", "rt_enum_register_name", "rt_find", "rt_for_iterable", "rt_hash_text",
    "rt_i64_to_hex", "rt_index_get", "rt_index_set", "rt_is_none", "rt_is_present", "rt_is_some", "rt_len", "rt_map",
    "rt_math_abs", "rt_math_acos", "rt_math_asin", "rt_math_atan", "rt_math_atan2", "rt_math_cbrt", "rt_math_ceil",
    "rt_math_clamp", "rt_math_cos", "rt_math_cosh", "rt_math_exp", "rt_math_floor", "rt_math_fma", "rt_math_gcd",
    "rt_math_hypot", "rt_math_inf", "rt_math_is_finite", "rt_math_is_inf", "rt_math_is_nan", "rt_math_log",
    "rt_math_log10", "rt_math_log2", "rt_math_max", "rt_math_min", "rt_math_nan", "rt_math_pow", "rt_math_round",
    "rt_math_sin", "rt_math_sinh", "rt_math_sqrt", "rt_math_tan", "rt_math_tanh", "rt_math_trunc", "rt_native_cmp",
    "rt_native_eq", "rt_native_neq", "rt_opt_bool_to_string", "rt_opt_f64_to_string", "rt_opt_f64_value_to_string",
    "rt_opt_i64_to_string", "rt_option_float_bits", "rt_option_float_pack", "rt_option_float_tag", "rt_option_map",
    "rt_opt_value_to_string", "rt_pool_safepoint", "rt_range_inclusive", "rt_raw_i64_to_string", "rt_slice",
    "rt_slice_text_bytes", "rt_string_builder_finish", "rt_string_builder_free", "rt_string_builder_len",
    "rt_string_builder_new", "rt_string_builder_push", "rt_string_byte_at", "rt_string_bytes", "rt_string_capitalize",
    "rt_string_center", "rt_string_char_at", "rt_string_char_code_at", "rt_string_char_count", "rt_string_chars",
    "rt_string_chomp", "rt_string_concat", "rt_string_contains", "rt_string_data", "rt_string_ends_with",
    "rt_string_eq", "rt_string_find", "rt_string_find_all", "rt_string_free", "rt_string_from_byte_array",
    "rt_string_index_of", "rt_string_is_alnum", "rt_string_is_alpha", "rt_string_is_digit", "rt_string_is_whitespace",
    "rt_string_join", "rt_string_len", "rt_string_lines", "rt_string_new", "rt_string_new_literal",
    "rt_string_pad_left", "rt_string_pad_right", "rt_string_parse_int", "rt_string_partition",
    "rt_string_remove_prefix", "rt_string_remove_suffix", "rt_string_repeat", "rt_string_replace",
    "rt_string_replace_first", "rt_string_rfind", "rt_string_rpartition", "rt_string_sorted", "rt_string_split",
    "rt_string_split_limit", "rt_string_squeeze", "rt_string_starts_with", "rt_string_substr",
    "rt_string_substr_from", "rt_string_swapcase", "rt_string_title", "rt_string_to_byte_array", "rt_string_to_digit",
    "rt_string_to_float", "rt_string_to_int", "rt_string_to_int_lenient", "rt_string_to_lower", "rt_string_to_upper",
    "rt_string_trim", "rt_string_trim_end", "rt_string_trim_end_matches", "rt_string_trim_start",
    "rt_string_trim_start_matches", "rt_string_zfill", "rt_struct_alloc", "rt_struct_receiver_valid",
    "rt_text_cmp_any", "rt_text_count_codepoints", "rt_text_eq_any", "rt_text_find", "rt_text_to_bytes",
    "rt_text_to_lower_ascii", "rt_text_to_upper_ascii", "rt_text_validate_utf8", "rt_to_int_dynamic",
    "rt_try_is_absent", "rt_tuple_free", "rt_tuple_get", "rt_tuple_len", "rt_tuple_new", "rt_tuple_set",
    "rt_typed_bytes_u8_push", "rt_typed_f64_at", "rt_typed_f64_push", "rt_typed_f64_set",
    "rt_typed_f64_store_type_trap", "rt_typed_words_i64_at", "rt_typed_words_i64_push", "rt_typed_words_i64_set",
    "rt_typed_words_u32_at", "rt_typed_words_u32_push", "rt_typed_words_u32_set", "rt_typed_words_u64_at",
    "rt_typed_words_u64_push", "rt_typed_words_u64_set", "rt_unwrap_or_self", "rt_value_as_bool", "rt_value_as_float",
    "rt_value_as_int", "rt_value_as_u64", "rt_value_bool", "rt_value_compare", "rt_value_eq", "rt_value_float",
    "rt_value_format_string", "rt_value_int", "rt_value_is_bool", "rt_value_is_float", "rt_value_is_int",
    "rt_value_is_nil", "rt_value_nil", "rt_value_raw_i64", "rt_value_to_string", "rt_value_truthy", "rt_value_u64",
    "rt_value_unbox_int",
];

fn is_language_runtime(name: &str) -> bool {
    LANGUAGE_RUNTIME.contains(&name)
}

/// Runtime symbols that end the process in the ordinary JIT; a sandboxed
/// module links this replacement instead, which leaves the sandbox.
const FATAL_RUNTIME: &[&str] = &[
    "rt_function_not_found",
    "rt_method_not_found",
    "rt_panic",
    "rt_value_not_callable",
];

extern "C" fn sandbox_fatal_runtime() -> ! {
    sandbox_raise(TRAP_CODE)
}

// ---------------------------------------------------------------------------
// Host function thunks
// ---------------------------------------------------------------------------

/// What a host call produced: the raw return word, or a trap code after every
/// owned value has been dropped (raising skips this frame).
fn host_dispatch(slot: usize, raw: [i64; MAX_ARGS]) -> Result<i64, i64> {
    let sandbox = CURRENT.with(|c| c.borrow().last().cloned()).ok_or(TRAP_HOST)?;
    let name = sandbox.host_names.get(slot).cloned().ok_or(TRAP_HOST)?;
    let sig = {
        let inner = sandbox.inner.lock().unwrap();
        inner.host_sigs.get(slot).cloned().flatten()
    };
    let fail = |message: String| -> i64 {
        sandbox.inner.lock().unwrap().error = message;
        TRAP_HOST
    };
    let Some(sig) = sig else {
        return Err(fail(format!("host function '{name}' has no declared signature")));
    };
    let ctx = HOST_CONTEXT.with(|c| c.get());
    if ctx.is_null() {
        return Err(fail(format!(
            "host function '{name}' called outside rt_jit_sandbox_invoke"
        )));
    }
    let mut args = Vec::with_capacity(sig.params.len());
    for (index, kind) in sig.params.iter().enumerate() {
        match raw_to_value(raw[index], *kind) {
            Some(value) => args.push(value),
            None => {
                return Err(fail(format!(
                    "host function '{name}': argument {index} nests deeper than {MAX_VALUE_DEPTH} levels"
                )))
            }
        }
    }
    // SAFETY: `ctx` points at the HostContext of the rt_jit_sandbox_invoke
    // frame below us on this thread; its references are not used again until
    // the compiled call returns.
    // The host function runs in the interpreter: its allocations are the
    // host's (the session heap the instance heap replaced goes back in; the
    // instance heap waits in `inner` for a nested call of this instance),
    // and the heap guard must not unwind through its frames.
    let outer = OUTER_HEAPS.with(|heaps| heaps.borrow_mut().pop()).flatten();
    let mine = simple_runtime::value::sandbox_heap_swap(outer);
    sandbox.inner.lock().unwrap().heap = mine;
    let host_scope = crate::codegen::jit_sandbox::suspend_compiled();
    let result = unsafe {
        let ctx = &*ctx;
        let function = (*ctx.functions).get(&name).cloned();
        match function {
            Some(function) => crate::interpreter::exec_function_with_value_args(
                &function,
                &args,
                &mut *ctx.env,
                &mut *ctx.functions,
                &mut *ctx.classes,
                &*ctx.enums,
                &*ctx.impl_methods,
            ),
            None => Err(CompileError::runtime(format!(
                "host function '{name}' is not defined in the calling interpreter"
            ))),
        }
    };
    crate::codegen::jit_sandbox::leave_compiled(host_scope);
    let mine = sandbox.inner.lock().unwrap().heap.take();
    let outer = simple_runtime::value::sandbox_heap_swap(mine);
    OUTER_HEAPS.with(|heaps| heaps.borrow_mut().push(outer));
    match result {
        Ok(value) => {
            value_to_raw(&value, sig.ret).map_err(|message| fail(format!("host function '{name}': {message}")))
        }
        Err(error) => Err(fail(format!("host function '{name}' failed: {error}"))),
    }
}

extern "C" fn host_thunk<const SLOT: usize>(a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64) -> i64 {
    match host_dispatch(SLOT, [a0, a1, a2, a3, a4, a5]) {
        Ok(raw) => raw,
        Err(code) => sandbox_raise(code),
    }
}

macro_rules! host_thunk_table {
    ($($slot:literal)*) => {
        [$(host_thunk::<$slot> as *const u8),*]
    };
}

fn host_thunk_address(slot: usize) -> *const u8 {
    let table: [*const u8; MAX_HOST_FUNCTIONS] = host_thunk_table!(
        0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31
        32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63
    );
    table[slot]
}

// ---------------------------------------------------------------------------
// Marshalling
// ---------------------------------------------------------------------------

/// Deepest value that crosses out of a sandbox; anything deeper is refused
/// instead of recursing past the host stack while it is copied.
const MAX_VALUE_DEPTH: usize = 1024;

/// Copy a raw word of compiled code into a host value; `None` when it nests
/// deeper than `MAX_VALUE_DEPTH`.
fn raw_to_value(raw: i64, kind: Kind) -> Option<Value> {
    match kind {
        Kind::Int => Some(Value::Int(raw)),
        Kind::Bool => Some(Value::Bool(raw & 0xff != 0)),
        Kind::Text | Kind::Any => runtime_to_value_bounded(RuntimeValue::from_raw(raw as u64), MAX_VALUE_DEPTH),
        Kind::Void | Kind::Unsupported => Some(Value::Nil),
    }
}

fn value_to_raw(value: &Value, kind: Kind) -> Result<i64, String> {
    match (kind, value) {
        (Kind::Void, _) => Ok(0),
        (Kind::Int, Value::Int(v)) => Ok(*v),
        (Kind::Int, Value::Bool(v)) => Ok(*v as i64),
        (Kind::Bool, Value::Bool(v)) => Ok(*v as i64),
        (Kind::Bool, Value::Int(v)) => Ok((*v != 0) as i64),
        (Kind::Text, Value::Str(_)) => Ok(value_to_runtime(value).to_raw() as i64),
        (Kind::Any, Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Nil) => {
            Ok(value_to_runtime(value).to_raw() as i64)
        }
        (kind, _) => Err(format!("value does not match the declared {kind:?} type")),
    }
}

fn staged_to_raw(arg: &StagedArg, kind: Kind) -> Result<i64, String> {
    match arg {
        StagedArg::Int(v) => value_to_raw(&Value::Int(*v), kind),
        StagedArg::Text(v) => value_to_raw(&Value::text(v.clone()), kind),
    }
}

// ---------------------------------------------------------------------------
// Compile-time policy
// ---------------------------------------------------------------------------

struct ImportSpec {
    native: HashSet<String>,
    host: Vec<String>,
}

/// Parse the allow-list: names separated by commas or whitespace. `name` is a
/// native runtime symbol; `host:name` is a host function.
fn parse_imports(spec: &str) -> Result<ImportSpec, String> {
    let mut native = HashSet::new();
    let mut host = Vec::new();
    for entry in spec
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|e| !e.is_empty())
    {
        let (is_host, name) = match entry.strip_prefix("host:") {
            Some(name) => (true, name),
            None => (false, entry),
        };
        let valid = !name.is_empty()
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            && !name.starts_with(|c: char| c.is_ascii_digit());
        if !valid {
            return Err(format!("invalid import allow-list entry '{entry}'"));
        }
        if is_host {
            if !host.iter().any(|h| h == name) {
                host.push(name.to_string());
            }
        } else {
            native.insert(name.to_string());
        }
    }
    if host.len() > MAX_HOST_FUNCTIONS {
        return Err(format!(
            "more than {MAX_HOST_FUNCTIONS} host functions in the import allow-list"
        ));
    }
    if let Some(both) = host.iter().find(|h| native.contains(*h)) {
        return Err(format!("'{both}' is listed both as a native and as a host import"));
    }
    Ok(ImportSpec { native, host })
}

fn banned_instruction(inst: &MirInst) -> Option<&'static str> {
    Some(match inst {
        MirInst::InlineAsm { .. } => "inline assembly",
        MirInst::InterpCall { .. } | MirInst::InterpEval { .. } => "interpreter bridge call",
        MirInst::ActorSpawn { .. }
        | MirInst::ActorSend { .. }
        | MirInst::ActorRecv { .. }
        | MirInst::ActorJoin { .. }
        | MirInst::ActorReply { .. } => "actor operation",
        MirInst::FutureCreate { .. } | MirInst::Await { .. } | MirInst::Wait { .. } => "async operation",
        MirInst::GeneratorCreate { .. } | MirInst::Yield { .. } | MirInst::GeneratorNext { .. } => "generator",
        MirInst::ParMap { .. } | MirInst::ParReduce { .. } | MirInst::ParFilter { .. } | MirInst::ParForEach { .. } => {
            "parallel operation"
        }
        MirInst::GpuAtomic { .. }
        | MirInst::GpuAtomicCmpXchg { .. }
        | MirInst::GpuBarrier
        | MirInst::GpuMemFence { .. }
        | MirInst::GpuSharedAlloc { .. }
        | MirInst::NeighborLoad { .. } => "GPU operation",
        _ => return None,
    })
}

/// Drop the per-back-edge `rt_pool_safepoint` call the MIR lowering emits.
/// It lets pool worker threads yield; a sandboxed loop already pays a fuel
/// tick on every back-edge and is bounded by its budget.
fn strip_pool_safepoints(mir: &mut MirModule) {
    for func in &mut mir.functions {
        for block in &mut func.blocks {
            for inst in &mut block.instructions {
                if let MirInst::Call {
                    dest: Some(dest),
                    target,
                    ..
                } = inst
                {
                    if target.name() == "rt_pool_safepoint" {
                        *inst = MirInst::ConstInt { dest: *dest, value: 0 };
                    }
                }
            }
            block.instructions.retain(
                |inst| !matches!(inst, MirInst::Call { dest: None, target, .. } if target.name() == "rt_pool_safepoint"),
            );
        }
    }
}

/// First reason `mir` may not run in a sandbox with these imports, checked
/// before any code is generated.
fn mir_violation(mir: &MirModule, sandbox: &Sandbox) -> Option<String> {
    let mut externs: Vec<&String> = mir.extern_fn_names.iter().collect();
    externs.sort();
    for name in externs {
        if !sandbox.extern_allowed(name) {
            return Some(format!("extern '{name}' is not in the import allow-list"));
        }
    }
    for func in &mir.functions {
        if func.generator_states.is_some() || func.async_states.is_some() {
            return Some(format!(
                "function '{}' is a generator or async state machine",
                func.name
            ));
        }
        if func.attributes.iter().any(|a| a == "naked") {
            return Some(format!("function '{}' is naked", func.name));
        }
        if func.params.len() + func.locals.len() > MAX_FUNCTION_SLOTS {
            return Some(format!(
                "function '{}' has more than {MAX_FUNCTION_SLOTS} parameters and locals",
                func.name
            ));
        }
        for block in &func.blocks {
            for inst in &block.instructions {
                if let Some(what) = banned_instruction(inst) {
                    return Some(format!("{what} in function '{}'", func.name));
                }
            }
        }
    }
    None
}

impl Sandbox {
    /// May the module DECLARE `name` as an `extern fn`? Only what the host
    /// named: the language runtime subset is for codegen, never for source,
    /// which could otherwise call `rt_alloc` or `rt_cstring_to_text` with
    /// its own arguments.
    fn extern_allowed(&self, name: &str) -> bool {
        self.native_allowed.contains(name) || self.host_names.iter().any(|h| h == name)
    }

    /// May a module of this instance import `name` at all?
    fn import_allowed(&self, name: &str) -> bool {
        self.native_allowed.contains(name)
            || self.host_names.iter().any(|h| h == name)
            || is_language_runtime(name)
            || FATAL_RUNTIME.contains(&name)
    }
}

/// `(denied, data, all)`: referenced function imports this instance does not
/// allow, every data import, and every function import with `(root)` appended
/// to the ones the MIR does not name (declared by codegen itself).
fn import_report(jit: &JitCompiler, mir: &MirModule, sandbox: &Sandbox) -> (Vec<String>, Vec<String>, Vec<String>) {
    let (imported_functions, imported_data) = jit.imported_names();
    let mut referenced = crate::codegen::common_backend::referenced_call_names(&mir.functions);
    for func in &mir.functions {
        for block in &func.blocks {
            for inst in &block.instructions {
                if let MirInst::Call { target, .. } = inst {
                    referenced.insert(target.name().to_string());
                }
            }
        }
    }
    let mut denied: Vec<String> = imported_functions
        .iter()
        .filter(|name| referenced.contains(*name) && !sandbox.import_allowed(name))
        .cloned()
        .collect();
    denied.sort();
    let mut all: Vec<String> = imported_functions
        .into_iter()
        .map(|name| {
            if referenced.contains(&name) {
                name
            } else {
                format!("{name}(root)")
            }
        })
        .collect();
    all.sort();
    (denied, imported_data, all)
}

/// What a successful compile produced, before it is stored in the instance.
struct CompiledModule {
    functions: HashMap<String, CompiledFn>,
    host_sigs: Vec<Option<Signature>>,
    module_init: Option<usize>,
    imports: Vec<String>,
}

/// Run `f` below a sandbox entry with the fault guard armed, so a host stack
/// overflow or a fault inside it comes back as a trap code instead of ending
/// the process. On a trap everything `f` owned is leaked.
fn run_guarded<F: FnOnce() -> R, R>(f: F) -> Result<R, i64> {
    struct Slot<F, R> {
        f: Option<F>,
        r: Option<R>,
    }
    extern "C" fn shim<F: FnOnce() -> R, R>(ctx: i64) -> i64 {
        // SAFETY: `ctx` is the `Slot` on the frame of `run_guarded` below us.
        let slot = unsafe { &mut *(ctx as *mut Slot<F, R>) };
        if let Some(f) = slot.f.take() {
            slot.r = Some(f());
        }
        0
    }
    let mut slot = Slot { f: Some(f), r: None };
    let ctx = [&mut slot as *mut Slot<F, R> as i64];
    let previous = crate::codegen::jit_sandbox::arm_fault_guard(true, thread_stack_low().unwrap_or(0));
    // Armed, so a panic in the compiler leaves through the panic hook.
    let polling = simple_runtime::sandbox_exit::set_thread_armed(true);
    let hold = simple_runtime::sandbox_exit::hold_depth();
    let mut trap = 0i64;
    // SAFETY: `shim` takes one word and returns one word.
    unsafe { spl_jit_sandbox_enter(shim::<F, R> as *const u8, 1, ctx.as_ptr(), &mut trap) };
    simple_runtime::sandbox_exit::set_thread_armed(polling);
    crate::codegen::jit_sandbox::restore_fault_guard(previous);
    if trap != 0 {
        simple_runtime::sandbox_exit::restore_hold(hold);
        std::mem::forget(slot);
        return Err(trap);
    }
    slot.r.take().ok_or(TRAP_CODE)
}

/// Parse, check, lower and generate code for `source` into `jit`. The bool of
/// an error says whether `jit` may hold part of the module and must be
/// dropped.
fn compile_pipeline(
    sandbox: &Sandbox,
    source: &str,
    allow_all_native: bool,
    jit: &mut JitCompiler,
) -> Result<CompiledModule, (String, bool)> {
    let keep = |message: String| (message, false);
    let mut parser = Parser::new(source);
    let ast = parser.parse().map_err(|e| keep(format!("parse: {e:?}")))?;
    simple_type::check(&ast.items).map_err(|e| keep(format!("type: {e:?}")))?;
    let declared_externs = extern_signatures(&ast);
    let hir_module = hir::lower(&ast).map_err(|e| keep(format!("hir: {e:?}")))?;
    if !allow_all_native {
        // No value may enter a slot of another representation: compiled code
        // reads a slot by its declared type (hir/analysis/sandbox_type_guard.rs).
        if let Some(violation) = crate::hir::analysis::sandbox_type_guard::check_sandbox_types(&hir_module).first() {
            return Err(keep(format!("sandbox: type: {violation}")));
        }
    }
    let mut mir = lower_to_mir(&hir_module).map_err(|e| keep(format!("mir: {e:?}")))?;
    strip_pool_safepoints(&mut mir);
    if !allow_all_native {
        if let Some(violation) = mir_violation(&mir, sandbox) {
            return Err(keep(format!("sandbox: {violation}")));
        }
    }

    let mut host_sigs = vec![None; sandbox.host_names.len()];
    for (slot, name) in sandbox.host_names.iter().enumerate() {
        if mir.functions.iter().any(|f| &f.name == name && !f.blocks.is_empty()) {
            return Err(keep(format!(
                "sandbox: '{name}' is a host import and cannot be defined by the module"
            )));
        }
        let Some(sig) = declared_externs.get(name).cloned() else {
            continue;
        };
        if sig.params.len() > MAX_ARGS {
            return Err(keep(format!(
                "sandbox: host function '{name}' takes more than {MAX_ARGS} arguments"
            )));
        }
        if sig.params.iter().any(|k| matches!(k, Kind::Unsupported | Kind::Void)) || sig.ret == Kind::Unsupported {
            return Err(keep(format!(
                "sandbox: host function '{name}' may only use i64, bool, text and any in its signature"
            )));
        }
        host_sigs[slot] = Some(sig);
    }

    jit.compile_module(&mir).map_err(|e| (format!("codegen: {e}"), true))?;

    // Fail closed on the module's final import set. A referenced import that
    // is not allowed is a compile error; an unreferenced one is bound to the
    // denied stub by `JitCompiler::new_sandboxed` either way.
    let (denied, imported_data, imports) = import_report(jit, &mir, sandbox);
    if !allow_all_native {
        if let Some(name) = imported_data.first() {
            return Err((format!("sandbox: data import '{name}' is not allowed"), true));
        }
        if let Some(name) = denied.first() {
            return Err((
                format!("sandbox: import '{name}' is not in the import allow-list"),
                true,
            ));
        }
    }

    let mut functions = HashMap::new();
    for func in mir.functions.iter().filter(|f| !f.blocks.is_empty()) {
        if let Some(ptr) = jit.get_function_ptr(&func.name) {
            functions.insert(
                func.name.clone(),
                CompiledFn {
                    ptr: ptr as usize,
                    sig: Signature {
                        params: func.params.iter().map(|p| kind_of(p.ty)).collect(),
                        ret: kind_of(func.return_type),
                    },
                },
            );
        }
    }
    Ok(CompiledModule {
        functions,
        host_sigs,
        module_init: jit.get_function_ptr("__module_init").map(|p| p as usize),
        imports,
    })
}

/// Compile `source` into the instance. Returns its function imports (see
/// `import_report`).
fn compile_in_sandbox(sandbox: &Sandbox, source: &str, allow_all_native: bool) -> Result<Vec<String>, String> {
    if source.len() > MAX_SOURCE_BYTES {
        return Err(format!(
            "sandbox: source is {} bytes, more than the {MAX_SOURCE_BYTES} byte limit",
            source.len()
        ));
    }
    // The instance lock is not held while compiling: a trap below would
    // never release it.
    let mut jit = {
        let mut inner = sandbox.inner.lock().unwrap();
        if inner.compiled {
            return Err("sandbox: a module is already compiled in this instance".to_string());
        }
        if inner.depth != 0 {
            return Err("sandbox: cannot compile while a call is running".to_string());
        }
        inner.jit.take().ok_or("sandbox: instance has no JIT")?
    };
    let outcome = run_guarded(|| compile_pipeline(sandbox, source, allow_all_native, &mut jit));
    let panic = crate::codegen::jit_sandbox::take_panic_message();
    let mut inner = sandbox.inner.lock().unwrap();
    match outcome {
        Ok(Ok(module)) => {
            inner.jit = Some(jit);
            inner.functions = module.functions;
            inner.host_sigs = module.host_sigs;
            inner.module_init = module.module_init;
            inner.module_init_ran = false;
            inner.compiled = true;
            Ok(module.imports)
        }
        Ok(Err((message, drop_jit))) => {
            if !drop_jit {
                inner.jit = Some(jit);
            }
            Err(message)
        }
        Err(trap) => {
            // The compiler was cut off mid-way; nothing of it is reused.
            std::mem::forget(jit);
            Err(if let Some(message) = panic {
                format!("sandbox: the compiler panicked on this source: {message}")
            } else if trap == TRAP_STACK {
                "sandbox: source nests too deeply for the compiler (host stack exhausted)".to_string()
            } else {
                "sandbox: the compiler faulted on this source".to_string()
            })
        }
    }
}

fn create_sandbox(imports: &str, allow_all_native: bool) -> Result<i64, String> {
    let spec = parse_imports(imports)?;
    // The runtime fatal hook and the fault guard; a platform without the
    // fault guard still gets the explicit checks.
    crate::codegen::jit_sandbox::install_process_hooks();
    let provider = default_runtime_provider();
    for name in &spec.native {
        if !crate::codegen::jit::jit_import_resolves_without_dlsym(provider.as_ref(), name) {
            return Err(format!(
                "allow-listed native import '{name}' is not a seed runtime symbol"
            ));
        }
    }
    let state = Box::new(std::cell::UnsafeCell::new(SandboxState::new()));
    let state_addr = state.get() as usize as i64;
    let mut host_symbols: Vec<(String, *const u8)> = spec
        .host
        .iter()
        .enumerate()
        .map(|(slot, name)| (name.clone(), host_thunk_address(slot)))
        .collect();
    let native = spec.native.clone();
    let mut overridden: HashSet<String> = spec.host.iter().cloned().collect();
    for name in FATAL_RUNTIME {
        // The host may allow-list the real symbol; otherwise the module gets
        // the replacement that leaves the sandbox.
        if !native.contains(*name) && overridden.insert((*name).to_string()) {
            host_symbols.push(((*name).to_string(), sandbox_fatal_runtime as *const u8));
        }
    }
    let allowed = move |name: &str| {
        !overridden.contains(name) && (allow_all_native || native.contains(name) || is_language_runtime(name))
    };
    let jit = JitCompiler::new_sandboxed(
        provider,
        &allowed,
        &host_symbols,
        sandbox_denied_import as *const u8,
        state_addr,
    )
    .map_err(|e| format!("JIT init: {e}"))?;

    let sandbox = Arc::new(Sandbox {
        state,
        native_allowed: spec.native,
        host_names: spec.host,
        inner: Mutex::new(Inner {
            jit: Some(jit),
            steps: DEFAULT_STEPS,
            memory_bytes: DEFAULT_MEMORY_BYTES,
            ..Inner::default()
        }),
    });
    let handle = {
        let mut next = NEXT_HANDLE.lock().unwrap();
        let handle = *next;
        *next += 1;
        handle
    };
    SANDBOXES.lock().unwrap().insert(handle, sandbox);
    Ok(handle)
}

// ---------------------------------------------------------------------------
// Running
// ---------------------------------------------------------------------------

/// Lowest address of the calling thread's stack, when the platform tells us.
fn thread_stack_low() -> Option<u64> {
    #[cfg(target_os = "linux")]
    // SAFETY: plain pthread attribute query on the calling thread.
    unsafe {
        let mut attr: libc::pthread_attr_t = std::mem::zeroed();
        if libc::pthread_getattr_np(libc::pthread_self(), &mut attr) != 0 {
            return None;
        }
        let mut addr: *mut libc::c_void = std::ptr::null_mut();
        let mut size: libc::size_t = 0;
        let rc = libc::pthread_attr_getstack(&attr, &mut addr, &mut size);
        libc::pthread_attr_destroy(&mut attr);
        if rc != 0 {
            return None;
        }
        Some(addr as u64)
    }
    #[cfg(target_os = "macos")]
    // SAFETY: plain pthread queries on the calling thread.
    unsafe {
        let thread = libc::pthread_self();
        let top = libc::pthread_get_stackaddr_np(thread) as u64;
        let size = libc::pthread_get_stacksize_np(thread) as u64;
        (top > size).then(|| top - size)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        None
    }
}

/// The stack limit for a call entered at about `here`. `None` when the thread
/// has too little stack left, or when the platform cannot say where its stack
/// ends: without that floor the limit would be a guess, so the call is
/// refused.
fn stack_limit_for(here: u64) -> Option<u64> {
    let low = thread_stack_low()?;
    let floor = low + STACK_RESERVE_BYTES;
    if here <= floor + 64 * 1024 {
        return None;
    }
    Some(here.saturating_sub(SANDBOX_STACK_BYTES).max(floor))
}
fn status_message(status: i64) -> &'static str {
    match status {
        0 => "",
        TRAP_STEPS => "script execution step limit reached",
        TRAP_DEADLINE => "script execution deadline reached",
        TRAP_MEMORY => "script execution memory limit reached",
        TRAP_DIV_ZERO => "integer division by zero",
        TRAP_STACK => "stack overflow",
        TRAP_CODE => "runtime trap in compiled code",
        TRAP_DENIED_IMPORT => "call to an import outside the allow-list",
        TRAP_HOST => "host function failed",
        _ => "sandbox call error",
    }
}

fn enter(sandbox: &Sandbox, function: usize, argv: &[i64]) -> (i64, i64) {
    let mut trap = 0i64;
    // SAFETY: the calling thread owns the running task (see `invoke`), and
    // the state cell outlives the call.
    let scope =
        unsafe { crate::codegen::jit_sandbox::enter_compiled(sandbox.state.get(), thread_stack_low().unwrap_or(0)) };
    // SAFETY: `function` is a finalized function of a live sandbox instance
    // with `argv.len()` word-sized parameters (checked by the caller).
    let hold = simple_runtime::sandbox_exit::hold_depth();
    let result = unsafe { spl_jit_sandbox_enter(function as *const u8, argv.len() as i64, argv.as_ptr(), &mut trap) };
    if trap != 0 {
        // The exit skipped every `HoldRaise` drop below this frame.
        simple_runtime::sandbox_exit::restore_hold(hold);
    }
    crate::codegen::jit_sandbox::leave_compiled(scope);
    (result, trap)
}

fn call_error(inner: &mut Inner, message: String) -> i64 {
    inner.error = message;
    STATUS_CALL_ERROR
}

/// Run `name` with the staged arguments. Returns the status code.
fn invoke(sandbox: &Arc<Sandbox>, name: &str, host: *const HostContext) -> i64 {
    let here = &sandbox as *const _ as u64;
    let (function, argv, init, top_level, steps, task_micros, memory_bytes, memory_exhausted) = {
        let mut inner = sandbox.inner.lock().unwrap();
        let staged = std::mem::take(&mut inner.staged);
        inner.result_int = 0;
        inner.result_text.clear();
        inner.error.clear();
        if !inner.compiled {
            return call_error(&mut inner, "no module is compiled in this instance".to_string());
        }
        let thread = std::thread::current().id();
        if inner.depth > 0 && inner.owner != Some(thread) {
            return call_error(&mut inner, "instance is running on another thread".to_string());
        }
        let Some(function) = inner.functions.get(name).cloned() else {
            return call_error(&mut inner, format!("function '{name}' is not defined"));
        };
        if function.sig.params.len() != staged.len() || staged.len() > MAX_ARGS {
            return call_error(
                &mut inner,
                format!(
                    "function '{name}' takes {} argument(s), {} staged",
                    function.sig.params.len(),
                    staged.len()
                ),
            );
        }
        if function.sig.ret == Kind::Unsupported {
            return call_error(
                &mut inner,
                format!("function '{name}' returns a type that cannot cross the boundary"),
            );
        }
        // Everything the call allocates, from its text arguments on, belongs
        // to the instance and is freed by rt_jit_sandbox_cleanup.
        let heap = inner.heap.take().or_else(simple_runtime::value::sandbox_heap_new);
        let outer = simple_runtime::value::sandbox_heap_swap(heap);
        let mut argv = Vec::with_capacity(staged.len());
        for (arg, kind) in staged.iter().zip(&function.sig.params) {
            match staged_to_raw(arg, *kind) {
                Ok(raw) => argv.push(raw),
                Err(message) => {
                    inner.heap = simple_runtime::value::sandbox_heap_swap(outer);
                    return call_error(&mut inner, format!("function '{name}': {message}"));
                }
            }
        }
        OUTER_HEAPS.with(|heaps| heaps.borrow_mut().push(outer));
        let init = if inner.module_init_ran { None } else { inner.module_init };
        inner.module_init_ran = true;
        let top_level = inner.depth == 0;
        inner.depth += 1;
        inner.owner = Some(thread);
        // What is left of the instance budget and of the process budget; 0
        // means neither bounds this task.
        let instance_left = if inner.memory_bytes > 0 {
            inner.memory_bytes - inner.memory_charged
        } else {
            i64::MAX
        };
        let process_limit = PROCESS_MEMORY_LIMIT.load(std::sync::atomic::Ordering::Relaxed);
        let process_left = if process_limit > 0 {
            process_limit - PROCESS_MEMORY_CHARGED.load(std::sync::atomic::Ordering::Relaxed)
        } else {
            i64::MAX
        };
        let left = instance_left.min(process_left);
        let memory_exhausted = left <= 0;
        let task_memory = if left == i64::MAX { 0 } else { left.max(1) };
        (
            function,
            argv,
            init,
            top_level,
            inner.steps,
            inner.task_micros,
            task_memory,
            memory_exhausted,
        )
    };

    let mut status = 0i64;
    let mut panic = None;
    let mut init_failed = false;
    let mut task_started = false;
    let mut result = 0i64;
    if top_level {
        match stack_limit_for(here) {
            Some(limit) => {
                let deadline = (task_micros > 0)
                    .then(|| std::time::Instant::now() + std::time::Duration::from_micros(task_micros as u64));
                // SAFETY: this thread owns the running call; nothing else
                // touches the state cell until `depth` returns to 0.
                unsafe { (*sandbox.state.get()).begin_task(steps, deadline, memory_bytes as usize, limit) };
                task_started = true;
            }
            None => {
                status = TRAP_STACK;
                // The initializer did not run; the instance must not be
                // used as if it had.
                init_failed = init.is_some();
            }
        }
        if status == 0 && memory_exhausted {
            status = TRAP_MEMORY;
            init_failed = init.is_some();
        }
    }
    if status == 0 {
        CURRENT.with(|c| c.borrow_mut().push(sandbox.clone()));
        let previous_host = HOST_CONTEXT.with(|c| c.replace(host));
        if let Some(init) = init {
            status = enter(sandbox, init, &[]).1;
            init_failed = status != 0;
        }
        if status == 0 {
            (result, status) = enter(sandbox, function.ptr, &argv);
        }
        panic = crate::codegen::jit_sandbox::take_panic_message();
        HOST_CONTEXT.with(|c| c.set(previous_host));
        CURRENT.with(|c| {
            c.borrow_mut().pop();
        });
    }

    let mut too_deep = false;
    let returned = if status == 0 {
        match function.sig.ret {
            Kind::Text | Kind::Any => {
                let value = raw_to_value(result, function.sig.ret);
                if value.is_none() {
                    too_deep = true;
                    status = TRAP_STACK;
                }
                value
            }
            Kind::Bool => Some(Value::Int((result & 0xff != 0) as i64)),
            Kind::Int => Some(Value::Int(result)),
            Kind::Void | Kind::Unsupported => None,
        }
    } else {
        None
    };
    let outer = OUTER_HEAPS.with(|heaps| heaps.borrow_mut().pop()).flatten();
    let heap = simple_runtime::value::sandbox_heap_swap(outer);
    let mut inner = sandbox.inner.lock().unwrap();
    inner.depth -= 1;
    inner.heap = heap;
    if inner.depth == 0 {
        inner.owner = None;
    }
    if top_level && task_started {
        // The seed runtime never frees what a task allocated, so its heap
        // growth is charged for the lifetime of the instance and the process.
        // SAFETY: the task is over; this thread still owns the state cell.
        let base = unsafe { (*sandbox.state.get()).memory_base };
        let grown = crate::mem_trace::live().saturating_sub(base) as i64;
        inner.memory_charged = inner.memory_charged.saturating_add(grown);
        PROCESS_MEMORY_CHARGED.fetch_add(grown, std::sync::atomic::Ordering::Relaxed);
    }
    if init_failed {
        // Module-level state is half initialised: nothing may run on it.
        inner.compiled = false;
        inner.functions.clear();
        inner.error = format!("module initializer failed: {}", status_message(status));
    }
    if let Some(message) = panic {
        // The panic may have cut a runtime call off mid-update: nothing may
        // run on this module again.
        inner.compiled = false;
        inner.functions.clear();
        inner.error = format!("runtime panic in compiled code: {message}");
    }
    match returned {
        Some(Value::Int(v)) => inner.result_int = v,
        Some(Value::Bool(v)) => inner.result_int = v as i64,
        Some(Value::Str(text)) => inner.result_text = text.as_str().to_string(),
        _ => {}
    }
    if too_deep {
        inner.error = format!("result nests deeper than {MAX_VALUE_DEPTH} levels");
    }
    if status != 0 && inner.error.is_empty() {
        inner.error = status_message(status).to_string();
    }
    status
}

// ---------------------------------------------------------------------------
// Externs
// ---------------------------------------------------------------------------

fn int_arg(args: &[Value], index: usize, symbol: &str) -> Result<i64, CompileError> {
    match args.get(index) {
        Some(Value::Int(value)) => Ok(*value),
        Some(Value::Bool(value)) => Ok(*value as i64),
        _ => Err(CompileError::runtime(format!(
            "{symbol}: argument {index} must be an integer"
        ))),
    }
}

fn text_arg<'a>(args: &'a [Value], index: usize, symbol: &str) -> Result<&'a str, CompileError> {
    match args.get(index) {
        Some(Value::Str(value)) => Ok(value.as_str()),
        _ => Err(CompileError::runtime(format!(
            "{symbol}: argument {index} must be text"
        ))),
    }
}

fn sandbox_arg(args: &[Value], symbol: &str) -> Result<Arc<Sandbox>, CompileError> {
    let handle = int_arg(args, 0, symbol)?;
    SANDBOXES
        .lock()
        .unwrap()
        .get(&handle)
        .cloned()
        .ok_or_else(|| CompileError::runtime(format!("{symbol}: invalid sandbox handle {handle}")))
}

/// rt_jit_sandbox_create(imports: text) -> i64
/// `imports` is the allow-list: `name` for a native runtime symbol,
/// `host:name` for a host function, separated by commas or whitespace.
/// Returns a handle (> 0), or -1 when the list is malformed or names a
/// native symbol the seed runtime does not have.
pub fn rt_jit_sandbox_create(args: &[Value]) -> Result<Value, CompileError> {
    let imports = text_arg(args, 0, "rt_jit_sandbox_create")?;
    match create_sandbox(imports, false) {
        Ok(handle) => Ok(Value::Int(handle)),
        Err(message) => {
            eprintln!("rt_jit_sandbox_create: {message}");
            Ok(Value::Int(-1))
        }
    }
}

/// rt_jit_sandbox_set_budget(handle, steps, task_micros, memory_bytes) -> i64
/// Budget of every following top-level call: `steps` fuel ticks (one per
/// function entry and per loop iteration; 0 stops the first tick),
/// `task_micros` wall time (0 = unbounded) and `memory_bytes` of process
/// heap growth (0 = unbounded; 256 MiB until set). The memory budget is
/// for the LIFETIME of the instance: the seed runtime never frees what a
/// task allocated, so growth is charged per instance and per process (see
/// rt_jit_sandbox_set_process_memory) and an exhausted instance returns
/// status 3 at once. Growth is sampled every 16384 ticks, and an allocation
/// of 64 KiB or more that would pass the limit stops the task before it is
/// made. The deadline is also read after every runtime call. Returns 0.
pub fn rt_jit_sandbox_set_budget(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_set_budget")?;
    let steps = int_arg(args, 1, "rt_jit_sandbox_set_budget")?;
    let task_micros = int_arg(args, 2, "rt_jit_sandbox_set_budget")?;
    let memory_bytes = int_arg(args, 3, "rt_jit_sandbox_set_budget")?;
    let mut inner = sandbox.inner.lock().unwrap();
    inner.steps = steps.max(0);
    inner.task_micros = task_micros.max(0);
    inner.memory_bytes = memory_bytes.max(0);
    Ok(Value::Int(0))
}

/// Trust levels `rt_jit_sandbox_compile` accepts (the consumer's `ScriptTrust`).
pub const TRUST_TRUSTED_BUNDLE: &str = "trusted_bundle";
pub const TRUST_HOSTILE_PAGE: &str = "hostile_page";

/// rt_jit_sandbox_compile(handle, source: text, trust: text) -> text
/// Type-checks and compiles `source`. Returns "" or the error. One module
/// per instance. `trust` is "trusted_bundle" or "hostile_page"; hostile
/// source is REFUSED until the frontend rejects ill-typed programs (TODO 588,
/// 589): a forged pointer is still dereferenced by compiled code. Any other
/// trust value is refused too.
pub fn rt_jit_sandbox_compile(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_compile")?;
    let source = text_arg(args, 1, "rt_jit_sandbox_compile")?;
    let trust = text_arg(args, 2, "rt_jit_sandbox_compile")?;
    let refusal = match trust {
        TRUST_TRUSTED_BUNDLE => None,
        TRUST_HOSTILE_PAGE => Some(
            "sandbox: hostile page source is refused: compiled code is not memory-safe for ill-typed source yet (TODO 588, 589)"
                .to_string(),
        ),
        other => Some(format!("sandbox: unknown trust level '{other}'")),
    };
    if let Some(message) = refusal {
        return Ok(Value::text(message));
    }
    match compile_in_sandbox(&sandbox, source, false) {
        Ok(_) => Ok(Value::text(String::new())),
        Err(message) => Ok(Value::text(message)),
    }
}

/// rt_jit_sandbox_set_process_memory(bytes: i64) -> i64
/// Heap growth all sandboxed tasks of this process may cause together
/// (default 1 GiB, 0 = unbounded). The seed runtime never returns what a task
/// allocated, so the charge only grows; once it is spent every invoke returns
/// status 3. Returns the bytes charged so far.
pub fn rt_jit_sandbox_set_process_memory(args: &[Value]) -> Result<Value, CompileError> {
    let bytes = int_arg(args, 0, "rt_jit_sandbox_set_process_memory")?;
    PROCESS_MEMORY_LIMIT.store(bytes.max(0), std::sync::atomic::Ordering::Relaxed);
    Ok(Value::Int(
        PROCESS_MEMORY_CHARGED.load(std::sync::atomic::Ordering::Relaxed),
    ))
}

/// rt_jit_sandbox_has_function(handle, name: text) -> bool
pub fn rt_jit_sandbox_has_function(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_has_function")?;
    let name = text_arg(args, 1, "rt_jit_sandbox_has_function")?;
    let found = sandbox.inner.lock().unwrap().functions.contains_key(name);
    Ok(Value::Bool(found))
}

/// rt_jit_sandbox_arg_i64(handle, value: i64) -> i64
/// Stages the next argument (i64 or bool) of the following invoke.
pub fn rt_jit_sandbox_arg_i64(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_arg_i64")?;
    let value = int_arg(args, 1, "rt_jit_sandbox_arg_i64")?;
    let mut inner = sandbox.inner.lock().unwrap();
    inner.staged.push(StagedArg::Int(value));
    Ok(Value::Int(inner.staged.len() as i64))
}

/// rt_jit_sandbox_arg_text(handle, value: text) -> i64
/// Stages the next argument (text) of the following invoke.
pub fn rt_jit_sandbox_arg_text(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_arg_text")?;
    let value = text_arg(args, 1, "rt_jit_sandbox_arg_text")?;
    let mut inner = sandbox.inner.lock().unwrap();
    inner.staged.push(StagedArg::Text(value.to_string()));
    Ok(Value::Int(inner.staged.len() as i64))
}

/// rt_jit_sandbox_invoke(handle, name: text) -> i64
/// Calls a compiled function with the staged arguments. Returns 0, or:
/// 1 step limit, 2 deadline, 3 memory limit, 4 integer division by zero,
/// 5 stack overflow, 6 runtime trap, 7 denied import, 8 host function
/// failed, 9 call error. Host functions run in the calling interpreter.
pub fn rt_jit_sandbox_invoke(
    args: &[Value],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_invoke")?;
    let name = text_arg(args, 1, "rt_jit_sandbox_invoke")?;
    let host = HostContext {
        env,
        functions,
        classes,
        enums,
        impl_methods,
    };
    Ok(Value::Int(invoke(&sandbox, name, &host)))
}

/// rt_jit_sandbox_result_i64(handle) -> i64
/// The i64 or bool result of the last successful invoke (0 otherwise).
pub fn rt_jit_sandbox_result_i64(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_result_i64")?;
    let value = sandbox.inner.lock().unwrap().result_int;
    Ok(Value::Int(value))
}

/// rt_jit_sandbox_result_text(handle) -> text
/// The text result of the last successful invoke ("" otherwise).
pub fn rt_jit_sandbox_result_text(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_result_text")?;
    let value = sandbox.inner.lock().unwrap().result_text.clone();
    Ok(Value::text(value))
}

/// rt_jit_sandbox_error(handle) -> text
/// Why the last invoke did not return 0 ("" when it did).
pub fn rt_jit_sandbox_error(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_error")?;
    let value = sandbox.inner.lock().unwrap().error.clone();
    Ok(Value::text(value))
}

/// rt_jit_sandbox_steps_used(handle) -> i64
/// Fuel ticks charged by the last top-level invoke.
pub fn rt_jit_sandbox_steps_used(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_steps_used")?;
    let inner = sandbox.inner.lock().unwrap();
    if inner.depth != 0 && inner.owner != Some(std::thread::current().id()) {
        return Ok(Value::Int(0));
    }
    // SAFETY: no call is running on another thread (checked above).
    let used = unsafe { (*sandbox.state.get()).steps_used() };
    Ok(Value::Int(used))
}

/// rt_jit_sandbox_cleanup(handle) -> i64
/// Drops the instance and frees every object its module allocated; the heap
/// growth charged to the process budget is returned, up to the bytes that
/// freeing gave back. Refused (-1) while one of its calls is running. The
/// code pages are NOT returned to the system (cranelift-jit forgets them on
/// drop, as for `rt_jit_cleanup`).
pub fn rt_jit_sandbox_cleanup(args: &[Value]) -> Result<Value, CompileError> {
    let handle = int_arg(args, 0, "rt_jit_sandbox_cleanup")?;
    let mut sandboxes = SANDBOXES.lock().unwrap();
    let Some(sandbox) = sandboxes.get(&handle) else {
        return Err(CompileError::runtime(format!(
            "rt_jit_sandbox_cleanup: invalid sandbox handle {handle}"
        )));
    };
    let (heap, charged) = {
        let mut inner = sandbox.inner.lock().unwrap();
        if inner.depth != 0 {
            return Ok(Value::Int(-1));
        }
        // A call that already holds this instance (it took it from the table
        // before the remove below) finds no module and runs nothing on the
        // objects freed here.
        inner.compiled = false;
        inner.functions.clear();
        (inner.heap.take(), std::mem::take(&mut inner.memory_charged))
    };
    sandboxes.remove(&handle);
    drop(sandboxes);
    if let Some(heap) = heap {
        let before = crate::mem_trace::live();
        simple_runtime::value::sandbox_heap_free(heap);
        let freed = before.saturating_sub(crate::mem_trace::live()) as i64;
        PROCESS_MEMORY_CHARGED.fetch_sub(freed.min(charged), std::sync::atomic::Ordering::Relaxed);
    }
    Ok(Value::Int(0))
}

#[cfg(test)]
#[path = "jit_sandbox_native_tests.rs"]
mod tests;
