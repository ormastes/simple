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
use crate::mir::{lower_to_mir_sandbox, MirInst, MirModule};
use crate::runtime_bridge::{runtime_to_value_bounded, value_to_runtime};
use crate::value::{Env, Value};
use simple_runtime::RuntimeValue;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

/// Status of `rt_jit_sandbox_invoke` when the call could not be made at all
/// (unknown function, argument mismatch, module not compiled).
pub const STATUS_CALL_ERROR: i64 = 9;

/// Host functions one module may import.
const MAX_HOST_FUNCTIONS: usize = 256;
/// Arguments of one host function or one invoked function.
const MAX_ARGS: usize = 16;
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

/// Acquire a mutex even if a prior panic poisoned it, preventing cascade panics
/// across unrelated sandbox operations. Note: under `panic=abort` bootstrap
/// builds or Windows `__fastfail`, Rust unwinding does not run `Drop`.
fn lock_unpoisoned<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// How one value crosses the sandbox boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Int,
    Float,
    Bool,
    Text,
    Void,
    /// A tagged `RuntimeValue` (declared `any`).
    Any,
    /// Narrow 32-bit signed JIR integer marshalled in a sign-extended i64 slot.
    JirI32,
    /// IEEE-754 `f64` marshalled as raw bits in an i64 slot for JIR host calls.
    JirF64,
    Unsupported,
}

fn kind_of(ty: TypeId) -> Kind {
    match ty {
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 => {
            Kind::Int
        }
        TypeId::F64 => Kind::Float,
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
            "f64" => Kind::Float,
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
    Float(f64),
    Bool(bool),
    Text(String),
    Any(Value),
}

#[derive(Default)]
struct Inner {
    jit: Option<JitCompiler>,
    compiled: bool,
    source_compiled: bool,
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
    result_float: f64,
    result_text: String,
    result_any: Option<Value>,
    error: String,
    depth: usize,
    owner: Option<std::thread::ThreadId>,
    /// Objects the module allocated, while no call of it runs (a running call
    /// holds them as this thread's session heap).
    heap: Option<simple_runtime::value::SandboxHeap>,
    /// Non-transient C-heap blocks (`rt_alloc`, `rt_struct_alloc`, `rt_struct_alloc_typed`)
    /// owned by this instance while no call is running: `(ptr, byte_size)`.
    raw_allocs: Vec<(usize, usize)>,
    /// Total live bytes in `raw_allocs`.
    raw_bytes_live: usize,
    /// Unfinished `rt_string_builder_new` handles owned by this instance.
    string_builders: HashSet<i64>,
    /// Per-instance interned string literals keyed by `(rodata_addr, byte_len)`,
    /// avoiding process-global `STRING_LITERAL_INTERN` pollution across `JITModule::free_memory`.
    literal_cache: HashMap<(usize, u64), RuntimeValue>,
    /// Linear memory of each compiled JIR module that declares one, by the
    /// module's serial. Its bytes are charged to `memory_charged`.
    jir_memories: HashMap<i64, Vec<u8>>,
}

/// Target resolved for a JIR `SECTION_IMPORTS` `op_id` from the sandbox allow-list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum JirImportTarget {
    Native(String),
    Host { slot: usize, name: String },
}

struct Sandbox {
    /// Budget cell whose address is baked into the compiled code.
    state: Box<std::cell::UnsafeCell<SandboxState>>,
    native_allowed: HashSet<String>,
    host_names: Vec<String>,
    jir_imports: HashMap<u32, JirImportTarget>,
    inner: Mutex<Inner>,
}

// SAFETY: `state` is touched only by the thread that owns the running call
// (`Inner::owner`), and the JIT compiler lives behind `inner`.
unsafe impl Send for Sandbox {}
unsafe impl Sync for Sandbox {}

/// Sandbox handles stay strictly disjoint from `jit_native::NEXT_HANDLE` (`1..`)
/// so `rt_jit_compile_ir` can distinguish fuelled sandbox handles from raw handles.
const SANDBOX_HANDLE_BASE: i64 = 1_000_000_001;
static SANDBOXES: LazyLock<Mutex<HashMap<i64, Arc<Sandbox>>>> = LazyLock::new(|| Mutex::new(HashMap::new()));
static NEXT_HANDLE: LazyLock<Mutex<i64>> = LazyLock::new(|| Mutex::new(SANDBOX_HANDLE_BASE));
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

#[derive(Default)]
struct ActiveNonTransient {
    raw_allocs: Vec<(usize, usize)>,
    raw_bytes_base: usize,
    raw_bytes_live: usize,
    string_builders: HashSet<i64>,
    literal_cache: HashMap<(usize, u64), RuntimeValue>,
}

thread_local! {
    static CURRENT: RefCell<Vec<Arc<Sandbox>>> = const { RefCell::new(Vec::new()) };
    static HOST_CONTEXT: Cell<*const HostContext> = const { Cell::new(std::ptr::null()) };
    /// For each `invoke` running on this thread, innermost last: the session
    /// heap its instance heap replaced (the host's, or an outer instance's).
    static OUTER_HEAPS: RefCell<Vec<Option<simple_runtime::value::SandboxHeap>>> = const { RefCell::new(Vec::new()) };
    /// Per active sandbox call frame on this thread: non-transient C raw allocations
    /// and StringBuilder handles owned by that instance.
    static ACTIVE_NON_TRANSIENT: RefCell<Vec<ActiveNonTransient>> = const { RefCell::new(Vec::new()) };
    /// Reusable scratch buffer for linear string operations; automatically cleared
    /// and deallocated in `enter()` if a `_longjmp` trap unwinds mid-call.
    static SANDBOX_SCRATCH: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

extern "C" {
    fn spl_jit_sandbox_enter(function: *const u8, argc: i64, argv: *const i64, trap_out: *mut i64) -> i64;
    #[link_name = "rt_alloc"]
    fn c_rt_alloc(size: i64) -> *mut u8;
    #[link_name = "rt_struct_alloc"]
    fn c_rt_struct_alloc(size: i64) -> *mut u8;
    #[link_name = "rt_struct_alloc_typed"]
    fn c_rt_struct_alloc_typed(size: i64, type_id: i64) -> *mut u8;
    #[link_name = "rt_free"]
    fn c_rt_free(ptr: *mut u8);
    fn spl_free_batch_v1(ptrs: *mut *mut u8, count: usize);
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
    "rt_alloc", "rt_any_add", "rt_any_cast_float_checked", "rt_any_cast_int", "rt_any_cast_int_checked", "rt_any_div", "rt_any_ge", "rt_any_gt", "rt_any_le", "rt_any_lt",
    "rt_any_mod", "rt_any_mul", "rt_any_sub", "rt_any_to_int", "rt_any_to_int_opt", "rt_array_all", "rt_array_all_truthy", "rt_array_any",
    "rt_array_any_truthy", "rt_array_at", "rt_array_clear", "rt_array_concat", "rt_array_concat_checked", "rt_array_copy", "rt_array_count",
    "rt_array_data_ptr_text", "rt_array_each", "rt_array_enumerate", "rt_array_extend_i64", "rt_array_fill",
    "rt_array_filter", "rt_array_find", "rt_array_first", "rt_array_flatten", "rt_array_free", "rt_array_free_deep", "rt_array_free_deep_numbers",
    "rt_array_get", "rt_array_get_text", "rt_array_index_of", "rt_array_join", "rt_array_last",
    "rt_array_last_index_of", "rt_array_len", "rt_array_len_safe", "rt_array_map", "rt_array_max", "rt_array_min",
    "rt_array_new", "rt_array_new_with_cap", "rt_array_new_with_cap_bool", "rt_array_new_with_cap_f64", "rt_array_new_with_cap_i64",
    "rt_array_new_with_cap_text", "rt_array_new_with_cap_u64", "rt_array_pop", "rt_array_push", "rt_array_push_grow",
    "rt_array_range", "rt_array_reduce", "rt_array_remove", "rt_array_repeat", "rt_array_reverse",
    "rt_array_reversed", "rt_array_set", "rt_array_set_len_known_text", "rt_array_set_text", "rt_array_sort",
    "rt_array_sort_desc", "rt_array_sorted", "rt_array_sum", "rt_array_take", "rt_array_unique", "rt_array_zip",
    "rt_byte_array_new", "rt_char_from_code", "rt_char_to_string", "rt_closure_func_ptr", "rt_closure_get_capture", "rt_closure_new",
    "rt_closure_set_capture", "rt_contains", "rt_cstring_to_text", "rt_dict_clear", "rt_dict_contains", "rt_dict_copy",
    "rt_dict_entries", "rt_dict_free", "rt_dict_get", "rt_dict_get_i64_raw", "rt_dict_insert", "rt_dict_keys",
    "rt_dict_len", "rt_dict_new", "rt_dict_remove", "rt_dict_set", "rt_dict_set_i64_raw", "rt_dict_values",
    "rt_enum_check_discriminant", "rt_enum_check_variant", "rt_enum_discriminant", "rt_enum_id", "rt_enum_new",
    "rt_enum_new_none", "rt_enum_new_raw_f64", "rt_enum_payload", "rt_enum_payload_tagged", "rt_enum_register_name", "rt_enum_register_raw_f64_payload", "rt_enum_register_renderer", "rt_find", "rt_for_iterable", "rt_hash_text",
    "rt_i64_to_hex", "rt_index_get", "rt_index_set", "rt_is_none", "rt_is_present", "rt_is_some", "rt_len", "rt_map",
    "rt_math_abs", "rt_math_acos", "rt_math_asin", "rt_math_atan", "rt_math_atan2", "rt_math_cbrt", "rt_math_ceil",
    "rt_math_clamp", "rt_math_cos", "rt_math_cosh", "rt_math_exp", "rt_math_floor", "rt_math_fma", "rt_math_gcd",
    "rt_math_hypot", "rt_math_inf", "rt_math_is_finite", "rt_math_is_inf", "rt_math_is_nan", "rt_math_log",
    "rt_math_log10", "rt_math_log2", "rt_math_max", "rt_math_min", "rt_math_nan", "rt_math_pow", "rt_math_round",
    "rt_math_sin", "rt_math_sinh", "rt_math_sqrt", "rt_math_tan", "rt_math_tanh", "rt_math_trunc",
    "rt_mut_param_set", "rt_mut_param_take", "rt_native_cmp",
    "rt_native_eq", "rt_native_neq", "rt_opt_bool_to_string", "rt_opt_f64_to_string", "rt_opt_f64_value_to_string",
    "rt_opt_i64_to_string", "rt_option_float_bits", "rt_option_float_pack", "rt_option_float_tag", "rt_option_float_tagged", "rt_float_option_release_word", "rt_box_flat_i64_option_for_any", "rt_box_flat_bool_option_for_any", "rt_box_flat_f64_option_for_any", "rt_box_tagged_option_for_any", "rt_option_map",
    "rt_opt_value_to_string", "rt_pool_safepoint", "rt_range_inclusive", "rt_raw_f32_to_string", "rt_raw_i64_to_string", "rt_slice",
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
    "rt_string_trim_start_matches", "rt_string_zfill", "rt_struct_alloc", "rt_struct_alloc_typed", "rt_struct_check_type", "rt_struct_receiver_valid", "rt_struct_register_any_renderer", "rt_struct_type_id",
    "rt_text_cmp_any", "rt_text_count_codepoints", "rt_text_eq_any", "rt_text_find", "rt_text_to_bytes",
    "rt_text_to_lower_ascii", "rt_text_to_upper_ascii", "rt_text_validate_utf8", "rt_to_int_dynamic",
    // Declared for every module with an indexed read or an integer `/`, `%`;
    // sandboxed code never calls them (codegen keeps its trap-code guards
    // there) and both leave through `sandbox_exit::before_fatal`.
    "rt_trap_div_zero", "rt_trap_index_oob", "rt_trap_negative_exponent",
    "rt_try_is_absent", "rt_tuple_free", "rt_tuple_get", "rt_tuple_len", "rt_tuple_new", "rt_tuple_set",
    "rt_typed_bytes_u8_push", "rt_typed_f64_at", "rt_typed_f64_push", "rt_typed_f64_set",
    "rt_float_array_extend", "rt_float_array_numeric_input", "rt_typed_f64_store_type_trap", "rt_typed_words_i64_at", "rt_typed_words_i64_push", "rt_typed_words_i64_set",
    "rt_typed_words_u32_at", "rt_typed_words_u32_push", "rt_typed_words_u32_set", "rt_typed_words_u64_at",
    "rt_typed_words_u64_push", "rt_typed_words_u64_set", "rt_unit_inner", "rt_unit_type_id", "rt_unwrap_or_self", "rt_unwrap_or_trap", "rt_unwrap_or_trap_tagged",
    "rt_value_as_bool", "rt_value_as_float", "rt_value_as_int", "rt_value_as_u64", "rt_value_bool", "rt_value_compare",
    "rt_value_eq", "rt_value_float", "rt_value_format_string", "rt_value_int", "rt_value_is_array", "rt_value_is_bool",
    "rt_value_is_float", "rt_value_is_int", "rt_value_is_nil", "rt_value_is_u64", "rt_value_is_unit", "rt_value_nil",
    "rt_value_raw_i64", "rt_value_to_string", "rt_value_truthy", "rt_value_u64", "rt_value_u64_compact",
    "rt_value_unbox_int", "rt_value_unit",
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
// Sandbox non-transient allocation & linear runtime call twins
// ---------------------------------------------------------------------------

const LINEAR_POLL_BYTES: usize = 256 * 1024;
const LINEAR_POLL_ITEMS: usize = 4096;
const LINEAR_ALLOC_FAST_BYTES: usize = 4096;
const LINEAR_MEM_POLL_ITEMS: usize = 1024;

#[inline]
fn unpack_struct_alloc_bytes(size: i64) -> Option<usize> {
    if size < 0 {
        return None;
    }
    let word = size as u64;
    let bytes = if (word & (1u64 << 62)) != 0 {
        (word & 0x000f_ffff) as usize
    } else {
        usize::try_from(word).ok()?
    };
    (bytes <= isize::MAX as usize).then_some(bytes)
}

#[inline]
fn active_c_raw_growth() -> usize {
    ACTIVE_NON_TRANSIENT.with(|stack| {
        stack
            .borrow()
            .last()
            .map_or(0, |frame| frame.raw_bytes_live.saturating_sub(frame.raw_bytes_base))
    })
}

#[inline]
fn check_sandbox_memory_with_c_raw(extra_bytes: usize) {
    crate::codegen::jit_sandbox::check_active_memory_allowance(active_c_raw_growth().saturating_add(extra_bytes));
}

#[inline]
fn record_raw_alloc(ptr: *mut u8, bytes: usize) {
    if ptr.is_null() {
        return;
    }
    let _hold = simple_runtime::sandbox_exit::hold_raise();
    ACTIVE_NON_TRANSIENT.with(|stack| {
        if let Some(frame) = stack.borrow_mut().last_mut() {
            frame.raw_allocs.push((ptr as usize, bytes));
            frame.raw_bytes_live = frame.raw_bytes_live.saturating_add(bytes);
        }
    });
}

extern "C" fn sandbox_rt_alloc(size: i64) -> *mut u8 {
    crate::codegen::jit_sandbox::poll_active_deadline();
    if size == 0 {
        return std::ptr::null_mut();
    }
    let Some(bytes) = (size > 0).then(|| usize::try_from(size).ok()).flatten() else {
        sandbox_raise(TRAP_MEMORY);
    };
    if bytes > isize::MAX as usize {
        sandbox_raise(TRAP_MEMORY);
    }
    check_sandbox_memory_with_c_raw(bytes);
    let ptr = unsafe { c_rt_alloc(size) };
    record_raw_alloc(ptr, bytes);
    crate::codegen::jit_sandbox::poll_active_deadline();
    ptr
}

extern "C" fn sandbox_rt_struct_alloc(size: i64) -> *mut u8 {
    crate::codegen::jit_sandbox::poll_active_deadline();
    if size == 0 {
        return std::ptr::null_mut();
    }
    let Some(bytes) = (size > 0).then(|| usize::try_from(size).ok()).flatten() else {
        sandbox_raise(TRAP_MEMORY);
    };
    if bytes > isize::MAX as usize {
        sandbox_raise(TRAP_MEMORY);
    }
    check_sandbox_memory_with_c_raw(bytes);
    let ptr = unsafe { c_rt_struct_alloc(size) };
    record_raw_alloc(ptr, bytes);
    crate::codegen::jit_sandbox::poll_active_deadline();
    ptr
}

extern "C" fn sandbox_rt_struct_alloc_typed(size: i64, type_id: i64) -> *mut u8 {
    crate::codegen::jit_sandbox::poll_active_deadline();
    if size == 0 {
        return std::ptr::null_mut();
    }
    let Some(bytes) = unpack_struct_alloc_bytes(size) else {
        sandbox_raise(TRAP_MEMORY);
    };
    if bytes == 0 {
        return std::ptr::null_mut();
    }
    check_sandbox_memory_with_c_raw(bytes);
    let ptr = unsafe { c_rt_struct_alloc_typed(size, type_id) };
    record_raw_alloc(ptr, bytes);
    crate::codegen::jit_sandbox::poll_active_deadline();
    ptr
}

extern "C" fn sandbox_rt_free(ptr: *mut u8) {
    crate::codegen::jit_sandbox::poll_active_deadline();
    if ptr.is_null() {
        return;
    }
    let target = ptr as usize;
    let owned = {
        let _hold = simple_runtime::sandbox_exit::hold_raise();
        ACTIVE_NON_TRANSIENT.with(|stack| {
            let mut stack = stack.borrow_mut();
            let Some(frame) = stack.last_mut() else {
                return false;
            };
            if let Some(pos) = frame.raw_allocs.iter().rposition(|(p, _)| *p == target) {
                let (_, bytes) = frame.raw_allocs.swap_remove(pos);
                frame.raw_bytes_live = frame.raw_bytes_live.saturating_sub(bytes);
                true
            } else {
                false
            }
        })
    };
    if owned {
        unsafe { c_rt_free(ptr) };
    }
}

#[inline]
fn owns_string_builder(handle: i64) -> bool {
    if handle == 0 {
        return false;
    }
    let _hold = simple_runtime::sandbox_exit::hold_raise();
    ACTIVE_NON_TRANSIENT.with(|stack| {
        stack
            .borrow()
            .last()
            .is_some_and(|frame| frame.string_builders.contains(&handle))
    })
}

#[inline]
fn take_owned_string_builder(handle: i64) -> bool {
    if handle == 0 {
        return false;
    }
    let _hold = simple_runtime::sandbox_exit::hold_raise();
    ACTIVE_NON_TRANSIENT.with(|stack| {
        stack
            .borrow_mut()
            .last_mut()
            .is_some_and(|frame| frame.string_builders.remove(&handle))
    })
}

extern "C" fn sandbox_rt_string_new_literal(bytes: *const u8, len: u64) -> RuntimeValue {
    if bytes.is_null() && len > 0 {
        return RuntimeValue::NIL;
    }
    if len <= 1 {
        // Process-wide SHORT_STRING_CACHE is indexed by byte value, never by rodata pointer.
        return simple_runtime::value::rt_string_new(bytes, len);
    }
    let key = (bytes as usize, len);
    let cached = {
        let _hold = simple_runtime::sandbox_exit::hold_raise();
        ACTIVE_NON_TRANSIENT.with(|stack| {
            stack
                .borrow()
                .last()
                .and_then(|frame| frame.literal_cache.get(&key).copied())
        })
    };
    if let Some(rv) = cached {
        return rv;
    }
    check_sandbox_memory_with_c_raw(len as usize);
    let _hold = simple_runtime::sandbox_exit::hold_raise();
    let rv = simple_runtime::value::rt_string_new(bytes, len);
    ACTIVE_NON_TRANSIENT.with(|stack| {
        if let Some(frame) = stack.borrow_mut().last_mut() {
            if rv.is_heap() {
                simple_runtime::value::sandbox_string_set_shared(rv, true);
                frame.literal_cache.insert(key, rv);
            }
        }
    });
    drop(_hold);
    check_sandbox_memory_with_c_raw(0);
    rv
}

extern "C" fn sandbox_rt_string_builder_new() -> i64 {
    crate::codegen::jit_sandbox::poll_active_deadline();
    check_sandbox_memory_with_c_raw(64);
    let handle = simple_runtime::value::string_builder::rt_string_builder_new();
    if handle != 0 {
        let recorded = {
            let _hold = simple_runtime::sandbox_exit::hold_raise();
            ACTIVE_NON_TRANSIENT.with(|stack| {
                if let Some(frame) = stack.borrow_mut().last_mut() {
                    frame.string_builders.insert(handle);
                    true
                } else {
                    false
                }
            })
        };
        if !recorded {
            let _hold = simple_runtime::sandbox_exit::hold_raise();
            unsafe { simple_runtime::value::string_builder::rt_string_builder_free(handle) };
            return 0;
        }
    }
    handle
}

extern "C" fn sandbox_rt_string_builder_push(handle: i64, s: RuntimeValue) -> i64 {
    crate::codegen::jit_sandbox::poll_active_deadline();
    if !owns_string_builder(handle) {
        return 0;
    }
    let add_len = rv_string_bytes(s).map_or(0, |b| b.len());
    check_sandbox_memory_with_c_raw(add_len);
    let res = {
        let _hold = simple_runtime::sandbox_exit::hold_raise();
        // SAFETY: `owns_string_builder(handle)` verified `handle` is a live builder
        // created by this sandbox instance and not yet finished or freed.
        unsafe { simple_runtime::value::string_builder::rt_string_builder_push(handle, s) }
    };
    check_sandbox_memory_with_c_raw(0);
    crate::codegen::jit_sandbox::poll_active_deadline();
    res
}

extern "C" fn sandbox_rt_string_builder_len(handle: i64) -> i64 {
    crate::codegen::jit_sandbox::poll_active_deadline();
    if !owns_string_builder(handle) {
        return -1;
    }
    // SAFETY: `owns_string_builder(handle)` verified `handle` belongs to this instance.
    unsafe { simple_runtime::value::string_builder::rt_string_builder_len(handle) }
}

extern "C" fn sandbox_rt_string_builder_finish(handle: i64) -> RuntimeValue {
    crate::codegen::jit_sandbox::poll_active_deadline();
    if !owns_string_builder(handle) {
        return RuntimeValue::NIL;
    }
    // SAFETY: `owns_string_builder(handle)` verified `handle` belongs to this instance.
    let len = unsafe { simple_runtime::value::string_builder::rt_string_builder_len(handle) }.max(0) as usize;
    // Check memory allowance BEFORE removing `handle` from `frame.string_builders`
    // so a trap here leaves `handle` tracked for `rt_jit_sandbox_cleanup`.
    check_sandbox_memory_with_c_raw(len);
    if !take_owned_string_builder(handle) {
        return RuntimeValue::NIL;
    }
    let res = {
        let _hold = simple_runtime::sandbox_exit::hold_raise();
        // SAFETY: `take_owned_string_builder(handle)` atomically claimed ownership of `handle`.
        unsafe { simple_runtime::value::string_builder::rt_string_builder_finish(handle) }
    };
    check_sandbox_memory_with_c_raw(0);
    crate::codegen::jit_sandbox::poll_active_deadline();
    res
}

extern "C" fn sandbox_rt_string_builder_free(handle: i64) {
    crate::codegen::jit_sandbox::poll_active_deadline();
    if !take_owned_string_builder(handle) {
        return;
    }
    let _hold = simple_runtime::sandbox_exit::hold_raise();
    // SAFETY: `take_owned_string_builder(handle)` atomically claimed ownership of `handle`.
    unsafe { simple_runtime::value::string_builder::rt_string_builder_free(handle) };
}

fn free_raw_alloc_list(raw_allocs: Vec<(usize, usize)>) {
    if raw_allocs.is_empty() {
        return;
    }
    let mut batch: [*mut u8; 512] = [std::ptr::null_mut(); 512];
    let mut count = 0usize;
    for (ptr, _) in raw_allocs {
        if ptr == 0 {
            continue;
        }
        batch[count] = ptr as *mut u8;
        count += 1;
        if count == batch.len() {
            unsafe { spl_free_batch_v1(batch.as_mut_ptr(), count) };
            count = 0;
        }
    }
    if count > 0 {
        unsafe { spl_free_batch_v1(batch.as_mut_ptr(), count) };
    }
}

#[inline]
fn rv_string_bytes<'a>(rv: RuntimeValue) -> Option<&'a [u8]> {
    let len = simple_runtime::value::rt_string_len(rv);
    if len < 0 {
        return None;
    }
    if len == 0 {
        return Some(&[]);
    }
    let data = simple_runtime::value::rt_string_data(rv);
    if data.is_null() {
        return Some(&[]);
    }
    Some(unsafe { std::slice::from_raw_parts(data, len as usize) })
}

#[inline]
fn scratch_reset_and_reserve(cap: usize) {
    check_sandbox_memory_with_c_raw(cap);
    let _hold = simple_runtime::sandbox_exit::hold_raise();
    SANDBOX_SCRATCH.with(|s| {
        let mut buf = s.borrow_mut();
        buf.clear();
        if buf.capacity() < cap {
            let add = cap - buf.len();
            if buf.try_reserve(add).is_err() {
                drop(buf);
                drop(_hold);
                sandbox_raise(TRAP_MEMORY);
            }
        }
    });
}

#[inline]
fn scratch_push_bytes(bytes: &[u8]) {
    if bytes.is_empty() {
        return;
    }
    let next_len = SANDBOX_SCRATCH.with(|s| s.borrow().len().saturating_add(bytes.len()));
    check_sandbox_memory_with_c_raw(next_len);
    let _hold = simple_runtime::sandbox_exit::hold_raise();
    SANDBOX_SCRATCH.with(|s| {
        let mut buf = s.borrow_mut();
        if buf.try_reserve(bytes.len()).is_err() {
            drop(buf);
            drop(_hold);
            sandbox_raise(TRAP_MEMORY);
        }
        buf.extend_from_slice(bytes);
    });
}

#[inline]
fn scratch_finish_to_string() -> RuntimeValue {
    // Move `buf` out of `SANDBOX_SCRATCH` under `hold_raise` first so the
    // thread-local `RefCell` is never borrowed across a memory trap / `_longjmp`.
    let buf = {
        let _hold = simple_runtime::sandbox_exit::hold_raise();
        SANDBOX_SCRATCH.with(|s| std::mem::take(&mut *s.borrow_mut()))
    };
    let len = buf.len();
    // When `TrackingAlloc` is active (`simple` binary), `buf` (`len` bytes) is
    // already counted in `mem_trace::live()` and `rt_string_new` temporarily adds
    // `len` more bytes; when `TrackingAlloc` is inactive (embedded / lib tests),
    // account for both `buf` and the target string (`2 * len`).
    let peak_extra = if crate::mem_trace::is_active() {
        len
    } else {
        len.saturating_mul(2)
    };
    if crate::codegen::jit_sandbox::would_exceed_active_memory_allowance(
        active_c_raw_growth().saturating_add(peak_extra),
    ) {
        {
            let _hold = simple_runtime::sandbox_exit::hold_raise();
            drop(buf);
        }
        crate::codegen::jit_sandbox::raise_active_memory_limit();
    }
    let _hold = simple_runtime::sandbox_exit::hold_raise();
    let rv = simple_runtime::value::rt_string_new(buf.as_ptr(), len as u64);
    drop(buf);
    drop(_hold);
    check_sandbox_memory_with_c_raw(if crate::mem_trace::is_active() { 0 } else { len });
    rv
}

#[inline]
fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    if needle.len() > haystack.len() {
        return None;
    }
    let first = needle[0];
    if needle.len() == 1 {
        return haystack.iter().position(|&b| b == first);
    }
    let last_start = haystack.len() - needle.len();
    let mut pos = 0usize;
    while pos <= last_start {
        let rel = haystack[pos..=last_start].iter().position(|&b| b == first)?;
        let idx = pos + rel;
        if haystack[idx..idx + needle.len()] == *needle {
            return Some(idx);
        }
        pos = idx + 1;
    }
    None
}

#[inline]
fn rfind_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() {
        return Some(haystack.len());
    }
    if needle.len() > haystack.len() {
        return None;
    }
    let first = needle[0];
    if needle.len() == 1 {
        return haystack.iter().rposition(|&b| b == first);
    }
    let mut end = haystack.len() - needle.len() + 1;
    while end > 0 {
        let idx = haystack[..end].iter().rposition(|&b| b == first)?;
        if haystack[idx..idx + needle.len()] == *needle {
            return Some(idx);
        }
        end = idx;
    }
    None
}

fn polled_is_valid_utf8(bytes: &[u8]) -> bool {
    let mut pos = 0usize;
    while pos < bytes.len() {
        crate::codegen::jit_sandbox::poll_active_deadline();
        let end = bytes.len().min(pos.saturating_add(LINEAR_POLL_BYTES));
        match std::str::from_utf8(&bytes[pos..end]) {
            Ok(_) => pos = end,
            Err(err) => {
                // An incomplete multi-byte sequence at a non-final chunk boundary
                // has `error_len() == None` and `valid_up_to() > 0`.
                if end < bytes.len() && err.error_len().is_none() && err.valid_up_to() > 0 {
                    pos += err.valid_up_to();
                } else {
                    return false;
                }
            }
        }
    }
    true
}

/// Polled substring search from `start`, checking the sandbox deadline every
/// `LINEAR_POLL_BYTES` so a 64 MiB search stops within ~0.2 ms of the deadline.
fn polled_find_from(haystack: &[u8], needle: &[u8], mut start: usize) -> Option<usize> {
    if needle.is_empty() {
        return (start <= haystack.len()).then_some(start);
    }
    if start.saturating_add(needle.len()) > haystack.len() {
        return None;
    }
    let overlap = needle.len() - 1;
    while start + needle.len() <= haystack.len() {
        crate::codegen::jit_sandbox::poll_active_deadline();
        let window_len = LINEAR_POLL_BYTES.max(needle.len().saturating_mul(2));
        let window_end = haystack.len().min(start.saturating_add(window_len));
        if let Some(rel) = find_subslice(&haystack[start..window_end], needle) {
            return Some(start + rel);
        }
        if window_end == haystack.len() {
            return None;
        }
        start = window_end - overlap;
    }
    None
}

fn polled_rfind(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() {
        return Some(haystack.len());
    }
    if needle.len() > haystack.len() {
        return None;
    }
    let overlap = needle.len() - 1;
    let mut window_end = haystack.len();
    while window_end >= needle.len() {
        crate::codegen::jit_sandbox::poll_active_deadline();
        let window_len = LINEAR_POLL_BYTES.max(needle.len().saturating_mul(2));
        let window_start = window_end.saturating_sub(window_len);
        if let Some(rel) = rfind_subslice(&haystack[window_start..window_end], needle) {
            return Some(window_start + rel);
        }
        if window_start == 0 {
            return None;
        }
        window_end = window_start + overlap;
    }
    None
}

extern "C" fn sandbox_rt_string_find(string: RuntimeValue, needle: RuntimeValue) -> i64 {
    crate::codegen::jit_sandbox::poll_active_deadline();
    let (Some(h), Some(n)) = (rv_string_bytes(string), rv_string_bytes(needle)) else {
        return -1;
    };
    if h.len() <= LINEAR_POLL_BYTES {
        let res = simple_runtime::value::rt_string_find(string, needle);
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    let res = polled_find_from(h, n, 0).map(|i| i as i64).unwrap_or(-1);
    crate::codegen::jit_sandbox::poll_active_deadline();
    res
}

extern "C" fn sandbox_rt_string_contains(string: RuntimeValue, needle: RuntimeValue) -> i64 {
    (sandbox_rt_string_find(string, needle) >= 0) as i64
}

extern "C" fn sandbox_rt_string_rfind(string: RuntimeValue, needle: RuntimeValue) -> i64 {
    crate::codegen::jit_sandbox::poll_active_deadline();
    if string.heap_type() == Some(simple_runtime::value::HeapObjectType::Array) {
        return simple_runtime::value::rt_string_rfind(string, needle);
    }
    let (Some(h), Some(n)) = (rv_string_bytes(string), rv_string_bytes(needle)) else {
        return -1;
    };
    if h.len() <= LINEAR_POLL_BYTES {
        let res = simple_runtime::value::rt_string_rfind(string, needle);
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    let res = polled_rfind(h, n).map(|i| i as i64).unwrap_or(-1);
    crate::codegen::jit_sandbox::poll_active_deadline();
    res
}

extern "C" fn sandbox_rt_string_index_of(string: RuntimeValue, needle: RuntimeValue) -> RuntimeValue {
    let idx = sandbox_rt_string_find(string, needle);
    if idx >= 0 {
        simple_runtime::value::rt_enum_new(
            1,
            simple_runtime::value::hash_variant_discriminant("Some"),
            RuntimeValue::from_int(idx),
        )
    } else {
        simple_runtime::value::rt_enum_new(
            1,
            simple_runtime::value::hash_variant_discriminant("None"),
            RuntimeValue::NIL,
        )
    }
}

extern "C" fn sandbox_rt_string_count(string: RuntimeValue, delimiter: RuntimeValue) -> i64 {
    crate::codegen::jit_sandbox::poll_active_deadline();
    let (Some(h), Some(d)) = (rv_string_bytes(string), rv_string_bytes(delimiter)) else {
        return 0;
    };
    if h.len() <= LINEAR_POLL_BYTES {
        let res = simple_runtime::value::rt_string_count(string, delimiter);
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    if d.is_empty() {
        let mut count = 0i64;
        for chunk in h.chunks(LINEAR_POLL_BYTES) {
            crate::codegen::jit_sandbox::poll_active_deadline();
            count += String::from_utf8_lossy(chunk).chars().count() as i64;
        }
        return count;
    }
    let mut count = 0i64;
    let mut start = 0usize;
    while let Some(found) = polled_find_from(h, d, start) {
        count += 1;
        if (count as usize) % LINEAR_POLL_ITEMS == 0 {
            crate::codegen::jit_sandbox::poll_active_deadline();
        }
        start = found + d.len();
    }
    crate::codegen::jit_sandbox::poll_active_deadline();
    count
}

extern "C" fn sandbox_rt_string_find_all(string: RuntimeValue, needle: RuntimeValue) -> RuntimeValue {
    crate::codegen::jit_sandbox::poll_active_deadline();
    check_sandbox_memory_with_c_raw(0);
    let (Some(h), Some(n)) = (rv_string_bytes(string), rv_string_bytes(needle)) else {
        return simple_runtime::value::rt_array_new(0);
    };
    if h.len() <= LINEAR_ALLOC_FAST_BYTES {
        let res = simple_runtime::value::rt_string_find_all(string, needle);
        check_sandbox_memory_with_c_raw(0);
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    if n.is_empty() || std::str::from_utf8(n).is_err() || !polled_is_valid_utf8(h) {
        return simple_runtime::value::rt_array_new(0);
    }
    let result = simple_runtime::value::rt_array_new(0);
    let tracked = crate::mem_trace::is_active();
    let mut loop_bytes = 0usize;
    let mut start = 0usize;
    let mut items = 0usize;
    while let Some(found) = polled_find_from(h, n, start) {
        simple_runtime::value::rt_array_push(result, RuntimeValue::from_int(found as i64));
        items += 1;
        loop_bytes = loop_bytes.saturating_add(std::mem::size_of::<RuntimeValue>());
        if items % LINEAR_MEM_POLL_ITEMS == 0 {
            check_sandbox_memory_with_c_raw(if tracked { 0 } else { loop_bytes });
        }
        if items % LINEAR_POLL_ITEMS == 0 {
            crate::codegen::jit_sandbox::poll_active_deadline();
        }
        start = found + n.len();
    }
    check_sandbox_memory_with_c_raw(if tracked { 0 } else { loop_bytes });
    crate::codegen::jit_sandbox::poll_active_deadline();
    result
}

extern "C" fn sandbox_rt_string_replace(
    string: RuntimeValue,
    pattern: RuntimeValue,
    replacement: RuntimeValue,
) -> RuntimeValue {
    crate::codegen::jit_sandbox::poll_active_deadline();
    let Some(s_bytes) = rv_string_bytes(string) else {
        return string;
    };
    let (Some(p_bytes), Some(r_bytes)) = (rv_string_bytes(pattern), rv_string_bytes(replacement)) else {
        return simple_runtime::value::rt_string_new(s_bytes.as_ptr(), s_bytes.len() as u64);
    };
    if s_bytes.len() <= LINEAR_POLL_BYTES
        && s_bytes
            .len()
            .saturating_mul(r_bytes.len().max(1))
            .checked_div(p_bytes.len().max(1))
            .unwrap_or(usize::MAX)
            <= LINEAR_POLL_BYTES
    {
        let res = simple_runtime::value::rt_string_replace(string, pattern, replacement);
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    scratch_reset_and_reserve(s_bytes.len().min(LINEAR_POLL_BYTES));
    if p_bytes.is_empty() {
        let rep_cow = String::from_utf8_lossy(r_bytes);
        let rep = rep_cow.as_bytes();
        scratch_push_bytes(rep);
        let mut idx = 0usize;
        let mut chars_seen = 0usize;
        while idx < s_bytes.len() {
            if chars_seen % LINEAR_POLL_ITEMS == 0 {
                crate::codegen::jit_sandbox::poll_active_deadline();
            }
            let rest = &s_bytes[idx..s_bytes.len().min(idx + 4)];
            let ch_bytes = match std::str::from_utf8(rest) {
                Ok(valid) => {
                    let ch = valid.chars().next().unwrap();
                    let len = ch.len_utf8();
                    idx += len;
                    &rest[..len]
                }
                Err(err) if err.valid_up_to() > 0 => {
                    // SAFETY: `rest[..err.valid_up_to()]` was just proven valid UTF-8.
                    let valid = unsafe { std::str::from_utf8_unchecked(&rest[..err.valid_up_to()]) };
                    let ch = valid.chars().next().unwrap();
                    let len = ch.len_utf8();
                    idx += len;
                    &rest[..len]
                }
                Err(err) => {
                    idx += err.error_len().unwrap_or(1);
                    "\u{FFFD}".as_bytes()
                }
            };
            scratch_push_bytes(ch_bytes);
            scratch_push_bytes(rep);
            chars_seen += 1;
        }
        let rv = scratch_finish_to_string();
        crate::codegen::jit_sandbox::poll_active_deadline();
        return rv;
    }

    let mut start = 0usize;
    let mut matches = 0usize;
    while start < s_bytes.len() {
        crate::codegen::jit_sandbox::poll_active_deadline();
        match polled_find_from(s_bytes, p_bytes, start) {
            Some(found) => {
                for chunk in s_bytes[start..found].chunks(LINEAR_POLL_BYTES) {
                    crate::codegen::jit_sandbox::poll_active_deadline();
                    scratch_push_bytes(chunk);
                }
                scratch_push_bytes(r_bytes);
                start = found + p_bytes.len();
                matches += 1;
                if matches % LINEAR_POLL_ITEMS == 0 {
                    crate::codegen::jit_sandbox::poll_active_deadline();
                }
            }
            None => {
                for chunk in s_bytes[start..].chunks(LINEAR_POLL_BYTES) {
                    crate::codegen::jit_sandbox::poll_active_deadline();
                    scratch_push_bytes(chunk);
                }
                start = s_bytes.len();
            }
        }
    }
    let rv = scratch_finish_to_string();
    crate::codegen::jit_sandbox::poll_active_deadline();
    rv
}

extern "C" fn sandbox_rt_string_replace_first(
    string: RuntimeValue,
    pattern: RuntimeValue,
    replacement: RuntimeValue,
) -> RuntimeValue {
    crate::codegen::jit_sandbox::poll_active_deadline();
    let (Some(s_bytes), Some(p_bytes), Some(r_bytes)) = (
        rv_string_bytes(string),
        rv_string_bytes(pattern),
        rv_string_bytes(replacement),
    ) else {
        return string;
    };
    if s_bytes.len() <= LINEAR_POLL_BYTES && r_bytes.len() <= LINEAR_POLL_BYTES {
        let res = simple_runtime::value::rt_string_replace_first(string, pattern, replacement);
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    if std::str::from_utf8(p_bytes).is_err()
        || std::str::from_utf8(r_bytes).is_err()
        || !polled_is_valid_utf8(s_bytes)
    {
        return string;
    }
    let found = polled_find_from(s_bytes, p_bytes, 0);
    let Some(pos) = found else {
        return simple_runtime::value::rt_string_new(s_bytes.as_ptr(), s_bytes.len() as u64);
    };
    let out_len = s_bytes
        .len()
        .saturating_sub(p_bytes.len())
        .saturating_add(r_bytes.len());
    scratch_reset_and_reserve(out_len.min(LINEAR_POLL_BYTES));
    for chunk in s_bytes[..pos].chunks(LINEAR_POLL_BYTES) {
        crate::codegen::jit_sandbox::poll_active_deadline();
        scratch_push_bytes(chunk);
    }
    for chunk in r_bytes.chunks(LINEAR_POLL_BYTES) {
        crate::codegen::jit_sandbox::poll_active_deadline();
        scratch_push_bytes(chunk);
    }
    for chunk in s_bytes[pos + p_bytes.len()..].chunks(LINEAR_POLL_BYTES) {
        crate::codegen::jit_sandbox::poll_active_deadline();
        scratch_push_bytes(chunk);
    }
    let rv = scratch_finish_to_string();
    crate::codegen::jit_sandbox::poll_active_deadline();
    rv
}

extern "C" fn sandbox_rt_string_repeat(string: RuntimeValue, count: i64) -> RuntimeValue {
    crate::codegen::jit_sandbox::poll_active_deadline();
    let Some(bytes) = rv_string_bytes(string) else {
        return string;
    };
    if count <= 0 || bytes.is_empty() {
        return simple_runtime::value::rt_string_new(std::ptr::null(), 0);
    }
    if count == 1 {
        return string;
    }
    let total = match (bytes.len() as u64).checked_mul(count as u64) {
        Some(total) if total <= isize::MAX as u64 => total as usize,
        _ => sandbox_raise(TRAP_MEMORY),
    };
    scratch_reset_and_reserve(total);
    let mut copied_since_poll = 0usize;
    for _ in 0..count {
        for chunk in bytes.chunks(LINEAR_POLL_BYTES) {
            scratch_push_bytes(chunk);
            copied_since_poll += chunk.len();
            if copied_since_poll >= LINEAR_POLL_BYTES {
                copied_since_poll = 0;
                crate::codegen::jit_sandbox::poll_active_deadline();
            }
        }
    }
    let rv = scratch_finish_to_string();
    crate::codegen::jit_sandbox::poll_active_deadline();
    rv
}

extern "C" fn sandbox_rt_string_split(string: RuntimeValue, delimiter: RuntimeValue) -> RuntimeValue {
    crate::codegen::jit_sandbox::poll_active_deadline();
    check_sandbox_memory_with_c_raw(0);
    let (Some(s_bytes), Some(d_bytes)) = (rv_string_bytes(string), rv_string_bytes(delimiter)) else {
        return simple_runtime::value::rt_array_new(0);
    };
    if s_bytes.len() <= LINEAR_ALLOC_FAST_BYTES || d_bytes.is_empty() {
        if d_bytes.is_empty() && s_bytes.len() > LINEAR_ALLOC_FAST_BYTES {
            // Empty-delimiter split produces one element per character.
            check_sandbox_memory_with_c_raw(s_bytes.len().saturating_mul(24));
        }
        let res = simple_runtime::value::rt_string_split(string, delimiter);
        check_sandbox_memory_with_c_raw(0);
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    let result = simple_runtime::value::rt_array_new(0);
    let tracked = crate::mem_trace::is_active();
    let mut loop_bytes = 0usize;
    let mut start = 0usize;
    let mut parts = 0usize;
    while let Some(found) = polled_find_from(s_bytes, d_bytes, start) {
        let part = &s_bytes[start..found];
        let extra = if tracked {
            part.len()
        } else {
            loop_bytes.saturating_add(part.len())
        };
        if part.len() >= LINEAR_ALLOC_FAST_BYTES || parts % LINEAR_MEM_POLL_ITEMS == 0 {
            check_sandbox_memory_with_c_raw(extra);
        }
        let part_rv = simple_runtime::value::rt_string_new(part.as_ptr(), part.len() as u64);
        simple_runtime::value::rt_array_push(result, part_rv);
        parts += 1;
        loop_bytes = loop_bytes.saturating_add(32usize.saturating_add(part.len()));
        if parts % LINEAR_POLL_ITEMS == 0 {
            crate::codegen::jit_sandbox::poll_active_deadline();
        }
        start = found + d_bytes.len();
    }
    let tail = &s_bytes[start..];
    check_sandbox_memory_with_c_raw(if tracked {
        tail.len()
    } else {
        loop_bytes.saturating_add(tail.len())
    });
    let tail_rv = simple_runtime::value::rt_string_new(tail.as_ptr(), tail.len() as u64);
    simple_runtime::value::rt_array_push(result, tail_rv);
    loop_bytes = loop_bytes.saturating_add(32usize.saturating_add(tail.len()));
    check_sandbox_memory_with_c_raw(if tracked { 0 } else { loop_bytes });
    crate::codegen::jit_sandbox::poll_active_deadline();
    result
}

extern "C" fn sandbox_rt_string_split_limit(
    string: RuntimeValue,
    delimiter: RuntimeValue,
    limit: i64,
) -> RuntimeValue {
    if limit <= 0 {
        return sandbox_rt_string_split(string, delimiter);
    }
    crate::codegen::jit_sandbox::poll_active_deadline();
    check_sandbox_memory_with_c_raw(0);
    let (Some(s_bytes), Some(d_bytes)) = (rv_string_bytes(string), rv_string_bytes(delimiter)) else {
        return simple_runtime::value::rt_array_new(0);
    };
    if s_bytes.len() <= LINEAR_ALLOC_FAST_BYTES || d_bytes.is_empty() || limit == 1 {
        if limit == 1 {
            check_sandbox_memory_with_c_raw(s_bytes.len());
        } else if d_bytes.is_empty() && s_bytes.len() > LINEAR_ALLOC_FAST_BYTES {
            let est = s_bytes.len().min(limit as usize);
            check_sandbox_memory_with_c_raw(est.saturating_mul(24).saturating_add(s_bytes.len()));
        }
        let res = simple_runtime::value::rt_string_split_limit(string, delimiter, limit);
        check_sandbox_memory_with_c_raw(0);
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    let result = simple_runtime::value::rt_array_new((limit as usize).min(1024) as u64);
    let tracked = crate::mem_trace::is_active();
    let mut loop_bytes = 0usize;
    let mut start = 0usize;
    let mut count = 1i64;
    while count < limit {
        let Some(end) = polled_find_from(s_bytes, d_bytes, start) else {
            break;
        };
        let part = &s_bytes[start..end];
        let extra = if tracked {
            part.len()
        } else {
            loop_bytes.saturating_add(part.len())
        };
        if part.len() >= LINEAR_ALLOC_FAST_BYTES || (count as usize) % LINEAR_MEM_POLL_ITEMS == 0 {
            check_sandbox_memory_with_c_raw(extra);
        }
        simple_runtime::value::rt_array_push(
            result,
            simple_runtime::value::rt_string_new(part.as_ptr(), part.len() as u64),
        );
        loop_bytes = loop_bytes.saturating_add(32usize.saturating_add(part.len()));
        start = end + d_bytes.len();
        count += 1;
        if (count as usize) % LINEAR_POLL_ITEMS == 0 {
            crate::codegen::jit_sandbox::poll_active_deadline();
        }
    }
    let tail = &s_bytes[start..];
    check_sandbox_memory_with_c_raw(if tracked {
        tail.len()
    } else {
        loop_bytes.saturating_add(tail.len())
    });
    simple_runtime::value::rt_array_push(
        result,
        simple_runtime::value::rt_string_new(tail.as_ptr(), tail.len() as u64),
    );
    loop_bytes = loop_bytes.saturating_add(32usize.saturating_add(tail.len()));
    check_sandbox_memory_with_c_raw(if tracked { 0 } else { loop_bytes });
    crate::codegen::jit_sandbox::poll_active_deadline();
    result
}

extern "C" fn sandbox_rt_string_lines(string: RuntimeValue) -> RuntimeValue {
    crate::codegen::jit_sandbox::poll_active_deadline();
    check_sandbox_memory_with_c_raw(0);
    let Some(bytes) = rv_string_bytes(string) else {
        return simple_runtime::value::rt_array_new(0);
    };
    if bytes.len() <= LINEAR_ALLOC_FAST_BYTES {
        let res = simple_runtime::value::rt_string_lines(string);
        check_sandbox_memory_with_c_raw(0);
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    let result = simple_runtime::value::rt_array_new(0);
    let tracked = crate::mem_trace::is_active();
    let mut loop_bytes = 0usize;
    let mut start = 0usize;
    let mut lines = 0usize;
    while start < bytes.len() {
        let mut scan = start;
        let nl = loop {
            crate::codegen::jit_sandbox::poll_active_deadline();
            let end = bytes.len().min(scan + LINEAR_POLL_BYTES);
            if let Some(rel) = bytes[scan..end].iter().position(|&b| b == b'\n') {
                break Some(scan + rel);
            }
            if end == bytes.len() {
                break None;
            }
            scan = end;
        };
        let slice = match nl {
            Some(pos) => {
                let mut line_end = pos;
                if line_end > start && bytes[line_end - 1] == b'\r' {
                    line_end -= 1;
                }
                let s = &bytes[start..line_end];
                start = pos + 1;
                s
            }
            None => {
                let s = &bytes[start..];
                start = bytes.len();
                s
            }
        };
        let extra = if tracked {
            slice.len()
        } else {
            loop_bytes.saturating_add(slice.len())
        };
        if slice.len() >= LINEAR_ALLOC_FAST_BYTES || lines % LINEAR_MEM_POLL_ITEMS == 0 {
            check_sandbox_memory_with_c_raw(extra);
        }
        let rv = {
            let _hold = simple_runtime::sandbox_exit::hold_raise();
            let cow = String::from_utf8_lossy(slice);
            simple_runtime::value::rt_string_new(cow.as_ptr(), cow.len() as u64)
        };
        simple_runtime::value::rt_array_push(result, rv);
        loop_bytes = loop_bytes.saturating_add(32usize.saturating_add(slice.len()));
        lines += 1;
        if lines % LINEAR_POLL_ITEMS == 0 {
            crate::codegen::jit_sandbox::poll_active_deadline();
        }
    }
    check_sandbox_memory_with_c_raw(if tracked { 0 } else { loop_bytes });
    crate::codegen::jit_sandbox::poll_active_deadline();
    result
}

fn sandbox_transform_case(string: RuntimeValue, upper: bool) -> RuntimeValue {
    crate::codegen::jit_sandbox::poll_active_deadline();
    let Some(bytes) = rv_string_bytes(string) else {
        return string;
    };
    if bytes.is_empty() {
        return simple_runtime::value::rt_string_new(std::ptr::null(), 0);
    }
    if bytes.len() <= LINEAR_POLL_BYTES {
        let res = if upper {
            simple_runtime::value::rt_string_to_upper(string)
        } else {
            simple_runtime::value::rt_string_to_lower(string)
        };
        crate::codegen::jit_sandbox::poll_active_deadline();
        return res;
    }
    scratch_reset_and_reserve(bytes.len());
    let mut pos = 0usize;
    while pos < bytes.len() {
        crate::codegen::jit_sandbox::poll_active_deadline();
        let mut end = bytes.len().min(pos + LINEAR_POLL_BYTES);
        // Do not split a multi-byte UTF-8 sequence across chunk boundaries.
        if end < bytes.len() {
            while end > pos && (bytes[end] & 0b1100_0000) == 0b1000_0000 {
                end -= 1;
            }
            if end == pos {
                end = bytes.len().min(pos + LINEAR_POLL_BYTES);
            }
        }
        let chunk = &bytes[pos..end];
        let cow = String::from_utf8_lossy(chunk);
        let mapped = if upper { cow.to_uppercase() } else { cow.to_lowercase() };
        scratch_push_bytes(mapped.as_bytes());
        pos = end;
    }
    let rv = scratch_finish_to_string();
    crate::codegen::jit_sandbox::poll_active_deadline();
    rv
}

extern "C" fn sandbox_rt_string_to_upper(string: RuntimeValue) -> RuntimeValue {
    sandbox_transform_case(string, true)
}

extern "C" fn sandbox_rt_string_to_lower(string: RuntimeValue) -> RuntimeValue {
    sandbox_transform_case(string, false)
}

extern "C" fn sandbox_rt_string_join(array: RuntimeValue, separator: RuntimeValue) -> RuntimeValue {
    crate::codegen::jit_sandbox::poll_active_deadline();
    let arr_len = simple_runtime::value::rt_array_len(array);
    if arr_len <= 0 {
        return simple_runtime::value::rt_string_new(std::ptr::null(), 0);
    }
    let sep_bytes = rv_string_bytes(separator).unwrap_or(&[]);
    scratch_reset_and_reserve((arr_len as usize).min(LINEAR_POLL_BYTES));
    let mut bytes_since_poll = 0usize;
    for i in 0..arr_len {
        if (i as usize) % LINEAR_POLL_ITEMS == 0 {
            crate::codegen::jit_sandbox::poll_active_deadline();
        }
        if i > 0 && !sep_bytes.is_empty() {
            for chunk in sep_bytes.chunks(LINEAR_POLL_BYTES) {
                scratch_push_bytes(chunk);
                bytes_since_poll += chunk.len();
                if bytes_since_poll >= LINEAR_POLL_BYTES {
                    bytes_since_poll = 0;
                    crate::codegen::jit_sandbox::poll_active_deadline();
                }
            }
        }
        let elem = simple_runtime::value::rt_array_get(array, i);
        if elem.heap_type() != Some(simple_runtime::value::HeapObjectType::String) {
            let _hold = simple_runtime::sandbox_exit::hold_raise();
            SANDBOX_SCRATCH.with(|s| *s.borrow_mut() = Vec::new());
            drop(_hold);
            sandbox_raise(TRAP_CODE);
        }
        if let Some(elem_bytes) = rv_string_bytes(elem) {
            for chunk in elem_bytes.chunks(LINEAR_POLL_BYTES) {
                scratch_push_bytes(chunk);
                bytes_since_poll += chunk.len();
                if bytes_since_poll >= LINEAR_POLL_BYTES {
                    bytes_since_poll = 0;
                    crate::codegen::jit_sandbox::poll_active_deadline();
                }
            }
        }
    }
    let rv = scratch_finish_to_string();
    crate::codegen::jit_sandbox::poll_active_deadline();
    rv
}

const SANDBOX_RUNTIME_OVERRIDES: &[(&str, *const u8)] = &[
    ("rt_alloc", sandbox_rt_alloc as *const u8),
    ("rt_struct_alloc", sandbox_rt_struct_alloc as *const u8),
    ("rt_struct_alloc_typed", sandbox_rt_struct_alloc_typed as *const u8),
    ("rt_string_new_literal", sandbox_rt_string_new_literal as *const u8),
    ("rt_string_builder_new", sandbox_rt_string_builder_new as *const u8),
    ("rt_string_builder_push", sandbox_rt_string_builder_push as *const u8),
    ("rt_string_builder_len", sandbox_rt_string_builder_len as *const u8),
    ("rt_string_builder_finish", sandbox_rt_string_builder_finish as *const u8),
    ("rt_string_builder_free", sandbox_rt_string_builder_free as *const u8),
    ("rt_string_find", sandbox_rt_string_find as *const u8),
    ("rt_string_contains", sandbox_rt_string_contains as *const u8),
    ("rt_string_rfind", sandbox_rt_string_rfind as *const u8),
    ("rt_string_index_of", sandbox_rt_string_index_of as *const u8),
    ("rt_string_count", sandbox_rt_string_count as *const u8),
    ("rt_string_find_all", sandbox_rt_string_find_all as *const u8),
    ("rt_string_replace", sandbox_rt_string_replace as *const u8),
    ("rt_string_replace_first", sandbox_rt_string_replace_first as *const u8),
    ("rt_string_repeat", sandbox_rt_string_repeat as *const u8),
    ("rt_string_split", sandbox_rt_string_split as *const u8),
    ("rt_string_split_limit", sandbox_rt_string_split_limit as *const u8),
    ("rt_string_lines", sandbox_rt_string_lines as *const u8),
    ("rt_string_to_upper", sandbox_rt_string_to_upper as *const u8),
    ("rt_string_to_lower", sandbox_rt_string_to_lower as *const u8),
    ("rt_string_join", sandbox_rt_string_join as *const u8),
];

// ---------------------------------------------------------------------------
// JIR linear memory
// ---------------------------------------------------------------------------

pub(crate) const JIR_MEM_CHECK: &str = "__jir_mem_check";
pub(crate) const JIR_MEM_LOAD: &str = "__jir_mem_load";
pub(crate) const JIR_MEM_STORE: &str = "__jir_mem_store";
pub(crate) const JIR_MEM_SIZE: &str = "__jir_mem_size";

/// Helpers that lowered JIR memory instructions call (jit_jir.rs). Every
/// parameter and result is one 64-bit word. Each memory instruction costs one
/// fuel tick, as in the WebAssembly interpreter; a load pays it in its check.
pub(crate) const JIR_MEMORY_HELPERS: &[(&str, *const u8)] = &[
    (JIR_MEM_CHECK, jir_mem_check as *const u8),
    (JIR_MEM_LOAD, jir_mem_load as *const u8),
    (JIR_MEM_STORE, jir_mem_store as *const u8),
    (JIR_MEM_SIZE, jir_mem_size as *const u8),
];

/// Bytes `[address + offset, address + offset + width)` of a memory of `len`
/// bytes, or `None` when the sum overflows or the range ends past `len`.
pub(crate) fn jir_memory_range(len: usize, address: u64, offset: u64, width: u64) -> Option<std::ops::Range<usize>> {
    let start = address.checked_add(offset)?;
    let end = start.checked_add(width)?;
    if end > len as u64 {
        return None;
    }
    // `end <= len`, so both bounds fit in usize.
    Some(start as usize..end as usize)
}

/// Run `f` on one memory of the sandbox whose code is running on this thread.
/// `f` must not leave the sandbox: the instance lock is held.
fn with_jir_memory<R>(memory: i64, f: impl FnOnce(&mut Vec<u8>) -> R) -> Option<R> {
    CURRENT.with(|current| {
        let current = current.borrow();
        let mut inner = lock_unpoisoned(&current.last()?.inner);
        inner.jir_memories.get_mut(&memory).map(f)
    })
}

/// 0 when the access of opcode `op` is in bounds, else the JIR trap code.
extern "C" fn jir_mem_check(memory: i64, address: i64, offset: i64, op: i64) -> i64 {
    crate::codegen::jit_sandbox::tick_active_task();
    let in_bounds = with_jir_memory(memory, |bytes| {
        let (width, _) = super::jit_jir::memory_access_shape(op as u8)?;
        jir_memory_range(bytes.len(), address as u64, offset as u64, width)
    });
    match in_bounds.flatten() {
        Some(_) => 0,
        None => super::jit_jir::TRAP_MEMORY_OUT_OF_BOUNDS,
    }
}

/// The loaded value: integers extended to 64 bits, an f64 as its bits. The
/// lowering checks first; an access that is out of bounds all the same leaves
/// the sandbox here.
extern "C" fn jir_mem_load(memory: i64, address: i64, offset: i64, op: i64) -> i64 {
    use super::jit_jir::*;
    let value = with_jir_memory(memory, |bytes| {
        let op = op as u8;
        let (width, _) = memory_access_shape(op)?;
        let range = jir_memory_range(bytes.len(), address as u64, offset as u64, width)?;
        let mut word = [0u8; 8];
        word[..width as usize].copy_from_slice(bytes.get(range)?);
        let raw = u64::from_le_bytes(word);
        Some(match op {
            OP_I32_LOAD8_S | OP_I64_LOAD8_S => i64::from(raw as i8),
            OP_I32_LOAD16_S | OP_I64_LOAD16_S => i64::from(raw as i16),
            OP_I32_LOAD | OP_I64_LOAD32_S => i64::from(raw as i32),
            _ => raw as i64,
        })
    });
    match value.flatten() {
        Some(value) => value,
        None => sandbox_raise(TRAP_CODE),
    }
}

/// Writes the low bytes of `value`. 0 on success; an access that is out of
/// bounds writes nothing and answers the JIR trap code.
extern "C" fn jir_mem_store(memory: i64, address: i64, offset: i64, op: i64, value: i64) -> i64 {
    crate::codegen::jit_sandbox::tick_active_task();
    let stored = with_jir_memory(memory, |bytes| {
        let (width, _) = super::jit_jir::memory_access_shape(op as u8)?;
        let range = jir_memory_range(bytes.len(), address as u64, offset as u64, width)?;
        bytes
            .get_mut(range)?
            .copy_from_slice(&value.to_le_bytes()[..width as usize]);
        Some(())
    });
    match stored.flatten() {
        Some(()) => 0,
        None => super::jit_jir::TRAP_MEMORY_OUT_OF_BOUNDS,
    }
}

/// Current length in pages.
extern "C" fn jir_mem_size(memory: i64) -> i64 {
    crate::codegen::jit_sandbox::tick_active_task();
    with_jir_memory(memory, |bytes| (bytes.len() / super::jit_jir::JIR_PAGE_BYTES) as i64).unwrap_or(0)
}

/// Give the module `memory` of an idle instance a zero-filled linear memory,
/// charged to the memory budgets. `Ok(Err(_))` when it does not fit in them.
pub(crate) fn sandbox_add_jir_memory(handle: i64, memory: i64, pages: u32) -> Result<Result<(), String>, String> {
    let sandbox = lock_unpoisoned(&SANDBOXES)
        .get(&handle)
        .cloned()
        .ok_or_else(|| format!("rt_jit_compile_ir: invalid JIT handle {handle}"))?;
    charge_jir_memory(handle, &sandbox, memory, pages)
}

fn charge_jir_memory(handle: i64, sandbox: &Sandbox, memory: i64, pages: u32) -> Result<Result<(), String>, String> {
    let bytes = pages as usize * super::jit_jir::JIR_PAGE_BYTES;
    let charge = bytes as i64;
    let mut inner = lock_unpoisoned(&sandbox.inner);
    // A cleanup on another thread since the lookup has taken the JIT and settled
    // the charges; nothing would release a charge made now.
    if inner.jit.is_none() {
        return Err(format!("rt_jit_compile_ir: sandbox handle {handle} has no JIT"));
    }
    // A memory that uses up a budget leaves no call anything to run with, so it
    // is refused here and not at each call.
    if charge > 0 && inner.memory_bytes > 0 && charge >= inner.memory_bytes.saturating_sub(inner.memory_charged) {
        return Ok(Err(format!("{pages} memory page(s) leave nothing of the sandbox memory budget")));
    }
    let order = std::sync::atomic::Ordering::Relaxed;
    let process_limit = PROCESS_MEMORY_LIMIT.load(order);
    let process_charged = PROCESS_MEMORY_CHARGED.fetch_add(charge, order);
    if charge > 0 && process_limit > 0 && charge >= process_limit.saturating_sub(process_charged) {
        PROCESS_MEMORY_CHARGED.fetch_sub(charge, order);
        return Ok(Err(format!("{pages} memory page(s) leave nothing of the process memory budget")));
    }
    let mut data = Vec::new();
    if data.try_reserve_exact(bytes).is_err() {
        PROCESS_MEMORY_CHARGED.fetch_sub(charge, order);
        return Ok(Err(format!("{pages} memory page(s) could not be allocated")));
    }
    data.resize(bytes, 0u8);
    inner.memory_charged = inner.memory_charged.saturating_add(charge);
    inner.jir_memories.insert(memory, data);
    Ok(Ok(()))
}

/// The linear memories of an instance, in compile order.
#[cfg(test)]
pub(crate) fn jir_memory_snapshot(handle: i64) -> Vec<Vec<u8>> {
    let sandbox = lock_unpoisoned(&SANDBOXES).get(&handle).cloned().expect("sandbox");
    let inner = lock_unpoisoned(&sandbox.inner);
    let mut memories: Vec<(&i64, &Vec<u8>)> = inner.jir_memories.iter().collect();
    memories.sort();
    memories.into_iter().map(|(_, bytes)| bytes.clone()).collect()
}

/// Look a new handle up, clean it up, then charge a memory of `pages` to it, as
/// two racing threads would. Whether that was refused, and what it left charged.
#[cfg(test)]
pub(crate) fn charge_after_cleanup(pages: u32) -> (bool, i64) {
    let Ok(Value::Int(handle)) = rt_jit_sandbox_create(&[Value::text("")]) else {
        panic!("expected sandbox handle");
    };
    let sandbox = lock_unpoisoned(&SANDBOXES).get(&handle).cloned().expect("sandbox");
    rt_jit_sandbox_cleanup(&[Value::Int(handle)]).expect("cleanup");
    let refused = charge_jir_memory(handle, &sandbox, 0, pages).is_err();
    let inner = lock_unpoisoned(&sandbox.inner);
    (refused, inner.memory_charged + inner.jir_memories.len() as i64)
}

/// Overwrite the only linear memory of an instance.
#[cfg(test)]
pub(crate) fn jir_memory_fill(handle: i64, data: &[u8]) {
    let sandbox = lock_unpoisoned(&SANDBOXES).get(&handle).cloned().expect("sandbox");
    let mut inner = lock_unpoisoned(&sandbox.inner);
    for bytes in inner.jir_memories.values_mut() {
        bytes.copy_from_slice(data);
    }
}

/// Undo `sandbox_add_jir_memory` for a module that did not compile.
pub(crate) fn sandbox_drop_jir_memory(handle: i64, memory: i64) {
    let Some(sandbox) = lock_unpoisoned(&SANDBOXES).get(&handle).cloned() else {
        return;
    };
    let mut inner = lock_unpoisoned(&sandbox.inner);
    if let Some(data) = inner.jir_memories.remove(&memory) {
        let charge = data.len() as i64;
        inner.memory_charged = inner.memory_charged.saturating_sub(charge);
        PROCESS_MEMORY_CHARGED.fetch_sub(charge, std::sync::atomic::Ordering::Relaxed);
    }
}

// ---------------------------------------------------------------------------
// Host function thunks
// ---------------------------------------------------------------------------

/// Restores compiled-mode scope and session heap even if the calling host
/// interpreter function unwinds via a Rust panic.
struct HostCallGuard<'a> {
    sandbox: &'a Sandbox,
    host_scope: Option<crate::codegen::jit_sandbox::CompiledScope>,
}

impl Drop for HostCallGuard<'_> {
    fn drop(&mut self) {
        if let Some(scope) = self.host_scope.take() {
            crate::codegen::jit_sandbox::leave_compiled(scope);
        }
        let (mine, frame) = {
            let mut inner = lock_unpoisoned(&self.sandbox.inner);
            let frame = ActiveNonTransient {
                raw_allocs: std::mem::take(&mut inner.raw_allocs),
                raw_bytes_base: inner.raw_bytes_live,
                raw_bytes_live: inner.raw_bytes_live,
                string_builders: std::mem::take(&mut inner.string_builders),
                literal_cache: std::mem::take(&mut inner.literal_cache),
            };
            (inner.heap.take(), frame)
        };
        let outer = simple_runtime::value::sandbox_heap_swap(mine);
        let _ = OUTER_HEAPS.try_with(|heaps| heaps.borrow_mut().push(outer));
        let _ = ACTIVE_NON_TRANSIENT.try_with(|stack| stack.borrow_mut().push(frame));
    }
}

fn host_jit_arg_kind_to_kind(kind: crate::codegen::jit_sandbox::HostJitArgKind) -> Kind {
    use crate::codegen::jit_sandbox::HostJitArgKind;
    match kind {
        HostJitArgKind::Int => Kind::Int,
        HostJitArgKind::Float => Kind::Float,
        HostJitArgKind::Bool => Kind::Bool,
        HostJitArgKind::Text => Kind::Text,
        HostJitArgKind::Void => Kind::Void,
        HostJitArgKind::Any => Kind::Any,
        HostJitArgKind::Unsupported => Kind::Unsupported,
    }
}

/// Call a host function compiled into the active Cranelift `JitCompiler`
/// (`simple run` hybrid JIT). Must be called while `HostCallGuard` has swapped
/// back to the host heap and disarmed sandbox fault/budget scopes.
fn call_compiled_host_jit_fn(
    name: &str,
    entry: &crate::codegen::jit_sandbox::HostJitFnEntry,
    args: &[Value],
) -> Result<Value, CompileError> {
    if entry.params.len() != args.len() || args.len() > MAX_ARGS {
        return Err(CompileError::runtime(format!(
            "host function '{name}' expects {} argument(s), got {}",
            entry.params.len(),
            args.len()
        )));
    }
    let ret_kind = host_jit_arg_kind_to_kind(entry.ret);
    if ret_kind == Kind::Unsupported {
        return Err(CompileError::runtime(format!(
            "host function '{name}' returns an unsupported boundary type"
        )));
    }
    let mut raw_args = [0i64; MAX_ARGS];
    for (idx, (val, param_kind)) in args.iter().zip(entry.params.iter()).enumerate() {
        let kind = host_jit_arg_kind_to_kind(*param_kind);
        if matches!(kind, Kind::Unsupported | Kind::Void) {
            return Err(CompileError::runtime(format!(
                "host function '{name}': parameter {idx} has unsupported boundary type"
            )));
        }
        raw_args[idx] = value_to_raw(val, kind)
            .map_err(|msg| CompileError::runtime(format!("host function '{name}': parameter {idx}: {msg}")))?;
    }
    let p = entry.ptr;
    // SAFETY: `entry` was published by `JitCompiler::finalize_and_publish` with
    // `entry.params.len()` uniform I64 arguments and one I64 return word.
    let raw_ret: i64 = unsafe {
        match args.len() {
            0 => (std::mem::transmute::<usize, extern "C" fn() -> i64>(p))(),
            1 => (std::mem::transmute::<usize, extern "C" fn(i64) -> i64>(p))(raw_args[0]),
            2 => (std::mem::transmute::<usize, extern "C" fn(i64, i64) -> i64>(p))(raw_args[0], raw_args[1]),
            3 => (std::mem::transmute::<usize, extern "C" fn(i64, i64, i64) -> i64>(p))(
                raw_args[0], raw_args[1], raw_args[2],
            ),
            4 => (std::mem::transmute::<usize, extern "C" fn(i64, i64, i64, i64) -> i64>(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3],
            ),
            5 => (std::mem::transmute::<usize, extern "C" fn(i64, i64, i64, i64, i64) -> i64>(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4],
            ),
            6 => (std::mem::transmute::<usize, extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64>(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5],
            ),
            7 => (std::mem::transmute::<usize, extern "C" fn(i64, i64, i64, i64, i64, i64, i64) -> i64>(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6],
            ),
            8 => (std::mem::transmute::<usize, extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64) -> i64>(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6], raw_args[7],
            ),
            9 => (std::mem::transmute::<
                usize,
                extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64,
            >(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6], raw_args[7],
                raw_args[8],
            ),
            10 => (std::mem::transmute::<
                usize,
                extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64,
            >(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6], raw_args[7],
                raw_args[8], raw_args[9],
            ),
            11 => (std::mem::transmute::<
                usize,
                extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64,
            >(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6], raw_args[7],
                raw_args[8], raw_args[9], raw_args[10],
            ),
            12 => (std::mem::transmute::<
                usize,
                extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64,
            >(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6], raw_args[7],
                raw_args[8], raw_args[9], raw_args[10], raw_args[11],
            ),
            13 => (std::mem::transmute::<
                usize,
                extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64,
            >(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6], raw_args[7],
                raw_args[8], raw_args[9], raw_args[10], raw_args[11], raw_args[12],
            ),
            14 => (std::mem::transmute::<
                usize,
                extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64,
            >(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6], raw_args[7],
                raw_args[8], raw_args[9], raw_args[10], raw_args[11], raw_args[12], raw_args[13],
            ),
            15 => (std::mem::transmute::<
                usize,
                extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64,
            >(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6], raw_args[7],
                raw_args[8], raw_args[9], raw_args[10], raw_args[11], raw_args[12], raw_args[13], raw_args[14],
            ),
            16 => (std::mem::transmute::<
                usize,
                extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64,
            >(p))(
                raw_args[0], raw_args[1], raw_args[2], raw_args[3], raw_args[4], raw_args[5], raw_args[6], raw_args[7],
                raw_args[8], raw_args[9], raw_args[10], raw_args[11], raw_args[12], raw_args[13], raw_args[14],
                raw_args[15],
            ),
            _ => unreachable!(),
        }
    };
    raw_to_value_checked(raw_ret, ret_kind).map_err(|msg| CompileError::runtime(format!("host function '{name}': {msg}")))
}

/// Temporarily clears `HOST_CONTEXT` while an interpreted host callback runs so
/// any nested JIT -> `rt_interp_call("rt_jit_sandbox_invoke")` ->
/// `rt_jit_sandbox_invoke_from_jit` re-entry cannot alias the live `&mut`
/// borrows held by `exec_function_with_value_args`.
struct ClearHostContextGuard {
    previous: *const HostContext,
}

impl ClearHostContextGuard {
    fn new() -> Self {
        Self {
            previous: HOST_CONTEXT.with(|c| c.replace(std::ptr::null())),
        }
    }
}

impl Drop for ClearHostContextGuard {
    fn drop(&mut self) {
        let _ = HOST_CONTEXT.try_with(|c| c.set(self.previous));
    }
}

/// What a host call produced: the raw return word, or a trap code after every
/// owned value has been dropped (raising skips this frame).
fn host_dispatch(slot: usize, raw: [i64; MAX_ARGS]) -> Result<i64, i64> {
    let sandbox = CURRENT.with(|c| c.borrow().last().cloned()).ok_or(TRAP_HOST)?;
    let name = sandbox.host_names.get(slot).cloned().ok_or(TRAP_HOST)?;
    let sig = {
        let inner = lock_unpoisoned(&sandbox.inner);
        inner.host_sigs.get(slot).cloned().flatten()
    };
    let fail = |message: String| -> i64 {
        lock_unpoisoned(&sandbox.inner).error = message;
        TRAP_HOST
    };
    let Some(sig) = sig else {
        return Err(fail(format!("host function '{name}' has no declared signature")));
    };
    let ctx = HOST_CONTEXT.with(|c| c.get());
    let mut args = Vec::with_capacity(sig.params.len());
    for (index, kind) in sig.params.iter().enumerate() {
        match raw_to_value_checked(raw[index], *kind) {
            Ok(value) => args.push(value),
            Err(reason) => {
                return Err(fail(format!("host function '{name}': argument {index}: {reason}")));
            }
        }
    }
    // The host function runs outside the sandbox: its allocations belong to
    // the host (the session heap the instance heap replaced goes back in; the
    // instance heap waits in `inner` for a nested call of this instance),
    // and the heap guard must not unwind through its frames.
    let outer = OUTER_HEAPS.with(|heaps| heaps.borrow_mut().pop()).flatten();
    let mine = simple_runtime::value::sandbox_heap_swap(outer);
    let active_nt = ACTIVE_NON_TRANSIENT.with(|stack| stack.borrow_mut().pop());
    let c_raw_delta = active_nt
        .as_ref()
        .map_or(0, |f| f.raw_bytes_live.saturating_sub(f.raw_bytes_base));
    {
        let mut inner = lock_unpoisoned(&sandbox.inner);
        inner.heap = mine;
        if let Some(nt) = active_nt {
            inner.raw_allocs = nt.raw_allocs;
            inner.raw_bytes_live = nt.raw_bytes_live;
            inner.string_builders = nt.string_builders;
            inner.literal_cache = nt.literal_cache;
            if c_raw_delta > 0 {
                inner.memory_charged = inner.memory_charged.saturating_add(c_raw_delta as i64);
                PROCESS_MEMORY_CHARGED.fetch_add(c_raw_delta as i64, std::sync::atomic::Ordering::Relaxed);
            }
        }
    }
    let guard = HostCallGuard {
        sandbox: &sandbox,
        host_scope: Some(crate::codegen::jit_sandbox::suspend_compiled()),
    };
    let interp_fn = if !ctx.is_null() {
        // SAFETY: `ctx` points at the `HostContext` of an enclosing pure-interpreter
        // `rt_jit_sandbox_invoke` frame on this thread.
        unsafe { (*(*ctx).functions).get(&name).cloned() }
    } else {
        None
    };
    let result = if let Some(function) = interp_fn {
        let _clear_host_ctx = ClearHostContextGuard::new();
        // SAFETY: `_clear_host_ctx` nulled `HOST_CONTEXT` for the duration of
        // `exec_function_with_value_args`, preventing nested `rt_jit_sandbox_invoke_from_jit`
        // calls from aliasing `&mut *ctx.env`, `&mut *ctx.functions`, or `&mut *ctx.classes`.
        unsafe {
            let ctx = &*ctx;
            crate::interpreter::exec_function_with_value_args(
                &function,
                &args,
                &mut *ctx.env,
                &mut *ctx.functions,
                &mut *ctx.classes,
                &*ctx.enums,
                &*ctx.impl_methods,
            )
        }
    } else if let Some(entry) = crate::codegen::jit_sandbox::lookup_active_host_jit_fn(&name) {
        call_compiled_host_jit_fn(&name, &entry, &args)
    } else if let Some(spliced) = crate::interpreter_sffi::try_call_spliced_interp_function(&name, &args) {
        spliced
    } else if ctx.is_null() && !crate::codegen::jit_sandbox::has_active_host_jit() {
        Err(CompileError::runtime(format!(
            "host function '{name}' called outside rt_jit_sandbox_invoke"
        )))
    } else {
        Err(CompileError::runtime(format!(
            "host function '{name}' is not defined in the calling interpreter"
        )))
    };
    drop(guard);
    match result {
        Ok(value) => {
            value_to_raw(&value, sig.ret).map_err(|message| fail(format!("host function '{name}': {message}")))
        }
        Err(error) => Err(fail(format!("host function '{name}' failed: {error}"))),
    }
}

#[allow(clippy::too_many_arguments)]
extern "C" fn host_thunk<const SLOT: usize>(
    a0: i64,
    a1: i64,
    a2: i64,
    a3: i64,
    a4: i64,
    a5: i64,
    a6: i64,
    a7: i64,
    a8: i64,
    a9: i64,
    a10: i64,
    a11: i64,
    a12: i64,
    a13: i64,
    a14: i64,
    a15: i64,
) -> i64 {
    match host_dispatch(
        SLOT,
        [
            a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
        ],
    ) {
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
        64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95
        96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 114 115 116 117 118 119 120 121 122 123 124 125 126 127
        128 129 130 131 132 133 134 135 136 137 138 139 140 141 142 143 144 145 146 147 148 149 150 151 152 153 154 155 156 157 158 159
        160 161 162 163 164 165 166 167 168 169 170 171 172 173 174 175 176 177 178 179 180 181 182 183 184 185 186 187 188 189 190 191
        192 193 194 195 196 197 198 199 200 201 202 203 204 205 206 207 208 209 210 211 212 213 214 215 216 217 218 219 220 221 222 223
        224 225 226 227 228 229 230 231 232 233 234 235 236 237 238 239 240 241 242 243 244 245 246 247 248 249 250 251 252 253 254 255
    );
    table[slot]
}

// ---------------------------------------------------------------------------
// Marshalling
// ---------------------------------------------------------------------------

/// Deepest value that crosses out of a sandbox; anything deeper is refused
/// instead of recursing past the host stack while it is copied.
const MAX_VALUE_DEPTH: usize = 1024;

/// Validate a runtime string's bytes with `std::str::from_utf8` before exposing
/// it to the host, refusing invalid UTF-8 instead of silently yielding `nil`/`""`.
fn raw_text_to_value(raw: i64) -> Result<Value, String> {
    let rv = RuntimeValue::from_raw(raw as u64);
    let len = simple_runtime::value::rt_string_len(rv);
    if len < 0 {
        return Err("value is not a text object".to_string());
    }
    if len == 0 {
        return Ok(Value::text(String::new()));
    }
    let data = simple_runtime::value::rt_string_data(rv);
    if data.is_null() {
        return Ok(Value::text(String::new()));
    }
    // SAFETY: `rt_string_len` validated `rv` is a heap string with `len` bytes at `data`.
    let slice = unsafe { std::slice::from_raw_parts(data, len as usize) };
    match std::str::from_utf8(slice) {
        Ok(s) => Ok(Value::text(s.to_string())),
        Err(_) => Err("invalid UTF-8 in text value".to_string()),
    }
}

/// Copy a raw word of compiled code into a host value, rejecting invalid UTF-8
/// text and values nested deeper than `MAX_VALUE_DEPTH`.
fn raw_to_value_checked(raw: i64, kind: Kind) -> Result<Value, String> {
    match kind {
        Kind::Int => Ok(Value::Int(raw)),
        Kind::Float => Ok(Value::Float(f64::from_bits(raw as u64))),
        Kind::JirI32 => Ok(Value::Int((raw as i32) as i64)),
        Kind::JirF64 => Ok(Value::Float(f64::from_bits(raw as u64))),
        Kind::Bool => Ok(Value::Bool(raw & 0xff != 0)),
        Kind::Text => raw_text_to_value(raw),
        Kind::Any => runtime_to_value_bounded(RuntimeValue::from_raw(raw as u64), MAX_VALUE_DEPTH)
            .ok_or_else(|| format!("value nests deeper than {MAX_VALUE_DEPTH} levels")),
        Kind::Void | Kind::Unsupported => Ok(Value::Nil),
    }
}

#[cfg(test)]
fn raw_to_value(raw: i64, kind: Kind) -> Option<Value> {
    raw_to_value_checked(raw, kind).ok()
}

fn validate_any_iter<'a>(items: impl Iterator<Item = &'a Value>, depth: usize) -> Result<(), String> {
    for item in items {
        validate_any_value(item, depth + 1)?;
    }
    Ok(())
}

fn validate_any_value(value: &Value, depth: usize) -> Result<(), String> {
    if depth >= MAX_VALUE_DEPTH {
        return Err(format!("value nests deeper than {MAX_VALUE_DEPTH} levels"));
    }
    match value {
        Value::Int(_)
        | Value::UInt { .. }
        | Value::Float(_)
        | Value::Float32(_)
        | Value::Bool(_)
        | Value::Str(_)
        | Value::Symbol(_)
        | Value::Nil
        | Value::ByteArray(_)
        | Value::FrozenByteArray(_) => Ok(()),
        Value::Array(items) | Value::FrozenArray(items) => validate_any_iter(items.iter(), depth),
        Value::Tuple(items) => validate_any_iter(items.iter(), depth),
        Value::FixedSizeArray { data, .. } => validate_any_iter(data.iter(), depth),
        Value::LabeledTuple { values, .. } => validate_any_iter(values.iter(), depth),
        Value::Dict(map) | Value::FrozenDict(map) => validate_any_iter(map.values(), depth),
        _ => Err("value does not match the declared Any type".to_string()),
    }
}

fn value_to_raw(value: &Value, kind: Kind) -> Result<i64, String> {
    match (kind, value) {
        (Kind::Void, _) => Ok(0),
        (Kind::Int, Value::Int(v)) => Ok(*v),
        (Kind::Int, Value::Bool(v)) => Ok(*v as i64),
        (Kind::Float, Value::Float(v)) => Ok(v.to_bits() as i64),
        (Kind::JirI32, Value::Int(v)) => Ok((*v as i32) as i64),
        (Kind::JirF64, Value::Float(v)) => Ok(v.to_bits() as i64),
        (Kind::Bool, Value::Bool(v)) => Ok(*v as i64),
        (Kind::Bool, Value::Int(v)) => Ok((*v != 0) as i64),
        (Kind::Text, Value::Str(_)) => Ok(value_to_runtime(value).to_raw() as i64),
        (Kind::Any, _) => {
            validate_any_value(value, 0)?;
            Ok(value_to_runtime(value).to_raw() as i64)
        }
        (kind, _) => Err(format!("value does not match the declared {kind:?} type")),
    }
}

fn staged_to_raw(arg: &StagedArg, kind: Kind) -> Result<i64, String> {
    match (arg, kind) {
        (StagedArg::Int(v), Kind::JirF64) => Ok(*v),
        (StagedArg::Int(v), _) => value_to_raw(&Value::Int(*v), kind),
        (StagedArg::Float(v), Kind::Float) | (StagedArg::Float(v), Kind::JirF64) => Ok(v.to_bits() as i64),
        (StagedArg::Float(v), Kind::Any) => value_to_raw(&Value::Float(*v), kind),
        (StagedArg::Float(_), _) => Err(format!("value does not match the declared {kind:?} type")),
        (StagedArg::Bool(v), _) => value_to_raw(&Value::Bool(*v), kind),
        (StagedArg::Text(v), Kind::Text) => {
            Ok(simple_runtime::value::rt_string_new(v.as_ptr(), v.len() as u64).to_raw() as i64)
        }
        (StagedArg::Text(v), _) => value_to_raw(&Value::text(v.clone()), kind),
        (StagedArg::Any(v), Kind::JirF64) => match v {
            Value::Float(f) => Ok(f.to_bits() as i64),
            Value::Int(i) => Ok(*i),
            _ => Err("value does not match the declared JirF64 type".to_string()),
        },
        (StagedArg::Any(v), _) => value_to_raw(v, kind),
    }
}

// ---------------------------------------------------------------------------
// Compile-time policy
// ---------------------------------------------------------------------------

struct ImportSpec {
    native: HashSet<String>,
    host: Vec<String>,
    jir_imports: HashMap<u32, JirImportTarget>,
}

fn is_valid_ident(name: &str) -> bool {
    !name.is_empty()
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !name.starts_with(|c: char| c.is_ascii_digit())
}

/// Parse the allow-list: names separated by commas or whitespace. `name` is a
/// native runtime symbol; `host:name` is a host function; `jir:<op_id>=<target>`
/// binds a JIR `SECTION_IMPORTS` `op_id` to `host:name` or a native runtime symbol.
fn parse_imports(spec: &str) -> Result<ImportSpec, String> {
    let mut native = HashSet::new();
    let mut host = Vec::new();
    let mut jir_imports: HashMap<u32, JirImportTarget> = HashMap::new();
    for entry in spec
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|e| !e.is_empty())
    {
        if let Some(rest) = entry.strip_prefix("jir:") {
            let Some((op_raw, target)) = rest.split_once('=') else {
                return Err(format!("invalid jir import allow-list entry '{entry}'"));
            };
            if op_raw.is_empty() || !op_raw.bytes().all(|b| b.is_ascii_digit()) {
                return Err(format!("invalid jir op_id in allow-list entry '{entry}'"));
            }
            let op_id: u32 = op_raw
                .parse()
                .map_err(|_| format!("invalid jir op_id '{op_raw}' in '{entry}'"))?;
            if jir_imports.contains_key(&op_id) {
                return Err(format!("duplicate jir import binding for op_id {op_id}"));
            }
            if let Some(host_name) = target.strip_prefix("host:") {
                if !is_valid_ident(host_name) {
                    return Err(format!("invalid host target '{target}' in '{entry}'"));
                }
                let slot = if let Some(idx) = host.iter().position(|h| h == host_name) {
                    idx
                } else {
                    host.push(host_name.to_string());
                    host.len() - 1
                };
                jir_imports.insert(
                    op_id,
                    JirImportTarget::Host {
                        slot,
                        name: host_name.to_string(),
                    },
                );
            } else {
                if !is_valid_ident(target) {
                    return Err(format!("invalid native target '{target}' in '{entry}'"));
                }
                if FATAL_RUNTIME.contains(&target) {
                    return Err(format!("'{target}' is fatal runtime and cannot be bound by jir import"));
                }
                native.insert(target.to_string());
                jir_imports.insert(op_id, JirImportTarget::Native(target.to_string()));
            }
            continue;
        }
        let (is_host, name) = match entry.strip_prefix("host:") {
            Some(name) => (true, name),
            None => (false, entry),
        };
        if !is_valid_ident(name) {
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
    Ok(ImportSpec {
        native,
        host,
        jir_imports,
    })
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
        MirInst::Call { target, .. } if target.name() == "rt_actor_spawn" => "actor operation",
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
            || JIR_MEMORY_HELPERS.iter().any(|(helper, _)| *helper == name)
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

fn build_sandbox_jit(
    native_allowed: &HashSet<String>,
    host_names: &[String],
    allow_all_native: bool,
    state_addr: i64,
) -> Result<JitCompiler, String> {
    let provider = default_runtime_provider();
    let mut host_symbols: Vec<(String, *const u8)> = host_names
        .iter()
        .enumerate()
        .map(|(slot, name)| (name.clone(), host_thunk_address(slot)))
        .collect();
    let native = native_allowed.clone();
    let mut overridden: HashSet<String> = host_names.iter().cloned().collect();
    for name in FATAL_RUNTIME {
        if !native.contains(*name) && overridden.insert((*name).to_string()) {
            host_symbols.push(((*name).to_string(), sandbox_fatal_runtime as *const u8));
        }
    }
    for &(name, ptr) in SANDBOX_RUNTIME_OVERRIDES.iter().chain(JIR_MEMORY_HELPERS) {
        if overridden.insert(name.to_string()) {
            host_symbols.push((name.to_string(), ptr));
        }
    }
    if (allow_all_native || native.contains("rt_free")) && overridden.insert("rt_free".to_string()) {
        host_symbols.push(("rt_free".to_string(), sandbox_rt_free as *const u8));
    }
    let allowed = move |name: &str| {
        !overridden.contains(name) && (allow_all_native || native.contains(name) || is_language_runtime(name))
    };
    JitCompiler::new_sandboxed(
        provider,
        &allowed,
        &host_symbols,
        sandbox_denied_import as *const u8,
        state_addr,
    )
    .map_err(|e| format!("JIT init: {e}"))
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
    let mut mir = lower_to_mir_sandbox(&hir_module).map_err(|e| keep(format!("mir: {e:?}")))?;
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
                "sandbox: host function '{name}' may only use i64, f64, bool, text and any in its signature"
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
        let mut inner = lock_unpoisoned(&sandbox.inner);
        if inner.source_compiled {
            return Err("sandbox: a module is already compiled in this instance".to_string());
        }
        if inner.depth != 0 {
            return Err("sandbox: cannot compile while a call is running".to_string());
        }
        inner.jit.take().ok_or("sandbox: instance has no JIT")?
    };
    let outcome = run_guarded(|| compile_pipeline(sandbox, source, allow_all_native, &mut jit));
    let panic = crate::codegen::jit_sandbox::take_panic_message();
    let mut inner = lock_unpoisoned(&sandbox.inner);
    match outcome {
        Ok(Ok(module)) => {
            inner.jit = Some(jit);
            for (k, v) in module.functions {
                inner.functions.insert(k, v);
            }
            if inner.host_sigs.len() < module.host_sigs.len() {
                inner.host_sigs.resize(module.host_sigs.len(), None);
            }
            for (slot, sig) in module.host_sigs.into_iter().enumerate() {
                if let Some(s) = sig {
                    inner.host_sigs[slot] = Some(s);
                }
            }
            inner.module_init = module.module_init;
            inner.module_init_ran = false;
            inner.source_compiled = true;
            inner.compiled = true;
            Ok(module.imports)
        }
        Ok(Err((message, drop_jit))) => {
            if drop_jit {
                // SAFETY: `jit` failed compilation/import-check and published no live caller pointers.
                drop(inner);
                unsafe { jit.free_memory() };
            } else {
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
    let jit = build_sandbox_jit(&spec.native, &spec.host, allow_all_native, state_addr)?;

    let host_count = spec.host.len();
    let sandbox = Arc::new(Sandbox {
        state,
        native_allowed: spec.native,
        host_names: spec.host,
        jir_imports: spec.jir_imports,
        inner: Mutex::new(Inner {
            jit: Some(jit),
            host_sigs: vec![None; host_count],
            steps: DEFAULT_STEPS,
            memory_bytes: DEFAULT_MEMORY_BYTES,
            ..Inner::default()
        }),
    });
    let handle = {
        let mut next = lock_unpoisoned(&NEXT_HANDLE);
        let handle = *next;
        *next += 1;
        handle
    };
    lock_unpoisoned(&SANDBOXES).insert(handle, sandbox);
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
    #[cfg(target_os = "windows")]
    // SAFETY: kernel32 GetCurrentThreadStackLimits writes the calling thread's
    // reserved stack range [low, high) into two local usize variables.
    unsafe {
        #[link(name = "kernel32")]
        extern "system" {
            fn GetCurrentThreadStackLimits(low_limit: *mut usize, high_limit: *mut usize);
        }
        let mut low: usize = 0;
        let mut high: usize = 0;
        GetCurrentThreadStackLimits(&mut low, &mut high);
        (low != 0 && high > low).then_some(low as u64)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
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

/// Enter compiled sandbox code. Simple's Cranelift backend lowers every
/// parameter and return (including `f64`, bitcast as raw IEEE-754 bits) as
/// an `i64` word (`codegen/shared.rs`), so one integer-class trampoline covers
/// all combinations of `i64`/`f64`/`bool`/`text`/`any`.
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
        // The exit skipped every `HoldRaise` drop below this frame, and any
        // linear runtime scratch buffer in flight must be reclaimed now.
        simple_runtime::sandbox_exit::restore_hold(hold);
        let _ = SANDBOX_SCRATCH.try_with(|s| {
            *s.borrow_mut() = Vec::new();
        });
    }
    crate::codegen::jit_sandbox::leave_compiled(scope);
    (result, trap)
}

fn call_error(inner: &mut Inner, message: String) -> i64 {
    inner.error = message;
    STATUS_CALL_ERROR
}

/// Restores `CURRENT`, `HOST_CONTEXT`, `OUTER_HEAPS`, `inner.heap`,
/// `inner.depth`, and `inner.owner` if `invoke` exits early or unwinds.
struct InvokeGuard<'a> {
    sandbox: &'a Arc<Sandbox>,
    pushed_current: bool,
    previous_host: Option<*const HostContext>,
    heap_active: bool,
}

impl Drop for InvokeGuard<'_> {
    fn drop(&mut self) {
        if let Some(prev) = self.previous_host.take() {
            let _ = HOST_CONTEXT.try_with(|c| c.set(prev));
        }
        if self.pushed_current {
            self.pushed_current = false;
            let _ = CURRENT.try_with(|c| {
                c.borrow_mut().pop();
            });
        }
        if self.heap_active {
            self.heap_active = false;
            let outer = OUTER_HEAPS.try_with(|heaps| heaps.borrow_mut().pop()).ok().flatten().flatten();
            let heap = simple_runtime::value::sandbox_heap_swap(outer);
            let active_nt = ACTIVE_NON_TRANSIENT
                .try_with(|stack| stack.borrow_mut().pop())
                .ok()
                .flatten();
            let c_raw_delta = active_nt
                .as_ref()
                .map_or(0, |f| f.raw_bytes_live.saturating_sub(f.raw_bytes_base));
            let mut inner = lock_unpoisoned(&self.sandbox.inner);
            inner.depth = inner.depth.saturating_sub(1);
            inner.heap = heap;
            if let Some(nt) = active_nt {
                inner.raw_allocs = nt.raw_allocs;
                inner.raw_bytes_live = nt.raw_bytes_live;
                inner.string_builders = nt.string_builders;
                inner.literal_cache = nt.literal_cache;
                if c_raw_delta > 0 {
                    inner.memory_charged = inner.memory_charged.saturating_add(c_raw_delta as i64);
                    PROCESS_MEMORY_CHARGED.fetch_add(c_raw_delta as i64, std::sync::atomic::Ordering::Relaxed);
                }
            }
            if inner.depth == 0 {
                inner.owner = None;
            }
        }
    }
}

/// Run `name` with the staged arguments. Returns the status code.
fn invoke(sandbox: &Arc<Sandbox>, name: &str, host: *const HostContext) -> i64 {
    let here = &sandbox as *const _ as u64;
    let (function, argv, init, top_level, steps, task_micros, memory_bytes, memory_exhausted) = {
        let mut inner = lock_unpoisoned(&sandbox.inner);
        let staged = std::mem::take(&mut inner.staged);
        inner.result_int = 0;
        inner.result_float = 0.0;
        inner.result_text.clear();
        inner.result_any = None;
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
        let active_nt = ActiveNonTransient {
            raw_allocs: std::mem::take(&mut inner.raw_allocs),
            raw_bytes_base: inner.raw_bytes_live,
            raw_bytes_live: inner.raw_bytes_live,
            string_builders: std::mem::take(&mut inner.string_builders),
            literal_cache: std::mem::take(&mut inner.literal_cache),
        };
        ACTIVE_NON_TRANSIENT.with(|stack| stack.borrow_mut().push(active_nt));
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

    let mut guard = InvokeGuard {
        sandbox,
        pushed_current: false,
        previous_host: None,
        heap_active: true,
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
        guard.pushed_current = true;
        guard.previous_host = Some(HOST_CONTEXT.with(|c| c.replace(host)));
        if let Some(init) = init {
            status = enter(sandbox, init, &[]).1;
            init_failed = status != 0;
        }
        if status == 0 {
            (result, status) = enter(sandbox, function.ptr, &argv);
        }
        panic = crate::codegen::jit_sandbox::take_panic_message();
        if let Some(prev) = guard.previous_host.take() {
            HOST_CONTEXT.with(|c| c.set(prev));
        }
        guard.pushed_current = false;
        CURRENT.with(|c| {
            c.borrow_mut().pop();
        });
    }

    let mut decode_error: Option<String> = None;
    let returned = if status == 0 {
        match function.sig.ret {
            Kind::Text | Kind::Any => match raw_to_value_checked(result, function.sig.ret) {
                Ok(value) => Some(value),
                Err(message) => {
                    status = if function.sig.ret == Kind::Text { TRAP_CODE } else { TRAP_STACK };
                    decode_error = Some(if function.sig.ret == Kind::Text {
                        message
                    } else {
                        format!("result nests deeper than {MAX_VALUE_DEPTH} levels")
                    });
                    None
                }
            },
            Kind::Bool => Some(Value::Bool(result & 0xff != 0)),
            Kind::Int => Some(Value::Int(result)),
            Kind::Float => Some(Value::Float(f64::from_bits(result as u64))),
            Kind::JirI32 => Some(Value::Int((result as i32) as i64)),
            Kind::JirF64 => Some(Value::Int(result)),
            Kind::Void | Kind::Unsupported => None,
        }
    } else {
        None
    };
    drop(guard);
    let mut inner = lock_unpoisoned(&sandbox.inner);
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
        Some(value) => {
            match &value {
                Value::Int(v) => inner.result_int = *v,
                Value::Float(v) => inner.result_float = *v,
                Value::Bool(v) => inner.result_int = *v as i64,
                Value::Str(text) => inner.result_text = text.as_str().to_string(),
                _ => {}
            }
            inner.result_any = Some(value);
        }
        None => {}
    }
    if let Some(message) = decode_error {
        inner.error = message;
    }
    if status != 0 && inner.error.is_empty() {
        inner.error = status_message(status).to_string();
    }
    status
}

// ---------------------------------------------------------------------------
// JIR v1 sandbox bridge (called by jit_jir.rs)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub(crate) struct SandboxJirCompiled {
    pub fn_ptrs: Vec<usize>,
    pub reader_ptrs: Vec<Option<usize>>,
    pub trap_take_ptr: usize,
}

fn jir_type_to_kind(code: u8) -> Kind {
    match code {
        1 => Kind::JirI32, // TYPE_I32
        2 => Kind::Int,    // TYPE_I64
        4 => Kind::JirF64, // TYPE_F64
        5 => Kind::Bool,   // TYPE_BOOL
        9 => Kind::Void,   // TYPE_UNIT
        _ => Kind::Unsupported,
    }
}

fn kind_compatible(a: Kind, b: Kind) -> bool {
    a == b
}

pub(crate) fn is_sandbox_handle(handle: i64) -> bool {
    lock_unpoisoned(&SANDBOXES).contains_key(&handle)
}

pub(crate) fn sandbox_lookup_jir_import(handle: i64, op_id: u32) -> Result<Option<JirImportTarget>, String> {
    let sandboxes = lock_unpoisoned(&SANDBOXES);
    let Some(sandbox) = sandboxes.get(&handle) else {
        return Err(format!("invalid sandbox handle {handle}"));
    };
    Ok(sandbox.jir_imports.get(&op_id).cloned())
}

/// Compile a validated JIR-derived `MirModule` inside the sandbox's fuelled JIT.
/// `Err(msg)` = invalid handle / busy; `Ok(Err((code, msg)))` = refused module.
pub(crate) fn sandbox_compile_jir(
    handle: i64,
    module_id: i64,
    mir: &MirModule,
    host_bindings: &[(usize, Vec<u8>, u8)],
    exports: &[(usize, String, Vec<u8>, u8)],
    trap_take_symbol: &str,
    entry_reader_symbols: &[Option<String>],
) -> Result<Result<SandboxJirCompiled, (u16, String)>, String> {
    let sandbox = {
        let sandboxes = lock_unpoisoned(&SANDBOXES);
        let Some(sandbox) = sandboxes.get(&handle).cloned() else {
            return Err(format!("rt_jit_compile_ir: invalid JIT handle {handle}"));
        };
        sandbox
    };

    let mut prepared_sigs: Vec<(usize, Signature)> = Vec::new();
    for (slot, params, ret) in host_bindings {
        if *slot >= sandbox.host_names.len() || params.len() > MAX_ARGS {
            return Ok(Err((
                super::jit_jir::E_IMPORT_NOT_ALLOWED,
                format!("JIR host import slot {slot} exceeds sandbox bounds"),
            )));
        }
        let param_kinds: Vec<Kind> = params.iter().copied().map(jir_type_to_kind).collect();
        let ret_kind = jir_type_to_kind(*ret);
        if param_kinds.iter().any(|k| matches!(k, Kind::Unsupported | Kind::Void)) || ret_kind == Kind::Unsupported {
            return Ok(Err((
                super::jit_jir::E_IMPORT_NOT_ALLOWED,
                "JIR host import uses unsupported boundary type".to_string(),
            )));
        }
        prepared_sigs.push((
            *slot,
            Signature {
                params: param_kinds,
                ret: ret_kind,
            },
        ));
    }

    let mut jit = {
        let mut inner = lock_unpoisoned(&sandbox.inner);
        if inner.depth != 0 {
            return Err("rt_jit_compile_ir: sandbox instance is currently running".to_string());
        }
        for (slot, sig) in &prepared_sigs {
            if let Some(existing) = inner.host_sigs.get(*slot).and_then(|s| s.as_ref()) {
                if existing.params.len() != sig.params.len()
                    || !existing
                        .params
                        .iter()
                        .zip(&sig.params)
                        .all(|(a, b)| kind_compatible(*a, *b))
                    || !kind_compatible(existing.ret, sig.ret)
                {
                    return Ok(Err((
                        super::jit_jir::E_IMPORT_NOT_ALLOWED,
                        format!("JIR host import slot {slot} signature conflicts with an earlier binding"),
                    )));
                }
            }
        }
        inner
            .jit
            .take()
            .ok_or_else(|| format!("rt_jit_compile_ir: sandbox handle {handle} has no JIT"))?
    };

    let outcome = run_guarded(|| -> Result<SandboxJirCompiled, (u16, String, bool)> {
        jit.compile_module(mir)
            .map_err(|e| (super::jit_jir::E_CODEGEN, e.to_string(), true))?;
        let (denied, imported_data, _) = import_report(&jit, mir, &sandbox);
        if let Some(name) = imported_data.first() {
            return Err((
                super::jit_jir::E_IMPORT_NOT_ALLOWED,
                format!("sandbox: data import '{name}' is not allowed"),
                true,
            ));
        }
        if let Some(name) = denied.first() {
            return Err((
                super::jit_jir::E_IMPORT_NOT_ALLOWED,
                format!("sandbox: import '{name}' is not in the import allow-list"),
                true,
            ));
        }
        let trap_take_ptr = jit
            .get_function_ptr(trap_take_symbol)
            .ok_or_else(|| (super::jit_jir::E_CODEGEN, "missing JIR trap reader".to_string(), true))?
            as usize;
        let mut fn_ptrs = Vec::with_capacity(exports.len());
        for (_, symbol, _, _) in exports {
            let ptr = jit
                .get_function_ptr(symbol)
                .ok_or_else(|| (super::jit_jir::E_CODEGEN, format!("missing JIR function {symbol}"), true))?
                as usize;
            fn_ptrs.push(ptr);
        }
        let mut reader_ptrs = Vec::with_capacity(entry_reader_symbols.len());
        for sym in entry_reader_symbols {
            let ptr = match sym {
                Some(name) => Some(
                    jit.get_function_ptr(name)
                        .ok_or_else(|| (super::jit_jir::E_CODEGEN, format!("missing JIR entry reader {name}"), true))?
                        as usize,
                ),
                None => None,
            };
            reader_ptrs.push(ptr);
        }
        Ok(SandboxJirCompiled {
            fn_ptrs,
            reader_ptrs,
            trap_take_ptr,
        })
    });

    let panic = crate::codegen::jit_sandbox::take_panic_message();
    let mut inner = lock_unpoisoned(&sandbox.inner);
    match outcome {
        Ok(Ok(compiled)) => {
            if inner.host_sigs.len() < sandbox.host_names.len() {
                inner.host_sigs.resize(sandbox.host_names.len(), None);
            }
            for (slot, sig) in prepared_sigs {
                inner.host_sigs[slot] = Some(sig);
            }
            for ((fn_idx, _, params, ret), ptr) in exports.iter().zip(compiled.fn_ptrs.iter()) {
                let param_kinds: Vec<Kind> = params.iter().copied().map(jir_type_to_kind).collect();
                let ret_kind = jir_type_to_kind(*ret);
                if !param_kinds.iter().any(|k| *k == Kind::Unsupported) && ret_kind != Kind::Unsupported {
                    inner.functions.insert(
                        format!("__jir_m{module_id}_f{fn_idx}"),
                        CompiledFn {
                            ptr: *ptr,
                            sig: Signature {
                                params: param_kinds,
                                ret: ret_kind,
                            },
                        },
                    );
                }
            }
            inner.jit = Some(jit);
            inner.compiled = true;
            Ok(Ok(compiled))
        }
        Ok(Err((code, msg, drop_jit))) => {
            if drop_jit && !inner.compiled {
                drop(inner);
                // SAFETY: `jit` holds no active compiled module.
                unsafe { jit.free_memory() };
            } else {
                inner.jit = Some(jit);
            }
            Ok(Err((code, msg)))
        }
        Err(trap) => {
            std::mem::forget(jit);
            let msg = if let Some(p) = panic {
                format!("sandbox: the compiler panicked on this JIR module: {p}")
            } else if trap == TRAP_STACK {
                "sandbox: JIR module exhausted compiler host stack".to_string()
            } else {
                "sandbox: the compiler faulted on this JIR module".to_string()
            };
            Ok(Err((super::jit_jir::E_CODEGEN, msg)))
        }
    }
}

struct SavedSandboxState {
    fuel: i64,
    stack_limit: u64,
    reserve: i64,
    step_limit: i64,
    deadline: Option<std::time::Instant>,
    deadline_ticks: u64,
    stop: i64,
    memory_limit: usize,
    memory_base: usize,
}

unsafe fn save_sandbox_state(state: &SandboxState) -> SavedSandboxState {
    SavedSandboxState {
        fuel: state.fuel,
        stack_limit: state.stack_limit,
        reserve: state.reserve,
        step_limit: state.step_limit,
        deadline: state.deadline,
        deadline_ticks: state.deadline_ticks,
        stop: state.stop,
        memory_limit: state.memory_limit,
        memory_base: state.memory_base,
    }
}

unsafe fn restore_sandbox_state(state: &mut SandboxState, saved: SavedSandboxState) {
    state.fuel = saved.fuel;
    state.stack_limit = saved.stack_limit;
    state.reserve = saved.reserve;
    state.step_limit = saved.step_limit;
    state.deadline = saved.deadline;
    state.deadline_ticks = saved.deadline_ticks;
    state.stop = saved.stop;
    state.memory_limit = saved.memory_limit;
    state.memory_base = saved.memory_base;
}

pub(crate) fn sandbox_call_jir(
    handle: i64,
    fn_ptr: usize,
    args: &[i64],
    trap_take_ptr: usize,
) -> Result<(i64, i64), String> {
    let here = &handle as *const _ as u64;
    let sandbox = {
        let sandboxes = lock_unpoisoned(&SANDBOXES);
        let Some(sandbox) = sandboxes.get(&handle).cloned() else {
            return Err(format!("rt_jit_call_desc: invalid JIT handle {handle}"));
        };
        sandbox
    };
    if args.len() > MAX_ARGS {
        return Ok((super::jit_jir::CALL_ARITY_NOT_SUPPORTED, 0));
    }

    let (top_level, steps, task_micros, task_memory, memory_exhausted) = {
        let mut inner = lock_unpoisoned(&sandbox.inner);
        if !inner.compiled {
            return Err(format!("rt_jit_call_desc: sandbox handle {handle} has no compiled module"));
        }
        let thread = std::thread::current().id();
        if inner.depth > 0 && inner.owner != Some(thread) {
            return Err("rt_jit_call_desc: sandbox instance is running on another thread".to_string());
        }
        inner.error.clear();
        let heap = inner.heap.take().or_else(simple_runtime::value::sandbox_heap_new);
        let outer = simple_runtime::value::sandbox_heap_swap(heap);
        OUTER_HEAPS.with(|heaps| heaps.borrow_mut().push(outer));
        let active_nt = ActiveNonTransient {
            raw_allocs: std::mem::take(&mut inner.raw_allocs),
            raw_bytes_base: inner.raw_bytes_live,
            raw_bytes_live: inner.raw_bytes_live,
            string_builders: std::mem::take(&mut inner.string_builders),
            literal_cache: std::mem::take(&mut inner.literal_cache),
        };
        ACTIVE_NON_TRANSIENT.with(|stack| stack.borrow_mut().push(active_nt));
        let top_level = inner.depth == 0;
        inner.depth += 1;
        inner.owner = Some(thread);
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
        (top_level, inner.steps, inner.task_micros, task_memory, memory_exhausted)
    };

    let mut guard = InvokeGuard {
        sandbox: &sandbox,
        pushed_current: false,
        previous_host: None,
        heap_active: true,
    };

    let mut status = 0i64;
    let mut jir_trap = 0i64;
    let mut panic = None;
    let mut task_started = false;
    let mut result = 0i64;
    let mut stack_limit = u64::MAX;

    if top_level {
        match stack_limit_for(here) {
            Some(limit) => {
                stack_limit = limit;
            }
            None => {
                status = TRAP_STACK;
            }
        }
        if status == 0 && memory_exhausted {
            status = TRAP_MEMORY;
        }
    } else {
        stack_limit = unsafe { (*sandbox.state.get()).stack_limit };
    }

    if status == 0 {
        CURRENT.with(|c| c.borrow_mut().push(sandbox.clone()));
        guard.pushed_current = true;

        if top_level {
            // Clear any leftover trap state using a short internal budget before starting the user task.
            unsafe { (*sandbox.state.get()).begin_task(16, None, 0, stack_limit) };
            let _ = enter(&sandbox, trap_take_ptr, &[]);
            let deadline = (task_micros > 0)
                .then(|| std::time::Instant::now() + std::time::Duration::from_micros(task_micros as u64));
            unsafe { (*sandbox.state.get()).begin_task(steps, deadline, task_memory as usize, stack_limit) };
            task_started = true;
        } else {
            let saved = unsafe { save_sandbox_state(&*sandbox.state.get()) };
            unsafe { (*sandbox.state.get()).begin_task(16, None, 0, stack_limit) };
            let _ = enter(&sandbox, trap_take_ptr, &[]);
            unsafe { restore_sandbox_state(&mut *sandbox.state.get(), saved) };
        }

        let (call_result, trap) = enter(&sandbox, fn_ptr, args);
        result = call_result;
        status = trap;
        panic = crate::codegen::jit_sandbox::take_panic_message();

        // Read & clear the JIR trap cell only if the call returned normally without a sandbox trap/panic.
        if panic.is_none() && status == 0 {
            let saved = unsafe { save_sandbox_state(&*sandbox.state.get()) };
            unsafe { (*sandbox.state.get()).begin_task(16, None, 0, stack_limit) };
            let (take_val, take_trap) = enter(&sandbox, trap_take_ptr, &[]);
            if take_trap == 0 {
                jir_trap = take_val;
            }
            unsafe { restore_sandbox_state(&mut *sandbox.state.get(), saved) };
        }

        guard.pushed_current = false;
        CURRENT.with(|c| {
            c.borrow_mut().pop();
        });
    }

    drop(guard);
    let mut inner = lock_unpoisoned(&sandbox.inner);
    if top_level && task_started {
        let base = unsafe { (*sandbox.state.get()).memory_base };
        let grown = crate::mem_trace::live().saturating_sub(base) as i64;
        inner.memory_charged = inner.memory_charged.saturating_add(grown);
        PROCESS_MEMORY_CHARGED.fetch_add(grown, std::sync::atomic::Ordering::Relaxed);
    }
    if let Some(message) = panic {
        inner.compiled = false;
        inner.functions.clear();
        inner.error = format!("runtime panic in compiled code: {message}");
        return Ok((TRAP_CODE, 0));
    }
    if status != 0 {
        if inner.error.is_empty() {
            inner.error = status_message(status).to_string();
        }
        return Ok((status, 0));
    }
    if jir_trap != 0 {
        inner.error = format!("jir trap {jir_trap}");
        return Ok((jir_trap, 0));
    }
    Ok((0, result))
}

pub(crate) fn sandbox_call_entry_reader(handle: i64, reader_ptr: usize) -> Result<i64, String> {
    let here = &handle as *const _ as u64;
    let sandbox = {
        let sandboxes = lock_unpoisoned(&SANDBOXES);
        let Some(sandbox) = sandboxes.get(&handle).cloned() else {
            return Err(format!("rt_jit_entry_count: invalid JIT handle {handle}"));
        };
        sandbox
    };
    let limit = stack_limit_for(here).ok_or_else(|| "rt_jit_entry_count: stack limit exceeded".to_string())?;
    {
        let mut inner = lock_unpoisoned(&sandbox.inner);
        if !inner.compiled {
            return Err(format!("rt_jit_entry_count: sandbox handle {handle} has no compiled module"));
        }
        let thread = std::thread::current().id();
        if inner.depth != 0 && inner.owner != Some(thread) {
            return Err("rt_jit_entry_count: sandbox instance is running on another thread".to_string());
        }
        inner.depth += 1;
        inner.owner = Some(thread);
    }
    struct EntryReaderGuard<'a> {
        sandbox: &'a Sandbox,
        pushed_current: bool,
    }
    impl Drop for EntryReaderGuard<'_> {
        fn drop(&mut self) {
            if self.pushed_current {
                let _ = CURRENT.try_with(|c| {
                    c.borrow_mut().pop();
                });
            }
            let mut inner = lock_unpoisoned(&self.sandbox.inner);
            inner.depth = inner.depth.saturating_sub(1);
            if inner.depth == 0 {
                inner.owner = None;
            }
        }
    }
    let mut reader_guard = EntryReaderGuard {
        sandbox: &sandbox,
        pushed_current: false,
    };
    CURRENT.with(|c| c.borrow_mut().push(sandbox.clone()));
    reader_guard.pushed_current = true;
    let saved = unsafe { save_sandbox_state(&*sandbox.state.get()) };
    unsafe { (*sandbox.state.get()).begin_task(16, None, 0, limit) };
    let (val, trap) = enter(&sandbox, reader_ptr, &[]);
    unsafe { restore_sandbox_state(&mut *sandbox.state.get(), saved) };
    drop(reader_guard);
    if trap != 0 {
        return Err(format!("rt_jit_entry_count: read trapped with code {trap}"));
    }
    Ok(val)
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
    lock_unpoisoned(&SANDBOXES)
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
    let mut inner = lock_unpoisoned(&sandbox.inner);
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
    let found = lock_unpoisoned(&sandbox.inner).functions.contains_key(name);
    Ok(Value::Bool(found))
}

/// rt_jit_sandbox_arg_i64(handle, value: i64) -> i64
/// Stages the next argument (i64 or bool) of the following invoke.
pub fn rt_jit_sandbox_arg_i64(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_arg_i64")?;
    let value = int_arg(args, 1, "rt_jit_sandbox_arg_i64")?;
    let mut inner = lock_unpoisoned(&sandbox.inner);
    inner.staged.push(StagedArg::Int(value));
    Ok(Value::Int(inner.staged.len() as i64))
}

/// rt_jit_sandbox_arg_f64(handle, value: f64) -> i64
/// Stages the next IEEE-754 f64 argument of the following invoke.
pub fn rt_jit_sandbox_arg_f64(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_arg_f64")?;
    let value = match args.get(1) {
        Some(Value::Float(v)) => *v,
        _ => {
            return Err(CompileError::runtime(
                "rt_jit_sandbox_arg_f64: argument 1 must be a float".to_string(),
            ))
        }
    };
    let mut inner = lock_unpoisoned(&sandbox.inner);
    inner.staged.push(StagedArg::Float(value));
    Ok(Value::Int(inner.staged.len() as i64))
}

/// rt_jit_sandbox_arg_bool(handle, value: bool) -> i64
/// Stages the next boolean argument of the following invoke.
pub fn rt_jit_sandbox_arg_bool(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_arg_bool")?;
    let value = match args.get(1) {
        Some(Value::Bool(v)) => *v,
        Some(Value::Int(v)) => *v != 0,
        _ => {
            return Err(CompileError::runtime(
                "rt_jit_sandbox_arg_bool: argument 1 must be a boolean".to_string(),
            ))
        }
    };
    let mut inner = lock_unpoisoned(&sandbox.inner);
    inner.staged.push(StagedArg::Bool(value));
    Ok(Value::Int(inner.staged.len() as i64))
}

/// rt_jit_sandbox_arg_text(handle, value: text) -> i64
/// Stages the next argument (text) of the following invoke.
pub fn rt_jit_sandbox_arg_text(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_arg_text")?;
    let value = text_arg(args, 1, "rt_jit_sandbox_arg_text")?;
    let mut inner = lock_unpoisoned(&sandbox.inner);
    inner.staged.push(StagedArg::Text(value.to_string()));
    Ok(Value::Int(inner.staged.len() as i64))
}

/// rt_jit_sandbox_arg_any(handle, value: any) -> i64
/// Stages the next dynamically typed argument of the following invoke.
pub fn rt_jit_sandbox_arg_any(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_arg_any")?;
    let value = args
        .get(1)
        .cloned()
        .ok_or_else(|| CompileError::runtime("rt_jit_sandbox_arg_any: missing argument 1".to_string()))?;
    let mut inner = lock_unpoisoned(&sandbox.inner);
    inner.staged.push(StagedArg::Any(value));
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

/// Entry used by `interpreter_sffi::interp_call_handler` when compiled host JIT
/// code invokes `rt_jit_sandbox_invoke` via `rt_interp_call`: does not hold a
/// `RefCell` borrow on `INTERP_ENV`, allowing compiled host callbacks to
/// re-enter `rt_interp_call` freely.
pub fn rt_jit_sandbox_invoke_from_jit(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_invoke")?;
    let name = text_arg(args, 1, "rt_jit_sandbox_invoke")?;
    let current_host = HOST_CONTEXT.with(|c| c.get());
    Ok(Value::Int(invoke(&sandbox, name, current_host)))
}

/// Direct `rt_interp_call` dispatch for `rt_jit_sandbox_*` and the JIR sandbox
/// externs so hybrid JIT callers never lock `INTERP_ENV` across sandbox execution.
pub fn dispatch_interp_call(name: &str, args: &[Value]) -> Option<Result<Value, CompileError>> {
    Some(match name {
        "rt_jit_sandbox_create" => rt_jit_sandbox_create(args),
        "rt_jit_sandbox_set_budget" => rt_jit_sandbox_set_budget(args),
        "rt_jit_sandbox_set_process_memory" => rt_jit_sandbox_set_process_memory(args),
        "rt_jit_sandbox_compile" => rt_jit_sandbox_compile(args),
        "rt_jit_sandbox_has_function" => rt_jit_sandbox_has_function(args),
        "rt_jit_sandbox_arg_i64" => rt_jit_sandbox_arg_i64(args),
        "rt_jit_sandbox_arg_f64" => rt_jit_sandbox_arg_f64(args),
        "rt_jit_sandbox_arg_bool" => rt_jit_sandbox_arg_bool(args),
        "rt_jit_sandbox_arg_text" => rt_jit_sandbox_arg_text(args),
        "rt_jit_sandbox_arg_any" => rt_jit_sandbox_arg_any(args),
        "rt_jit_sandbox_invoke" => rt_jit_sandbox_invoke_from_jit(args),
        "rt_jit_sandbox_result_i64" => rt_jit_sandbox_result_i64(args),
        "rt_jit_sandbox_result_f64" => rt_jit_sandbox_result_f64(args),
        "rt_jit_sandbox_result_bool" => rt_jit_sandbox_result_bool(args),
        "rt_jit_sandbox_result_text" => rt_jit_sandbox_result_text(args),
        "rt_jit_sandbox_result_any" => rt_jit_sandbox_result_any(args),
        "rt_jit_sandbox_error" => rt_jit_sandbox_error(args),
        "rt_jit_sandbox_steps_used" => rt_jit_sandbox_steps_used(args),
        "rt_jit_sandbox_cleanup" => rt_jit_sandbox_cleanup(args),
        "rt_jit_compile_ir" => super::jit_jir::rt_jit_compile_ir(args),
        "rt_jit_ir_function_count" => super::jit_jir::rt_jit_ir_function_count(args),
        "rt_jit_call_desc" => super::jit_jir::rt_jit_call_desc(args),
        "rt_jit_entry_count" => super::jit_jir::rt_jit_entry_count(args),
        _ => return None,
    })
}

/// rt_jit_sandbox_result_i64(handle) -> i64
/// The i64 or bool result of the last successful invoke (0 otherwise).
pub fn rt_jit_sandbox_result_i64(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_result_i64")?;
    let value = lock_unpoisoned(&sandbox.inner).result_int;
    Ok(Value::Int(value))
}

/// rt_jit_sandbox_result_f64(handle) -> f64
/// The IEEE-754 f64 result of the last successful invoke (0.0 otherwise).
pub fn rt_jit_sandbox_result_f64(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_result_f64")?;
    let value = lock_unpoisoned(&sandbox.inner).result_float;
    Ok(Value::Float(value))
}

/// rt_jit_sandbox_result_bool(handle) -> bool
/// The boolean result of the last successful invoke (false otherwise).
pub fn rt_jit_sandbox_result_bool(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_result_bool")?;
    let inner = lock_unpoisoned(&sandbox.inner);
    let value = match &inner.result_any {
        Some(Value::Bool(b)) => *b,
        Some(Value::Int(i)) => *i != 0,
        Some(_) => false,
        None => inner.result_int != 0,
    };
    Ok(Value::Bool(value))
}

/// rt_jit_sandbox_result_text(handle) -> text
/// The text result of the last successful invoke ("" otherwise).
pub fn rt_jit_sandbox_result_text(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_result_text")?;
    let value = lock_unpoisoned(&sandbox.inner).result_text.clone();
    Ok(Value::text(value))
}

/// rt_jit_sandbox_result_any(handle) -> any
/// The dynamically typed result of the last successful invoke (nil otherwise).
pub fn rt_jit_sandbox_result_any(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_result_any")?;
    let value = lock_unpoisoned(&sandbox.inner).result_any.clone().unwrap_or(Value::Nil);
    Ok(value)
}

/// rt_jit_sandbox_error(handle) -> text
/// Why the last invoke did not return 0 ("" when it did).
pub fn rt_jit_sandbox_error(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_error")?;
    let value = lock_unpoisoned(&sandbox.inner).error.clone();
    Ok(Value::text(value))
}

/// rt_jit_sandbox_steps_used(handle) -> i64
/// Fuel ticks charged by the last top-level invoke.
pub fn rt_jit_sandbox_steps_used(args: &[Value]) -> Result<Value, CompileError> {
    let sandbox = sandbox_arg(args, "rt_jit_sandbox_steps_used")?;
    let inner = lock_unpoisoned(&sandbox.inner);
    if inner.depth != 0 && inner.owner != Some(std::thread::current().id()) {
        return Ok(Value::Int(0));
    }
    // SAFETY: no call is running on another thread (checked above).
    let used = unsafe { (*sandbox.state.get()).steps_used() };
    Ok(Value::Int(used))
}

/// rt_jit_sandbox_cleanup(handle) -> i64
/// Drops the instance and frees every object its module allocated (transient
/// heap objects, non-transient raw C structs/classes, abandoned StringBuilders,
/// and finalized `JITModule` segments where reclaimable); the heap growth
/// charged to the process budget is returned, up to the bytes that freeing
/// gave back. Refused (-1) while one of its calls is running.
pub fn rt_jit_sandbox_cleanup(args: &[Value]) -> Result<Value, CompileError> {
    let handle = int_arg(args, 0, "rt_jit_sandbox_cleanup")?;
    let mut sandboxes = lock_unpoisoned(&SANDBOXES);
    let Some(sandbox) = sandboxes.get(&handle) else {
        return Err(CompileError::runtime(format!(
            "rt_jit_sandbox_cleanup: invalid sandbox handle {handle}"
        )));
    };
    let (heap, raw_allocs, raw_bytes, builders, literals, jir_memories, jit, charged) = {
        let mut inner = lock_unpoisoned(&sandbox.inner);
        if inner.depth != 0 {
            return Ok(Value::Int(-1));
        }
        // A call that already holds this instance (it took it from the table
        // before the remove below) finds no module and runs nothing on the
        // objects or code pages freed here.
        inner.compiled = false;
        inner.functions.clear();
        inner.module_init = None;
        (
            inner.heap.take(),
            std::mem::take(&mut inner.raw_allocs),
            std::mem::take(&mut inner.raw_bytes_live),
            std::mem::take(&mut inner.string_builders),
            std::mem::take(&mut inner.literal_cache),
            std::mem::take(&mut inner.jir_memories),
            inner.jit.take(),
            std::mem::take(&mut inner.memory_charged),
        )
    };
    sandboxes.remove(&handle);
    drop(sandboxes);
    super::jit_jir::forget_handle(handle);
    // The linear memories were charged by their exact length, so they are
    // released by it too, not through the allocator reading below.
    let jir_bytes: i64 = jir_memories.values().map(|bytes| bytes.len() as i64).sum();
    let charged = charged.saturating_sub(jir_bytes);
    PROCESS_MEMORY_CHARGED.fetch_sub(jir_bytes, std::sync::atomic::Ordering::Relaxed);
    drop(jir_memories);
    let before = crate::mem_trace::live();
    for (_, rv) in &literals {
        simple_runtime::value::sandbox_string_set_shared(*rv, false);
    }
    if let Some(heap) = heap {
        simple_runtime::value::sandbox_heap_free(heap);
    } else {
        for (_, rv) in literals {
            simple_runtime::value::rt_string_free(rv);
        }
    }
    for sb in builders {
        unsafe { simple_runtime::value::string_builder::rt_string_builder_free(sb) };
    }
    let rust_freed = before.saturating_sub(crate::mem_trace::live()) as i64;
    free_raw_alloc_list(raw_allocs);
    let total_freed = rust_freed.saturating_add(raw_bytes as i64);
    if total_freed > 0 && charged > 0 {
        PROCESS_MEMORY_CHARGED.fetch_sub(total_freed.min(charged), std::sync::atomic::Ordering::Relaxed);
    }
    if let Some(jit) = jit {
        // SAFETY: `inner.depth == 0`, `inner.compiled == false`, `inner.functions`
        // cleared, and `handle` removed from `SANDBOXES` and `jit_jir`, so no
        // function pointer from this `JitCompiler` can execute or be entered again.
        unsafe { jit.free_memory() };
    }
    Ok(Value::Int(0))
}

#[cfg(test)]
#[path = "jit_sandbox_native_tests.rs"]
mod tests;
