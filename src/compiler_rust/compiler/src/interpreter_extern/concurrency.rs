// Concurrency Operations (Threads and Channels)
//
// Thread operations for isolated thread spawning and management
// Channel operations for thread communication

use crate::concurrent_providers::ConcurrentBackend;
use crate::concurrent_providers::registry::ConcurrentProviderRegistry;
use crate::error::CompileError;
use crate::interpreter::interpreter_state::{get_concurrent_registry, set_concurrent_registry, InterpreterThreadState};
use crate::value::{Env, LambdaParams, Value};
use simple_parser::ast::{ClassDef, EnumDef, Expr, FunctionDef};
use std::sync::mpsc::{channel, sync_channel, Receiver, Sender, SyncSender, TrySendError};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::Duration;
use std::collections::HashMap;

// Import interpreter functions from parent module
// super::super refers to the interpreter module (super is interpreter_extern)
use super::super::{evaluate_expr, exec_block_value};

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

const MAX_BOUNDED_CHANNEL_CAPACITY: i64 = 1_073_741_824;

pub(crate) enum InterpreterChannelSender {
    Unbounded(Sender<Value>),
    Bounded(SyncSender<Value>),
}

type ChannelRegistry = Arc<Mutex<HashMap<i64, (Option<InterpreterChannelSender>, Arc<Mutex<Receiver<Value>>>)>>>;
type InterpreterMutex = Arc<(Mutex<bool>, Condvar)>;

// Global storage for thread handles, channels, and results
lazy_static::lazy_static! {
    static ref THREAD_HANDLES: Arc<Mutex<HashMap<i64, (thread::JoinHandle<Result<Value, CompileError>>, Arc<Mutex<Option<String>>>)>>> =
        Arc::new(Mutex::new(HashMap::new()));
    static ref THREAD_RESULTS: Arc<Mutex<HashMap<i64, Value>>> =
        Arc::new(Mutex::new(HashMap::new()));
    static ref CHANNELS: ChannelRegistry =
        Arc::new(Mutex::new(HashMap::new()));
    static ref NEXT_HANDLE_ID: Arc<Mutex<i64>> = Arc::new(Mutex::new(1));
    static ref NEXT_CHANNEL_ID: Arc<Mutex<i64>> = Arc::new(Mutex::new(1));
    // TLS registry: maps handle id -> per-slot HashMap<thread_id_string, Value>
    static ref TLS_REGISTRY: Arc<Mutex<HashMap<i64, HashMap<String, Value>>>> =
        Arc::new(Mutex::new(HashMap::new()));
    static ref TLS_REGISTRY_I64: Arc<Mutex<HashMap<i64, HashMap<String, i64>>>> =
        Arc::new(Mutex::new(HashMap::new()));
    static ref NEXT_TLS_HANDLE: Arc<Mutex<i64>> = Arc::new(Mutex::new(1));
    static ref SFFI_MUTEXES: Mutex<HashMap<i64, InterpreterMutex>> =
        Mutex::new(HashMap::new());
    static ref NEXT_SFFI_MUTEX_ID: Mutex<i64> = Mutex::new(1);
    /// Condition variables for the native spl_condvar_* ABI: a signal
    /// generation counter plus the std Condvar that waits on it.
    static ref SFFI_CONDVARS: Mutex<HashMap<i64, Arc<(Mutex<u64>, Condvar)>>> =
        Mutex::new(HashMap::new());
    static ref NEXT_SFFI_CONDVAR_ID: Mutex<i64> = Mutex::new(1);
}

/// Clear all concurrency registries and reset ID counters.
/// Called between test runs to prevent OOM from accumulated state.
pub fn clear_concurrency_registries() {
    THREAD_HANDLES.lock().unwrap().clear();
    THREAD_RESULTS.lock().unwrap().clear();
    CHANNELS.lock().unwrap().clear();
    *NEXT_HANDLE_ID.lock().unwrap() = 1;
    *NEXT_CHANNEL_ID.lock().unwrap() = 1;
    TLS_REGISTRY.lock().unwrap().clear();
    TLS_REGISTRY_I64.lock().unwrap().clear();
    *NEXT_TLS_HANDLE.lock().unwrap() = 1;
    SFFI_MUTEXES.lock().unwrap().clear();
    *NEXT_SFFI_MUTEX_ID.lock().unwrap() = 1;
    SFFI_CONDVARS.lock().unwrap().clear();
    *NEXT_SFFI_CONDVAR_ID.lock().unwrap() = 1;
}

fn sffi_mutex_arg(args: &[Value], operation: &str) -> Result<i64, CompileError> {
    match args {
        [Value::Int(handle)] if *handle > 0 => Ok(*handle),
        _ => Err(CompileError::Runtime(format!(
            "{operation} expects one positive mutex handle"
        ))),
    }
}

fn sffi_mutex_lookup(handle: i64) -> Result<InterpreterMutex, CompileError> {
    SFFI_MUTEXES
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI mutex registry poisoned".to_string()))?
        .get(&handle)
        .cloned()
        .ok_or_else(|| CompileError::Runtime("unknown SFFI mutex handle".to_string()))
}

/// Interpreter counterpart for the native runtime mutex ABI.
pub fn spl_mutex_create(_args: &[Value]) -> Result<Value, CompileError> {
    let mut next = NEXT_SFFI_MUTEX_ID
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI mutex id registry poisoned".to_string()))?;
    let handle = *next;
    *next = next
        .checked_add(1)
        .ok_or_else(|| CompileError::Runtime("SFFI mutex handles exhausted".to_string()))?;
    SFFI_MUTEXES
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI mutex registry poisoned".to_string()))?
        .insert(handle, Arc::new((Mutex::new(false), Condvar::new())));
    Ok(Value::Int(handle))
}

pub fn spl_mutex_lock(args: &[Value]) -> Result<Value, CompileError> {
    let mutex = sffi_mutex_lookup(sffi_mutex_arg(args, "spl_mutex_lock")?)?;
    let (state, wake) = &*mutex;
    let mut locked = state
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI mutex poisoned".to_string()))?;
    while *locked {
        locked = wake
            .wait(locked)
            .map_err(|_| CompileError::Runtime("SFFI mutex poisoned".to_string()))?;
    }
    *locked = true;
    Ok(Value::Bool(true))
}

pub fn spl_mutex_try_lock(args: &[Value]) -> Result<Value, CompileError> {
    let mutex = sffi_mutex_lookup(sffi_mutex_arg(args, "spl_mutex_try_lock")?)?;
    let (state, _) = &*mutex;
    let mut locked = state
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI mutex poisoned".to_string()))?;
    if *locked {
        return Ok(Value::Bool(false));
    }
    *locked = true;
    Ok(Value::Bool(true))
}

pub fn spl_mutex_unlock(args: &[Value]) -> Result<Value, CompileError> {
    let mutex = sffi_mutex_lookup(sffi_mutex_arg(args, "spl_mutex_unlock")?)?;
    let (state, wake) = &*mutex;
    let mut locked = state
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI mutex poisoned".to_string()))?;
    if !*locked {
        return Err(CompileError::Runtime(
            "spl_mutex_unlock called for an unlocked mutex".to_string(),
        ));
    }
    *locked = false;
    wake.notify_one();
    Ok(Value::Bool(true))
}

pub fn spl_mutex_destroy(args: &[Value]) -> Result<Value, CompileError> {
    let handle = sffi_mutex_arg(args, "spl_mutex_destroy")?;
    let mutex = sffi_mutex_lookup(handle)?;
    if *mutex
        .0
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI mutex poisoned".to_string()))?
    {
        return Err(CompileError::Runtime("cannot destroy a locked SFFI mutex".to_string()));
    }
    let removed = SFFI_MUTEXES
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI mutex registry poisoned".to_string()))?
        .remove(&handle);
    if removed.is_none() {
        return Err(CompileError::Runtime("unknown SFFI mutex handle".to_string()));
    }
    Ok(Value::Nil)
}

// ============================================================================
// Thread Operations
// ============================================================================

/// Get number of available CPU cores
pub fn rt_thread_available_parallelism(_args: &[Value]) -> Result<Value, CompileError> {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        return registry
            .thread
            .thread_available_parallelism()
            .map(|n| Value::Int(n as i64));
    }

    let cores = thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    Ok(Value::Int(cores as i64))
}

/// Sleep current thread for specified milliseconds
pub fn rt_thread_sleep(args: &[Value]) -> Result<Value, CompileError> {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let millis = match &args[0] {
            Value::Int(n) => *n as u64,
            _ => {
                return Err(CompileError::Runtime(
                    "rt_thread_sleep expects integer milliseconds".to_string(),
                ))
            }
        };
        return registry.thread.thread_sleep(millis).map(|_| Value::Nil);
    }

    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_thread_sleep expects 1 argument (millis)".to_string(),
        ));
    }

    let millis = match &args[0] {
        Value::Int(n) => *n as u64,
        _ => {
            return Err(CompileError::Runtime(
                "rt_thread_sleep expects integer milliseconds".to_string(),
            ))
        }
    };

    // Sleep in short intervals so watchdog timeout can interrupt long sleeps.
    let mut remaining = millis;
    while remaining > 0 {
        if simple_common::fault_detection::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: simple_common::fault_detection::timeout_limit_secs(),
            });
        }
        let chunk = remaining.min(100);
        thread::sleep(Duration::from_millis(chunk));
        remaining -= chunk;
    }
    Ok(Value::Nil)
}

/// Yield current thread to scheduler
pub fn rt_thread_yield(_args: &[Value]) -> Result<Value, CompileError> {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        return registry.thread.thread_yield_now().map(|_| Value::Nil);
    }

    thread::yield_now();
    Ok(Value::Nil)
}

/// Native runtime pool submission is unavailable in interpreter mode.
/// Return 0 so the Simple stdlib can fall back to its synchronous task registry.
pub fn rt_pool_submit(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// PoolStateV1 is a real native-worker contract. Interpreter mode must not
/// pretend that bounded admission or OS-thread execution occurred.
pub fn rt_pool_state_v1_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::Runtime(
        "PoolStateV1 requires the native runtime".to_string(),
    ))
}

/// AVX2 affinity/parser-mask leases are native-only capabilities. Keep their
/// extern names resolvable in interpreter mode while failing closed on use.
fn cpu_affinity_avx2_interpreter_error() -> CompileError {
    CompileError::Runtime("CPU-affinity AVX2 ownership requires the native runtime".to_string())
}

pub fn rt_cpu_affinity_avx2_unavailable_i64(_args: &[Value]) -> Result<Value, CompileError> {
    Err(cpu_affinity_avx2_interpreter_error())
}

pub fn rt_cpu_affinity_avx2_unavailable_bool(_args: &[Value]) -> Result<Value, CompileError> {
    Err(cpu_affinity_avx2_interpreter_error())
}

pub fn rt_cpu_affinity_avx2_unavailable_cpu(_args: &[Value]) -> Result<Value, CompileError> {
    Err(cpu_affinity_avx2_interpreter_error())
}

/// Defensive interpreter stub for native pool handles.
pub fn rt_pool_is_done(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(1))
}

/// Defensive interpreter stub for native pool handles.
pub fn rt_pool_join(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Interpreter mode has no native worker pool; echo a valid requested width.
pub fn rt_pool_set_parallelism(args: &[Value]) -> Result<Value, CompileError> {
    let requested = match args.first() {
        Some(Value::Int(value)) if *value > 0 => *value,
        _ => 1,
    };
    Ok(Value::Int(requested))
}

/// Interpreter mode runs the fallback path on one carrier.
pub fn rt_pool_get_parallelism(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(1))
}

/// Interpreter mode has no native runtime-pool task counters.
pub fn rt_pool_submitted_count(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Interpreter mode has no native runtime-pool task counters.
pub fn rt_pool_completed_count(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Interpreter mode has no native runtime-pool task counters.
pub fn rt_pool_pending_count(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Interpreter mode has no native runtime-pool task counters.
pub fn rt_pool_busy_count(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Interpreter mode has no native runtime-pool task counters.
pub fn rt_pool_blocked_count(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Interpreter mode has no native global-FIFO runtime pool.
pub fn rt_pool_uses_global_fifo_queue(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Interpreter mode has no native work-stealing runtime pool.
pub fn rt_pool_uses_work_stealing(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Interpreter mode has no native runtime-pool worker to safepoint.
pub fn rt_pool_safepoint(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Native worker spawning is unavailable in interpreter mode.
pub fn spl_thread_pool_spawn_worker(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

/// Allocate a thread handle id from the SAME store `rt_thread_join` will read.
///
/// `rt_thread_join`/`rt_thread_is_done`/`rt_thread_free` delegate to
/// `registry.thread` for every non-`PureStd` backend, but the spawn entry points
/// used to unconditionally allocate from the local `NEXT_HANDLE_ID` and store into
/// the local `THREAD_RESULTS`. Under a `Native` backend that made join a lookup in
/// a table nothing ever wrote, and `NativeThreadProvider::thread_join` ends in
/// `.unwrap_or(Value::Nil)` — so every join silently returned nil. Spawn must be
/// backend-aware exactly where join is. Spawned workers now live in
/// `THREAD_HANDLES` (see `spawn_isolated_worker`); the id still comes from
/// the backend-aware allocator so it never collides with registry ids.
fn alloc_thread_handle_id() -> i64 {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        return registry.thread.next_handle_id();
    }
    let mut next_id = NEXT_HANDLE_ID.lock().unwrap();
    let handle_id = *next_id;
    *next_id += 1;
    handle_id
}

/// Store a completed spawn result in the store `rt_thread_join` will read.
/// Spawns now run on real OS threads (`spawn_isolated_worker`); this keeps
/// pinning the backend-aware allocate/store/join round trip in tests.
#[cfg(test)]
fn store_thread_result(handle_id: i64, result: Value) -> Result<(), CompileError> {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        return registry.thread.thread_spawn(handle_id, result);
    }
    THREAD_RESULTS.lock().unwrap().insert(handle_id, result);
    Ok(())
}

/// Spawn isolated thread with closure execution
///
/// Accepts a closure and optional arguments. Executes the closure with full
/// interpreter context. In PureStd mode, runs synchronously. In Native mode,
/// could be extended to spawn real OS threads.
pub fn rt_thread_spawn_isolated_with_context(
    args: &[Value],
    _env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::Runtime(
            "rt_thread_spawn_isolated expects at least 1 argument (closure, ...args)".to_string(),
        ));
    }

    // Extract the closure
    let (params, body, captured_env) = match isolated_entry_as_lambda(&args[0]) {
        Some(entry) => entry,
        None => {
            return Err(CompileError::Runtime(
                "rt_thread_spawn_isolated expects first argument to be a closure or function".to_string(),
            ))
        }
    };

    // Generate handle ID from whichever registry `rt_thread_join` will read.
    let handle_id = alloc_thread_handle_id();

    // Execute the closure with bound parameters
    let mut local_env = captured_env.clone();

    bind_isolated_params(&mut local_env, &params, &args[1..], functions, classes, enums, impl_methods)?;

    // Run on a real OS thread so a closure that rendezvous with its spawner
    // (Barrier.wait(), channel recv) cannot deadlock it; see the args variant.
    spawn_isolated_worker(
        handle_id,
        body,
        params.return_type().cloned(),
        local_env,
        functions,
        classes,
        enums,
        impl_methods,
        "rt_thread_spawn_isolated",
    )?;
    Ok(Value::Int(handle_id))
}

/// A thread entry is a closure or a named function value. A named function is
/// run as the equivalent call `name(p0, p1, ...)` over its captured environment,
/// so `spawn(worker_fn, a, b)` behaves like `spawn(, b: worker_fn(a, b), a, b)`.
fn isolated_entry_as_lambda(entry: &Value) -> Option<(LambdaParams, Box<Expr>, Env)> {
    match entry {
        Value::Lambda { params, body, env } => Some((LambdaParams::clone(params), body.clone(), Env::clone(env))),
        Value::Function { name, def, captured_env } => {
            let params: Vec<String> = def.params.iter().map(|p| p.name.clone()).collect();
            let call_args = params
                .iter()
                .map(|p| simple_parser::ast::Argument::new(None, Expr::Identifier(p.clone())))
                .collect();
            let body = Box::new(Expr::Call {
                callee: Box::new(Expr::Identifier(name.clone())),
                args: call_args,
            });
            let defaults = def.params.iter().map(|p| p.default.clone()).collect();
            Some((
                LambdaParams::with_return_type(params, defaults, def.return_type.clone()),
                body,
                Env::clone(captured_env),
            ))
        }
        _ => None,
    }
}

/// Bind a thread entry's parameters. An omitted one takes its default; without
/// a default it stays unbound, so reading it in the worker is an error.
fn bind_isolated_params(
    local_env: &mut Env,
    params: &LambdaParams,
    args: &[Value],
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(), CompileError> {
    for param in params.iter() {
        local_env.mark_local(param.clone());
    }
    for (i, param) in params.iter().enumerate() {
        let value = match (args.get(i), params.default_of(i)) {
            (Some(arg), _) => arg.clone(),
            (None, Some(default)) => evaluate_expr(default, local_env, functions, classes, enums, impl_methods)?,
            (None, None) => continue,
        };
        local_env.insert(param.clone(), value);
    }
    Ok(())
}

/// Spawn isolated thread with explicit arguments and interpreter context
///
/// Executes the closure synchronously with full interpreter context.
/// The closure receives two data arguments and can perform any operation.
pub fn rt_thread_spawn_isolated_with_args_context(
    args: &[Value],
    _env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::Runtime(
            "rt_thread_spawn_isolated_with_args expects 3 arguments (closure, data1, data2)".to_string(),
        ));
    }

    // Extract the closure
    let (params, body, captured_env) = match isolated_entry_as_lambda(&args[0]) {
        Some(entry) => entry,
        None => {
            return Err(CompileError::Runtime(
                "rt_thread_spawn_isolated_with_args expects first argument to be a closure or function".to_string(),
            ))
        }
    };

    // Generate handle ID from whichever registry `rt_thread_join` will read.
    // Done on the spawner: the concurrent registry is thread-local.
    let handle_id = alloc_thread_handle_id();

    // Execute the closure with bound parameters
    let mut local_env = captured_env.clone();

    bind_isolated_params(&mut local_env, &params, &args[1..], functions, classes, enums, impl_methods)?;

    spawn_isolated_worker(
        handle_id,
        body,
        params.return_type().cloned(),
        local_env,
        functions,
        classes,
        enums,
        impl_methods,
        "rt_thread_spawn_isolated_with_args",
    )?;
    Ok(Value::Int(handle_id))
}

/// Run an isolated closure body on a real OS thread and register its handle
/// for `rt_thread_join`. It used to be evaluated inline on the spawner, so a
/// closure that waits on the spawner (Barrier.wait(), channel recv, spin on an
/// atomic) deadlocked: the spawner could not reach its side of the rendezvous
/// until the "thread" returned. The worker gets a copy of the spawner's
/// interpreter thread state.
/// doc/08_tracking/bug/interpreter_isolated_thread_barrier_hang_2026-10-30.md
#[allow(clippy::too_many_arguments)]
fn spawn_isolated_worker(
    handle_id: i64,
    body: Box<Expr>,
    return_type: Option<simple_parser::ast::Type>,
    mut local_env: Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    what: &str,
) -> Result<(), CompileError> {
    let state = InterpreterThreadState::capture();
    let mut functions = functions.clone();
    let mut classes = classes.clone();
    let enums = enums.clone();
    let impl_methods = impl_methods.clone();
    let error_slot: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let worker_error = Arc::clone(&error_slot);
    let worker = thread::Builder::new()
        .name(format!("simple-isolated-{handle_id}"))
        .stack_size(ISOLATED_THREAD_STACK)
        .spawn(move || {
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                state.install();
                // Run the body as its defining module, as a closure call on the
                // spawner does: the copied CURRENT_EXEC_MODULE names whoever
                // called `rt_thread_spawn_isolated` (e.g. std.concurrent.thread),
                // and a `use lazy` name of the closure's module must resolve
                // through that module's lazy imports.
                let _closure_origin =
                    crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&local_env);
                let _fn_return_guard = crate::interpreter::push_current_fn_return_type(return_type.clone());
                let _expected_guard = crate::interpreter::push_expected_target_type(return_type.clone());
                let body_value =
                    evaluate_expr(&body, &mut local_env, &mut functions, &mut classes, &enums, &impl_methods)?;
                let raw = match &body_value {
                    Value::BlockClosure { .. } => exec_block_value(
                        body_value.clone(),
                        &mut local_env,
                        &mut functions,
                        &mut classes,
                        &enums,
                        &impl_methods,
                    )?,
                    _ => body_value,
                };
                Ok::<Value, CompileError>(crate::interpreter::interpreter_helpers::convert_lambda_return_value(
                    raw,
                    return_type.as_ref(),
                ))
            }));
            match outcome {
                Ok(Ok(val)) => Ok(val),
                Ok(Err(err)) => {
                    *worker_error.lock().unwrap_or_else(|e| e.into_inner()) = Some(err.to_string());
                    Err(err)
                }
                Err(payload) => {
                    let detail = if let Some(msg) = payload.downcast_ref::<&str>() {
                        (*msg).to_string()
                    } else if let Some(msg) = payload.downcast_ref::<String>() {
                        msg.clone()
                    } else {
                        String::new()
                    };
                    let message = if detail.is_empty() {
                        format!("isolated thread {handle_id} panicked")
                    } else {
                        format!("isolated thread {handle_id} panicked: {detail}")
                    };
                    *worker_error.lock().unwrap_or_else(|e| e.into_inner()) = Some(message);
                    std::panic::resume_unwind(payload);
                }
            }
        })
        .map_err(|e| CompileError::Runtime(format!("{what}: spawn failed: {e}")))?;

    THREAD_HANDLES.lock().unwrap().insert(handle_id, (worker, error_slot));
    Ok(())
}

/// Same stack the driver gives the main interpreter thread.
const ISOLATED_THREAD_STACK: usize = 64 * 1024 * 1024;

/// Join a real isolated worker thread if `handle_id` names one.
fn join_isolated_thread(handle_id: i64) -> Option<Result<Value, CompileError>> {
    let (worker, _error_slot) = THREAD_HANDLES.lock().unwrap().remove(&handle_id)?;
    Some(match worker.join() {
        Ok(result) => result,
        Err(payload) => {
            let detail = if let Some(msg) = payload.downcast_ref::<&str>() {
                (*msg).to_string()
            } else if let Some(msg) = payload.downcast_ref::<String>() {
                msg.clone()
            } else {
                String::new()
            };
            let message = if detail.is_empty() {
                format!("isolated thread {handle_id} panicked")
            } else {
                format!("isolated thread {handle_id} panicked: {detail}")
            };
            Err(CompileError::panic_raised(&message))
        }
    })
}

fn isolated_thread_is_done(handle_id: i64) -> Option<bool> {
    THREAD_HANDLES
        .lock()
        .unwrap()
        .get(&handle_id)
        .map(|(w, _)| w.is_finished())
}

fn isolated_thread_error(handle_id: i64) -> Option<String> {
    let slot = THREAD_HANDLES
        .lock()
        .unwrap()
        .get(&handle_id)
        .map(|(_, err)| Arc::clone(err))?;
    let msg = slot.lock().unwrap_or_else(|e| e.into_inner()).clone();
    Some(msg.unwrap_or_default())
}

/// Join a thread and get its result
pub fn rt_thread_join(args: &[Value]) -> Result<Value, CompileError> {
    if let Some(Value::Int(id)) = args.first() {
        if let Some(result) = join_isolated_thread(*id) {
            return result;
        }
    }
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let handle_id = match &args[0] {
            Value::Int(id) => *id,
            _ => {
                return Err(CompileError::Runtime(
                    "rt_thread_join expects integer handle".to_string(),
                ))
            }
        };
        return registry.thread.thread_join(handle_id);
    }

    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_thread_join expects 1 argument (handle)".to_string(),
        ));
    }

    let handle_id = match &args[0] {
        Value::Int(id) => *id,
        _ => {
            return Err(CompileError::Runtime(
                "rt_thread_join expects integer handle".to_string(),
            ))
        }
    };

    // Retrieve stored result
    let result = THREAD_RESULTS
        .lock()
        .unwrap()
        .remove(&handle_id)
        .unwrap_or(Value::Int(0));

    Ok(result)
}

/// Check if thread is done
pub fn rt_thread_is_done(args: &[Value]) -> Result<Value, CompileError> {
    if let Some(Value::Int(id)) = args.first() {
        if let Some(done) = isolated_thread_is_done(*id) {
            return Ok(Value::Int(if done { 1 } else { 0 }));
        }
    }
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let handle = match &args[0] {
            Value::Int(id) => *id,
            _ => {
                return Err(CompileError::Runtime(
                    "rt_thread_is_done expects integer handle".to_string(),
                ))
            }
        };
        return registry
            .thread
            .thread_is_done(handle)
            .map(|b| Value::Int(if b { 1 } else { 0 }));
    }

    // For now, always return true (thread is done)
    Ok(Value::Int(1))
}

/// Non-blocking query for the error text that ended a failed thread.
/// Returns `""` while the thread is running, when it ended without an error,
/// or when the handle is invalid / already freed. Never raises the worker error
/// in the caller and never waits for the thread.
pub fn rt_thread_error(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_thread_error expects 1 argument (handle)".to_string(),
        ));
    }
    let handle_id = match &args[0] {
        Value::Int(id) => *id,
        _ => {
            return Err(CompileError::Runtime(
                "rt_thread_error expects integer handle".to_string(),
            ))
        }
    };
    if let Some(msg) = isolated_thread_error(handle_id) {
        return Ok(Value::Str(msg.into()));
    }
    Ok(Value::Str(String::new().into()))
}

/// Zero-arg current-thread id backing for `spl_thread_current_id`.
///
/// Simple sources declare `spl_thread_current_id() -> i64` (0 args) and the C
/// runtime implements it as `spl_thread_current_id(void)`; the interpreter
/// registration previously aliased it to the 1-arg `rt_thread_id(handle)`,
/// which failed every 0-arg call. Each interpreter OS thread gets a stable
/// positive id assigned lazily from the handle counter.
thread_local! {
    static CURRENT_THREAD_I64: std::cell::Cell<i64> = std::cell::Cell::new(0);
}

pub fn spl_thread_current_id(_args: &[Value]) -> Result<Value, CompileError> {
    let id = CURRENT_THREAD_I64.with(|slot| {
        let existing = slot.get();
        if existing > 0 {
            return existing;
        }
        let mut next = NEXT_HANDLE_ID.lock().unwrap();
        let assigned = *next;
        *next += 1;
        slot.set(assigned);
        assigned
    });
    Ok(Value::Int(id))
}

/// Get thread ID
pub fn rt_thread_id(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_thread_id expects 1 argument (handle)".to_string(),
        ));
    }

    match &args[0] {
        Value::Int(handle) => Ok(Value::Int(*handle)),
        _ => Err(CompileError::Runtime("rt_thread_id expects integer handle".to_string())),
    }
}

/// Free thread handle
pub fn rt_thread_free(args: &[Value]) -> Result<Value, CompileError> {
    if let Some(Value::Int(id)) = args.first() {
        // Dropping an unjoined worker's JoinHandle detaches it.
        if THREAD_HANDLES.lock().unwrap().remove(id).is_some() {
            return Ok(Value::Nil);
        }
    }
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let handle = match &args[0] {
            Value::Int(id) => *id,
            _ => {
                return Err(CompileError::Runtime(
                    "rt_thread_free expects integer handle".to_string(),
                ))
            }
        };
        return registry.thread.thread_free(handle).map(|_| Value::Nil);
    }

    Ok(Value::Nil)
}

// ============================================================================
// Channel Operations
// ============================================================================

/// Create a new channel
pub fn rt_channel_new(_args: &[Value]) -> Result<Value, CompileError> {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        return registry.channel.channel_new().map(Value::Int);
    }

    let (tx, rx) = channel::<Value>();

    let mut channels = CHANNELS.lock().unwrap();
    let mut next_id = NEXT_CHANNEL_ID.lock().unwrap();
    let channel_id = *next_id;
    *next_id += 1;

    channels.insert(
        channel_id,
        (Some(InterpreterChannelSender::Unbounded(tx)), Arc::new(Mutex::new(rx))),
    );

    Ok(Value::Int(channel_id))
}

/// Create a new bounded channel (`1..=1_073_741_824`); returns `-1` for invalid capacity.
pub fn rt_channel_new_bounded(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_channel_new_bounded expects 1 argument (capacity)".to_string(),
        ));
    }
    let capacity = match &args[0] {
        Value::Int(c) => *c,
        _ => {
            return Err(CompileError::Runtime(
                "rt_channel_new_bounded expects integer capacity".to_string(),
            ))
        }
    };
    if capacity <= 0 || capacity > MAX_BOUNDED_CHANNEL_CAPACITY {
        return Ok(Value::Int(-1));
    }

    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        return registry.channel.channel_new().map(Value::Int);
    }

    let (tx, rx) = sync_channel::<Value>(capacity as usize);

    let mut channels = CHANNELS.lock().unwrap();
    let mut next_id = NEXT_CHANNEL_ID.lock().unwrap();
    let channel_id = *next_id;
    *next_id += 1;

    channels.insert(
        channel_id,
        (Some(InterpreterChannelSender::Bounded(tx)), Arc::new(Mutex::new(rx))),
    );

    Ok(Value::Int(channel_id))
}

/// Send value to channel with explicit checked status:
/// `0` = Closed/invalid, `1` = Accepted, `2` = Full.
pub fn rt_channel_send_checked(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::Runtime(
            "rt_channel_send_checked expects 2 arguments (channel_id, value)".to_string(),
        ));
    }

    let channel_id = match &args[0] {
        Value::Int(id) => *id,
        _ => {
            return Err(CompileError::Runtime(
                "rt_channel_send_checked expects integer channel_id".to_string(),
            ))
        }
    };

    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let value = args[1].clone();
        return registry
            .channel
            .channel_send(channel_id, value)
            .map(|admitted| Value::Int(i64::from(admitted)));
    }

    let channels = CHANNELS.lock().unwrap();
    let Some((Some(sender), _)) = channels.get(&channel_id) else {
        return Ok(Value::Int(0));
    };
    let value = args[1].clone();
    let status = match sender {
        InterpreterChannelSender::Unbounded(tx) => {
            if tx.send(value).is_ok() {
                1
            } else {
                0
            }
        }
        InterpreterChannelSender::Bounded(tx) => match tx.try_send(value) {
            Ok(()) => 1,
            Err(TrySendError::Full(_)) => 2,
            Err(TrySendError::Disconnected(_)) => 0,
        },
    };
    Ok(Value::Int(status))
}

/// Send value to channel
pub fn rt_channel_send(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::Runtime(
            "rt_channel_send expects 2 arguments (channel_id, value)".to_string(),
        ));
    }

    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let channel_id = match &args[0] {
            Value::Int(id) => *id,
            _ => {
                return Err(CompileError::Runtime(
                    "rt_channel_send expects integer channel_id".to_string(),
                ))
            }
        };
        let value = args[1].clone();
        // The native channel ABI returns one only when the message entered the
        // queue. Preserve that status in the interpreter instead of fabricating
        // unit/nil for an admitted or rejected send.
        return registry
            .channel
            .channel_send(channel_id, value)
            .map(|admitted| Value::Int(i64::from(admitted)));
    }

    match rt_channel_send_checked(args)? {
        Value::Int(1) => Ok(Value::Int(1)),
        _ => Ok(Value::Int(0)),
    }
}

/// Try to receive value from channel (non-blocking)
pub fn rt_channel_try_recv(args: &[Value]) -> Result<Value, CompileError> {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let channel_id = match &args[0] {
            Value::Int(id) => *id,
            _ => {
                return Err(CompileError::Runtime(
                    "rt_channel_try_recv expects integer channel_id".to_string(),
                ))
            }
        };
        return registry.channel.channel_try_recv(channel_id);
    }

    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_channel_try_recv expects 1 argument (channel_id)".to_string(),
        ));
    }

    let channel_id = match &args[0] {
        Value::Int(id) => *id,
        _ => {
            return Err(CompileError::Runtime(
                "rt_channel_try_recv expects integer channel_id".to_string(),
            ))
        }
    };

    let channels = CHANNELS.lock().unwrap();
    if let Some((_, rx)) = channels.get(&channel_id) {
        let rx = rx.lock().unwrap();
        match rx.try_recv() {
            Ok(value) => Ok(value),
            Err(_) => Ok(Value::Nil), // Return nil if no value available
        }
    } else {
        Err(CompileError::Runtime(format!("Channel {} not found", channel_id)))
    }
}

fn channel_checked_write_word(fn_name: &str, out_addr: i64, value: &Value) -> Result<(), CompileError> {
    let word = match value {
        Value::Int(v) => *v,
        Value::Bool(b) => i64::from(*b),
        Value::Nil => 0,
        other => {
            return Err(CompileError::Runtime(format!(
                "{fn_name} cannot encode non-scalar value {} into out_ptr word in interpreter mode",
                other.type_name()
            )))
        }
    };
    unsafe {
        (out_addr as usize as *mut i64).write_unaligned(word);
    }
    Ok(())
}

fn channel_pop_checked_interp(fn_name: &str, args: &[Value], blocking: bool) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::Runtime(format!(
            "{fn_name} expects 2 arguments (channel_id, out_ptr)"
        )));
    }

    let channel_id = match &args[0] {
        Value::Int(id) => *id,
        _ => {
            return Err(CompileError::Runtime(format!(
                "{fn_name} expects integer channel_id"
            )))
        }
    };
    let out_addr = match &args[1] {
        Value::Int(addr) => *addr,
        _ => {
            return Err(CompileError::Runtime(format!(
                "{fn_name} expects integer out_ptr address"
            )))
        }
    };
    if out_addr <= 0 {
        return Ok(Value::Int(0));
    }

    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let value = if blocking {
            registry.channel.channel_recv(channel_id)?
        } else {
            registry.channel.channel_try_recv(channel_id)?
        };
        return match value {
            Value::Nil => {
                let closed = registry.channel.channel_is_closed(channel_id).unwrap_or(true);
                Ok(Value::Int(if blocking || closed { 0 } else { 2 }))
            }
            present => {
                channel_checked_write_word(fn_name, out_addr, &present)?;
                Ok(Value::Int(1))
            }
        };
    }

    let (rx_clone, closed) = {
        let channels = CHANNELS.lock().unwrap();
        let Some((tx, rx)) = channels.get(&channel_id) else {
            return Ok(Value::Int(0));
        };
        (rx.clone(), tx.is_none())
    };

    let rx = rx_clone.lock().unwrap();
    match rx.try_recv() {
        Ok(value) => {
            channel_checked_write_word(fn_name, out_addr, &value)?;
            return Ok(Value::Int(1));
        }
        Err(std::sync::mpsc::TryRecvError::Disconnected) => return Ok(Value::Int(0)),
        Err(std::sync::mpsc::TryRecvError::Empty) => {
            if closed {
                return Ok(Value::Int(0));
            }
            if !blocking {
                return Ok(Value::Int(2));
            }
        }
    }

    loop {
        if simple_common::fault_detection::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: simple_common::fault_detection::timeout_limit_secs(),
            });
        }
        match rx.recv_timeout(Duration::from_millis(100)) {
            Ok(value) => {
                channel_checked_write_word(fn_name, out_addr, &value)?;
                return Ok(Value::Int(1));
            }
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => continue,
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => return Ok(Value::Int(0)),
        }
    }
}

/// Blocking receive from channel with explicit checked status:
/// `0` = Closed/invalid/null out_ptr, `1` = Received into `*out_ptr`.
pub fn rt_channel_recv_checked(args: &[Value]) -> Result<Value, CompileError> {
    channel_pop_checked_interp("rt_channel_recv_checked", args, true)
}

/// Nonblocking receive from channel with explicit checked status:
/// `0` = Closed/invalid/null out_ptr, `1` = Received into `*out_ptr`, `2` = Empty.
pub fn rt_channel_try_recv_checked(args: &[Value]) -> Result<Value, CompileError> {
    channel_pop_checked_interp("rt_channel_try_recv_checked", args, false)
}

/// Blocking receive from channel
pub fn rt_channel_recv(args: &[Value]) -> Result<Value, CompileError> {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let channel_id = match &args[0] {
            Value::Int(id) => *id,
            _ => {
                return Err(CompileError::Runtime(
                    "rt_channel_recv expects integer channel_id".to_string(),
                ))
            }
        };
        return registry.channel.channel_recv(channel_id);
    }

    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_channel_recv expects 1 argument (channel_id)".to_string(),
        ));
    }

    let channel_id = match &args[0] {
        Value::Int(id) => *id,
        _ => {
            return Err(CompileError::Runtime(
                "rt_channel_recv expects integer channel_id".to_string(),
            ))
        }
    };

    let channels = CHANNELS.lock().unwrap();
    if let Some((_, rx)) = channels.get(&channel_id) {
        let rx_clone = rx.clone();
        drop(channels); // Release lock before blocking

        let rx = rx_clone.lock().unwrap();
        // Poll with short timeout instead of blocking forever, so watchdog can interrupt.
        loop {
            if simple_common::fault_detection::is_timeout_exceeded() {
                return Err(CompileError::TimeoutExceeded {
                    timeout_secs: simple_common::fault_detection::timeout_limit_secs(),
                });
            }
            match rx.recv_timeout(Duration::from_millis(100)) {
                Ok(value) => return Ok(value),
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => continue,
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => return Ok(Value::Nil),
            }
        }
    } else {
        Err(CompileError::Runtime(format!("Channel {} not found", channel_id)))
    }
}

/// Close a channel
pub fn rt_channel_close(args: &[Value]) -> Result<Value, CompileError> {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let channel_id = match &args[0] {
            Value::Int(id) => *id,
            _ => {
                return Err(CompileError::Runtime(
                    "rt_channel_close expects integer channel_id".to_string(),
                ))
            }
        };
        return registry.channel.channel_close(channel_id).map(|_| Value::Nil);
    }

    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_channel_close expects 1 argument (channel_id)".to_string(),
        ));
    }

    let channel_id = match &args[0] {
        Value::Int(id) => *id,
        _ => {
            return Err(CompileError::Runtime(
                "rt_channel_close expects integer channel_id".to_string(),
            ))
        }
    };

    let mut channels = CHANNELS.lock().unwrap();
    if let Some((tx, _)) = channels.get_mut(&channel_id) {
        *tx = None;
    }

    Ok(Value::Nil)
}

/// Check if channel is closed
pub fn rt_channel_is_closed(args: &[Value]) -> Result<Value, CompileError> {
    let registry = get_concurrent_registry();
    if registry.backend() != ConcurrentBackend::PureStd {
        let channel_id = match &args[0] {
            Value::Int(id) => *id,
            _ => {
                return Err(CompileError::Runtime(
                    "rt_channel_is_closed expects integer channel_id".to_string(),
                ))
            }
        };
        return registry
            .channel
            .channel_is_closed(channel_id)
            .map(|b| Value::Int(if b { 1 } else { 0 }));
    }

    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_channel_is_closed expects 1 argument (channel_id)".to_string(),
        ));
    }

    let channel_id = match &args[0] {
        Value::Int(id) => *id,
        _ => {
            return Err(CompileError::Runtime(
                "rt_channel_is_closed expects integer channel_id".to_string(),
            ))
        }
    };

    let channels = CHANNELS.lock().unwrap();
    let is_closed = match channels.get(&channel_id) {
        Some((tx, _)) => tx.is_none(),
        None => true,
    };

    Ok(Value::Int(if is_closed { 1 } else { 0 }))
}

// ============================================================================
// Backend Configuration
// ============================================================================

/// Set the concurrent backend ("pure_std" or "native")
///
/// Switches the concurrent provider registry to use the specified backend.
/// This affects all subsequent concurrent operations (maps, channels, threads, etc.).
pub fn rt_set_concurrent_backend(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_set_concurrent_backend expects 1 argument (backend_name: text)".to_string(),
        ));
    }

    let name = match &args[0] {
        Value::Str(s) => s.clone(),
        _ => {
            return Err(CompileError::Runtime(
                "rt_set_concurrent_backend expects a string argument".to_string(),
            ))
        }
    };

    let backend = ConcurrentBackend::parse(&name).map_err(CompileError::Runtime)?;
    set_concurrent_registry(ConcurrentProviderRegistry::new(backend));
    Ok(Value::Nil)
}

/// Get the current concurrent backend name
pub fn rt_get_concurrent_backend(_args: &[Value]) -> Result<Value, CompileError> {
    let registry = get_concurrent_registry();
    let name = match registry.backend() {
        ConcurrentBackend::PureStd => "pure_std",
        ConcurrentBackend::Native => "native",
    };
    Ok(Value::text(name.to_string()))
}

#[cfg(test)]
fn lock_test_registry() -> std::sync::MutexGuard<'static, ()> {
    static TEST_REGISTRY_LOCK: Mutex<()> = Mutex::new(());
    TEST_REGISTRY_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_tls_is_raw_zero_while_generic_tls_is_nil() {
        let _guard = lock_test_registry();
        let handle = match rt_thread_local_new(&[]).expect("new TLS") {
            Value::Int(handle) => handle,
            other => panic!("expected handle, got {other:?}"),
        };
        let key = [Value::Int(handle)];
        assert_eq!(rt_thread_local_get(&key).expect("tagged get"), Value::Nil);
        assert_eq!(rt_thread_local_get_i64(&key).expect("scalar get"), Value::Int(0));

        rt_thread_local_set_i64(&[Value::Int(handle), Value::Int(i64::MAX)]).expect("scalar set");
        assert_eq!(rt_thread_local_get_i64(&key).expect("scalar get"), Value::Int(i64::MAX));
        assert_eq!(rt_thread_local_get(&key).expect("tagged get"), Value::Nil);

        rt_thread_local_set(&[Value::Int(handle), Value::text("value".to_string())])
            .expect("tagged set");
        assert_eq!(rt_thread_local_get_i64(&key).expect("scalar get"), Value::Int(i64::MAX));
        rt_thread_local_free(&key).expect("free TLS");
        assert_eq!(rt_thread_local_get_i64(&key).expect("freed scalar get"), Value::Int(0));
        assert_eq!(rt_thread_local_get(&key).expect("freed tagged get"), Value::Nil);
    }

    #[test]
    fn scalar_and_generic_tls_are_released_between_interpreter_test_runs() {
        let _guard = lock_test_registry();
        let handle = match rt_thread_local_new(&[]).expect("new TLS") {
            Value::Int(handle) => handle,
            other => panic!("expected handle, got {other:?}"),
        };
        let key = [Value::Int(handle)];
        rt_thread_local_set(&[Value::Int(handle), Value::text("old".to_string())])
            .expect("tagged set");
        rt_thread_local_set_i64(&[Value::Int(handle), Value::Int(42)]).expect("scalar set");

        clear_concurrency_registries();
        assert_eq!(rt_thread_local_get(&key).expect("cleared tagged get"), Value::Nil);
        assert_eq!(rt_thread_local_get_i64(&key).expect("cleared scalar get"), Value::Int(0));
        assert_eq!(TLS_REGISTRY.lock().unwrap().len(), 0);
        assert_eq!(TLS_REGISTRY_I64.lock().unwrap().len(), 0);
    }

    fn new_pure_std_channel() -> i64 {
        set_concurrent_registry(ConcurrentProviderRegistry::new(ConcurrentBackend::PureStd));
        clear_concurrency_registries();
        match rt_channel_new(&[]).expect("channel new") {
            Value::Int(id) => id,
            other => panic!("expected channel id, got {other:?}"),
        }
    }

    #[test]
    fn channel_close_preserves_buffered_messages() {
        let _guard = lock_test_registry();
        let id = new_pure_std_channel();
        assert!(matches!(
            rt_channel_send(&[Value::Int(id), Value::text("queued".to_string())]).expect("send"),
            Value::Int(1)
        ));
        rt_channel_close(&[Value::Int(id)]).expect("close");

        let received = rt_channel_try_recv(&[Value::Int(id)]).expect("try recv");
        assert!(matches!(received, Value::Str(ref value) if value.as_str() == "queued"));
        let empty = rt_channel_try_recv(&[Value::Int(id)]).expect("try recv empty");
        assert!(matches!(empty, Value::Nil));
    }

    #[test]
    fn channel_close_is_idempotent_and_send_after_close_is_noop() {
        let _guard = lock_test_registry();
        let id = new_pure_std_channel();
        rt_channel_close(&[Value::Int(id)]).expect("close");
        rt_channel_close(&[Value::Int(id)]).expect("second close");
        assert!(matches!(
            rt_channel_is_closed(&[Value::Int(id)]).expect("is closed"),
            Value::Int(1)
        ));

        assert!(matches!(
            rt_channel_send(&[Value::Int(id), Value::text("ignored".to_string())])
                .expect("send after close is ignored"),
            Value::Int(0)
        ));
        let received = rt_channel_try_recv(&[Value::Int(id)]).expect("try recv");
        assert!(matches!(received, Value::Nil));
    }

    #[test]
    fn bounded_channel_send_checked_distinguishes_full_and_closed() {
        let _guard = lock_test_registry();
        set_concurrent_registry(ConcurrentProviderRegistry::new(ConcurrentBackend::PureStd));
        clear_concurrency_registries();
        assert_eq!(rt_channel_new_bounded(&[Value::Int(0)]).unwrap(), Value::Int(-1));
        assert_eq!(rt_channel_new_bounded(&[Value::Int(-3)]).unwrap(), Value::Int(-1));

        let id = match rt_channel_new_bounded(&[Value::Int(1)]).expect("bounded channel") {
            Value::Int(id) => id,
            other => panic!("expected channel id, got {other:?}"),
        };
        assert_eq!(
            rt_channel_send_checked(&[Value::Int(id), Value::Int(101)]).unwrap(),
            Value::Int(1)
        );
        assert_eq!(
            rt_channel_send_checked(&[Value::Int(id), Value::Int(202)]).unwrap(),
            Value::Int(2)
        );
        assert_eq!(
            rt_channel_send(&[Value::Int(id), Value::Int(303)]).unwrap(),
            Value::Int(0)
        );
        assert_eq!(rt_channel_try_recv(&[Value::Int(id)]).unwrap(), Value::Int(101));
        assert_eq!(
            rt_channel_send_checked(&[Value::Int(id), Value::Int(202)]).unwrap(),
            Value::Int(1)
        );
        assert_eq!(rt_channel_try_recv(&[Value::Int(id)]).unwrap(), Value::Int(202));
        rt_channel_close(&[Value::Int(id)]).unwrap();
        assert_eq!(
            rt_channel_send_checked(&[Value::Int(id), Value::Int(404)]).unwrap(),
            Value::Int(0)
        );
    }

    #[test]
    fn checked_recv_and_try_recv_distinguish_present_empty_closed_and_null() {
        let _guard = lock_test_registry();
        clear_concurrency_registries();
        let id = match rt_channel_new_bounded(&[Value::Int(3)]).expect("bounded channel") {
            Value::Int(id) => id,
            other => panic!("expected channel id, got {other:?}"),
        };

        let mut slot: i64 = 12345;
        let slot_addr = (&mut slot as *mut i64) as usize as i64;

        // Open empty nonblocking -> 2 without mutating slot
        assert_eq!(
            rt_channel_try_recv_checked(&[Value::Int(id), Value::Int(slot_addr)]).unwrap(),
            Value::Int(2)
        );
        assert_eq!(slot, 12345);

        // Null / invalid out_ptr or unknown channel -> 0
        assert_eq!(
            rt_channel_try_recv_checked(&[Value::Int(id), Value::Int(0)]).unwrap(),
            Value::Int(0)
        );
        assert_eq!(
            rt_channel_recv_checked(&[Value::Int(-999), Value::Int(slot_addr)]).unwrap(),
            Value::Int(0)
        );
        assert_eq!(slot, 12345);

        // Queue scalar 0 and -17, close channel, then drain FIFO
        assert_eq!(
            rt_channel_send_checked(&[Value::Int(id), Value::Int(0)]).unwrap(),
            Value::Int(1)
        );
        assert_eq!(
            rt_channel_send_checked(&[Value::Int(id), Value::Int(-17)]).unwrap(),
            Value::Int(1)
        );
        rt_channel_close(&[Value::Int(id)]).unwrap();

        assert_eq!(
            rt_channel_try_recv_checked(&[Value::Int(id), Value::Int(slot_addr)]).unwrap(),
            Value::Int(1)
        );
        assert_eq!(slot, 0);

        assert_eq!(
            rt_channel_recv_checked(&[Value::Int(id), Value::Int(slot_addr)]).unwrap(),
            Value::Int(1)
        );
        assert_eq!(slot, -17);

        // Closed + drained -> 0
        assert_eq!(
            rt_channel_try_recv_checked(&[Value::Int(id), Value::Int(slot_addr)]).unwrap(),
            Value::Int(0)
        );
        assert_eq!(
            rt_channel_recv_checked(&[Value::Int(id), Value::Int(slot_addr)]).unwrap(),
            Value::Int(0)
        );
        assert_eq!(slot, -17);
    }
}

// ============================================================================
// Thread-Local Storage (TLS) Operations
//
// Interpreter-mode simulation of rt_thread_local_new/get/set/free.
// Each handle maps to a per-thread-id slot (keyed by std::thread::current().id()).
// ============================================================================

fn tls_thread_key() -> String {
    format!("{:?}", std::thread::current().id())
}

/// Create a new TLS handle. Returns an i64 handle id.
pub fn rt_thread_local_new(_args: &[Value]) -> Result<Value, CompileError> {
    let mut next = NEXT_TLS_HANDLE.lock().unwrap();
    let handle = *next;
    *next += 1;
    drop(next);
    TLS_REGISTRY.lock().unwrap().insert(handle, HashMap::new());
    Ok(Value::Int(handle))
}

/// Get the tagged value stored for this thread. Returns NIL if unset.
pub fn rt_thread_local_get(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_thread_local_get expects 1 argument (tls: i64)".to_string(),
        ));
    }
    let handle = match &args[0] {
        Value::Int(h) => *h,
        _ => {
            return Err(CompileError::Runtime(
                "rt_thread_local_get expects integer handle".to_string(),
            ))
        }
    };
    let registry = TLS_REGISTRY.lock().unwrap();
    let value = registry
        .get(&handle)
        .and_then(|slot| slot.get(&tls_thread_key()))
        .cloned()
        .unwrap_or(Value::Nil);
    Ok(value)
}

/// Set the value for this thread in the given TLS handle.
pub fn rt_thread_local_set(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::Runtime(
            "rt_thread_local_set expects 2 arguments (tls: i64, value: i64)".to_string(),
        ));
    }
    let handle = match &args[0] {
        Value::Int(h) => *h,
        _ => {
            return Err(CompileError::Runtime(
                "rt_thread_local_set expects integer handle".to_string(),
            ))
        }
    };
    let value = args[1].clone();
    let mut registry = TLS_REGISTRY.lock().unwrap();
    if let Some(slot) = registry.get_mut(&handle) {
        slot.insert(tls_thread_key(), value);
    }
    Ok(Value::Nil)
}

/// Interpreter counterpart of the raw-i64 TLS ABI, distinct from tagged values.
pub fn rt_thread_local_get_i64(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_thread_local_get_i64 expects 1 argument (tls: i64)".to_string(),
        ));
    }
    let handle = match &args[0] {
        Value::Int(h) => *h,
        _ => return Err(CompileError::Runtime("rt_thread_local_get_i64 expects integer handle".to_string())),
    };
    let registry = TLS_REGISTRY_I64.lock().unwrap();
    Ok(Value::Int(registry.get(&handle)
        .and_then(|slot| slot.get(&tls_thread_key()))
        .copied()
        .unwrap_or(0)))
}

pub fn rt_thread_local_set_i64(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::Runtime(
            "rt_thread_local_set_i64 expects 2 arguments (tls: i64, value: i64)".to_string(),
        ));
    }
    let (handle, value) = match (&args[0], &args[1]) {
        (Value::Int(handle), Value::Int(value)) => (*handle, *value),
        _ => return Err(CompileError::Runtime("rt_thread_local_set_i64 expects integer handle and value".to_string())),
    };
    let tagged_registry = TLS_REGISTRY.lock().unwrap();
    if tagged_registry.contains_key(&handle) {
        TLS_REGISTRY_I64.lock().unwrap()
            .entry(handle).or_default().insert(tls_thread_key(), value);
    }
    Ok(Value::Nil)
}

/// Free a TLS handle and all per-thread values stored in it.
pub fn rt_thread_local_free(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::Runtime(
            "rt_thread_local_free expects 1 argument (tls: i64)".to_string(),
        ));
    }
    let handle = match &args[0] {
        Value::Int(h) => *h,
        _ => {
            return Err(CompileError::Runtime(
                "rt_thread_local_free expects integer handle".to_string(),
            ))
        }
    };
    TLS_REGISTRY.lock().unwrap().remove(&handle);
    TLS_REGISTRY_I64.lock().unwrap().remove(&handle);
    Ok(Value::Nil)
}

// ============================================================================
// Tests: spawn/join must agree on WHICH registry holds the result
// ============================================================================

#[cfg(test)]
mod backend_aware_spawn_tests {
    use super::*;

    /// Every backend the enum can name. A new variant added without a matching
    /// spawn path will fail to compile here rather than silently return nil.
    fn all_backends() -> Vec<ConcurrentBackend> {
        vec![ConcurrentBackend::PureStd, ConcurrentBackend::Native]
    }

    /// REPRODUCING TEST for
    /// `native_concurrent_backend_spawn_not_backend_aware_join_is_2026-08-04`.
    ///
    /// Before the fix, spawn always allocated from `NEXT_HANDLE_ID` and stored into
    /// the local `THREAD_RESULTS`, while `rt_thread_join` under a non-PureStd
    /// backend read `registry.thread`. The join found nothing and
    /// `NativeThreadProvider::thread_join`'s `.unwrap_or(Value::Nil)` handed back
    /// nil — silently, with no error. This asserts the exact reported symptom.
    #[test]
    fn native_backend_spawn_result_survives_join() {
        let _guard = lock_test_registry();
        set_concurrent_registry(ConcurrentProviderRegistry::new(ConcurrentBackend::Native));

        let handle = alloc_thread_handle_id();
        store_thread_result(handle, Value::Int(42)).expect("store must succeed");

        let joined = rt_thread_join(&[Value::Int(handle)]).expect("join must succeed");
        assert_eq!(
            joined,
            Value::Int(42),
            "join returned {:?} — spawn stored the result somewhere join does not read",
            joined
        );
        assert_ne!(joined, Value::Nil, "join silently returned nil");
    }

    /// SIMILAR-BUG-PREVENTION TEST — generalizes to the defect CLASS:
    /// "a provider registry that only SOME paths on a round trip consult".
    ///
    /// For EVERY backend, and for several value shapes (not just the int in the
    /// bug report), a spawn-side store must be observable by the join-side read,
    /// and `rt_thread_is_done` must agree. Any future backend, or any future
    /// divergence between the allocate/store/read halves, fails here.
    #[test]
    fn spawn_and_join_agree_for_every_backend_and_value_shape() {
        let _guard = lock_test_registry();
        let shapes = vec![
            Value::Int(7),
            Value::text("hello".to_string()),
            Value::Bool(true),
            Value::Float(1.5),
        ];

        for backend in all_backends() {
            set_concurrent_registry(ConcurrentProviderRegistry::new(backend));

            let mut expected = Vec::new();
            // Allocate several handles first: a shared counter that is not
            // backend-aware would also collide, not merely lose values.
            for shape in &shapes {
                let handle = alloc_thread_handle_id();
                store_thread_result(handle, shape.clone())
                    .unwrap_or_else(|e| panic!("{:?}: store failed: {:?}", backend, e));
                expected.push((handle, shape.clone()));
            }

            let ids: Vec<i64> = expected.iter().map(|(h, _)| *h).collect();
            let mut sorted = ids.clone();
            sorted.sort_unstable();
            sorted.dedup();
            assert_eq!(
                sorted.len(),
                ids.len(),
                "{:?}: spawn handed out duplicate handle ids {:?}",
                backend,
                ids
            );

            for (handle, want) in expected {
                let done = rt_thread_is_done(&[Value::Int(handle)])
                    .unwrap_or_else(|e| panic!("{:?}: is_done failed: {:?}", backend, e));
                assert_eq!(
                    done,
                    Value::Int(1),
                    "{:?}: handle {} reported not-done after a stored result",
                    backend,
                    handle
                );

                let got = rt_thread_join(&[Value::Int(handle)])
                    .unwrap_or_else(|e| panic!("{:?}: join failed: {:?}", backend, e));
                assert_eq!(
                    got, want,
                    "{:?}: handle {} joined as {:?}, expected {:?} — the spawn-side \
                     store and the join-side read are consulting different stores",
                    backend, handle, got, want
                );
            }
        }

        set_concurrent_registry(ConcurrentProviderRegistry::new(ConcurrentBackend::PureStd));
    }

    #[test]
    fn rt_thread_error_reports_worker_failure_without_blocking_or_raising() {
        let _guard = lock_test_registry();
        clear_concurrency_registries();
        // Invalid handle returns empty string without error.
        assert_eq!(rt_thread_error(&[Value::Int(99999)]).unwrap(), Value::text(String::new()));

        // Spawn a worker whose slot records a runtime error.
        let handle_id = alloc_thread_handle_id();
        let err_slot = Arc::new(Mutex::new(None));
        let worker_err = Arc::clone(&err_slot);
        let worker = thread::spawn(move || {
            *worker_err.lock().unwrap() = Some("division by zero".to_string());
            Err(CompileError::Runtime("division by zero".to_string()))
        });
        THREAD_HANDLES.lock().unwrap().insert(handle_id, (worker, err_slot));
        while rt_thread_is_done(&[Value::Int(handle_id)]).unwrap() == Value::Int(0) {
            thread::sleep(std::time::Duration::from_millis(2));
        }
        let got = rt_thread_error(&[Value::Int(handle_id)]).expect("rt_thread_error must not raise");
        assert_eq!(got, Value::text("division by zero".to_string()));
        // Querying does not consume the handle.
        let again = rt_thread_error(&[Value::Int(handle_id)]).expect("rt_thread_error must be repeatable");
        assert_eq!(again, Value::text("division by zero".to_string()));
        rt_thread_free(&[Value::Int(handle_id)]).unwrap();
        assert_eq!(rt_thread_error(&[Value::Int(handle_id)]).unwrap(), Value::text(String::new()));
    }

    #[test]
    fn sffi_mutex_handles_are_checked_and_stateful() {
        let _guard = lock_test_registry();
        clear_concurrency_registries();
        let handle = match spl_mutex_create(&[]).expect("mutex create must succeed") {
            Value::Int(handle) if handle > 0 => handle,
            other => panic!("mutex create fabricated an invalid handle: {other:?}"),
        };
        assert_eq!(spl_mutex_try_lock(&[Value::Int(handle)]).unwrap(), Value::Bool(true));
        assert_eq!(spl_mutex_try_lock(&[Value::Int(handle)]).unwrap(), Value::Bool(false));
        assert!(spl_mutex_destroy(&[Value::Int(handle)]).is_err());
        assert_eq!(spl_mutex_unlock(&[Value::Int(handle)]).unwrap(), Value::Bool(true));
        assert_eq!(spl_mutex_destroy(&[Value::Int(handle)]).unwrap(), Value::Nil);
        assert!(spl_mutex_lock(&[Value::Int(handle)]).is_err());
        assert!(spl_mutex_lock(&[Value::Int(0)]).is_err());
    }

    #[test]
    fn join_isolated_thread_propagates_e3017_panic_payload() {
        let _guard = lock_test_registry();
        let handle_id = alloc_thread_handle_id();
        let worker = std::thread::spawn(move || -> Result<Value, CompileError> {
            std::panic::panic_any("worker boom");
        });
        THREAD_HANDLES
            .lock()
            .unwrap()
            .insert(handle_id, (worker, Arc::new(Mutex::new(None))));
        let err = rt_thread_join(&[Value::Int(handle_id)]).expect_err("panicking worker must return Err");
        let payload = err
            .panic_payload()
            .expect("worker panic must carry E3017 panic payload");
        assert!(payload.contains("worker boom"), "unexpected payload: {payload}");
    }
}

// ---- CPU topology, thread pinning, raw-address atomics (fiber scheduler) ----
// Thin shims over the linked runtime twins (`simple_runtime::cpu_topology`,
// `simple_runtime::parallel`), so worker threads spawned by the interpreter
// can be pinned and share lock-free run queues in raw memory.

fn int_arg(args: &[Value], idx: usize, symbol: &str) -> Result<i64, CompileError> {
    match args.get(idx) {
        Some(Value::Int(n)) => Ok(*n),
        Some(Value::UInt { value, .. }) => Ok(*value as i64),
        other => Err(CompileError::semantic(format!(
            "{symbol}: argument {idx} must be an integer, got {:?}",
            other
        ))),
    }
}

pub fn rt_cpu_topology_count(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(simple_runtime::cpu_topology::rt_cpu_topology_count()))
}

pub fn rt_cpu_topology_field(args: &[Value]) -> Result<Value, CompileError> {
    let index = int_arg(args, 0, "rt_cpu_topology_field")?;
    let field = int_arg(args, 1, "rt_cpu_topology_field")?;
    Ok(Value::Int(simple_runtime::cpu_topology::rt_cpu_topology_field(index, field)))
}

pub fn rt_thread_pin_current(args: &[Value]) -> Result<Value, CompileError> {
    let index = int_arg(args, 0, "rt_thread_pin_current")?;
    Ok(Value::Bool(simple_runtime::cpu_topology::rt_thread_pin_current(index)))
}

pub fn rt_thread_current_cpu(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(simple_runtime::cpu_topology::rt_thread_current_cpu()))
}

fn atomic_cell(args: &[Value], symbol: &str) -> Result<*mut i64, CompileError> {
    let addr = int_arg(args, 0, symbol)?;
    if addr == 0 || addr % 8 != 0 {
        return Err(CompileError::runtime(format!("{symbol}: address must be non-null and 8-byte aligned")));
    }
    Ok(addr as usize as *mut i64)
}

/// `rt_par_atomic_i64_is_lock_free(addr) -> i64`: 1 when `addr` names an
/// aligned i64 cell on a lock-free target. Null/misaligned yields 0 (not an
/// error), matching the runtime contract.
pub fn rt_par_atomic_i64_is_lock_free(args: &[Value]) -> Result<Value, CompileError> {
    let addr = int_arg(args, 0, "rt_par_atomic_i64_is_lock_free")?;
    Ok(Value::Int(unsafe {
        simple_runtime::rt_par_atomic_i64_is_lock_free(addr as usize as *mut i64)
    }))
}

pub fn rt_par_atomic_load_i64(args: &[Value]) -> Result<Value, CompileError> {
    let ptr = atomic_cell(args, "rt_par_atomic_load_i64")?;
    Ok(Value::Int(unsafe { simple_runtime::rt_par_atomic_load_i64(ptr) }))
}

pub fn rt_par_atomic_add_i64(args: &[Value]) -> Result<Value, CompileError> {
    let ptr = atomic_cell(args, "rt_par_atomic_add_i64")?;
    let value = int_arg(args, 1, "rt_par_atomic_add_i64")?;
    Ok(Value::Int(unsafe { simple_runtime::rt_par_atomic_add_i64(ptr, value) }))
}

pub fn rt_par_atomic_xchg_i64(args: &[Value]) -> Result<Value, CompileError> {
    let ptr = atomic_cell(args, "rt_par_atomic_xchg_i64")?;
    let value = int_arg(args, 1, "rt_par_atomic_xchg_i64")?;
    Ok(Value::Int(unsafe { simple_runtime::rt_par_atomic_xchg_i64(ptr, value) }))
}

pub fn rt_par_atomic_cmpxchg_i64(args: &[Value]) -> Result<Value, CompileError> {
    let ptr = atomic_cell(args, "rt_par_atomic_cmpxchg_i64")?;
    let expected = int_arg(args, 1, "rt_par_atomic_cmpxchg_i64")?;
    let value = int_arg(args, 2, "rt_par_atomic_cmpxchg_i64")?;
    Ok(Value::Int(unsafe { simple_runtime::rt_par_atomic_cmpxchg_i64(ptr, expected, value) }))
}

// ---------------------------------------------------------------------------
// spl_condvar_* : interpreter counterpart of the native condition-variable ABI
// (runtime_thread.c). Waiting atomically releases the SFFI mutex, blocks until
// the signal generation moves, then re-acquires the mutex.
// ---------------------------------------------------------------------------

fn sffi_handle_args(args: &[Value], count: usize, operation: &str) -> Result<Vec<i64>, CompileError> {
    if args.len() != count {
        return Err(CompileError::Runtime(format!("{operation} expects {count} argument(s)")));
    }
    args.iter()
        .map(|a| match a {
            Value::Int(v) => Ok(*v),
            _ => Err(CompileError::Runtime(format!("{operation} expects integer arguments"))),
        })
        .collect()
}

fn sffi_condvar_lookup(handle: i64) -> Result<Arc<(Mutex<u64>, Condvar)>, CompileError> {
    SFFI_CONDVARS
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI condvar registry poisoned".to_string()))?
        .get(&handle)
        .cloned()
        .ok_or_else(|| CompileError::Runtime("unknown SFFI condvar handle".to_string()))
}

pub fn spl_condvar_create(_args: &[Value]) -> Result<Value, CompileError> {
    let mut next = NEXT_SFFI_CONDVAR_ID
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI condvar id registry poisoned".to_string()))?;
    let handle = *next;
    *next = next
        .checked_add(1)
        .ok_or_else(|| CompileError::Runtime("SFFI condvar handles exhausted".to_string()))?;
    SFFI_CONDVARS
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI condvar registry poisoned".to_string()))?
        .insert(handle, Arc::new((Mutex::new(0), Condvar::new())));
    Ok(Value::Int(handle))
}

fn sffi_condvar_wait_impl(cv_handle: i64, mutex_handle: i64, timeout: Option<Duration>) -> Result<bool, CompileError> {
    let cv = sffi_condvar_lookup(cv_handle)?;
    let mutex = sffi_mutex_lookup(mutex_handle)?;
    let (generation, cvar) = &*cv;
    let (state, wake) = &*mutex;
    // Hold the generation lock across the unlock so a signal cannot be lost.
    let mut gen = generation
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI condvar poisoned".to_string()))?;
    let start = *gen;
    {
        let mut locked = state
            .lock()
            .map_err(|_| CompileError::Runtime("SFFI mutex poisoned".to_string()))?;
        if !*locked {
            return Err(CompileError::Runtime("spl_condvar_wait called without holding the mutex".to_string()));
        }
        *locked = false;
        wake.notify_one();
    }
    let signalled = match timeout {
        None => {
            while *gen == start {
                gen = cvar
                    .wait(gen)
                    .map_err(|_| CompileError::Runtime("SFFI condvar poisoned".to_string()))?;
            }
            true
        }
        Some(limit) => {
            let (guard, result) = cvar
                .wait_timeout_while(gen, limit, |g| *g == start)
                .map_err(|_| CompileError::Runtime("SFFI condvar poisoned".to_string()))?;
            gen = guard;
            !result.timed_out()
        }
    };
    drop(gen);
    let mut locked = state
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI mutex poisoned".to_string()))?;
    while *locked {
        locked = wake
            .wait(locked)
            .map_err(|_| CompileError::Runtime("SFFI mutex poisoned".to_string()))?;
    }
    *locked = true;
    Ok(signalled)
}

pub fn spl_condvar_wait(args: &[Value]) -> Result<Value, CompileError> {
    let h = sffi_handle_args(args, 2, "spl_condvar_wait")?;
    Ok(Value::Bool(sffi_condvar_wait_impl(h[0], h[1], None)?))
}

pub fn spl_condvar_wait_timeout(args: &[Value]) -> Result<Value, CompileError> {
    let h = sffi_handle_args(args, 3, "spl_condvar_wait_timeout")?;
    let millis = h[2].max(0) as u64;
    Ok(Value::Bool(sffi_condvar_wait_impl(h[0], h[1], Some(Duration::from_millis(millis)))?))
}

fn sffi_condvar_wake(args: &[Value], operation: &str, all: bool) -> Result<Value, CompileError> {
    let h = sffi_handle_args(args, 1, operation)?;
    let cv = sffi_condvar_lookup(h[0])?;
    let (generation, cvar) = &*cv;
    let mut gen = generation
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI condvar poisoned".to_string()))?;
    *gen = gen.wrapping_add(1);
    if all {
        cvar.notify_all();
    } else {
        cvar.notify_one();
    }
    Ok(Value::Bool(true))
}

pub fn spl_condvar_signal(args: &[Value]) -> Result<Value, CompileError> {
    sffi_condvar_wake(args, "spl_condvar_signal", false)
}

pub fn spl_condvar_broadcast(args: &[Value]) -> Result<Value, CompileError> {
    sffi_condvar_wake(args, "spl_condvar_broadcast", true)
}

pub fn spl_condvar_destroy(args: &[Value]) -> Result<Value, CompileError> {
    let h = sffi_handle_args(args, 1, "spl_condvar_destroy")?;
    SFFI_CONDVARS
        .lock()
        .map_err(|_| CompileError::Runtime("SFFI condvar registry poisoned".to_string()))?
        .remove(&h[0]);
    Ok(Value::Nil)
}

#[cfg(test)]
mod condvar_tests {
    use super::*;

    fn int(v: &Value) -> i64 {
        match v {
            Value::Int(i) => *i,
            other => panic!("expected int, got {other:?}"),
        }
    }

    #[test]
    fn signal_wakes_a_waiter_and_timeout_reports_false() {
        let _guard = lock_test_registry();
        let m = int(&spl_mutex_create(&[]).unwrap());
        let cv = int(&spl_condvar_create(&[]).unwrap());
        // Nobody signals: a short wait times out and still returns holding the mutex.
        spl_mutex_lock(&[Value::Int(m)]).unwrap();
        let r = spl_condvar_wait_timeout(&[Value::Int(cv), Value::Int(m), Value::Int(20)]).unwrap();
        assert!(matches!(r, Value::Bool(false)));
        spl_mutex_unlock(&[Value::Int(m)]).unwrap();
        // A signal from another thread wakes an untimed waiter.
        let (ready, locked) = sync_channel(0);
        let waiter = std::thread::spawn(move || {
            spl_mutex_lock(&[Value::Int(m)]).unwrap();
            ready.send(()).unwrap();
            let r = spl_condvar_wait(&[Value::Int(cv), Value::Int(m)]).unwrap();
            spl_mutex_unlock(&[Value::Int(m)]).unwrap();
            matches!(r, Value::Bool(true))
        });
        // Reacquisition proves the waiter has entered the atomic unlock/wait.
        locked.recv_timeout(Duration::from_secs(5)).unwrap();
        spl_mutex_lock(&[Value::Int(m)]).unwrap();
        spl_condvar_signal(&[Value::Int(cv)]).unwrap();
        spl_mutex_unlock(&[Value::Int(m)]).unwrap();
        assert!(waiter.join().unwrap());
        spl_condvar_destroy(&[Value::Int(cv)]).unwrap();
        spl_mutex_destroy(&[Value::Int(m)]).unwrap();
    }
}
