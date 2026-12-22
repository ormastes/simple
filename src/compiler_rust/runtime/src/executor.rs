//! Future Executor - JavaScript-style Promise/Future execution system
//!
//! Provides two execution modes:
//! - **Threaded (default)**: Futures run in a background thread pool, similar to JavaScript's event loop
//! - **Manual (embedded)**: Futures are queued and must be explicitly polled, suitable for embedded systems
//!
//! # Architecture
//!
//! ```text
//! ┌─────────────────────────────────────────────────────────────────┐
//! │                         FutureExecutor                          │
//! ├─────────────────────────────────────────────────────────────────┤
//! │  Mode: Threaded                   │  Mode: Manual              │
//! │  ┌─────────────────────────┐     │  ┌────────────────────────┐│
//! │  │     Thread Pool         │     │  │    Pending Queue       ││
//! │  │  ┌─────┐ ┌─────┐        │     │  │  ┌─────┐ ┌─────┐       ││
//! │  │  │ W1  │ │ W2  │ ...    │     │  │  │ F1  │ │ F2  │ ...   ││
//! │  │  └─────┘ └─────┘        │     │  │  └─────┘ └─────┘       ││
//! │  │                         │     │  │                        ││
//! │  │  Futures execute in     │     │  │  Futures wait until    ││
//! │  │  background threads     │     │  │  poll() is called      ││
//! │  └─────────────────────────┘     │  └────────────────────────┘│
//! └─────────────────────────────────────────────────────────────────┘
//! ```

use std::cell::Cell;
use std::collections::VecDeque;
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, RwLock};
use std::thread::{self, JoinHandle};
use std::time::Duration;

unsafe extern "C" {
    fn rt_pool_worker_block_begin();
    fn rt_pool_worker_block_end();
}

/// Last panic message recorded by a worker task. Poison-safe: uses unwrap_or_else on access.
static LAST_TASK_PANIC: Mutex<Option<String>> = Mutex::new(None);

/// Execution mode for futures
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum AsyncMode {
    /// Futures execute in background thread pool (default, like JavaScript)
    #[default]
    Threaded,
    /// Futures are queued and must be polled manually (for embedded systems)
    Manual,
}

/// Task wrapper for the executor
pub struct Task {
    id: u64,
    work: Box<dyn FnOnce() + Send + 'static>,
}

thread_local! {
    static CURRENT_EXECUTOR_TASK_ID: Cell<u64> = const { Cell::new(0) };
}

struct CurrentExecutorTaskGuard {
    previous: u64,
}

impl Drop for CurrentExecutorTaskGuard {
    fn drop(&mut self) {
        CURRENT_EXECUTOR_TASK_ID.with(|cell| cell.set(self.previous));
    }
}

fn enter_current_executor_task(task_id: u64) -> CurrentExecutorTaskGuard {
    let previous = CURRENT_EXECUTOR_TASK_ID.with(|cell| {
        let previous = cell.get();
        cell.set(task_id);
        previous
    });
    CurrentExecutorTaskGuard { previous }
}

fn current_executor_task_id() -> u64 {
    CURRENT_EXECUTOR_TASK_ID.with(Cell::get)
}

impl Task {
    fn new(id: u64, work: impl FnOnce() + Send + 'static) -> Self {
        Task {
            id,
            work: Box::new(work),
        }
    }

    fn execute(self) {
        let _task_scope = enter_current_executor_task(self.id);
        (self.work)();
    }
}

/// Promise state for tracking completion
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PromiseState {
    Pending,
    Fulfilled,
    Rejected,
}

/// A Promise-style future that can be resolved or rejected
pub struct Promise<T> {
    state: Arc<RwLock<PromiseState>>,
    value: Arc<Mutex<Option<Result<T, String>>>>,
    waker: Arc<(Mutex<bool>, Condvar)>,
}

impl<T: Clone> Promise<T> {
    /// Create a new pending promise
    pub fn new() -> Self {
        Promise {
            state: Arc::new(RwLock::new(PromiseState::Pending)),
            value: Arc::new(Mutex::new(None)),
            waker: Arc::new((Mutex::new(false), Condvar::new())),
        }
    }

    /// Resolve the promise with a value
    pub fn resolve(&self, value: T) {
        let mut v = self.value.lock().unwrap();
        if v.is_none() {
            *v = Some(Ok(value));
            *self.state.write().unwrap() = PromiseState::Fulfilled;
            self.wake();
        }
    }

    /// Reject the promise with an error
    pub fn reject(&self, error: String) {
        let mut v = self.value.lock().unwrap();
        if v.is_none() {
            *v = Some(Err(error));
            *self.state.write().unwrap() = PromiseState::Rejected;
            self.wake();
        }
    }

    /// Wake any waiting threads
    fn wake(&self) {
        let (lock, cvar) = &*self.waker;
        let mut ready = lock.lock().unwrap();
        *ready = true;
        cvar.notify_all();
    }

    /// Get the current state
    pub fn state(&self) -> PromiseState {
        *self.state.read().unwrap()
    }

    /// Check if the promise is settled (fulfilled or rejected)
    pub fn is_settled(&self) -> bool {
        self.state() != PromiseState::Pending
    }

    /// Wait for the promise to settle and return the result
    pub fn wait(&self) -> Result<T, String> {
        let (lock, cvar) = &*self.waker;
        let mut ready = lock.lock().unwrap();
        while !*ready {
            ready = cvar.wait(ready).unwrap();
        }
        self.value
            .lock()
            .unwrap()
            .clone()
            .unwrap_or_else(|| Err("Promise not settled".to_string()))
    }

    /// Try to get the result without blocking
    pub fn try_get(&self) -> Option<Result<T, String>> {
        if self.is_settled() {
            self.value.lock().unwrap().clone()
        } else {
            None
        }
    }
}

impl<T: Clone> Clone for Promise<T> {
    fn clone(&self) -> Self {
        Promise {
            state: self.state.clone(),
            value: self.value.clone(),
            waker: self.waker.clone(),
        }
    }
}

impl<T> Default for Promise<T>
where
    T: Clone,
{
    fn default() -> Self {
        Self::new()
    }
}

/// The global future executor
pub struct FutureExecutor {
    mode: RwLock<AsyncMode>,
    /// Thread pool workers (only used in Threaded mode)
    workers: Mutex<Vec<JoinHandle<()>>>,
    /// Task queue for thread pool
    task_queue: Arc<(Mutex<VecDeque<Task>>, Condvar)>,
    /// Pending tasks for manual mode
    pending_tasks: Mutex<VecDeque<Task>>,
    /// Next task ID
    next_task_id: AtomicU64,
    /// Number of worker threads
    worker_count: AtomicUsize,
    /// Shutdown flag (Arc for thread safety)
    shutdown: Arc<AtomicBool>,
    /// Whether the executor has been started
    started: AtomicBool,
}

impl FutureExecutor {
    /// Create a new executor with the specified mode
    pub fn new(mode: AsyncMode) -> Self {
        FutureExecutor {
            mode: RwLock::new(mode),
            workers: Mutex::new(Vec::new()),
            task_queue: Arc::new((Mutex::new(VecDeque::new()), Condvar::new())),
            pending_tasks: Mutex::new(VecDeque::new()),
            next_task_id: AtomicU64::new(1),
            worker_count: AtomicUsize::new(4), // Default 4 workers
            shutdown: Arc::new(AtomicBool::new(false)),
            started: AtomicBool::new(false),
        }
    }

    /// Create a new executor with default settings (Threaded mode)
    pub fn default_executor() -> Self {
        Self::new(AsyncMode::Threaded)
    }

    /// Set the number of worker threads (only affects Threaded mode)
    pub fn set_worker_count(&self, count: usize) {
        self.worker_count.store(count.max(1), Ordering::SeqCst);
    }

    /// Get the current execution mode
    pub fn mode(&self) -> AsyncMode {
        *self.mode.read().unwrap()
    }

    /// Set the execution mode (must be called before start)
    pub fn set_mode(&self, mode: AsyncMode) {
        if !self.started.load(Ordering::SeqCst) {
            *self.mode.write().unwrap() = mode;
        }
    }

    /// Start the executor (spawns worker threads in Threaded mode)
    pub fn start(&self) {
        if self.started.swap(true, Ordering::SeqCst) {
            return; // Already started
        }

        if self.mode() == AsyncMode::Threaded {
            self.spawn_workers();
        }
    }

    /// Spawn worker threads for the thread pool
    fn spawn_workers(&self) {
        crate::value::note_user_threads_started();
        let count = self.worker_count.load(Ordering::SeqCst);
        let mut workers = self.workers.lock().unwrap();

        for i in 0..count {
            let queue = self.task_queue.clone();
            let shutdown = self.shutdown.clone();

            let handle = thread::Builder::new()
                .name(format!("simple-future-worker-{}", i))
                .spawn(move || {
                    loop {
                        let (lock, cvar) = &*queue;
                        let mut tasks = lock.lock().unwrap_or_else(|e| e.into_inner());

                        // Wait for a task or shutdown
                        while tasks.is_empty() && !shutdown.load(Ordering::SeqCst) {
                            tasks = cvar.wait(tasks).unwrap_or_else(|e| e.into_inner());
                        }

                        if shutdown.load(Ordering::SeqCst) && tasks.is_empty() {
                            break;
                        }

                        if let Some(task) = tasks.pop_front() {
                            let task_id = task.id;
                            drop(tasks); // Release lock before executing
                            let result = panic::catch_unwind(AssertUnwindSafe(|| task.execute()));
                            if let Err(panic_info) = result {
                                let msg = if let Some(s) = panic_info.downcast_ref::<&str>() {
                                    s.to_string()
                                } else if let Some(s) = panic_info.downcast_ref::<String>() {
                                    s.clone()
                                } else {
                                    "<unknown panic payload>".to_string()
                                };
                                eprintln!("[simple-executor] task {} panicked: {}", task_id, msg);
                                *LAST_TASK_PANIC.lock().unwrap_or_else(|e| e.into_inner()) = Some(msg);
                            }
                        }
                    }
                })
                .expect("Failed to spawn worker thread");

            workers.push(handle);
        }
    }

    /// Submit a task to the executor
    pub fn submit<F>(&self, work: F) -> u64
    where
        F: FnOnce() + Send + 'static,
    {
        let task_id = self.next_task_id.fetch_add(1, Ordering::SeqCst);
        let task = Task::new(task_id, work);

        match self.mode() {
            AsyncMode::Threaded => {
                // Ensure executor is started
                if !self.started.load(Ordering::SeqCst) {
                    self.start();
                }

                let (lock, cvar) = &*self.task_queue;
                let mut queue = lock.lock().unwrap();
                queue.push_back(task);
                cvar.notify_one();
            }
            AsyncMode::Manual => {
                // Queue for manual polling
                let mut pending = self.pending_tasks.lock().unwrap();
                pending.push_back(task);
            }
        }

        task_id
    }

    /// Poll and execute one pending task (Manual mode only)
    /// Returns true if a task was executed
    pub fn poll_one(&self) -> bool {
        if self.mode() != AsyncMode::Manual {
            return false;
        }

        let task = {
            let mut pending = self.pending_tasks.lock().unwrap();
            pending.pop_front()
        };

        if let Some(task) = task {
            let task_id = task.id;
            let result = panic::catch_unwind(AssertUnwindSafe(|| task.execute()));
            if let Err(panic_info) = result {
                let msg = if let Some(s) = panic_info.downcast_ref::<&str>() {
                    s.to_string()
                } else if let Some(s) = panic_info.downcast_ref::<String>() {
                    s.clone()
                } else {
                    "<unknown panic payload>".to_string()
                };
                eprintln!("[simple-executor] task {} panicked: {}", task_id, msg);
                *LAST_TASK_PANIC.lock().unwrap_or_else(|e| e.into_inner()) = Some(msg);
            }
            true
        } else {
            false
        }
    }

    /// Poll and execute all pending tasks (Manual mode only)
    /// Returns the number of tasks executed
    pub fn poll_all(&self) -> usize {
        if self.mode() != AsyncMode::Manual {
            return 0;
        }

        let mut count = 0;
        while self.poll_one() {
            count += 1;
        }
        count
    }

    /// Get the number of pending tasks (Manual mode only)
    pub fn pending_count(&self) -> usize {
        if self.mode() != AsyncMode::Manual {
            return 0;
        }
        self.pending_tasks.lock().unwrap().len()
    }

    /// Shutdown the executor
    pub fn shutdown(&self) {
        // Set the flag under the queue lock: a worker that has just read it as
        // false holds the lock until it waits, so it cannot miss the wakeup.
        let (lock, cvar) = &*self.task_queue;
        let queue = lock.lock().unwrap_or_else(|e| e.into_inner());
        self.shutdown.store(true, Ordering::SeqCst);
        drop(queue);
        cvar.notify_all();

        // Join all workers
        let mut workers = self.workers.lock().unwrap_or_else(|e| e.into_inner());
        for handle in workers.drain(..) {
            if let Err(e) = handle.join() {
                let msg = if let Some(s) = e.downcast_ref::<&str>() {
                    s.to_string()
                } else if let Some(s) = e.downcast_ref::<String>() {
                    s.clone()
                } else {
                    "<unknown>".to_string()
                };
                eprintln!("[simple-executor] worker thread panicked at shutdown: {}", msg);
            }
        }
    }
}

impl Drop for FutureExecutor {
    fn drop(&mut self) {
        self.shutdown();
    }
}

/// Return and clear the last panic message recorded by a worker task, if any.
/// Poison-safe: if the lock is poisoned (due to a panic while storing), recovers the inner value.
pub fn take_last_task_panic() -> Option<String> {
    LAST_TASK_PANIC.lock().unwrap_or_else(|e| e.into_inner()).take()
}

// Global executor instance
lazy_static::lazy_static! {
    static ref GLOBAL_EXECUTOR: FutureExecutor = FutureExecutor::default_executor();
}

/// Get the global executor
pub fn executor() -> &'static FutureExecutor {
    &GLOBAL_EXECUTOR
}

/// Configure the global executor mode
pub fn configure_async_mode(mode: AsyncMode) {
    GLOBAL_EXECUTOR.set_mode(mode);
}

/// Configure the number of worker threads
pub fn configure_worker_count(count: usize) {
    GLOBAL_EXECUTOR.set_worker_count(count);
}

/// Submit a task to the global executor
pub fn spawn<F>(work: F) -> u64
where
    F: FnOnce() + Send + 'static,
{
    GLOBAL_EXECUTOR.submit(work)
}

/// Poll one pending task (Manual mode only)
pub fn poll_one() -> bool {
    GLOBAL_EXECUTOR.poll_one()
}

/// Poll all pending tasks (Manual mode only)
pub fn poll_all() -> usize {
    GLOBAL_EXECUTOR.poll_all()
}

/// Get the number of pending tasks
pub fn pending_count() -> usize {
    GLOBAL_EXECUTOR.pending_count()
}

/// Check if we're in manual mode
pub fn is_manual_mode() -> bool {
    GLOBAL_EXECUTOR.mode() == AsyncMode::Manual
}

// ============================================================================
// SFFI Functions for Executor
// ============================================================================

/// Set the async execution mode.
/// mode: 0 = Threaded (default), 1 = Manual
/// Returns 1 on success, 0 if already started.
#[no_mangle]
pub extern "C" fn rt_executor_set_mode(mode: i64) -> i64 {
    let async_mode = match mode {
        0 => AsyncMode::Threaded,
        1 => AsyncMode::Manual,
        _ => return 0,
    };

    if GLOBAL_EXECUTOR.started.load(Ordering::SeqCst) {
        return 0;
    }

    GLOBAL_EXECUTOR.set_mode(async_mode);
    1
}

/// Get the current async execution mode.
/// Returns: 0 = Threaded, 1 = Manual
#[no_mangle]
pub extern "C" fn rt_executor_get_mode() -> i64 {
    match GLOBAL_EXECUTOR.mode() {
        AsyncMode::Threaded => 0,
        AsyncMode::Manual => 1,
    }
}

/// Start the executor (spawns worker threads in Threaded mode).
#[no_mangle]
pub extern "C" fn rt_executor_start() {
    GLOBAL_EXECUTOR.start();
}

/// Set the number of worker threads (only affects Threaded mode before start).
#[no_mangle]
pub extern "C" fn rt_executor_set_workers(count: i64) {
    if count > 0 {
        GLOBAL_EXECUTOR.set_worker_count(count as usize);
    }
}

/// Poll and execute one pending task (Manual mode only).
/// Returns 1 if a task was executed, 0 otherwise.
#[no_mangle]
pub extern "C" fn rt_executor_poll() -> i64 {
    if GLOBAL_EXECUTOR.poll_one() {
        1
    } else {
        0
    }
}

/// Poll and execute all pending tasks (Manual mode only).
/// Returns the number of tasks executed.
#[no_mangle]
pub extern "C" fn rt_executor_poll_all() -> i64 {
    GLOBAL_EXECUTOR.poll_all() as i64
}

/// Get the number of pending tasks (Manual mode only).
#[no_mangle]
pub extern "C" fn rt_executor_pending_count() -> i64 {
    GLOBAL_EXECUTOR.pending_count() as i64
}

/// Shutdown the executor and wait for all workers to finish.
#[no_mangle]
pub extern "C" fn rt_executor_shutdown() {
    GLOBAL_EXECUTOR.shutdown();
}

/// Check if the executor is in manual mode.
/// Returns 1 if manual mode, 0 if threaded mode.
#[no_mangle]
pub extern "C" fn rt_executor_is_manual() -> i64 {
    if is_manual_mode() {
        1
    } else {
        0
    }
}

/// Return the FutureExecutor task id currently executing on this thread.
///
/// A value of 0 means no FutureExecutor task is active on this thread.
#[no_mangle]
pub extern "C" fn rt_executor_current_task_id() -> i64 {
    current_executor_task_id() as i64
}

// ============================================================================
// Isolated Thread Support
// ============================================================================

use crate::value::RuntimeValue;

/// Handle for an isolated thread
#[repr(C)]
pub struct IsolatedThreadHandle {
    /// Thread join handle (boxed to be SFFI-safe)
    join_handle: Option<JoinHandle<RuntimeValue>>,
    /// What the worker was given, until the handle is joined or freed
    inputs: Option<Arc<WorkerInputs>>,
    /// Thread ID
    thread_id: u64,
    /// Whether the thread has been joined
    joined: AtomicBool,
}

// Track thread IDs
static NEXT_THREAD_ID: AtomicU64 = AtomicU64::new(1);

// Twin of runtime_value.h rt_native_word_exceeds_user_va: a native closure
// word above the target's user virtual-address ceiling cannot be an address,
// so it is the int-tagged (addr << 3) form generated code passes through a
// generic extern slot. aarch64 user VA is 48-bit and bits 56-63 of a real
// pointer may carry a Top-Byte-Ignore / MTE tag, so those are not compared.
#[cfg(target_arch = "aarch64")]
const NATIVE_USER_VA_MAX: u64 = 0x0000_ffff_ffff_ffff;
#[cfg(target_arch = "aarch64")]
const NATIVE_PTR_TAG_BITS: u64 = 0xff00_0000_0000_0000;
#[cfg(not(target_arch = "aarch64"))]
const NATIVE_USER_VA_MAX: u64 = 0x0000_7fff_ffff_ffff;
#[cfg(not(target_arch = "aarch64"))]
const NATIVE_PTR_TAG_BITS: u64 = 0;

fn native_word_exceeds_user_va(word: u64) -> bool {
    (word & !NATIVE_PTR_TAG_BITS) > NATIVE_USER_VA_MAX
}
// Codegen emits direct-function records as two 64-bit slots on every target
// ([fn_addr, marker] at offsets 0 and 8), so the marker is a u64, not a usize.
const NATIVE_DIRECT_FUNCTION_RECORD_MARKER: u64 = 0x5344_4952_4543_5446;
const NATIVE_RECORD_SLOT_WORDS: usize = std::mem::size_of::<u64>() / std::mem::size_of::<usize>();

enum NativeCallable {
    ClosureRecord {
        entry: usize,
        closure_ptr: u64,
        raw_worker_args: bool,
    },
    DirectFunction {
        entry: usize,
        raw_worker_args: bool,
    },
}

impl NativeCallable {
    fn raw_worker_args(&self) -> bool {
        match self {
            Self::ClosureRecord { raw_worker_args, .. } | Self::DirectFunction { raw_worker_args, .. } => {
                *raw_worker_args
            }
        }
    }
}

// Explicit worker-closure ABI kind, chosen by the SPAWNER from the static type
// of what it passes (doc/08_tracking/bug/
// isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12.md). The
// runtime never infers it from the word's value. Twin: runtime_thread.c
// RT_WORKER_CLOSURE_*.
//   ADDRESS  the word is a machine address of a code entry or a closure
//            record; worker arguments are passed through unchanged.
//   VALUE    the word is a tagged Simple RuntimeValue, decoded by its own tag:
//            TAG_INT  (addr << 3) -> raw native record/entry, raw i64 args;
//            TAG_HEAP (addr | 1)  -> heap record, RuntimeValue args;
//            any other tag is not a callable and is rejected.
// Any other kind is rejected (spawn returns 0).
pub const RT_WORKER_CLOSURE_ADDRESS: i64 = 1;
pub const RT_WORKER_CLOSURE_VALUE: i64 = 2;

/// (payload address, raw_worker_args) for an explicitly kinded closure word.
fn native_worker_closure_word(kind: i64, word: u64) -> Option<(u64, bool)> {
    let decoded = match kind {
        RT_WORKER_CLOSURE_ADDRESS => {
            // Validity, not a guess: a word above the user-VA ceiling is not
            // an address of this process.
            if native_word_exceeds_user_va(word) {
                return None;
            }
            (word, false)
        }
        RT_WORKER_CLOSURE_VALUE => match word & 0x7 {
            0x0 => (word >> 3, true),
            0x1 => (word & !0x7, false),
            _ => return None,
        },
        _ => return None,
    };
    if decoded.0 < 4096 {
        return None;
    }
    Some(decoded)
}

/// The word a worker receives for one boxed argument, or None when the value
/// cannot cross threads. A raw i64 worker needs both integer forms undone: the
/// immediate `v << 3` and the heap box of a wide |v|. Runs on the SPAWNER
/// thread: the box may belong to the spawner's transient scope. Twin:
/// runtime_thread.c rt_native_worker_arg.
fn native_worker_arg(
    value: RuntimeValue,
    raw_worker_args: bool,
    created: &mut Vec<RuntimeValue>,
) -> Option<RuntimeValue> {
    if raw_worker_args && (value.is_int() || value.as_heap_i64().is_some()) {
        return Some(RuntimeValue(value.as_int() as u64));
    }
    value.clone_for_isolated_thread_into(created)
}

/// The heap objects a worker was given: its registered closure and the copies
/// of its arguments. They belong to the spawner's transient scope (or session),
/// which may end first; the pins held here defer that until the worker is done
/// AND its handle is joined or freed. Without a scope they are permanent, like
/// any other object. Twin of the closure pin in runtime_thread.c RtThreadData.
struct WorkerInputs(Vec<RuntimeValue>);

impl Drop for WorkerInputs {
    fn drop(&mut self) {
        for value in &self.0 {
            crate::value::heap_unpin(*value);
        }
    }
}

/// One accepted spawn: what the worker calls and what it is given.
struct WorkerCall {
    callable: NativeCallable,
    args: Vec<RuntimeValue>,
    /// Held for its drop, after the worker returned.
    _inputs: Arc<WorkerInputs>,
}

impl WorkerCall {
    /// Runs on the SPAWNER thread. None = refused, with nothing kept.
    fn prepare(kind: i64, closure_ptr: u64, args: &[RuntimeValue]) -> Option<(Self, Arc<WorkerInputs>)> {
        crate::value::note_user_threads_started();
        let callable = unsafe { native_callable(kind, closure_ptr) }?;
        let mut inputs = Vec::new();
        let copies: Option<Vec<_>> = args
            .iter()
            .map(|arg| native_worker_arg(*arg, callable.raw_worker_args(), &mut inputs))
            .collect();
        let Some(args) = copies else {
            inputs.into_iter().for_each(crate::value::free_transient_heap);
            return None;
        };
        // Only a registered closure keeps its heap tag; a native record's
        // address is 8-aligned and owned by the spawner's program.
        if let NativeCallable::ClosureRecord { closure_ptr, .. } = callable {
            if RuntimeValue(closure_ptr).is_heap() {
                inputs.push(RuntimeValue(closure_ptr));
            }
        }
        for value in &inputs {
            crate::value::heap_pin(*value);
        }
        let inputs = Arc::new(WorkerInputs(inputs));
        let call = Self {
            callable,
            args,
            _inputs: Arc::clone(&inputs),
        };
        Some((call, inputs))
    }

    /// Runs on the worker thread. A closure record's entry takes the record as
    /// hidden first argument; a direct-function entry takes none (codegen calls
    /// it with arg_vals[1..]). C twin: runtime_thread.c rt_isolated_wrapper.
    fn run(self) -> RuntimeValue {
        type Value = RuntimeValue;
        unsafe {
            match (&self.callable, self.args.as_slice()) {
                (NativeCallable::ClosureRecord { entry, closure_ptr, .. }, &[a]) => {
                    let func: extern "C" fn(u64, Value) -> Value = std::mem::transmute(*entry);
                    func(*closure_ptr, a)
                }
                (NativeCallable::ClosureRecord { entry, closure_ptr, .. }, &[a, b]) => {
                    let func: extern "C" fn(u64, Value, Value) -> Value = std::mem::transmute(*entry);
                    func(*closure_ptr, a, b)
                }
                (NativeCallable::DirectFunction { entry, .. }, &[a]) => {
                    let func: extern "C" fn(Value) -> Value = std::mem::transmute(*entry);
                    func(a)
                }
                (NativeCallable::DirectFunction { entry, .. }, &[a, b]) => {
                    let func: extern "C" fn(Value, Value) -> Value = std::mem::transmute(*entry);
                    func(a, b)
                }
                _ => unreachable!("a worker takes one or two arguments"),
            }
        }
    }
}

// True only when `addr` lies inside an executable PT_LOAD segment of a loaded
// object (twin of runtime_thread.c rt_native_address_is_code). dladdr alone is
// not evidence: it also resolves DATA addresses, so a static closure record in
// .data/.bss would be called as code.
#[cfg(any(target_os = "linux", target_os = "freebsd", target_os = "netbsd", target_os = "openbsd"))]
unsafe fn native_address_is_code(addr: usize) -> bool {
    struct Probe {
        addr: usize,
        found: bool,
    }
    unsafe extern "C" fn visit(info: *mut libc::dl_phdr_info, _size: libc::size_t, raw: *mut libc::c_void) -> libc::c_int {
        let probe = &mut *(raw as *mut Probe);
        let info = &*info;
        for i in 0..info.dlpi_phnum as usize {
            let ph = &*info.dlpi_phdr.add(i);
            // ELF constants are local: the libc crate exports PT_LOAD/PF_X
            // only for some targets (not FreeBSD/NetBSD).
            const PT_LOAD: u32 = 1;
            const PF_X: u32 = 1;
            if ph.p_type != PT_LOAD || (ph.p_flags & PF_X) == 0 {
                continue;
            }
            let lo = (info.dlpi_addr as usize).wrapping_add(ph.p_vaddr as usize);
            if probe.addr >= lo && probe.addr - lo < ph.p_memsz as usize {
                probe.found = true;
                return 1;
            }
        }
        0
    }
    let mut probe = Probe {
        addr: ((addr as u64) & !NATIVE_PTR_TAG_BITS) as usize,
        found: false,
    };
    libc::dl_iterate_phdr(Some(visit), &mut probe as *mut Probe as *mut libc::c_void);
    probe.found
}

#[cfg(any(target_os = "macos", target_os = "ios"))]
unsafe fn native_address_is_code(addr: usize) -> bool {
    const VM_REGION_SUBMAP_SHORT_INFO_COUNT_64: libc::mach_msg_type_number_t = 12;
    extern "C" {
        static mach_task_self_: libc::mach_port_t;
        fn mach_vm_region_recurse(
            target_task: libc::vm_map_t,
            address: *mut u64,
            size: *mut u64,
            nesting_depth: *mut libc::natural_t,
            info: *mut libc::c_int,
            info_cnt: *mut libc::mach_msg_type_number_t,
        ) -> libc::kern_return_t;
    }

    let target = (addr as u64) & !NATIVE_PTR_TAG_BITS;
    if target < 4096 {
        return false;
    }
    let mut depth: libc::natural_t = 0;
    for _ in 0..16 {
        let mut region_addr: u64 = target;
        let mut region_size: u64 = 0;
        let mut info = [0 as libc::c_int; 12];
        let mut count: libc::mach_msg_type_number_t = VM_REGION_SUBMAP_SHORT_INFO_COUNT_64;
        let kr = mach_vm_region_recurse(
            mach_task_self_,
            &mut region_addr,
            &mut region_size,
            &mut depth,
            info.as_mut_ptr(),
            &mut count,
        );
        if kr != 0 || region_size == 0 {
            return false;
        }
        if target < region_addr || (target - region_addr) >= region_size {
            return false;
        }
        // vm_region_submap_short_info_data_64_t (#pragma pack(4), 48 bytes):
        // int offset 0 (byte 0) = protection; int offset 8 (byte 32) = is_submap.
        if info[8] != 0 {
            depth = depth.saturating_add(1);
            continue;
        }
        return (info[0] & libc::VM_PROT_EXECUTE) != 0;
    }
    false
}

#[cfg(all(
    unix,
    not(any(
        target_os = "linux",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd",
        target_os = "macos",
        target_os = "ios"
    ))
))]
unsafe fn native_address_is_code(addr: usize) -> bool {
    let mut info: libc::Dl_info = std::mem::zeroed();
    libc::dladdr(addr as *const libc::c_void, &mut info) != 0 && !info.dli_fname.is_null()
}

// Windows: committed, executable pages. VirtualQuery never faults on any
// address and takes no lock of ours, so the classifier stays lockless.
#[cfg(windows)]
unsafe fn native_address_is_code(addr: usize) -> bool {
    use windows_sys::Win32::System::Memory::{
        PAGE_EXECUTE, PAGE_EXECUTE_READ, PAGE_EXECUTE_READWRITE, PAGE_EXECUTE_WRITECOPY, PAGE_GUARD,
    };
    match native_query_region(addr) {
        Some((_, protect)) => {
            protect & PAGE_GUARD == 0
                && protect & (PAGE_EXECUTE | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE | PAGE_EXECUTE_WRITECOPY) != 0
        }
        None => false,
    }
}

#[cfg(not(any(unix, windows)))]
unsafe fn native_address_is_code(_addr: usize) -> bool {
    false
}

// (region end, protection) of the committed region containing `addr`.
#[cfg(windows)]
fn native_query_region(addr: usize) -> Option<(usize, u32)> {
    use windows_sys::Win32::System::Memory::{VirtualQuery, MEMORY_BASIC_INFORMATION, MEM_COMMIT};
    let mut info: MEMORY_BASIC_INFORMATION = unsafe { std::mem::zeroed() };
    let size = std::mem::size_of::<MEMORY_BASIC_INFORMATION>();
    let n = unsafe { VirtualQuery(addr as *const std::ffi::c_void, &mut info, size) };
    if n == 0 || info.State != MEM_COMMIT {
        return None;
    }
    let end = (info.BaseAddress as usize).checked_add(info.RegionSize)?;
    if end <= addr {
        return None;
    }
    Some((end, info.Protect))
}

// Some(true) when `words` machine words at `addr` are committed and readable,
// Some(false) when they provably are not, None when this host has no
// fault-free probe (the record is then read as the spawner declared it).
#[cfg(windows)]
fn native_words_readable(addr: usize, words: usize) -> Option<bool> {
    use windows_sys::Win32::System::Memory::{PAGE_GUARD, PAGE_NOACCESS};
    let Some(end) = addr.checked_add(words * std::mem::size_of::<usize>()) else {
        return Some(false);
    };
    let mut cur = addr;
    while cur < end {
        match native_query_region(cur) {
            Some((region_end, protect)) if protect != 0 && protect & (PAGE_GUARD | PAGE_NOACCESS) == 0 => {
                cur = region_end;
            }
            _ => return Some(false),
        }
    }
    Some(true)
}

#[cfg(any(target_os = "macos", target_os = "ios"))]
fn native_words_readable(addr: usize, words: usize) -> Option<bool> {
    extern "C" {
        static mach_task_self_: libc::mach_port_t;
        fn mach_vm_read_overwrite(
            target_task: libc::vm_map_t,
            address: u64,
            size: u64,
            data: u64,
            out_size: *mut u64,
        ) -> libc::kern_return_t;
    }
    let mut copy = vec![0usize; words];
    let bytes = std::mem::size_of_val(copy.as_slice()) as u64;
    let mut copied = 0u64;
    let kr = unsafe {
        mach_vm_read_overwrite(
            mach_task_self_,
            addr as u64 & !NATIVE_PTR_TAG_BITS,
            bytes,
            copy.as_mut_ptr() as u64,
            &mut copied,
        )
    };
    Some(kr == 0 && copied == bytes)
}

// One system call that never faults, whatever the number of mappings.
// /proc/self/maps answers where a seccomp filter refuses it.
#[cfg(target_os = "linux")]
fn native_words_readable(addr: usize, words: usize) -> Option<bool> {
    let start = (addr as u64 & !NATIVE_PTR_TAG_BITS) as usize;
    let mut copy = vec![0usize; words];
    let bytes = std::mem::size_of_val(copy.as_slice());
    let to = libc::iovec {
        iov_base: copy.as_mut_ptr().cast(),
        iov_len: bytes,
    };
    let from = libc::iovec {
        iov_base: start as *mut libc::c_void,
        iov_len: bytes,
    };
    let got = unsafe { libc::process_vm_readv(libc::getpid(), &to, 1, &from, 1, 0) };
    if got >= 0 {
        return Some(got as usize == bytes);
    }
    if std::io::Error::last_os_error().raw_os_error() == Some(libc::EFAULT) {
        return Some(false);
    }
    let Some(last) = start.checked_add(bytes - 1) else {
        return Some(false);
    };
    Some(native_mapping_access(start)?.0 && native_mapping_access(last)?.0)
}

#[cfg(not(any(windows, target_os = "linux", target_os = "macos", target_os = "ios")))]
fn native_words_readable(_addr: usize, _words: usize) -> Option<bool> {
    None
}

// (readable, executable) of the mapping that holds `addr`, both false when
// nothing is mapped there, None when /proc/self/maps cannot be read. Unlike the
// ELF segment probe this also sees JIT code and heap pages.
// ponytail: walks every mapping, only for generated code that is not a
// registered closure; the C twin remembers code pages, add that if spawn shows.
#[cfg(target_os = "linux")]
fn native_mapping_access(addr: usize) -> Option<(bool, bool)> {
    let addr = addr as u64 & !NATIVE_PTR_TAG_BITS;
    let maps = std::fs::read("/proc/self/maps").ok().filter(|maps| !maps.is_empty())?;
    for line in maps.split(|byte| *byte == b'\n') {
        // lo-hi rwxp offset ...
        let mut fields = line.split(|byte| *byte == b' ');
        let range = std::str::from_utf8(fields.next()?).ok()?;
        let Some((lo, hi)) = range.split_once('-') else {
            continue;
        };
        let hex = |digits| u64::from_str_radix(digits, 16).ok();
        if (hex(lo)?..hex(hi)?).contains(&addr) {
            let perms = fields.next()?;
            return Some((perms.first() == Some(&b'r'), perms.get(2) == Some(&b'x')));
        }
    }
    Some((false, false))
}

// Some(true) when `addr` is executable, Some(false) when it provably is not,
// None when this host cannot tell. native_address_is_code already sees every
// mapping on Windows and Darwin. On ELF hosts it sees loaded objects only, so a
// miss may be JIT code: Linux asks /proc/self/maps, the BSDs have no probe here.
unsafe fn native_entry_is_code(addr: usize) -> Option<bool> {
    if native_address_is_code(addr) {
        return Some(true);
    }
    #[cfg(target_os = "linux")]
    return native_mapping_access(addr).map(|(_, executable)| executable);
    #[cfg(any(windows, target_os = "macos", target_os = "ios"))]
    return Some(false);
    #[cfg(not(any(windows, target_os = "linux", target_os = "macos", target_os = "ios")))]
    return None;
}

// The explicit kind decides the word's encoding; the record SHAPE (bare
// entry / direct-function record / closure record) is then read from the
// payload itself (code-segment test + the record's marker word). The payload must
// be code, or a readable record whose first word is code; anything else, for
// example an ordinary integer, is refused and never dereferenced or run. Where
// the host cannot tell, the word is taken as the spawner declared it.
// bug: isolated_thread_closure_slot_integer_jump_2026-12-22
unsafe fn native_callable(kind: i64, closure_arg: u64) -> Option<NativeCallable> {
    // A natively compiled non-capturing fn value is its BARE entry address, with
    // raw i64 args; tag-decoding it would jump to entry >> 3 or entry - 1. A
    // registered closure (below) is never inside an executable segment. Twin:
    // runtime_thread.c spl_worker_callable.
    if let (RT_WORKER_CLOSURE_VALUE, Ok(entry)) = (kind, usize::try_from(closure_arg)) {
        if native_address_is_code(entry) {
            return Some(NativeCallable::DirectFunction {
                entry,
                raw_worker_args: true,
            });
        }
    }
    let (payload, raw_worker_args) = native_worker_closure_word(kind, closure_arg)?;

    // Runtime-facing closure convention (seed codegen, 2026-08-21): a JIT
    // closure is a registered `HeapObjectType::Closure` whose word 0 is the
    // HeapHeader, not an entry. Its `func_ptr` is the `$boxed` entry
    // `extern "C" fn(closure: RuntimeValue, args: RuntimeValue..)`, so the
    // tagged closure word itself is the hidden first argument and worker
    // arguments stay tagged. Registry-validated, so a native record whose
    // word 0 happens to look like a header is never misread.
    // bug: seed_jit_spawned_thread_never_runs_join_segv_2026-11-09
    if kind == RT_WORKER_CLOSURE_VALUE && closure_arg & 0x7 == 0x1 {
        let closure_value = RuntimeValue(closure_arg);
        if let Some(clos) =
            crate::value::heap::get_typed_ptr::<crate::value::RuntimeClosure>(closure_value, crate::value::HeapObjectType::Closure)
        {
            let entry = (*clos).func_ptr as usize;
            if entry < 4096 {
                return None;
            }
            return Some(NativeCallable::ClosureRecord {
                entry,
                closure_ptr: closure_arg,
                raw_worker_args: false,
            });
        }
    }

    let payload_addr = payload as usize;
    if native_address_is_code(payload_addr) {
        return Some(NativeCallable::DirectFunction {
            entry: payload_addr,
            raw_worker_args,
        });
    }

    if payload & 0x7 != 0 {
        // Too unaligned for a record.
        return (native_entry_is_code(payload_addr) != Some(false)).then_some(NativeCallable::DirectFunction {
            entry: payload_addr,
            raw_worker_args,
        });
    }

    // Record first, so a record on an executable heap page is not run as code.
    if native_words_readable(payload_addr, 2 * NATIVE_RECORD_SLOT_WORDS) != Some(false) {
        let record = payload as *const u64;
        let entry = usize::try_from(*record).unwrap_or(0);
        if entry >= 4096 && native_entry_is_code(entry) != Some(false) {
            return Some(if *record.add(1) == NATIVE_DIRECT_FUNCTION_RECORD_MARKER {
                NativeCallable::DirectFunction { entry, raw_worker_args }
            } else {
                NativeCallable::ClosureRecord {
                    entry,
                    closure_ptr: payload,
                    raw_worker_args,
                }
            });
        }
    }
    (native_entry_is_code(payload_addr) == Some(true)).then_some(NativeCallable::DirectFunction {
        entry: payload_addr,
        raw_worker_args,
    })
}

/// Spawn an isolated thread with a closure and copied data.
///
/// The closure receives its native closure record as the implicit first
/// argument, then the copied data, and executes in a separate OS thread.
/// Communication with the main thread is only possible through channels.
///
/// # Arguments
/// * `closure_ptr` - Function pointer for the closure to execute
/// * `data` - Data to copy into the thread (must be copyable/cloneable)
///
/// # Returns
/// A thread handle that can be used to join the thread
#[no_mangle]
pub extern "C" fn rt_thread_spawn_isolated(closure_ptr: u64, data: RuntimeValue) -> u64 {
    // Simple-facing: generated code passes the closure as a tagged RuntimeValue.
    spawn_isolated_kind(RT_WORKER_CLOSURE_VALUE, closure_ptr, data)
}

/// Spawn with an explicit closure-word kind (`RT_WORKER_CLOSURE_*`) chosen by
/// the spawner; an unknown kind is rejected (returns 0).
#[no_mangle]
pub extern "C" fn rt_thread_spawn_isolated_kind(kind: i64, closure_ptr: u64, data: RuntimeValue) -> u64 {
    spawn_isolated_kind(kind, closure_ptr, data)
}

fn spawn_isolated_kind(kind: i64, closure_ptr: u64, data: RuntimeValue) -> u64 {
    spawn_isolated_worker(kind, closure_ptr, &[data])
}

fn spawn_isolated_worker(kind: i64, closure_ptr: u64, args: &[RuntimeValue]) -> u64 {
    let Some((call, inputs)) = WorkerCall::prepare(kind, closure_ptr, args) else {
        return 0;
    };
    let thread_id = NEXT_THREAD_ID.fetch_add(1, Ordering::SeqCst);

    // Spawn the OS thread
    let handle = thread::Builder::new()
        .name(format!("simple-isolated-{}", thread_id))
        .spawn(move || call.run())
        .expect("Failed to spawn isolated thread");

    // Create and box the handle
    let thread_handle = Box::new(IsolatedThreadHandle {
        join_handle: Some(handle),
        inputs: Some(inputs),
        thread_id,
        joined: AtomicBool::new(false),
    });

    Box::into_raw(thread_handle) as u64
}

/// Spawn an isolated thread with closure and explicit worker arguments.
#[no_mangle]
pub extern "C" fn rt_thread_spawn_isolated_with_args(
    closure_ptr: u64,
    data1: RuntimeValue,
    data2: RuntimeValue,
) -> u64 {
    spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_VALUE, closure_ptr, data1, data2)
}

/// Two-argument spawn with an explicit closure-word kind (`RT_WORKER_CLOSURE_*`).
#[no_mangle]
pub extern "C" fn rt_thread_spawn_isolated_with_args_kind(
    kind: i64,
    closure_ptr: u64,
    data1: RuntimeValue,
    data2: RuntimeValue,
) -> u64 {
    spawn_isolated_with_args_kind(kind, closure_ptr, data1, data2)
}

fn spawn_isolated_with_args_kind(kind: i64, closure_ptr: u64, data1: RuntimeValue, data2: RuntimeValue) -> u64 {
    spawn_isolated_worker(kind, closure_ptr, &[data1, data2])
}

/// Drop the joined worker's pins on its inputs. Those that the spawner's scope
/// left to the pins, and that the result may refer to, go to the joiner's scope.
fn release_joined_inputs(result: RuntimeValue, inputs: &mut Option<Arc<WorkerInputs>>) {
    if let Some(inputs) = inputs.take() {
        crate::value::adopt_joined_orphans(result, &inputs.0);
    }
}

/// Join an isolated thread and get its result.
/// This blocks until the thread completes.
///
/// # Arguments
/// * `handle` - The thread handle returned by spawn_isolated
///
/// # Returns
/// The result value from the thread, or NIL if already joined or invalid
#[no_mangle]
pub extern "C" fn rt_thread_join(handle: u64) -> RuntimeValue {
    if handle == 0 {
        return RuntimeValue::NIL;
    }

    let handle_ptr = handle as *mut IsolatedThreadHandle;

    unsafe {
        // Check if already joined
        if (*handle_ptr).joined.swap(true, Ordering::SeqCst) {
            return RuntimeValue::NIL;
        }

        // Take the join handle
        if let Some(join_handle) = (*handle_ptr).join_handle.take() {
            match join_handle.join() {
                Ok(result) => {
                    release_joined_inputs(result, &mut (*handle_ptr).inputs);
                    result
                }
                Err(_) => RuntimeValue::NIL, // Thread panicked
            }
        } else {
            RuntimeValue::NIL
        }
    }
}

/// Check if an isolated thread has completed without blocking.
///
/// # Returns
/// 1 if completed, 0 if still running
#[no_mangle]
pub extern "C" fn rt_thread_is_done(handle: u64) -> i64 {
    if handle == 0 {
        return 1;
    }

    let handle_ptr = handle as *mut IsolatedThreadHandle;

    unsafe {
        if (*handle_ptr).joined.load(Ordering::SeqCst) {
            return 1;
        }

        // Check if the thread is finished (thread handle is_finished)
        if let Some(ref join_handle) = (*handle_ptr).join_handle {
            if join_handle.is_finished() {
                1
            } else {
                0
            }
        } else {
            1 // No handle means already joined
        }
    }
}

/// Get the thread ID of an isolated thread.
#[no_mangle]
pub extern "C" fn rt_thread_id(handle: u64) -> i64 {
    if handle == 0 {
        return 0;
    }

    let handle_ptr = handle as *mut IsolatedThreadHandle;

    unsafe { (*handle_ptr).thread_id as i64 }
}

/// Free an isolated thread handle.
/// If the thread hasn't been joined, it will be detached.
#[no_mangle]
pub extern "C" fn rt_thread_free(handle: u64) {
    if handle == 0 {
        return;
    }

    let handle_ptr = handle as *mut IsolatedThreadHandle;

    unsafe {
        // Drop the boxed handle, which will detach the thread if not joined
        drop(Box::from_raw(handle_ptr));
    }
}

/// Get the number of available CPU cores.
/// Useful for determining parallelism level.
#[no_mangle]
pub extern "C" fn rt_thread_available_parallelism() -> i64 {
    std::thread::available_parallelism()
        .map(|n| n.get() as i64)
        .unwrap_or(1)
}

/// Compatibility alias used by older Simple libraries.
#[no_mangle]
pub extern "C" fn spl_thread_cpu_count() -> i64 {
    rt_thread_available_parallelism()
}

/// Sleep the current thread for the specified milliseconds.
#[no_mangle]
pub extern "C" fn rt_thread_sleep(millis: i64) {
    if millis > 0 {
        unsafe { rt_pool_worker_block_begin() };
        thread::sleep(Duration::from_millis(millis as u64));
        unsafe { rt_pool_worker_block_end() };
    }
}

/// Yield the current thread, allowing other threads to run.
#[no_mangle]
pub extern "C" fn rt_thread_yield() {
    thread::yield_now();
}

// ============================================================================
// Resource-Limited Thread Support
// ============================================================================

use crate::sandbox::limits::apply_resource_limits;
use crate::sandbox::ResourceLimits as RustResourceLimits;

/// Violation type codes for limited threads
/// These match the LimitViolation enum in Simple
const VIOLATION_NONE: i64 = 0;
const VIOLATION_CPU_TIME: i64 = 1;
const VIOLATION_MEMORY: i64 = 2;
const VIOLATION_FILE_DESCRIPTOR: i64 = 3;
const VIOLATION_THREAD_LIMIT: i64 = 4;
const VIOLATION_UNKNOWN: i64 = 5;

/// Handle for a resource-limited thread
#[repr(C)]
pub struct LimitedThreadHandle {
    /// Thread join handle
    join_handle: Option<JoinHandle<RuntimeValue>>,
    /// What the worker was given, until the handle is joined or freed
    inputs: Option<Arc<WorkerInputs>>,
    /// Thread ID
    thread_id: u64,
    /// Whether the thread has been joined
    joined: AtomicBool,
    /// Whether the thread was killed due to resource limit
    was_killed: AtomicBool,
    /// The violation type (if killed)
    violation_type: AtomicU64,
    /// The violation value (e.g., seconds exceeded, bytes exceeded)
    violation_value: AtomicU64,
    /// Resource limits applied to this thread
    cpu_time_limit: Option<u64>,
    memory_limit: Option<u64>,
    fd_limit: Option<u64>,
    thread_limit: Option<u64>,
}

/// Spawn a resource-limited isolated thread.
///
/// The thread will have resource limits applied via rlimit.
/// If any limit is -1, that resource is unlimited.
///
/// # Arguments
/// * `closure_ptr` - Function pointer for the closure to execute
/// * `data` - Data to copy into the thread
/// * `cpu_seconds` - CPU time limit in seconds (-1 for unlimited)
/// * `memory_bytes` - Memory limit in bytes (-1 for unlimited)
/// * `fd_limit` - File descriptor limit (-1 for unlimited)
/// * `thread_limit` - Thread count limit (-1 for unlimited, platform-specific)
///
/// # Returns
/// A thread handle that can be used to join the thread and check for violations
#[no_mangle]
pub extern "C" fn rt_thread_spawn_limited(
    closure_ptr: u64,
    data: RuntimeValue,
    cpu_seconds: i64,
    memory_bytes: i64,
    fd_limit: i64,
    thread_limit: i64,
) -> u64 {
    spawn_limited_worker(
        closure_ptr,
        &[data],
        [cpu_seconds, memory_bytes, fd_limit, thread_limit],
    )
}

fn spawn_limited_worker(closure_ptr: u64, args: &[RuntimeValue], limits: [i64; 4]) -> u64 {
    let [cpu_seconds, memory_bytes, fd_limit, thread_limit] = limits;
    let Some((call, inputs)) = WorkerCall::prepare(RT_WORKER_CLOSURE_VALUE, closure_ptr, args) else {
        return 0;
    };
    let thread_id = NEXT_THREAD_ID.fetch_add(1, Ordering::SeqCst);

    // Prepare resource limits
    let cpu_limit = if cpu_seconds >= 0 {
        Some(cpu_seconds as u64)
    } else {
        None
    };
    let mem_limit = if memory_bytes >= 0 {
        Some(memory_bytes as u64)
    } else {
        None
    };
    let fd_lim = if fd_limit >= 0 { Some(fd_limit as u64) } else { None };
    let thread_lim = if thread_limit >= 0 {
        Some(thread_limit as u64)
    } else {
        None
    };

    // Spawn the OS thread with resource limits
    let handle = thread::Builder::new()
        .name(format!("simple-limited-{}", thread_id))
        .spawn(move || {
            // Apply resource limits at the start of the thread
            let limits = RustResourceLimits {
                cpu_time: cpu_limit.map(Duration::from_secs),
                memory: mem_limit,
                file_descriptors: fd_lim,
                threads: thread_lim,
            };

            if let Err(e) = apply_resource_limits(&limits) {
                tracing::error!("Failed to apply resource limits: {}", e);
                // Continue execution even if limits fail to apply
            }

            call.run()
        })
        .expect("Failed to spawn limited thread");

    // Create and box the handle
    let thread_handle = Box::new(LimitedThreadHandle {
        join_handle: Some(handle),
        inputs: Some(inputs),
        thread_id,
        joined: AtomicBool::new(false),
        was_killed: AtomicBool::new(false),
        violation_type: AtomicU64::new(VIOLATION_NONE as u64),
        violation_value: AtomicU64::new(0),
        cpu_time_limit: cpu_limit,
        memory_limit: mem_limit,
        fd_limit: fd_lim,
        thread_limit: thread_lim,
    });

    Box::into_raw(thread_handle) as u64
}

/// Spawn a resource-limited isolated thread with explicit worker arguments.
#[no_mangle]
pub extern "C" fn rt_thread_spawn_limited_with_args(
    closure_ptr: u64,
    data1: RuntimeValue,
    data2: RuntimeValue,
    cpu_seconds: i64,
    memory_bytes: i64,
    fd_limit: i64,
    thread_limit: i64,
) -> u64 {
    spawn_limited_worker(
        closure_ptr,
        &[data1, data2],
        [cpu_seconds, memory_bytes, fd_limit, thread_limit],
    )
}

/// Join a resource-limited thread and get its result.
/// This blocks until the thread completes.
///
/// # Returns
/// The result value from the thread, or NIL if the thread was killed/failed
#[no_mangle]
pub extern "C" fn rt_thread_join_limited(handle: u64) -> RuntimeValue {
    if handle == 0 {
        return RuntimeValue::NIL;
    }

    let handle_ptr = handle as *mut LimitedThreadHandle;

    unsafe {
        // Check if already joined
        if (*handle_ptr).joined.swap(true, Ordering::SeqCst) {
            return RuntimeValue::NIL;
        }

        // Take the join handle
        if let Some(join_handle) = (*handle_ptr).join_handle.take() {
            match join_handle.join() {
                Ok(result) => {
                    release_joined_inputs(result, &mut (*handle_ptr).inputs);
                    result
                }
                Err(panic_info) => {
                    // Thread panicked - check if it was due to a resource limit
                    (*handle_ptr).was_killed.store(true, Ordering::SeqCst);

                    // Try to determine the violation type from the panic message
                    if let Some(msg) = panic_info.downcast_ref::<&str>() {
                        if msg.contains("SIGXCPU") || msg.contains("CPU time") {
                            (*handle_ptr)
                                .violation_type
                                .store(VIOLATION_CPU_TIME as u64, Ordering::SeqCst);
                            if let Some(cpu_limit) = (*handle_ptr).cpu_time_limit {
                                (*handle_ptr).violation_value.store(cpu_limit, Ordering::SeqCst);
                            }
                        } else if msg.contains("memory") || msg.contains("allocation") {
                            (*handle_ptr)
                                .violation_type
                                .store(VIOLATION_MEMORY as u64, Ordering::SeqCst);
                            if let Some(mem_limit) = (*handle_ptr).memory_limit {
                                (*handle_ptr).violation_value.store(mem_limit, Ordering::SeqCst);
                            }
                        } else {
                            (*handle_ptr)
                                .violation_type
                                .store(VIOLATION_UNKNOWN as u64, Ordering::SeqCst);
                        }
                    } else {
                        (*handle_ptr)
                            .violation_type
                            .store(VIOLATION_UNKNOWN as u64, Ordering::SeqCst);
                    }

                    RuntimeValue::NIL
                }
            }
        } else {
            RuntimeValue::NIL
        }
    }
}

/// Check if a limited thread was killed due to a resource violation.
///
/// # Returns
/// 1 if the thread was killed, 0 otherwise
#[no_mangle]
pub extern "C" fn rt_thread_was_killed(handle: u64) -> i64 {
    if handle == 0 {
        return 0;
    }

    let handle_ptr = handle as *mut LimitedThreadHandle;

    unsafe {
        if (*handle_ptr).was_killed.load(Ordering::SeqCst) {
            1
        } else {
            0
        }
    }
}

/// Get the violation type for a killed thread.
///
/// # Returns
/// 0 = None, 1 = CPU time, 2 = Memory, 3 = FD, 4 = Thread, 5 = Unknown
#[no_mangle]
pub extern "C" fn rt_thread_get_violation_type(handle: u64) -> i64 {
    if handle == 0 {
        return VIOLATION_NONE;
    }

    let handle_ptr = handle as *mut LimitedThreadHandle;

    unsafe { (*handle_ptr).violation_type.load(Ordering::SeqCst) as i64 }
}

/// Get the violation value for a killed thread (e.g., the limit that was exceeded).
///
/// # Returns
/// The value associated with the violation (seconds, bytes, count, etc.)
#[no_mangle]
pub extern "C" fn rt_thread_get_violation_value(handle: u64) -> i64 {
    if handle == 0 {
        return 0;
    }

    let handle_ptr = handle as *mut LimitedThreadHandle;

    unsafe { (*handle_ptr).violation_value.load(Ordering::SeqCst) as i64 }
}

/// Check if a limited thread has completed without blocking.
///
/// # Returns
/// 1 if completed, 0 if still running
#[no_mangle]
pub extern "C" fn rt_thread_is_done_limited(handle: u64) -> i64 {
    if handle == 0 {
        return 1;
    }

    let handle_ptr = handle as *mut LimitedThreadHandle;

    unsafe {
        if (*handle_ptr).joined.load(Ordering::SeqCst) {
            return 1;
        }

        if let Some(ref join_handle) = (*handle_ptr).join_handle {
            if join_handle.is_finished() {
                1
            } else {
                0
            }
        } else {
            1
        }
    }
}

/// Get the thread ID of a limited thread.
#[no_mangle]
pub extern "C" fn rt_thread_id_limited(handle: u64) -> i64 {
    if handle == 0 {
        return 0;
    }

    let handle_ptr = handle as *mut LimitedThreadHandle;

    unsafe { (*handle_ptr).thread_id as i64 }
}

/// Free a limited thread handle.
#[no_mangle]
pub extern "C" fn rt_thread_free_limited(handle: u64) {
    if handle == 0 {
        return;
    }

    let handle_ptr = handle as *mut LimitedThreadHandle;

    unsafe {
        drop(Box::from_raw(handle_ptr));
    }
}

#[cfg(test)]
#[path = "executor_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "executor_lifetime_tests.rs"]
mod lifetime_tests;

#[cfg(test)]
#[path = "executor_callable_tests.rs"]
mod callable_tests;
