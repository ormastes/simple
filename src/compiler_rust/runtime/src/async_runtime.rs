//! Cooperative async runtime scheduler for Simple futures.
//!
//! Provides a task-based cooperative scheduler that drives async functions
//! through their state machine states via non-blocking polling. Unlike the
//! threaded/promise executor in `executor.rs`, this scheduler polls task frames
//! in-place on the scheduler thread without blocking on condition variables,
//! allowing unrelated ready tasks to progress while delayed I/O tasks remain
//! pending.
//!
//! # Architecture
//!
//! ```text
//! ┌────────────────────────────────────────────────────┐
//! │                  AsyncScheduler                     │
//! ├────────────────────────────────────────────────────┤
//! │  Ready Queue: tasks ready to be polled             │
//! │  Wait List:   tasks waiting on another task ID     │
//! │                                                    │
//! │  poll_once() / run_until_complete(main_task):      │
//! │    pop ready task                                  │
//! │    poll one non-blocking step on scheduler thread  │
//! │    if Pending: re-queue without blocking thread    │
//! │    if Ready:   record result & wake dependents     │
//! └────────────────────────────────────────────────────┘
//! ```

use std::cell::Cell;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

use crate::value::heap::{get_typed_ptr_mut, HeapObjectType};
use crate::value::{rt_future_get_result, rt_future_is_ready, RuntimeFuture, RuntimeValue};

/// Unique task identifier.
static NEXT_TASK_ID: AtomicU64 = AtomicU64::new(1);

thread_local! {
    static CURRENT_ASYNC_TASK_ID: Cell<u64> = const { Cell::new(0) };
}

/// Non-blocking outcome of a single task poll step.
enum PollStep {
    Ready(RuntimeValue),
    Pending,
}

/// An async task managed by the scheduler.
struct AsyncTask {
    /// Unique ID for this task.
    id: u64,
    /// The future this task is driving.
    future: RuntimeValue,
    /// Optional pending sub-future yielded when this task suspended.
    awaited_future: Option<RuntimeValue>,
    /// Tasks waiting for this task to complete.
    dependents: Vec<u64>,
}

struct CurrentAsyncTaskGuard {
    previous: u64,
}

impl Drop for CurrentAsyncTaskGuard {
    fn drop(&mut self) {
        CURRENT_ASYNC_TASK_ID.with(|cell| cell.set(self.previous));
    }
}

fn enter_current_async_task(task_id: u64) -> CurrentAsyncTaskGuard {
    let previous = CURRENT_ASYNC_TASK_ID.with(|cell| {
        let previous = cell.get();
        cell.set(task_id);
        previous
    });
    CurrentAsyncTaskGuard { previous }
}

fn current_async_task_id() -> u64 {
    CURRENT_ASYNC_TASK_ID.with(Cell::get)
}

/// The cooperative async scheduler.
///
/// Maintains ready and waiting queues. Tasks in the ready queue are polled
/// non-blockingly on the scheduler thread by invoking their future's `body_func`
/// for a single step. If a task remains pending (external I/O or state-machine
/// suspension), other ready tasks continue making progress immediately.
pub struct AsyncScheduler {
    /// Tasks ready to be polled.
    ready: VecDeque<AsyncTask>,
    /// Tasks waiting for a dependency task ID.
    waiting: Vec<AsyncTask>,
    /// Completed task results, keyed by task ID.
    results: Vec<(u64, RuntimeValue)>,
}

impl Default for AsyncScheduler {
    fn default() -> Self {
        Self::new()
    }
}

impl AsyncScheduler {
    /// Create a new empty scheduler.
    pub fn new() -> Self {
        AsyncScheduler {
            ready: VecDeque::new(),
            waiting: Vec::new(),
            results: Vec::new(),
        }
    }

    /// Spawn a new task from a future. Returns the task ID.
    pub fn spawn(&mut self, future: RuntimeValue) -> u64 {
        let id = NEXT_TASK_ID.fetch_add(1, Ordering::SeqCst);
        self.ready.push_back(AsyncTask {
            id,
            future,
            awaited_future: None,
            dependents: Vec::new(),
        });
        id
    }

    /// Complete an externally-driven pending `RuntimeFuture` without blocking.
    /// Returns `true` if the future transitioned from pending to ready, or
    /// `false` if `future` was not a `RuntimeFuture` or was already ready.
    pub fn complete_future(future: RuntimeValue, value: RuntimeValue) -> bool {
        let Some(f) = get_typed_ptr_mut::<RuntimeFuture>(future, HeapObjectType::Future) else {
            return false;
        };
        unsafe {
            if (*f).state == 1 {
                return false;
            }
            (*f).result = value;
            (*f).done = 1;
            (*f).state = 1;
            true
        }
    }

    /// Look up the completed result for `task_id`, if it has finished.
    pub fn task_result(&self, task_id: u64) -> Option<RuntimeValue> {
        self.results
            .iter()
            .find_map(|(id, result)| if *id == task_id { Some(*result) } else { None })
    }

    /// Return the number of unfinished tasks in the scheduler.
    pub fn pending_count(&self) -> usize {
        self.ready.len() + self.waiting.len()
    }

    /// Perform one non-blocking poll step on a raw `RuntimeValue`.
    ///
    /// Never calls `rt_future_await`, never submits to `FutureExecutor`, and
    /// never blocks on a `Condvar`/`Promise`.
    fn poll_raw_future_once(future: RuntimeValue) -> (PollStep, Option<RuntimeValue>) {
        let Some(f) = get_typed_ptr_mut::<RuntimeFuture>(future, HeapObjectType::Future) else {
            // Eager-async value (non-Future): already resolved to itself.
            return (PollStep::Ready(future), None);
        };

        unsafe {
            if (*f).state == 1 {
                return (PollStep::Ready((*f).result), None);
            }

            if (*f).body_func == 0 {
                // Externally driven pending future (e.g. delayed I/O): do not block.
                return (PollStep::Pending, None);
            }

            let prev_async_state = (*f).async_state;
            let body_func = (*f).body_func;
            let arg = (*f).ctx;
            let func: extern "C" fn(RuntimeValue) -> RuntimeValue =
                std::mem::transmute(body_func as usize);
            let ret = func(arg);

            // 1. Explicit state-machine completion (`rt_async_mark_done` or direct resolve).
            if (*f).done != 0 || (*f).state == 1 {
                if (*f).result.is_nil() && !ret.is_nil() {
                    (*f).result = ret;
                }
                (*f).state = 1;
                (*f).done = 1;
                return (PollStep::Ready((*f).result), None);
            }

            // 2. Body yielded an inner RuntimeFuture (chained / awaited sub-future).
            if let Some(sub) = get_typed_ptr_mut::<RuntimeFuture>(ret, HeapObjectType::Future) {
                if std::ptr::eq(sub, f) {
                    return (PollStep::Pending, None);
                }
                if (*sub).state == 1 {
                    if (*f).async_state != prev_async_state {
                        // State machine advanced state and sub-future is ready;
                        // remain pending so next poll enters the resume block.
                        return (PollStep::Pending, None);
                    }
                    let resolved = (*sub).result;
                    (*f).result = resolved;
                    (*f).state = 1;
                    (*f).done = 1;
                    return (PollStep::Ready(resolved), None);
                }
                return (PollStep::Pending, Some(ret));
            }

            // 3. Cooperative state machine advanced `async_state` without completing.
            if (*f).async_state != prev_async_state {
                return (PollStep::Pending, None);
            }

            // 4. Single-shot lazy future completed in one poll step.
            (*f).result = ret;
            (*f).state = 1;
            (*f).done = 1;
            (PollStep::Ready(ret), None)
        }
    }

    /// Poll a single scheduler task once on the current thread without blocking.
    fn poll_task(task: &mut AsyncTask) -> PollStep {
        let _task_scope = enter_current_async_task(task.id);

        if let Some(sub_fut) = task.awaited_future {
            match Self::poll_raw_future_once(sub_fut) {
                (PollStep::Pending, Some(nested)) => {
                    task.awaited_future = Some(nested);
                    return PollStep::Pending;
                }
                (PollStep::Pending, None) => {
                    return PollStep::Pending;
                }
                (PollStep::Ready(sub_result), _) => {
                    task.awaited_future = None;
                    if let Some(f) =
                        get_typed_ptr_mut::<RuntimeFuture>(task.future, HeapObjectType::Future)
                    {
                        unsafe {
                            if (*f).async_state == 0 && (*f).done == 0 {
                                (*f).result = sub_result;
                                (*f).state = 1;
                                (*f).done = 1;
                                return PollStep::Ready(sub_result);
                            }
                        }
                    }
                }
            }
        }

        let (step, next_awaited) = Self::poll_raw_future_once(task.future);
        task.awaited_future = next_awaited;
        step
    }

    fn wake_dependents(&mut self, newly_ready_ids: &[u64]) {
        if newly_ready_ids.is_empty() {
            return;
        }
        let mut i = 0;
        while i < self.waiting.len() {
            let waiting_id = self.waiting[i].id;
            if newly_ready_ids.contains(&waiting_id) {
                let task = self.waiting.remove(i);
                self.ready.push_back(task);
            } else {
                i += 1;
            }
        }
    }

    /// Execute one cooperative non-blocking poll pass across currently ready tasks.
    /// Returns the number of tasks that reached `Ready` during this pass.
    pub fn poll_once(&mut self) -> usize {
        let mut newly_ready_ids: Vec<u64> = Vec::new();
        let mut completed_count = 0;

        let ready_count = self.ready.len();
        for _ in 0..ready_count {
            if let Some(mut task) = self.ready.pop_front() {
                match Self::poll_task(&mut task) {
                    PollStep::Ready(result) => {
                        self.results.push((task.id, result));
                        for dep_id in &task.dependents {
                            newly_ready_ids.push(*dep_id);
                        }
                        completed_count += 1;
                    }
                    PollStep::Pending => {
                        self.ready.push_back(task);
                    }
                }
            }
        }

        self.wake_dependents(&newly_ready_ids);
        completed_count
    }

    /// Run the scheduler until `main_task_id` completes, polling ready tasks
    /// cooperatively without blocking the executor thread inside `poll`.
    pub fn run_until_complete(&mut self, main_task_id: u64) -> RuntimeValue {
        if let Some(result) = self.task_result(main_task_id) {
            return result;
        }

        loop {
            let mut newly_ready_ids: Vec<u64> = Vec::new();
            let mut main_completed: Option<RuntimeValue> = None;
            let mut completed_in_pass = 0usize;

            let ready_count = self.ready.len();
            for _ in 0..ready_count {
                if let Some(mut task) = self.ready.pop_front() {
                    match Self::poll_task(&mut task) {
                        PollStep::Ready(result) => {
                            self.results.push((task.id, result));
                            for dep_id in &task.dependents {
                                newly_ready_ids.push(*dep_id);
                            }
                            completed_in_pass += 1;
                            if task.id == main_task_id {
                                main_completed = Some(result);
                                break;
                            }
                        }
                        PollStep::Pending => {
                            self.ready.push_back(task);
                        }
                    }
                }
            }

            self.wake_dependents(&newly_ready_ids);

            if let Some(result) = main_completed {
                return result;
            }

            if let Some(result) = self.task_result(main_task_id) {
                return result;
            }

            if self.ready.is_empty() && self.waiting.is_empty() {
                return RuntimeValue::NIL;
            }

            if self.ready.is_empty() && !self.waiting.is_empty() {
                std::thread::yield_now();
                while let Some(task) = self.waiting.pop() {
                    self.ready.push_back(task);
                }
                continue;
            }

            if completed_in_pass == 0 {
                std::thread::yield_now();
            }
        }
    }
}

// =============================================================================
// Global scheduler instance
// =============================================================================

lazy_static::lazy_static! {
    static ref GLOBAL_SCHEDULER: Mutex<AsyncScheduler> = Mutex::new(AsyncScheduler::new());
}

// =============================================================================
// SFFI Functions
// =============================================================================

/// Spawn a future as an async task in the global scheduler.
/// Returns a task handle (encoded as RuntimeValue integer).
#[no_mangle]
pub extern "C" fn rt_async_spawn(future: RuntimeValue) -> RuntimeValue {
    crate::value::note_user_threads_started();
    let mut sched = GLOBAL_SCHEDULER.lock().unwrap();
    let task_id = sched.spawn(future);
    RuntimeValue::from_int(task_id as i64)
}

/// Await a future using the cooperative non-blocking poll scheduler.
///
/// Creates a local scheduler and polls cooperatively until the future completes.
/// This avoids deadlocks with the global scheduler lock and avoids `rt_future_await`.
#[no_mangle]
pub extern "C" fn rt_async_schedule_await(future: RuntimeValue) -> RuntimeValue {
    if rt_future_is_ready(future) == 1 {
        return rt_future_get_result(future);
    }

    let mut sched = AsyncScheduler::new();
    let task_id = sched.spawn(future);
    sched.run_until_complete(task_id)
}

/// Run a future to completion using the cooperative scheduler.
/// This is the main entry point for async programs.
#[no_mangle]
pub extern "C" fn rt_async_run_until_complete(future: RuntimeValue) -> RuntimeValue {
    let mut sched = AsyncScheduler::new();
    let task_id = sched.spawn(future);
    sched.run_until_complete(task_id)
}

/// Spawn a future in the global scheduler without waiting.
/// Returns the task ID as an i64.
#[no_mangle]
pub extern "C" fn rt_async_spawn_task(future: RuntimeValue) -> i64 {
    crate::value::note_user_threads_started();
    let mut sched = GLOBAL_SCHEDULER.lock().unwrap();
    sched.spawn(future) as i64
}

/// Poll all ready tasks once in the global scheduler without blocking.
/// Returns the number of tasks that completed during this poll pass.
#[no_mangle]
pub extern "C" fn rt_async_poll_tasks() -> i64 {
    let mut sched = GLOBAL_SCHEDULER.lock().unwrap();
    sched.poll_once() as i64
}

/// Return the scheduler-owned async task id currently being polled.
///
/// A value of 0 means no Rust async scheduler task is active on this thread.
#[no_mangle]
pub extern "C" fn rt_async_current_task_id() -> i64 {
    current_async_task_id() as i64
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::executor::rt_executor_current_task_id;
    use crate::value::{
        rt_async_get_state, rt_async_mark_done, rt_async_set_state, rt_future_free, rt_future_new,
        rt_future_resolve,
    };

    extern "C" fn poll_observe_task_id_and_add(ctx: RuntimeValue) -> RuntimeValue {
        let active_id = rt_async_current_task_id();
        assert!(active_id > 0, "poll must run in-place under active scheduler task scope");
        assert_eq!(
            rt_executor_current_task_id(),
            0,
            "cooperative poll must not hop onto FutureExecutor worker pool"
        );
        RuntimeValue::from_int(ctx.as_int() + 1)
    }

    extern "C" fn two_step_state_machine(future_as_ctx: RuntimeValue) -> RuntimeValue {
        let state = rt_async_get_state(future_as_ctx);
        if state == 0 {
            rt_async_set_state(future_as_ctx, 1);
            RuntimeValue::NIL
        } else {
            rt_async_mark_done(future_as_ctx);
            RuntimeValue::from_int(314)
        }
    }

    extern "C" fn delegate_to_delayed_future(delayed_future: RuntimeValue) -> RuntimeValue {
        delayed_future
    }

    #[test]
    fn scheduler_runs_resolved_future() {
        let future = rt_future_resolve(RuntimeValue::from_int(42));
        let mut sched = AsyncScheduler::new();
        let task_id = sched.spawn(future);
        let result = sched.run_until_complete(task_id);
        assert_eq!(result.as_int(), 42);
        rt_future_free(future);
    }

    #[test]
    fn scheduler_handles_multiple_tasks() {
        let f1 = rt_future_resolve(RuntimeValue::from_int(10));
        let f2 = rt_future_resolve(RuntimeValue::from_int(20));

        let mut sched = AsyncScheduler::new();
        let _t1 = sched.spawn(f1);
        let t2 = sched.spawn(f2);

        let result = sched.run_until_complete(t2);
        assert_eq!(result.as_int(), 20);
        rt_future_free(f1);
        rt_future_free(f2);
    }

    #[test]
    fn sffi_schedule_await_resolved() {
        let future = rt_future_resolve(RuntimeValue::from_int(99));
        let result = rt_async_schedule_await(future);
        assert_eq!(result.as_int(), 99);
        rt_future_free(future);
    }

    #[test]
    fn sffi_run_until_complete_resolved() {
        let future = rt_future_resolve(RuntimeValue::from_int(7));
        let result = rt_async_run_until_complete(future);
        assert_eq!(result.as_int(), 7);
        rt_future_free(future);
    }

    #[test]
    fn current_task_id_defaults_to_zero() {
        assert_eq!(rt_async_current_task_id(), 0);
    }

    #[test]
    fn current_task_id_is_thread_local_and_restored() {
        assert_eq!(rt_async_current_task_id(), 0);
        {
            let _outer = enter_current_async_task(42);
            assert_eq!(rt_async_current_task_id(), 42);
            {
                let _inner = enter_current_async_task(7);
                assert_eq!(rt_async_current_task_id(), 7);
            }
            assert_eq!(rt_async_current_task_id(), 42);
        }
        assert_eq!(rt_async_current_task_id(), 0);
    }

    #[test]
    fn poll_drives_lazy_future_in_place_without_blocking_executor() {
        // AsyncScheduler polls directly on the calling thread (`rt_executor_current_task_id() == 0`)
        // and preserves `rt_async_current_task_id()` without calling blocking `rt_future_await`.
        let future = rt_future_new(
            poll_observe_task_id_and_add as *const () as u64,
            RuntimeValue::from_int(41),
        );
        let mut sched = AsyncScheduler::new();
        let task_id = sched.spawn(future);
        assert_eq!(sched.poll_once(), 1);
        assert_eq!(sched.task_result(task_id).map(|v| v.as_int()), Some(42));
        assert_eq!(rt_future_is_ready(future), 1);
        rt_future_free(future);
    }

    #[test]
    fn poll_suspends_and_resumes_multi_step_state_machine() {
        let future = rt_future_new(two_step_state_machine as *const () as u64, RuntimeValue::NIL);
        if let Some(f) = get_typed_ptr_mut::<RuntimeFuture>(future, HeapObjectType::Future) {
            unsafe {
                (*f).ctx = future;
            }
        }
        let mut sched = AsyncScheduler::new();
        let task_id = sched.spawn(future);

        // First poll advances state 0 -> 1 and returns Pending without blocking.
        assert_eq!(sched.poll_once(), 0);
        assert_eq!(rt_future_is_ready(future), 0);
        assert_eq!(sched.pending_count(), 1);

        // Second poll resumes state 1 -> done and completes with 314.
        assert_eq!(sched.poll_once(), 1);
        assert_eq!(rt_future_is_ready(future), 1);
        assert_eq!(sched.task_result(task_id).map(|v| v.as_int()), Some(314));
        assert_eq!(sched.pending_count(), 0);
        rt_future_free(future);
    }

    #[test]
    fn unrelated_task_progresses_while_delayed_io_task_stays_pending() {
        // Delayed I/O future starts pending (`body_func == 0`, unresolved).
        let delayed_io = rt_future_new(0, RuntimeValue::NIL);
        let io_waiter = rt_future_new(
            delegate_to_delayed_future as *const () as u64,
            delayed_io,
        );
        let unrelated = rt_future_new(
            poll_observe_task_id_and_add as *const () as u64,
            RuntimeValue::from_int(99),
        );

        let mut sched = AsyncScheduler::new();
        let io_task_id = sched.spawn(io_waiter);
        let unrelated_task_id = sched.spawn(unrelated);

        // Poll pass 1: io_waiter observes delayed_io is pending and yields
        // non-blockingly; unrelated task immediately runs and completes.
        assert_eq!(sched.poll_once(), 1);
        assert_eq!(sched.task_result(unrelated_task_id).map(|v| v.as_int()), Some(100));
        assert_eq!(sched.task_result(io_task_id), None);
        assert_eq!(rt_future_is_ready(io_waiter), 0);
        assert_eq!(sched.pending_count(), 1);

        // Poll pass 2 while I/O is still pending: zero blocking, still pending.
        assert_eq!(sched.poll_once(), 0);
        assert_eq!(sched.pending_count(), 1);

        // External I/O completes; next non-blocking poll resolves io_waiter.
        assert!(AsyncScheduler::complete_future(
            delayed_io,
            RuntimeValue::from_int(777),
        ));
        assert_eq!(sched.poll_once(), 1);
        assert_eq!(sched.task_result(io_task_id).map(|v| v.as_int()), Some(777));
        assert_eq!(rt_future_is_ready(io_waiter), 1);
        assert_eq!(sched.pending_count(), 0);

        rt_future_free(delayed_io);
        rt_future_free(io_waiter);
        rt_future_free(unrelated);
    }
}
