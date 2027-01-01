use std::collections::{HashMap, VecDeque};
use std::sync::{mpsc, Arc, Mutex, OnceLock};
use std::thread;

// Re-export actor ABI types from common for convenience
pub use simple_common::actor::{
    ActorHandle, ActorLifecycle, ActorSpawner, Message, ThreadSpawner, DEFAULT_ACTOR_MAILBOX_CAPACITY,
};

/// Cap retained panic death reasons so repeated panicking actors cannot grow
/// memory without bound while keeping recent failure reasons queryable.
const MAX_RETAINED_DEATH_REASONS: usize = 1024;

/// Maximum number of recently-finished, unjoined actor lifecycles (without
/// channel buffers) retained so a near-immediate `join(h)` performs a real OS
/// `pthread_join`. Older detached actors are detached and dropped.
const MAX_FINISHED_JOINS: usize = 16;

struct DeathReasons {
    map: HashMap<usize, String>,
    order: VecDeque<usize>,
}

// Death reasons for actors whose body panicked, keyed by actor id.
// Written only on the panic path; queried by rt_actor_death_reason.
fn death_reasons() -> &'static Mutex<DeathReasons> {
    static REASONS: OnceLock<Mutex<DeathReasons>> = OnceLock::new();
    REASONS.get_or_init(|| {
        Mutex::new(DeathReasons {
            map: HashMap::new(),
            order: VecDeque::new(),
        })
    })
}

fn record_death_reason(id: usize, msg: String) {
    let mut guard = death_reasons().lock().unwrap_or_else(|e| e.into_inner());
    if guard.map.insert(id, msg).is_none() {
        guard.order.push_back(id);
        while guard.order.len() > MAX_RETAINED_DEATH_REASONS {
            if let Some(oldest) = guard.order.pop_front() {
                guard.map.remove(&oldest);
            }
        }
    }
}

/// Death reason recorded for an actor whose body panicked, if any.
pub fn actor_death_reason(id: usize) -> Option<String> {
    death_reasons()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .map
        .get(&id)
        .cloned()
}

fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "unknown panic".to_string()
    }
}

enum ActorSlot {
    /// Reserved before `thread::spawn` starts; replaced with `Active(handle)`
    /// once `ActorHandle` is constructed unless the thread already exited.
    Spawning,
    /// Running actor handle owned by the scheduler.
    Active(ActorHandle),
}

struct SchedulerState {
    /// Monotonically increasing next actor id (starts at 1, never reused).
    next_id: usize,
    mailboxes: HashMap<usize, mpsc::SyncSender<Message>>,
    actors: HashMap<usize, ActorSlot>,
    /// Bounded FIFO of `(id, lifecycle)` for recently-exited actors whose
    /// inbox/outbox channels have already been released.
    finished_joins: VecDeque<(usize, Arc<Mutex<ActorLifecycle>>)>,
}

struct Scheduler {
    state: Mutex<SchedulerState>,
}

impl Scheduler {
    fn reserve_spawn(&self, inbox: mpsc::SyncSender<Message>) -> usize {
        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let id = state.next_id;
        state.next_id = state.next_id.checked_add(1).expect("actor id overflow");
        state.mailboxes.insert(id, inbox);
        state.actors.insert(id, ActorSlot::Spawning);
        id
    }

    fn install_handle(&self, id: usize, handle: ActorHandle) {
        let mut unused_handle: Option<ActorHandle> = None;
        let mut evicted: Option<Arc<Mutex<ActorLifecycle>>> = None;
        {
            let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            match state.actors.get_mut(&id) {
                Some(slot @ ActorSlot::Spawning) => {
                    *slot = ActorSlot::Active(handle);
                }
                _ => {
                    // The actor thread already exited before install_handle ran.
                    // Drop the handle (freeing its inbox/outbox channel buffers)
                    // and keep only the lightweight lifecycle in finished_joins
                    // so an immediate join(h) still performs a real OS join.
                    let lifecycle = handle.lifecycle_handle();
                    unused_handle = Some(handle);
                    state.finished_joins.push_back((id, lifecycle));
                    if state.finished_joins.len() > MAX_FINISHED_JOINS {
                        evicted = state.finished_joins.pop_front().map(|(_, lc)| lc);
                    }
                }
            }
        }
        // Drop channels and any evicted JoinHandle outside the scheduler lock.
        drop(unused_handle);
        drop(evicted);
    }

    fn on_actor_exit(&self, id: usize) {
        let removed_mailbox;
        let mut removed_handle: Option<ActorHandle> = None;
        let mut evicted: Option<Arc<Mutex<ActorLifecycle>>> = None;
        {
            let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            removed_mailbox = state.mailboxes.remove(&id);
            if let Some(ActorSlot::Active(handle)) = state.actors.remove(&id) {
                let lifecycle = handle.lifecycle_handle();
                removed_handle = Some(handle);
                state.finished_joins.push_back((id, lifecycle));
                if state.finished_joins.len() > MAX_FINISHED_JOINS {
                    evicted = state.finished_joins.pop_front().map(|(_, lc)| lc);
                }
            }
            if state.mailboxes.is_empty() && state.mailboxes.capacity() > 64 {
                state.mailboxes.shrink_to_fit();
            }
            if state.actors.is_empty() && state.actors.capacity() > 64 {
                state.actors.shrink_to_fit();
            }
        }
        // Drop channels and any evicted JoinHandle outside the scheduler lock.
        drop(removed_mailbox);
        drop(removed_handle);
        drop(evicted);
    }

    fn get_active_handle(&self, id: usize) -> Option<ActorHandle> {
        let state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        match state.actors.get(&id) {
            Some(ActorSlot::Active(handle)) => Some(handle.clone()),
            _ => None,
        }
    }

    fn send_to(&self, id: usize, msg: Message) -> Result<(), String> {
        let tx = {
            let state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            state.mailboxes.get(&id).cloned()
        };
        tx.ok_or_else(|| format!("unknown actor id {id}"))?
            .try_send(msg)
            .map_err(|e| format!("send failed: {e}"))
    }

    fn join(&self, id: usize) -> Result<(), String> {
        enum Lookup {
            Lifecycle(Arc<Mutex<ActorLifecycle>>),
            AlreadyExited,
            Unknown,
        }

        let lookup = loop {
            let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            match state.actors.get(&id) {
                Some(ActorSlot::Spawning) => {
                    drop(state);
                    thread::yield_now();
                    continue;
                }
                Some(ActorSlot::Active(handle)) => {
                    break Lookup::Lifecycle(handle.lifecycle_handle());
                }
                None => {
                    if let Some(pos) = state.finished_joins.iter().position(|(fid, _)| *fid == id) {
                        let (_, lc) = state.finished_joins.remove(pos).unwrap();
                        break Lookup::Lifecycle(lc);
                    } else if id >= 1 && id < state.next_id {
                        break Lookup::AlreadyExited;
                    } else {
                        break Lookup::Unknown;
                    }
                }
            }
        };

        match lookup {
            Lookup::Lifecycle(lifecycle) => {
                let res = lifecycle
                    .lock()
                    .map_err(|_| "join lock poisoned".to_string())
                    .and_then(|mut guard| guard.join())
                    .map_err(|err| actor_death_reason(id).unwrap_or(err))
                    .and_then(|()| match actor_death_reason(id) {
                        Some(reason) => Err(reason),
                        None => Ok(()),
                    });
                // Remove any finished_joins entry pushed by on_actor_exit while
                // we were blocked in join() so joined actors retain zero state.
                let leftover = {
                    let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
                    state
                        .finished_joins
                        .iter()
                        .position(|(fid, _)| *fid == id)
                        .and_then(|pos| state.finished_joins.remove(pos))
                        .map(|(_, lc)| lc)
                };
                drop(leftover);
                res
            }
            Lookup::AlreadyExited => match actor_death_reason(id) {
                Some(reason) => Err(reason),
                None => Ok(()),
            },
            Lookup::Unknown => Err(format!("unknown actor id {id}")),
        }
    }

    fn close_mailbox(&self, id: usize) -> bool {
        let removed = {
            let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            state.mailboxes.remove(&id)
        };
        let existed = removed.is_some();
        drop(removed);
        existed
    }

    fn clear(&self) {
        let (mailboxes, actors, finished) = {
            let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            // Never reset next_id: actor IDs remain strictly monotonic to avoid ABA reuse.
            let mb = std::mem::take(&mut state.mailboxes);
            let ac = std::mem::take(&mut state.actors);
            let fj = std::mem::take(&mut state.finished_joins);
            (mb, ac, fj)
        };
        drop(mailboxes);
        drop(actors);
        drop(finished);
        let mut reasons = death_reasons().lock().unwrap_or_else(|e| e.into_inner());
        reasons.map.clear();
        reasons.order.clear();
    }
}

fn scheduler() -> &'static Scheduler {
    static SCHEDULER: OnceLock<Scheduler> = OnceLock::new();
    SCHEDULER.get_or_init(|| Scheduler {
        state: Mutex::new(SchedulerState {
            next_id: 1,
            mailboxes: HashMap::new(),
            actors: HashMap::new(),
            finished_joins: VecDeque::new(),
        }),
    })
}

/// Spawn a new actor thread with mailbox setup. Returns a handle.
pub fn spawn_actor<F>(f: F) -> ActorHandle
where
    F: FnOnce(mpsc::Receiver<Message>, mpsc::SyncSender<Message>) + Send + 'static,
{
    crate::value::note_user_threads_started();
    let (in_tx, in_rx) = mpsc::sync_channel(DEFAULT_ACTOR_MAILBOX_CAPACITY);
    let (out_tx, out_rx) = mpsc::sync_channel(DEFAULT_ACTOR_MAILBOX_CAPACITY);

    // Reserve the actor slot BEFORE spawning the OS thread so an exit guard
    // running on a very fast thread can never race ahead of registration.
    let id = scheduler().reserve_spawn(in_tx.clone());

    struct SpawnRollbackGuard {
        id: usize,
        armed: bool,
    }
    impl Drop for SpawnRollbackGuard {
        fn drop(&mut self) {
            if self.armed {
                scheduler().on_actor_exit(self.id);
            }
        }
    }
    let mut rollback = SpawnRollbackGuard { id, armed: true };

    let jh = thread::spawn(move || {
        struct ExitGuard {
            id: usize,
        }
        impl Drop for ExitGuard {
            fn drop(&mut self) {
                scheduler().on_actor_exit(self.id);
            }
        }
        // Declared first so it drops LAST (after f, in_rx, out_tx, and any
        // death_reasons update).
        let _exit_guard = ExitGuard { id };

        // Record a death reason before the panic propagates so joiners can ask
        // why the actor died (the JoinHandle error payload alone is opaque by
        // the time rt_actor_join maps it to 0). Failure path only.
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || f(in_rx, out_tx)));
        if let Err(payload) = result {
            let msg = panic_message(payload.as_ref());
            eprintln!("[simple-actor] actor {id} panicked: {msg}");
            record_death_reason(id, msg);
            drop(_exit_guard);
            std::panic::resume_unwind(payload);
        }
    });

    rollback.armed = false;

    let handle = ActorHandle::new(id, in_tx, out_rx, Some(jh));
    // Install handle clone in scheduler (or release channels immediately if
    // the thread already exited).
    scheduler().install_handle(id, handle.clone());
    handle
}

/// Look up an active (not yet exited) actor handle by id.
pub(crate) fn get_active_actor_handle(id: usize) -> Option<ActorHandle> {
    scheduler().get_active_handle(id)
}

/// Clear scheduler tables (used by runtime reset / test cleanup).
pub(crate) fn clear_scheduler() {
    scheduler().clear();
}

/// Snapshot of scheduler table sizes `(mailboxes, active_actors, finished_joins)`.
#[cfg(test)]
pub(crate) fn scheduler_stats() -> (usize, usize, usize) {
    let state = scheduler().state.lock().unwrap_or_else(|e| e.into_inner());
    (state.mailboxes.len(), state.actors.len(), state.finished_joins.len())
}

/// Returns true if the scheduler still holds a mailbox sender or active actor
/// handle (which retain the bounded channel buffers) for `id`.
#[cfg(test)]
pub(crate) fn scheduler_has_active_or_mailbox(id: usize) -> bool {
    let state = scheduler().state.lock().unwrap_or_else(|e| e.into_inner());
    state.mailboxes.contains_key(&id) || state.actors.contains_key(&id)
}

/// Returns true if `id` is currently in the bounded `finished_joins` queue.
#[cfg(test)]
pub(crate) fn scheduler_has_finished_join(id: usize) -> bool {
    let state = scheduler().state.lock().unwrap_or_else(|e| e.into_inner());
    state.finished_joins.iter().any(|(fid, _)| *fid == id)
}

/// Send a message to an actor by id (scheduler dispatch).
pub fn send_to(id: usize, msg: Message) -> Result<(), String> {
    scheduler().send_to(id, msg)
}

/// Join an actor by id (scheduler join table).
pub fn join_actor(id: usize) -> Result<(), String> {
    scheduler().join(id)
}

/// Remove the scheduler-owned sender so a stopped actor's blocked receive wakes.
pub fn stop_actor(id: usize) -> bool {
    scheduler().close_mailbox(id)
}

/// Actor spawner that registers with the global scheduler.
///
/// This spawner integrates with the runtime's scheduler for cross-actor
/// message dispatch via `send_to(id, msg)`.
#[derive(Default)]
pub struct ScheduledSpawner;

impl ScheduledSpawner {
    pub fn new() -> Self {
        Self
    }
}

impl ActorSpawner for ScheduledSpawner {
    fn spawn<F>(&self, f: F) -> ActorHandle
    where
        F: FnOnce(mpsc::Receiver<Message>, mpsc::SyncSender<Message>) + Send + 'static,
    {
        spawn_actor(f)
    }
}
