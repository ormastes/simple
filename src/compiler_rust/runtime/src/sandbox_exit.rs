//! Hooks that let the JIT sandbox turn a process-ending runtime error into a
//! trap of the sandboxed call, and stop a long runtime call at its deadline.
//!
//! Several runtime functions end the process on a contract violation
//! (`str.repeat` overflow, a typed-array write of the wrong width, an
//! unresolved dispatch). That is right for a program the user launched and
//! wrong for hostile page source running inside a host. Every such site in
//! the functions a sandboxed module may link calls `before_fatal()` (or
//! `before_fatal_memory()` when the cause is a size the guest chose) first.
//! With no hook installed, or when the calling thread is not running
//! sandboxed code, the hook returns and the process ends as before.
//!
//! Runtime functions whose cost is not bounded by one pass over the memory
//! budget call `poll()`, `Poller::tick()` (sorts, `unique`, repeat loops) or
//! `charge(units)` (comparisons, by bytes or elements compared). While compiled sandbox code runs
//! on the thread (`set_thread_armed`), that calls the poll hook, which leaves
//! the sandbox when the task is past its deadline. A poll site must hold no
//! lock: leaving skips the Rust frames above the compiled code.
//!
//! Installed by `simple-compiler` (codegen/jit_sandbox.rs).

use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};

/// `before_fatal`: a runtime contract trap.
pub const FATAL_TRAP: i64 = 0;
/// `before_fatal_memory`: an allocation size the caller cannot have.
pub const FATAL_MEMORY: i64 = 1;
/// `before_fatal_div_zero`: integer division or modulo by zero.
pub const FATAL_DIV_ZERO: i64 = 2;

/// Units of work between two polls in `Poller`.
pub const POLL_INTERVAL: u32 = 4096;

static FATAL_HOOK: AtomicUsize = AtomicUsize::new(0);
static POLL_HOOK: AtomicUsize = AtomicUsize::new(0);
/// Threads marked by `set_thread_armed`; zero in a process that never runs
/// sandboxed code, so `charge` is one relaxed load there.
static ARMED_THREADS: AtomicUsize = AtomicUsize::new(0);

/// Units of `charge` between two polls (about a millisecond of comparing).
pub const POLL_WORK: usize = 1 << 20;

thread_local! {
    static ARMED: Cell<bool> = const { Cell::new(false) };
    static WORK: Cell<usize> = const { Cell::new(0) };
    static HOLD: Cell<u32> = const { Cell::new(0) };
}

/// Install the fatal hook. It must either not return (it left the sandbox)
/// or return to let the caller end the process. Its argument is
/// `FATAL_TRAP` or `FATAL_MEMORY`.
pub fn set_sandbox_fatal_hook(hook: extern "C" fn(i64)) {
    FATAL_HOOK.store(hook as usize, Ordering::Relaxed);
}

/// Install the poll hook. It either returns (keep going) or leaves the
/// sandbox.
pub fn set_sandbox_poll_hook(hook: extern "C" fn()) {
    POLL_HOOK.store(hook as usize, Ordering::Relaxed);
}

/// Mark this thread as running (`true`) or not running sandboxed code.
/// Returns the previous mark.
pub fn set_thread_armed(armed: bool) -> bool {
    let previous = ARMED.try_with(|a| a.replace(armed)).unwrap_or(armed);
    if armed && !previous {
        ARMED_THREADS.fetch_add(1, Ordering::Relaxed);
    } else if !armed && previous {
        ARMED_THREADS.fetch_sub(1, Ordering::Relaxed);
    }
    previous
}

/// Count `units` of work (bytes or elements compared) and poll once every
/// `POLL_WORK` units, so an element loop of many mid-sized comparisons is
/// stopped as surely as one long comparison.
#[inline]
pub fn charge(units: usize) {
    if ARMED_THREADS.load(Ordering::Relaxed) != 0 {
        charge_slow(units);
    }
}

#[cold]
#[inline(never)]
fn charge_slow(units: usize) {
    if !thread_armed() {
        return;
    }
    let work = WORK.try_with(|w| w.get()).unwrap_or(0).saturating_add(units);
    if work >= POLL_WORK {
        let _ = WORK.try_with(|w| w.set(0));
        poll_slow();
    } else {
        let _ = WORK.try_with(|w| w.set(work));
    }
}

/// While the returned value lives, the sandbox heap guard does not leave the
/// sandbox from inside an allocation on this thread (the per-slice check
/// still sees the growth). Held around runtime code that allocates while a
/// `RefCell` is borrowed, which a non-local exit would leave borrowed.
/// `hold_raise` on a thread running sandboxed code; `None` (one relaxed load)
/// in a process that runs none.
#[inline]
pub fn hold_raise_if_armed() -> Option<HoldRaise> {
    (ARMED_THREADS.load(Ordering::Relaxed) != 0 && thread_armed()).then(hold_raise)
}

pub fn hold_raise() -> HoldRaise {
    let _ = HOLD.try_with(|h| h.set(h.get() + 1));
    HoldRaise(())
}

/// True while a `hold_raise` value lives on this thread.
#[inline]
pub fn raise_held() -> bool {
    HOLD.try_with(|h| h.get() != 0).unwrap_or(false)
}

/// The `hold_raise` count on this thread, for `restore_hold` after a
/// non-local exit skipped the `HoldRaise` drops below it.
pub fn hold_depth() -> u32 {
    HOLD.try_with(|h| h.get()).unwrap_or(0)
}

pub fn restore_hold(depth: u32) {
    let _ = HOLD.try_with(|h| h.set(depth));
}

pub struct HoldRaise(());

impl Drop for HoldRaise {
    fn drop(&mut self) {
        let _ = HOLD.try_with(|h| h.set(h.get().saturating_sub(1)));
    }
}

/// True while compiled sandbox code runs on this thread.
#[inline]
pub fn thread_armed() -> bool {
    ARMED.try_with(|a| a.get()).unwrap_or(false)
}

fn call_fatal(kind: i64) {
    let hook = FATAL_HOOK.load(Ordering::Relaxed);
    if hook != 0 {
        // SAFETY: only `set_sandbox_fatal_hook` stores here, with a valid
        // `extern "C" fn(i64)`.
        let hook: extern "C" fn(i64) = unsafe { std::mem::transmute(hook) };
        hook(kind);
    }
}

/// Call before ending the process from a runtime function.
#[inline]
pub fn before_fatal() {
    call_fatal(FATAL_TRAP);
}

/// Call before ending the process because a guest-chosen size cannot be
/// allocated (overflow, or past `isize::MAX`). Inside the sandbox this is a
/// memory-budget trap.
#[inline]
pub fn before_fatal_memory() {
    call_fatal(FATAL_MEMORY);
}

/// Call before ending the process because of integer division or modulo by
/// zero. Inside the sandbox this leaves with `TRAP_DIV_ZERO`.
#[inline]
pub fn before_fatal_div_zero() {
    call_fatal(FATAL_DIV_ZERO);
}

/// Leave the sandbox if the running task is past its deadline. A no-op on a
/// thread that is not running sandboxed code.
#[inline]
pub fn poll() {
    if thread_armed() {
        poll_slow();
    }
}

#[cold]
#[inline(never)]
fn poll_slow() {
    let hook = POLL_HOOK.load(Ordering::Relaxed);
    if hook != 0 {
        // SAFETY: only `set_sandbox_poll_hook` stores here, with a valid
        // `extern "C" fn()`.
        let hook: extern "C" fn() = unsafe { std::mem::transmute(hook) };
        hook();
    }
}

/// Polls once every `POLL_INTERVAL` ticks.
#[derive(Default)]
pub struct Poller {
    count: u32,
}

impl Poller {
    pub const fn new() -> Self {
        Self { count: 0 }
    }

    #[inline]
    pub fn tick(&mut self) {
        self.count += 1;
        if self.count >= POLL_INTERVAL {
            self.count = 0;
            poll();
        }
    }
}

/// `Layout::from_size_align(size, align)`, or a memory trap (sandbox) or
/// process end when the size cannot be expressed.
pub fn checked_layout(size: Option<usize>, align: usize) -> std::alloc::Layout {
    match size.and_then(|size| std::alloc::Layout::from_size_align(size, align).ok()) {
        Some(layout) => layout,
        None => {
            before_fatal_memory();
            eprintln!("Runtime error: allocation size overflow");
            std::process::abort();
        }
    }
}
