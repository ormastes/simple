//! Hook that lets the JIT sandbox turn a process-ending runtime error into a
//! trap of the sandboxed call.
//!
//! Several runtime functions end the process on a contract violation
//! (`str.repeat` overflow, a typed-array write of the wrong width, an
//! unresolved dispatch). That is right for a program the user launched and
//! wrong for hostile page source running inside a host. Every such site in
//! the functions a sandboxed module may link calls `before_fatal()` first.
//! With no hook installed, or when the calling thread is not running
//! sandboxed code, the hook returns and the process ends as before.
//!
//! Installed by `simple-compiler` (codegen/jit_sandbox.rs).

use std::sync::atomic::{AtomicUsize, Ordering};

static FATAL_HOOK: AtomicUsize = AtomicUsize::new(0);

/// Install the hook. It must either not return (it left the sandbox) or
/// return to let the caller end the process.
pub fn set_sandbox_fatal_hook(hook: extern "C" fn()) {
    FATAL_HOOK.store(hook as usize, Ordering::Relaxed);
}

/// Call before ending the process from a runtime function.
#[inline]
pub fn before_fatal() {
    let hook = FATAL_HOOK.load(Ordering::Relaxed);
    if hook != 0 {
        // SAFETY: only `set_sandbox_fatal_hook` stores here, with a valid
        // `extern "C" fn()`.
        let hook: extern "C" fn() = unsafe { std::mem::transmute(hook) };
        hook();
    }
}
