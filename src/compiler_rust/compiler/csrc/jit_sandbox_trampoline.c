/*
 * Entry trampoline for sandboxed JIT code (seed-only).
 *
 * spl_jit_sandbox_enter() calls a compiled function below a non-local exit
 * point; spl_jit_sandbox_raise() unwinds to the innermost active one. The
 * frames skipped are Cranelift frames, which own no destructors and need no
 * unwind info for this: _setjmp/_longjmp restore the callee-saved registers,
 * stack pointer and resume address and leave the signal mask alone. Windows
 * uses the clang builtins instead, because its setjmp unwinds through SEH
 * tables that JIT frames do not have.
 *
 * Callers: src/compiler_rust/compiler/src/codegen/jit_sandbox.rs and
 * interpreter_extern/jit_sandbox_native.rs.
 */
#include <stdint.h>
#include <stdlib.h>

#if defined(_MSC_VER) && !defined(__clang__)
#define SPL_SANDBOX_THREAD_LOCAL __declspec(thread)
#define SPL_SANDBOX_NOINLINE __declspec(noinline)
#define SPL_SANDBOX_NORETURN __declspec(noreturn)
#else
#define SPL_SANDBOX_THREAD_LOCAL _Thread_local
#define SPL_SANDBOX_NOINLINE __attribute__((noinline))
#define SPL_SANDBOX_NORETURN _Noreturn
#endif

#if defined(_WIN32)
#include <setjmp.h>
typedef jmp_buf spl_sandbox_jmp_buf;
/*
 * On Windows x64/ARM64 UCRT, setjmp() stores the caller's frame pointer in
 * _JUMP_BUFFER.Frame so longjmp() invokes RtlUnwindEx(). Cranelift JIT frames
 * lack SEH .pdata tables, so RtlUnwindEx() faults. Zeroing Frame after
 * setjmp() returns 0 makes UCRT longjmp() bypass SEH unwinding and directly
 * restore all Win64 callee-saved integer + XMM registers, RSP, and RIP.
 */
static inline void spl_sandbox_disable_seh_unwind(jmp_buf buf) {
#if defined(_M_X64) || defined(__x86_64__) || defined(_M_ARM64) || defined(__aarch64__)
    ((_JUMP_BUFFER *)(void *)buf)->Frame = 0;
#else
    (void)buf;
#endif
}
#define SPL_SANDBOX_SETJMP(buffer) setjmp(buffer)
#define SPL_SANDBOX_LONGJMP(buffer) longjmp(buffer, 1)
#else
#include <setjmp.h>
typedef jmp_buf spl_sandbox_jmp_buf;
static inline void spl_sandbox_disable_seh_unwind(jmp_buf buf) { (void)buf; }
#define SPL_SANDBOX_SETJMP(buffer) _setjmp(buffer)
#define SPL_SANDBOX_LONGJMP(buffer) _longjmp(buffer, 1)
#endif

typedef struct SplSandboxFrame {
    spl_sandbox_jmp_buf jump_buffer;
    struct SplSandboxFrame *previous;
} SplSandboxFrame;

static SPL_SANDBOX_THREAD_LOCAL SplSandboxFrame *spl_sandbox_top;
static SPL_SANDBOX_THREAD_LOCAL int64_t spl_sandbox_code;

typedef int64_t (*spl_sandbox_fn0)(void);
typedef int64_t (*spl_sandbox_fn1)(int64_t);
typedef int64_t (*spl_sandbox_fn2)(int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn3)(int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn4)(int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn5)(int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn6)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn7)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn8)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);

/* Returns the callee's result and stores 0 in *trap_out, or returns 0 and
 * stores the raised code (never 0) in *trap_out. argc must be 0..8. */
SPL_SANDBOX_NOINLINE int64_t spl_jit_sandbox_enter(void *function, int64_t argc, const int64_t *argv,
                                                        int64_t *trap_out) {
    SplSandboxFrame frame;
    int64_t *volatile out = trap_out;
    volatile int64_t result = 0;

    frame.previous = spl_sandbox_top;
    if (SPL_SANDBOX_SETJMP(frame.jump_buffer)) {
        spl_sandbox_top = spl_sandbox_top->previous;
        *out = spl_sandbox_code;
        return 0;
    }
    spl_sandbox_disable_seh_unwind(frame.jump_buffer);
    spl_sandbox_top = &frame;
    switch (argc) {
    case 0: result = ((spl_sandbox_fn0)function)(); break;
    case 1: result = ((spl_sandbox_fn1)function)(argv[0]); break;
    case 2: result = ((spl_sandbox_fn2)function)(argv[0], argv[1]); break;
    case 3: result = ((spl_sandbox_fn3)function)(argv[0], argv[1], argv[2]); break;
    case 4: result = ((spl_sandbox_fn4)function)(argv[0], argv[1], argv[2], argv[3]); break;
    case 5: result = ((spl_sandbox_fn5)function)(argv[0], argv[1], argv[2], argv[3], argv[4]); break;
    case 6: result = ((spl_sandbox_fn6)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5]); break;
    case 7:
        result = ((spl_sandbox_fn7)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6]);
        break;
    case 8:
        result = ((spl_sandbox_fn8)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7]);
        break;
    default: spl_sandbox_top = frame.previous; *out = 6; return 0;
    }
    spl_sandbox_top = frame.previous;
    *out = 0;
    return result;
}

/* Non-zero while a spl_jit_sandbox_enter frame is live on this thread, so
 * spl_jit_sandbox_raise has somewhere to go. */
int64_t spl_jit_sandbox_active(void) {
    return spl_sandbox_top != 0;
}

/* Unwind to the innermost spl_jit_sandbox_enter with a non-zero code. With no
 * active entry there is nowhere safe to go. */
SPL_SANDBOX_NORETURN void spl_jit_sandbox_raise(int64_t code) {
    if (spl_sandbox_top == 0) {
        abort();
    }
    spl_sandbox_code = code == 0 ? 6 : code;
    SPL_SANDBOX_LONGJMP(spl_sandbox_top->jump_buffer);
}

/*
 * Fault guard.
 *
 * Compiled code is bounded by its own stack-limit check, but the runtime
 * functions it calls recurse on guest data (formatting or comparing a deeply
 * nested value), and a nil or ill-typed receiver can still be dereferenced.
 * While a thread is armed, SIGSEGV and SIGBUS on it leave the innermost
 * sandbox entry with status 5 (the fault is at the thread's stack guard) or
 * status 6, instead of ending the host. A thread that is not armed gets the
 * previous handler, unchanged.
 *
 * The handler runs on the thread's alternate signal stack (Rust gives one to
 * the main thread and to every thread it spawns; one is added here when a
 * thread has none), so a stack overflow can be handled at all.
 */
#if !defined(_WIN32)
#include <signal.h>
#include <stdatomic.h>

static SPL_SANDBOX_THREAD_LOCAL int spl_sandbox_armed;
static SPL_SANDBOX_THREAD_LOCAL uintptr_t spl_sandbox_stack_low;
static SPL_SANDBOX_THREAD_LOCAL int spl_sandbox_has_altstack;
static struct sigaction spl_sandbox_previous_segv;
static struct sigaction spl_sandbox_previous_bus;
static struct sigaction spl_sandbox_previous_fpe;
static atomic_int spl_sandbox_handler_state;

#define SPL_SANDBOX_GUARD_BELOW ((uintptr_t)16 << 20)
#define SPL_SANDBOX_GUARD_ABOVE ((uintptr_t)256 << 10)

static void spl_sandbox_fault(int sig, siginfo_t *info, void *context) {
    if (spl_sandbox_armed && spl_sandbox_top != 0) {
        spl_sandbox_armed = 0;
        if (sig == SIGFPE) {
            spl_sandbox_code = 4;
        } else {
            uintptr_t address = (uintptr_t)info->si_addr;
            uintptr_t low = spl_sandbox_stack_low;
            int at_stack_guard =
                low != 0 && address + SPL_SANDBOX_GUARD_BELOW >= low && address < low + SPL_SANDBOX_GUARD_ABOVE;
            spl_sandbox_code = at_stack_guard ? 5 : 6;
        }
        _longjmp(spl_sandbox_top->jump_buffer, 1);
    }
    struct sigaction *previous =
        sig == SIGSEGV ? &spl_sandbox_previous_segv : (sig == SIGBUS ? &spl_sandbox_previous_bus : &spl_sandbox_previous_fpe);
    if ((previous->sa_flags & SA_SIGINFO) && previous->sa_sigaction != 0) {
        previous->sa_sigaction(sig, info, context);
        return;
    }
    if (previous->sa_handler != SIG_DFL && previous->sa_handler != SIG_IGN) {
        previous->sa_handler(sig);
        return;
    }
    /* Default action: put it back and return, so the instruction faults again. */
    signal(sig, SIG_DFL);
}


/*
 * Panic exit. A Rust panic in a runtime function cannot unwind through its
 * `extern "C"` edge: Rust calls abort() there. The sandbox's panic hook
 * (codegen/jit_sandbox.rs) marks the thread and returns, so std finishes its
 * panic bookkeeping and releases its hook lock; the SIGABRT that follows
 * leaves the innermost sandbox entry with status 6. An abort with no panic
 * pending gets the previous handler, unchanged.
 */
static SPL_SANDBOX_THREAD_LOCAL int spl_sandbox_panic_pending;
static struct sigaction spl_sandbox_previous_abrt;

void spl_jit_sandbox_set_panic_pending(int64_t pending) {
    spl_sandbox_panic_pending = pending != 0;
}

static void spl_sandbox_abort(int sig, siginfo_t *info, void *context) {
    if (spl_sandbox_panic_pending && spl_sandbox_armed && spl_sandbox_top != 0) {
        spl_sandbox_panic_pending = 0;
        spl_sandbox_armed = 0;
        spl_sandbox_code = 6;
        _longjmp(spl_sandbox_top->jump_buffer, 1);
    }
    struct sigaction *previous = &spl_sandbox_previous_abrt;
    if ((previous->sa_flags & SA_SIGINFO) && previous->sa_sigaction != 0) {
        previous->sa_sigaction(sig, info, context);
        return;
    }
    if (previous->sa_handler != SIG_DFL && previous->sa_handler != SIG_IGN) {
        previous->sa_handler(sig);
        return;
    }
    /* Default action: put it back and raise again (a SIGABRT from kill or
     * raise, not only from abort(), must still end the process). */
    signal(sig, SIG_DFL);
    raise(sig);
}

/* Install the handler once per process. Returns 1 when it is in place. */
int64_t spl_jit_sandbox_install_fault_guard(void) {
    int expected = 0;
    if (!atomic_compare_exchange_strong(&spl_sandbox_handler_state, &expected, 1)) {
        return atomic_load(&spl_sandbox_handler_state) == 2;
    }
    struct sigaction action;
    action.sa_sigaction = spl_sandbox_fault;
    sigemptyset(&action.sa_mask);
    /* SA_NODEFER: the handler leaves with _longjmp, which restores no mask. */
    action.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER;
    if (sigaction(SIGSEGV, &action, &spl_sandbox_previous_segv) != 0 ||
        sigaction(SIGBUS, &action, &spl_sandbox_previous_bus) != 0 ||
        sigaction(SIGFPE, &action, &spl_sandbox_previous_fpe) != 0) {
        return 0;
    }
    action.sa_sigaction = spl_sandbox_abort;
    if (sigaction(SIGABRT, &action, &spl_sandbox_previous_abrt) != 0) {
        return 0;
    }
    atomic_store(&spl_sandbox_handler_state, 2);
    return 1;
}

/* Arm (1) or disarm (0) the calling thread; `stack_low` is the lowest address
 * of its stack, or 0 to keep the last one. Returns the previous state. */
int64_t spl_jit_sandbox_arm(int64_t armed, uint64_t stack_low) {
    int previous = spl_sandbox_armed;
    if (armed && !spl_sandbox_has_altstack) {
        stack_t current;
        if (sigaltstack(0, &current) == 0 && (current.ss_flags & SS_DISABLE)) {
            stack_t fresh;
            fresh.ss_size = 64 * 1024;
            fresh.ss_sp = malloc(fresh.ss_size);
            fresh.ss_flags = 0;
            if (fresh.ss_sp != 0) {
                sigaltstack(&fresh, 0);
            }
        }
        spl_sandbox_has_altstack = 1;
    }
    if (stack_low != 0) {
        spl_sandbox_stack_low = (uintptr_t)stack_low;
    }
    spl_sandbox_armed = armed != 0;
    return previous;
}
#else
int64_t spl_jit_sandbox_install_fault_guard(void) { return 0; }
void spl_jit_sandbox_set_panic_pending(int64_t pending) { (void)pending; }
int64_t spl_jit_sandbox_arm(int64_t armed, uint64_t stack_low) {
    (void)armed;
    (void)stack_low;
    return 0;
}
#endif
