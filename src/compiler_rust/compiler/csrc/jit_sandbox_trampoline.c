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
static SPL_SANDBOX_THREAD_LOCAL int spl_sandbox_armed;
static SPL_SANDBOX_THREAD_LOCAL uintptr_t spl_sandbox_stack_low;
static SPL_SANDBOX_THREAD_LOCAL int spl_sandbox_panic_pending;
#if defined(_WIN32)
static SPL_SANDBOX_THREAD_LOCAL int spl_sandbox_stack_overflowed;
#endif

#define SPL_SANDBOX_GUARD_BELOW ((uintptr_t)16 << 20)
#define SPL_SANDBOX_GUARD_ABOVE ((uintptr_t)256 << 10)

typedef int64_t (*spl_sandbox_fn0)(void);
typedef int64_t (*spl_sandbox_fn1)(int64_t);
typedef int64_t (*spl_sandbox_fn2)(int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn3)(int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn4)(int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn5)(int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn6)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn7)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn8)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn9)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn10)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t,
                                    int64_t);
typedef int64_t (*spl_sandbox_fn11)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t,
                                    int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn12)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t,
                                    int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn13)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t,
                                    int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn14)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t,
                                    int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn15)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t,
                                    int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn16)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t,
                                    int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);

#if defined(_WIN32)
#include <malloc.h>
#endif

/* Returns the callee's result and stores 0 in *trap_out, or returns 0 and
 * stores the raised code (never 0) in *trap_out. argc must be 0..16. */
SPL_SANDBOX_NOINLINE int64_t spl_jit_sandbox_enter(void *function, int64_t argc, const int64_t *argv,
                                                        int64_t *trap_out) {
    SplSandboxFrame frame;
    int64_t *volatile out = trap_out;
    volatile int64_t result = 0;

    frame.previous = spl_sandbox_top;
    if (SPL_SANDBOX_SETJMP(frame.jump_buffer)) {
#if defined(_WIN32)
        if (spl_sandbox_stack_overflowed) {
            spl_sandbox_stack_overflowed = 0;
            (void)_resetstkoflw();
        }
#endif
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
    case 9:
        result = ((spl_sandbox_fn9)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7],
                                             argv[8]);
        break;
    case 10:
        result = ((spl_sandbox_fn10)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7],
                                              argv[8], argv[9]);
        break;
    case 11:
        result = ((spl_sandbox_fn11)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7],
                                              argv[8], argv[9], argv[10]);
        break;
    case 12:
        result = ((spl_sandbox_fn12)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7],
                                              argv[8], argv[9], argv[10], argv[11]);
        break;
    case 13:
        result = ((spl_sandbox_fn13)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7],
                                              argv[8], argv[9], argv[10], argv[11], argv[12]);
        break;
    case 14:
        result = ((spl_sandbox_fn14)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7],
                                              argv[8], argv[9], argv[10], argv[11], argv[12], argv[13]);
        break;
    case 15:
        result = ((spl_sandbox_fn15)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7],
                                              argv[8], argv[9], argv[10], argv[11], argv[12], argv[13], argv[14]);
        break;
    case 16:
        result = ((spl_sandbox_fn16)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7],
                                              argv[8], argv[9], argv[10], argv[11], argv[12], argv[13], argv[14],
                                              argv[15]);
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

void spl_jit_sandbox_set_panic_pending(int64_t pending) {
    spl_sandbox_panic_pending = pending != 0;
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

static SPL_SANDBOX_THREAD_LOCAL int spl_sandbox_has_altstack;
static struct sigaction spl_sandbox_previous_segv;
static struct sigaction spl_sandbox_previous_bus;
static struct sigaction spl_sandbox_previous_fpe;
static atomic_int spl_sandbox_handler_state;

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
static struct sigaction spl_sandbox_previous_abrt;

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
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <signal.h>
#include <string.h>

static SPL_SANDBOX_THREAD_LOCAL int spl_sandbox_has_stack_guarantee;
static LONG spl_sandbox_handler_state;
static PVOID spl_sandbox_veh_handle;
static void(__cdecl *spl_sandbox_previous_abrt)(int);

#if defined(_M_X64) || defined(__x86_64__)
static void spl_sandbox_apply_jump_buffer_to_context(PCONTEXT ctx, const spl_sandbox_jmp_buf buf) {
    const _JUMP_BUFFER *jb = (const _JUMP_BUFFER *)(const void *)buf;
    ctx->Rax = 1;
    ctx->Rbx = jb->Rbx;
    ctx->Rsp = jb->Rsp;
    ctx->Rbp = jb->Rbp;
    ctx->Rsi = jb->Rsi;
    ctx->Rdi = jb->Rdi;
    ctx->R12 = jb->R12;
    ctx->R13 = jb->R13;
    ctx->R14 = jb->R14;
    ctx->R15 = jb->R15;
    ctx->Rip = jb->Rip;
    ctx->MxCsr = jb->MxCsr;
    ctx->FltSave.MxCsr = jb->MxCsr;
    ctx->FltSave.ControlWord = jb->FpCsr;
    ctx->EFlags &= ~(DWORD)0x400;
#define SPL_COPY_XMM(n) memcpy(&ctx->Xmm##n, &jb->Xmm##n, sizeof(ctx->Xmm##n))
    SPL_COPY_XMM(6);
    SPL_COPY_XMM(7);
    SPL_COPY_XMM(8);
    SPL_COPY_XMM(9);
    SPL_COPY_XMM(10);
    SPL_COPY_XMM(11);
    SPL_COPY_XMM(12);
    SPL_COPY_XMM(13);
    SPL_COPY_XMM(14);
    SPL_COPY_XMM(15);
#undef SPL_COPY_XMM
}
#elif defined(_M_ARM64) || defined(__aarch64__)
static void spl_sandbox_apply_jump_buffer_to_context(PCONTEXT ctx, const spl_sandbox_jmp_buf buf) {
    const _JUMP_BUFFER *jb = (const _JUMP_BUFFER *)(const void *)buf;
    ctx->X0 = 1;
    ctx->X19 = jb->X19;
    ctx->X20 = jb->X20;
    ctx->X21 = jb->X21;
    ctx->X22 = jb->X22;
    ctx->X23 = jb->X23;
    ctx->X24 = jb->X24;
    ctx->X25 = jb->X25;
    ctx->X26 = jb->X26;
    ctx->X27 = jb->X27;
    ctx->X28 = jb->X28;
    ctx->Fp = jb->Fp;
    ctx->Lr = jb->Lr;
    ctx->Sp = jb->Sp;
    ctx->Pc = jb->Lr;
    ctx->Fpcr = jb->Fpcr;
    ctx->Fpsr = jb->Fpsr;
    for (int i = 0; i < 8; ++i) {
        ctx->V[8 + i].D[0] = jb->D[i];
    }
}
#endif

#define SPL_WIN_GCC_UNWIND_EXCEPTION 0x20474343u
#define SPL_WIN_MSVC_CXX_EXCEPTION 0xE06D7363u

static LONG WINAPI spl_sandbox_veh(PEXCEPTION_POINTERS info) {
    if (!spl_sandbox_armed || spl_sandbox_top == 0 || info == 0 || info->ExceptionRecord == 0 ||
        info->ContextRecord == 0) {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    DWORD code = info->ExceptionRecord->ExceptionCode;
    if (spl_sandbox_panic_pending &&
        (code == SPL_WIN_GCC_UNWIND_EXCEPTION || code == SPL_WIN_MSVC_CXX_EXCEPTION)) {
        /*
         * Rust's panic hook has already returned (so std's HOOK lock is
         * released) before unwinding enters RaiseException. Intercept here
         * because core::panicking::panic_cannot_unwind on Windows ends in
         * __fastfail (int 0x29), which bypasses SIGABRT and VEH.
         */
        spl_sandbox_panic_pending = 0;
        spl_sandbox_armed = 0;
        spl_sandbox_code = 6;
        if (code == SPL_WIN_MSVC_CXX_EXCEPTION) {
            SPL_SANDBOX_LONGJMP(spl_sandbox_top->jump_buffer);
        }
        spl_sandbox_apply_jump_buffer_to_context(info->ContextRecord, spl_sandbox_top->jump_buffer);
        return EXCEPTION_CONTINUE_EXECUTION;
    }
    if (code == EXCEPTION_STACK_OVERFLOW) {
        spl_sandbox_armed = 0;
        spl_sandbox_stack_overflowed = 1;
        spl_sandbox_code = 5;
        spl_sandbox_apply_jump_buffer_to_context(info->ContextRecord, spl_sandbox_top->jump_buffer);
        return EXCEPTION_CONTINUE_EXECUTION;
    }
    if (code == EXCEPTION_ACCESS_VIOLATION || code == EXCEPTION_IN_PAGE_ERROR) {
        uintptr_t address = info->ExceptionRecord->NumberParameters >= 2
                                ? (uintptr_t)info->ExceptionRecord->ExceptionInformation[1]
                                : 0;
        uintptr_t low = spl_sandbox_stack_low;
        int at_stack_guard =
            low != 0 && address + SPL_SANDBOX_GUARD_BELOW >= low && address < low + SPL_SANDBOX_GUARD_ABOVE;
        spl_sandbox_armed = 0;
        spl_sandbox_code = at_stack_guard ? 5 : 6;
        spl_sandbox_apply_jump_buffer_to_context(info->ContextRecord, spl_sandbox_top->jump_buffer);
        return EXCEPTION_CONTINUE_EXECUTION;
    }
    if (code == EXCEPTION_INT_DIVIDE_BY_ZERO) {
        spl_sandbox_armed = 0;
        spl_sandbox_code = 4;
        spl_sandbox_apply_jump_buffer_to_context(info->ContextRecord, spl_sandbox_top->jump_buffer);
        return EXCEPTION_CONTINUE_EXECUTION;
    }
    if (code == EXCEPTION_ILLEGAL_INSTRUCTION || code == EXCEPTION_PRIV_INSTRUCTION) {
        spl_sandbox_armed = 0;
        spl_sandbox_code = 6;
        spl_sandbox_apply_jump_buffer_to_context(info->ContextRecord, spl_sandbox_top->jump_buffer);
        return EXCEPTION_CONTINUE_EXECUTION;
    }
    return EXCEPTION_CONTINUE_SEARCH;
}

static void __cdecl spl_sandbox_abort(int sig) {
    if (spl_sandbox_panic_pending && spl_sandbox_armed && spl_sandbox_top != 0) {
        spl_sandbox_panic_pending = 0;
        spl_sandbox_armed = 0;
        spl_sandbox_code = 6;
        /* UCRT resets SIGABRT to SIG_DFL on invocation; re-arm before unwinding. */
        (void)signal(SIGABRT, spl_sandbox_abort);
        SPL_SANDBOX_LONGJMP(spl_sandbox_top->jump_buffer);
    }
    if (spl_sandbox_previous_abrt != SIG_DFL && spl_sandbox_previous_abrt != SIG_IGN &&
        spl_sandbox_previous_abrt != SIG_ERR && spl_sandbox_previous_abrt != 0) {
        (void)signal(SIGABRT, spl_sandbox_abort);
        spl_sandbox_previous_abrt(sig);
        return;
    }
    (void)signal(SIGABRT, SIG_DFL);
    (void)raise(sig);
}

int64_t spl_jit_sandbox_install_fault_guard(void) {
    LONG prev = InterlockedCompareExchange(&spl_sandbox_handler_state, 1, 0);
    if (prev != 0) {
        while (InterlockedCompareExchange(&spl_sandbox_handler_state, 1, 1) == 1) {
            Sleep(0);
        }
        return InterlockedCompareExchange(&spl_sandbox_handler_state, 2, 2) == 2;
    }
    spl_sandbox_veh_handle = AddVectoredExceptionHandler(1, spl_sandbox_veh);
    if (spl_sandbox_veh_handle == 0) {
        InterlockedExchange(&spl_sandbox_handler_state, 0);
        return 0;
    }
    spl_sandbox_previous_abrt = signal(SIGABRT, spl_sandbox_abort);
    if (spl_sandbox_previous_abrt == SIG_ERR) {
        RemoveVectoredExceptionHandler(spl_sandbox_veh_handle);
        spl_sandbox_veh_handle = 0;
        InterlockedExchange(&spl_sandbox_handler_state, 0);
        return 0;
    }
    InterlockedExchange(&spl_sandbox_handler_state, 2);
    return 1;
}

int64_t spl_jit_sandbox_arm(int64_t armed, uint64_t stack_low) {
    int previous = spl_sandbox_armed;
    if (armed && !spl_sandbox_has_stack_guarantee) {
        ULONG guarantee = 32 * 1024;
        (void)SetThreadStackGuarantee(&guarantee);
        spl_sandbox_has_stack_guarantee = 1;
    }
    if (stack_low != 0) {
        spl_sandbox_stack_low = (uintptr_t)stack_low;
    }
    spl_sandbox_armed = armed != 0;
    return previous;
}
#endif
