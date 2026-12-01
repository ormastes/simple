/*
 * Entry trampoline for sandboxed JIT code (seed-only, clang-only).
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

#if defined(_WIN32)
typedef void *spl_sandbox_jmp_buf[5];
#define SPL_SANDBOX_SETJMP(buffer) __builtin_setjmp(buffer)
#define SPL_SANDBOX_LONGJMP(buffer) __builtin_longjmp(buffer, 1)
#else
#include <setjmp.h>
typedef jmp_buf spl_sandbox_jmp_buf;
#define SPL_SANDBOX_SETJMP(buffer) _setjmp(buffer)
#define SPL_SANDBOX_LONGJMP(buffer) _longjmp(buffer, 1)
#endif

typedef struct SplSandboxFrame {
    spl_sandbox_jmp_buf jump_buffer;
    struct SplSandboxFrame *previous;
} SplSandboxFrame;

static _Thread_local SplSandboxFrame *spl_sandbox_top;
static _Thread_local int64_t spl_sandbox_code;

typedef int64_t (*spl_sandbox_fn0)(void);
typedef int64_t (*spl_sandbox_fn1)(int64_t);
typedef int64_t (*spl_sandbox_fn2)(int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn3)(int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn4)(int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn5)(int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_sandbox_fn6)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);

/* Returns the callee's result and stores 0 in *trap_out, or returns 0 and
 * stores the raised code (never 0) in *trap_out. argc must be 0..6. */
__attribute__((noinline)) int64_t spl_jit_sandbox_enter(void *function, int64_t argc, const int64_t *argv,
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
    spl_sandbox_top = &frame;
    switch (argc) {
    case 0: result = ((spl_sandbox_fn0)function)(); break;
    case 1: result = ((spl_sandbox_fn1)function)(argv[0]); break;
    case 2: result = ((spl_sandbox_fn2)function)(argv[0], argv[1]); break;
    case 3: result = ((spl_sandbox_fn3)function)(argv[0], argv[1], argv[2]); break;
    case 4: result = ((spl_sandbox_fn4)function)(argv[0], argv[1], argv[2], argv[3]); break;
    case 5: result = ((spl_sandbox_fn5)function)(argv[0], argv[1], argv[2], argv[3], argv[4]); break;
    case 6: result = ((spl_sandbox_fn6)function)(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5]); break;
    default: spl_sandbox_top = frame.previous; *out = 6; return 0;
    }
    spl_sandbox_top = frame.previous;
    *out = 0;
    return result;
}

/* Unwind to the innermost spl_jit_sandbox_enter with a non-zero code. With no
 * active entry there is nowhere safe to go. */
_Noreturn void spl_jit_sandbox_raise(int64_t code) {
    if (spl_sandbox_top == 0) {
        abort();
    }
    spl_sandbox_code = code == 0 ? 6 : code;
    SPL_SANDBOX_LONGJMP(spl_sandbox_top->jump_buffer);
}
