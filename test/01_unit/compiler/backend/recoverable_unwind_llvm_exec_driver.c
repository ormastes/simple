/* Host driver for recoverable_unwind_llvm_native_exec_spec.spl.
 * The uw_* functions are emitted by the pure-Simple textual LLVM backend
 * (MirToLlvm) from hand-built MIR Throw / Resume / CallTerminator; this file
 * only calls them and reports what came back. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

int64_t uw_thrower(void);
int64_t uw_catch_thrower(void);
int64_t uw_catch_normal(void);
int64_t uw_catch_tag(void);
int64_t uw_catch_rethrow(void);
int64_t rt_exception_frame_depth(void);

int main(int argc, char** argv) {
    if (argc > 1 && strcmp(argv[1], "uncaught") == 0) {
        uw_thrower();
        puts("UNWIND uncaught returned normally");
        return 0;
    }
    int64_t caught = uw_catch_thrower();
    int64_t normal = uw_catch_normal();
    int64_t tag = uw_catch_tag();
    int64_t rethrow = uw_catch_rethrow();
    printf("UNWIND caught=%lld normal=%lld tag=%lld rethrow=%lld depth=%lld\n",
           (long long)caught, (long long)normal, (long long)tag,
           (long long)rethrow, (long long)rt_exception_frame_depth());
    return 0;
}
