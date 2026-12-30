/* A core-C link has no JIT sandbox. Each rt_jit_* entry of std.jit.sandboxed_jit
 * must link and refuse. Without the definitions this file does not link. */
#include "runtime.h"
#include <stdio.h>

extern int64_t rt_jit_sandbox_create(int64_t);
extern int64_t rt_jit_sandbox_set_budget(int64_t, int64_t, int64_t, int64_t);
extern int64_t rt_jit_sandbox_compile(int64_t, int64_t, int64_t);
extern bool rt_jit_sandbox_has_function(int64_t, int64_t);
extern int64_t rt_jit_sandbox_arg_i64(int64_t, int64_t);
extern int64_t rt_jit_sandbox_invoke(int64_t, int64_t);
extern int64_t rt_jit_sandbox_result_i64(int64_t);
extern int64_t rt_jit_sandbox_error(int64_t);
extern int64_t rt_jit_sandbox_steps_used(int64_t);
extern int64_t rt_jit_sandbox_cleanup(int64_t);
extern int64_t rt_jit_compile_ir(int64_t, int64_t, int64_t, int64_t);
extern int64_t rt_jit_ir_function_count(int64_t, int64_t);
extern int64_t rt_jit_call_desc(int64_t, int64_t, int64_t, int64_t, int64_t);
extern int64_t rt_jit_entry_count(int64_t, int64_t, int64_t);
extern int64_t rt_jit_create(void);
extern int64_t rt_jit_create_for_target(int64_t);
extern int64_t rt_jit_backend_name(int64_t);
extern int64_t rt_jit_compile_source(int64_t, int64_t);
extern int64_t rt_jit_call_i64(int64_t, int64_t, int64_t);
extern int64_t rt_jit_call_void(int64_t, int64_t);
extern bool rt_jit_has_function(int64_t, int64_t);
extern int64_t rt_jit_cleanup(int64_t);

static int failed = 0;
static void check(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", what); failed = 1; }
}

int main(void) {
    check(rt_jit_sandbox_create(0) == -1, "create");
    check(rt_jit_sandbox_set_budget(1, 1, 1, 1) == -1, "set_budget");
    check(rt_string_len(rt_jit_sandbox_compile(1, 0, 0)) > 0, "compile");
    check(!rt_jit_sandbox_has_function(1, 0), "has_function");
    check(rt_jit_sandbox_arg_i64(1, 1) == -1, "arg_i64");
    check(rt_jit_sandbox_invoke(1, 0) == -1, "invoke");
    check(rt_jit_sandbox_result_i64(1) == 0, "result_i64");
    check(rt_string_len(rt_jit_sandbox_error(1)) > 0, "error");
    check(rt_jit_sandbox_steps_used(1) == 0, "steps_used");
    check(rt_jit_sandbox_cleanup(1) == -1, "cleanup");
    check(rt_string_len(rt_jit_compile_ir(1, 1, 0, 0)) > 0, "compile_ir");
    check(rt_jit_ir_function_count(1, 1) == -1, "ir_function_count");
    check(rt_array_len((SplArray *)(uintptr_t)rt_jit_call_desc(1, 1, 0, 0, 0)) == 0, "call_desc");
    check(rt_jit_entry_count(1, 1, 0) == -1, "entry_count");
    check(rt_jit_create() == -1, "jit_create");
    check(rt_jit_create_for_target(0) == -1, "jit_create_for_target");
    check(rt_string_len(rt_jit_backend_name(1)) > 0, "jit_backend_name");
    check(rt_string_len(rt_jit_compile_source(1, 0)) > 0, "jit_compile_source");
    check(rt_jit_call_i64(1, 0, 42) == -1, "jit_call_i64");
    check(rt_jit_call_void(1, 0) == -1, "jit_call_void");
    check(!rt_jit_has_function(1, 0), "jit_has_function");
    check(rt_jit_cleanup(1) == -1, "jit_cleanup");
    if (failed) return 1;
    puts("PASS: 22 JIT entries refuse");
    return 0;
}
