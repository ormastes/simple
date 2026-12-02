#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_enum_release_fresh_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
/* rt_enum_release_fresh frees only an enum box no one else can hold.
 *
 * The compiler emits it for a `Result`/`Option` a call returned and the
 * caller provably drops (bug native_struct_arg_per_call_leak_2026-12-01,
 * "Result/Option wrappers"). It can prove the HANDLE is dead, not that the
 * BOX is private: rt_enum_new interns boxes by (enum id, discriminant,
 * payload), shares unit-payload singletons, and hands scope-owned boxes to a
 * transient scope. Each of those must be refused (return 0, box intact).
 *
 * Checks:
 *   1. a fresh box (intern table full) is freed once (1), a second release of
 *      the same handle is refused (0), and it is no longer an enum;
 *   2. an interned box (Err(-9) shape) is refused and still reads back;
 *   3. unit-payload singletons (None, Ok(true), Err(0)) are refused;
 *   4. a box built inside a transient scope is refused;
 *   5. non-enum values (tagged int, nil, a raw heap-tagged word) are refused.
 *
 * Build + run (from the repo root):
 *   clang -std=gnu11 -O1 -o /tmp/rterf src/runtime/test/rt_enum_release_fresh_selfcheck.c \
 *       -lm -lpthread -Wl,--unresolved-symbols=ignore-all && /tmp/rterf
 */
#include "../runtime_native.c"
#include <stdio.h>

static int failures = 0;

static void check(int ok, const char* what) {
    if (!ok) {
        failures++;
        printf("FAIL: %s\n", what);
    }
}

static int64_t tagged_int(int64_t v) { return (int64_t)((uint64_t)v << 3); }

#define FILL_ENUM_ID 7001

int main(void) {
    /* 2 first: an interned key while the table still has room. */
    int64_t err9 = rt_enum_new(0, 1, tagged_int(-9));
    check(rt_enum_new(0, 1, tagged_int(-9)) == err9, "Err(-9) is interned (precondition)");
    check(rt_enum_release_fresh(err9) == 0, "interned box is refused");
    check(rt_enum_payload(err9) == tagged_int(-9), "interned box still reads back");

    /* Fill the intern table so later boxes are private allocations. */
    for (int i = 0; i < RT_ENUM_INTERN_MAX; i++) rt_enum_new(FILL_ENUM_ID, 0, tagged_int(i + 1));

    /* 1. fresh box */
    int64_t fresh = rt_enum_new(0, 0, tagged_int(123456789));
    check(rt_core_as_enum(fresh) != NULL, "fresh box is an enum (precondition)");
    check(rt_enum_new(0, 0, tagged_int(123456789)) != fresh, "fresh box is not interned (precondition)");
    check(rt_enum_release_fresh(fresh) == 1, "fresh box is freed");
    check(rt_enum_release_fresh(fresh) == 0, "double release is refused");
    check(rt_core_as_enum(fresh) == NULL, "released box is no longer a registered enum");

    /* 3. singletons */
    int64_t none = rt_enum_new((int32_t)RT_OPTION_ENUM_ID, 1, rt_core_nil());
    int64_t ok_true = rt_enum_new(0, 0, rt_core_from_special(RT_VALUE_SPECIAL_TRUE));
    int64_t err_zero = rt_enum_new(0, 1, 0);
    check(rt_enum_release_fresh(none) == 0, "None singleton is refused");
    check(rt_enum_release_fresh(ok_true) == 0, "Ok(true) singleton is refused");
    check(rt_enum_release_fresh(err_zero) == 0, "Err(0) singleton is refused");
    check(rt_core_as_enum(none) != NULL && rt_core_as_enum(ok_true) != NULL, "singletons stay registered");

    /* 4. transient scope */
    check(rt_transient_array_scope_begin() == 1, "transient scope begins");
    int64_t scoped = rt_enum_new(0, 0, tagged_int(987654321));
    check(rt_enum_release_fresh(scoped) == 0, "scope-owned box is refused");
    check(rt_enum_payload(scoped) == tagged_int(987654321), "scope-owned box still reads back");
    check(rt_transient_array_scope_end() == 1, "transient scope ends");

    /* 5. non-enum values */
    check(rt_enum_release_fresh(tagged_int(42)) == 0, "tagged int is refused");
    check(rt_enum_release_fresh(rt_core_nil()) == 0, "nil is refused");
    check(rt_enum_release_fresh((int64_t)0x1001) == 0, "unregistered heap-tagged word is refused");

    if (failures) {
        printf("rt_enum_release_fresh_selfcheck: %d failure(s)\n", failures);
        return 1;
    }
    puts("rt_enum_release_fresh_selfcheck: PASS");
    return 0;
}
#endif
