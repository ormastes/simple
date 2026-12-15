#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_option_release_local_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
/* Self-check for hosted C native Option ownership reclamation (TODO 1384):
 *   1. wide-payload Some(HeapInt/HeapUInt) reclamation frees both the enum box
 *      and the wide payload box, refuses double-release, and bounds registry count
 *      across repeated reset loops;
 *   2. creation-token guard (rt_object_unscoped + rt_object_release_ok) handles
 *      outer, live-scope, retired-scope (UAF/quarantine negative control), and
 *      paused-scope wide Some values without double-free or UAF;
 *   3. None singleton, non-Option enums, and rc-rooted raw-f64 Option boxes are
 *      refused (return 0); unrooted raw-f64 Option boxes are freed (return 1).
 *
 * Build + run (from the repo root):
 *   clang -std=gnu11 -O1 -o /tmp/rtorl src/runtime/test/rt_option_release_local_selfcheck.c \
 *       -lm -lpthread -Wl,--unresolved-symbols=ignore-all && /tmp/rtorl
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

#define FILL_OPT_ENUM_ID 7002

int main(void) {
    /* 1. Singletons and non-Option enums are refused. */
    int64_t none = rt_option_none();
    int64_t non_opt = rt_enum_new(99, 0, rt_value_int_wide((1LL << 62) + 5));
    check(rt_option_release_local(none) == 0, "None singleton refused");
    check(rt_option_release_local(non_opt) == 0, "non-Option enum refused");
    check(rt_option_release_local(rt_core_nil()) == 0, "nil refused");
    check(rt_option_release_local(rt_value_int(7)) == 0, "tagged int refused");

    /* 2. Raw-f64 Option box is freed; rc-rooted private Some(wide) is refused. */
    double fval = 1.25;
    int64_t fbits = 0;
    memcpy(&fbits, &fval, sizeof(fbits));
    int64_t raw_unrooted = rt_enum_new_raw_f64_option(fbits);
    check(rt_option_release_local(raw_unrooted) == 1, "unrooted raw-f64 option freed");
    check(rt_option_release_local(raw_unrooted) == 0, "raw-f64 double free refused");
    check(rt_core_as_enum(raw_unrooted) == NULL, "freed raw-f64 option unregistered");

    /* Fill the intern table so private Some(wide) boxes below are not interned. */
    for (int i = 0; i < RT_ENUM_INTERN_MAX; i++) {
        rt_enum_new(FILL_OPT_ENUM_ID, 0, rt_value_int(i + 1));
    }
    int64_t rooted_wide = rt_value_int_wide((1LL << 62) + 9);
    int64_t rooted_opt = rt_option_some(rooted_wide);
    check(rt_rc_share(rooted_opt) == 1, "private wide Some can be rc-rooted");
    check(rt_option_release_local(rooted_opt) == 0, "rc-rooted wide Some refused");
    check(rt_core_as_enum(rooted_opt) != NULL && rt_core_as_heap_int(rooted_wide) != NULL,
        "rc-rooted wide Some and payload survive");
    int64_t rc_payload = rt_value_int_wide((1LL << 62) + 19);
    check(rt_rc_share(rc_payload) == 1, "wide payload can be rc-rooted");
    int64_t unrooted_wrapper = rt_option_some(rc_payload);
    check(rt_option_release_local(unrooted_wrapper) == 1, "unrooted wrapper around rc-rooted wide freed");
    check(rt_core_as_enum(unrooted_wrapper) == NULL && rt_core_as_heap_int(rc_payload) != NULL,
        "rc-rooted wide payload survives wrapper release");
    check(rt_rc_release(rc_payload) == 1, "rc-rooted wide payload released by rc");
    check(rt_core_as_heap_int(rc_payload) == NULL, "rc-released wide payload unregistered");

    /* 3. Scope-change creation-token + wide payload reclamation. */
    int64_t outer_wide = rt_value_int_wide((1LL << 62) + 11);
    int64_t outer_opt = rt_option_some(outer_wide);
    int64_t outer_token = rt_object_unscoped(outer_opt);
    check(outer_token == 1, "unscoped wide Some gets token 1");

    check(rt_transient_array_scope_begin() == 1, "scope begins");
    int64_t live_wide = rt_value_u64(99ULL);
    int64_t live_opt = rt_option_some(live_wide);
    int64_t live_token = rt_object_unscoped(live_opt);
    check(live_token < 0, "scoped wide Some gets negative scope-id token");
    check(rt_object_release_ok(live_token) == 1, "live scope token admits release");
    check(rt_option_release_local(live_opt) == 1, "live-scope wide Some freed early");
    check(rt_core_as_enum(live_opt) == NULL && rt_core_as_heap_uint(live_wide) == NULL,
        "live-scope enum and wide payload both unregistered");

    int64_t scoped_wide = rt_value_int_wide((1LL << 62) + 22);
    int64_t scoped_opt = rt_option_some(scoped_wide);
    int64_t retired_token = rt_object_unscoped(scoped_opt);
    check(retired_token == live_token, "second scoped wide Some shares same live scope id");

    check(rt_transient_array_scope_pause() == 1, "scope pauses");
    int64_t paused_wide = rt_value_u64(123ULL);
    int64_t paused_opt = rt_option_some(paused_wide);
    int64_t paused_token = rt_object_unscoped(paused_opt);
    check(paused_token == 1, "paused-born wide Some gets token 1");

    check(rt_transient_array_scope_end() == 1, "scope ends cleanly after early free");
    /* Negative control: retired scope token must be quarantined (0), never UAF. */
    check(rt_object_release_ok(retired_token) == 0, "retired scope token refused");
    check(rt_object_release_ok(0) == 0, "zero token refused");

    /* Outer and paused-born boxes remain live until explicitly released. */
    check(rt_core_as_enum(paused_opt) != NULL && rt_core_as_heap_uint(paused_wide) != NULL,
        "paused-born wide Some survives scope_end");
    check(rt_object_release_ok(paused_token) == 1, "paused-born token stays valid");
    check(rt_option_release_local(paused_opt) == 1, "paused-born wide Some reclaimed");
    check(rt_core_as_enum(paused_opt) == NULL && rt_core_as_heap_uint(paused_wide) == NULL,
        "paused-born enum and wide payload unregistered");

    /* Fill the intern table so unscoped wide boxes in the loop are private. */
    for (int i = 0; i < RT_ENUM_INTERN_MAX; i++) {
        rt_enum_new(FILL_OPT_ENUM_ID, 0, rt_value_int(i + 1));
    }

    check(rt_object_release_ok(outer_token) == 1, "outer token stays valid after inner scope");
    int64_t outer_wide2 = rt_value_int_wide((1LL << 62) + 33);
    int64_t outer_opt2 = rt_option_some(outer_wide2);
    check(rt_option_release_local(outer_opt2) == 1, "unscoped wide Some freed post-intern");
    check(rt_option_release_local(outer_opt2) == 0, "unscoped wide Some double-free refused");
    check(rt_core_as_enum(outer_opt2) == NULL && rt_core_as_heap_int(outer_wide2) == NULL,
        "unscoped enum and wide payload both unregistered");

    /* 4. Repeated wide-payload reset loop keeps registry count bounded. */
    const int64_t before_count = rt_heap_registry_count();
    for (int64_t i = 0; i < 20000; i++) {
        int64_t w = rt_value_int_wide((1LL << 62) + i);
        int64_t o = rt_option_some(w);
        check(rt_option_release_local(o) == 1, "loop wide Some reclaimed");
    }
    const int64_t after_count = rt_heap_registry_count();
    check(after_count == before_count, "wide Option reset loop leaves zero leaked registry entries");

    if (failures > 0) {
        printf("FAIL: %d check(s) failed\n", failures);
        return 1;
    }
    puts("PASS: rt_option_release_local_selfcheck passed");
    return 0;
}
#endif
