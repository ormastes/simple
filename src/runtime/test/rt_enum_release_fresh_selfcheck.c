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
 *   5. non-enum values (tagged int, nil, a raw heap-tagged word) are refused;
 *   6. rt_enum_box_free frees a session-owned paused-born carrier shell;
 *   7. with no session and the scope paused the carrier shell is interned and
 *      rt_enum_box_free refuses it; its FreshTexts list must survive.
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

    /* 7. Refusal case of the module-surface carrier free loop
     *    (module_surface_root_carrier_free_boxes, FreshTexts arm). With no
     *    session live and the scope paused, rt_enum_new interns the shell, so
     *    rt_enum_box_free refuses it (0) and the shell outlives the loop. Its
     *    FreshTexts list must outlive it too: the loop frees the list only
     *    when the shell free returned exactly 1. Runs before the intern table
     *    is filled, while interning still happens. */
    check(rt_transient_array_scope_begin() == 1, "refusal: scope begins");
    check(rt_transient_array_scope_pause() == 1, "refusal: scope pauses");
    SplArray* fresh_list = rt_array_new(2);
    rt_array_push(fresh_list, tagged_int(11));
    rt_array_push(fresh_list, tagged_int(12));
    int64_t fresh_word = (int64_t)(uintptr_t)fresh_list;
    int64_t fresh_shell = rt_enum_new(0, 0, fresh_word);
    check(rt_enum_new(0, 0, fresh_word) == fresh_shell,
        "refusal: a paused-born shell with no session is interned (precondition)");
    int64_t shell_freed = rt_enum_box_free(fresh_shell);
    check(shell_freed == 0, "refusal: the interned shell is refused");
    if (shell_freed == 1) rt_array_free(fresh_list); /* the loop's FreshTexts arm */
    check(rt_core_as_registered_array(fresh_word) != NULL && rt_array_len(fresh_list) == 2,
        "refusal: the list survives its refused shell");
    check(rt_enum_payload(fresh_shell) == fresh_word, "refusal: the refused shell still reads its list");
    /* The order this replaces: list first, then the refused shell free. The
     * shell is left pointing at a freed list; a later list at the recycled
     * address is handed that stale shell by rt_enum_new. */
    SplArray* stale_list = rt_array_new(1);
    rt_array_push(stale_list, tagged_int(21));
    int64_t stale_word = (int64_t)(uintptr_t)stale_list;
    int64_t stale_shell = rt_enum_new(0, 0, stale_word);
    rt_array_free(stale_list);
    check(rt_enum_box_free(stale_shell) == 0, "old order: the shell is refused after its list was freed");
    check(rt_core_as_registered_array(stale_word) == NULL && rt_enum_payload(stale_shell) == stale_word,
        "old order: the refused shell points at a freed list");
    SplArray* reused_list = rt_array_new(1);
    if ((int64_t)(uintptr_t)reused_list == stale_word) {
        check(rt_enum_new(0, 0, stale_word) == stale_shell,
            "old order: a list at the recycled address gets the stale shell back");
    } else {
        puts("NOTE: refusal section: allocator did not recycle the freed list address; stale-shell reuse not exercised");
    }
    rt_array_free(reused_list);
    check(rt_transient_array_scope_end() == 1, "refusal: scope ends");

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

    /* 6. rt_enum_box_free: the caller-owned twin. It frees a box a session
     *    owns (the module-surface promote carriers built while the registry
     *    freeze scope is paused, parse_phase_rss_growth_2026-12-07.md), never
     *    the payload, and still refuses every shared shape above. */
    check(rt_enum_box_free(err9) == 0, "box free: interned box is refused");
    check(rt_enum_payload(err9) == tagged_int(-9), "box free: interned box still reads back");
    check(rt_enum_box_free(none) == 0 && rt_enum_box_free(ok_true) == 0 && rt_enum_box_free(err_zero) == 0,
        "box free: unit singletons are refused");
    check(rt_enum_box_free(tagged_int(42)) == 0 && rt_enum_box_free(rt_core_nil()) == 0 &&
        rt_enum_box_free((int64_t)0x1001) == 0, "box free: non-enum values are refused");
    uint32_t session = rt_session_heap_begin();
    check(session != 0, "box free: session begins");
    check(rt_transient_array_scope_begin() == 1, "box free: scope begins");
    SplArray* first = rt_array_new(2);
    rt_array_push(first, tagged_int(1));
    rt_array_push(first, tagged_int(2));
    SplArray* second = rt_array_new(1);
    rt_array_push(second, tagged_int(3));
    check(rt_transient_array_scope_pause() == 1, "box free: scope pauses");
    check(rt_transient_heap_promote_share_begin() == 1, "box free: share window opens");
    int64_t shell = rt_enum_new(0, 0, (int64_t)(uintptr_t)first);
    check(rt_enum_new(0, 0, (int64_t)(uintptr_t)first) != shell, "box free: paused-born shell is not interned");
    SplArray* carrier = rt_array_new(1);
    rt_array_push(carrier, shell);
    check(rt_transient_heap_promote((int64_t)(uintptr_t)carrier) == 1, "box free: carrier promotes");
    check(rt_enum_box_free(shell) == 1, "box free: session-owned shell is freed after the promote");
    check(rt_enum_box_free(shell) == 0, "box free: double free is refused");
    check(rt_core_as_enum(shell) == NULL, "box free: freed shell is no longer a registered enum");
    rt_array_free(carrier);
    /* Same share window: the next shell may reuse the freed address and must
     * be walked, not skipped as already committed. */
    int64_t shell2 = rt_enum_new(0, 0, (int64_t)(uintptr_t)second);
    SplArray* carrier2 = rt_array_new(1);
    rt_array_push(carrier2, shell2);
    check(rt_transient_heap_promote((int64_t)(uintptr_t)carrier2) == 1, "box free: second carrier promotes");
    check(rt_enum_box_free(shell2) == 1, "box free: second shell is freed");
    rt_array_free(carrier2);
    /* The mechanism being fixed: a shell nobody frees is session-owned and
     * outlives the scope, holding its page until the session ends. */
    int64_t kept = rt_enum_new(0, 0, (int64_t)(uintptr_t)second);
    check(rt_transient_heap_promote_share_end() == 1, "box free: share window closes");
    check(rt_transient_array_scope_end() == 1, "box free: scope ends");
    check(rt_core_as_registered_array((int64_t)(uintptr_t)first) != NULL && rt_array_len(first) == 2,
        "box free: first payload survives the scope");
    check(rt_core_as_registered_array((int64_t)(uintptr_t)second) != NULL && rt_array_len(second) == 1,
        "box free: reused-address payload was walked and survives");
    check(rt_core_as_enum(kept) != NULL, "box free: an unfreed paused-born shell outlives the scope");
    check(rt_session_heap_end(session) == 1, "box free: session ends");
    check(rt_core_as_enum(kept) == NULL, "box free: session end frees the unfreed shell");

    if (failures) {
        printf("rt_enum_release_fresh_selfcheck: %d failure(s)\n", failures);
        return 1;
    }
    puts("rt_enum_release_fresh_selfcheck: PASS");
    return 0;
}
#endif
