/* Self-check for rt_free / rt_realloc on registered enum singletons, interned
 * enums, and pinned closures (bug rt_free_ignores_second_holder_enum_closure_c_2026-12-24).
 *
 * Verifies that spl_object_entry_forget_v1 refuses (returns 0) when a
 * registered RT_VALUE_HEAP_ENUM belongs to rt_enum_unit_singletons or
 * rt_enum_intern_table, or when a registered RT_VALUE_HEAP_CLOSURE is pinned
 * in rt_core_closure_pins, while continuing to admit private scope-born enums
 * and unpinned closures.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../runtime.h"

extern void spl_closure_pin_stats(int64_t* retains, int64_t* releases, int64_t* live);

#define TAGGED_NIL  0x3LL
#define TAGGED_TRUE 0xBLL

static int failures = 0;

static void check(int condition, const char* message) {
    if (condition) {
        printf("  ok   %s\n", message);
    } else {
        printf("  FAIL %s\n", message);
        failures++;
    }
}

static void* obj_header(int64_t tagged) {
    return (void*)((uintptr_t)(uint64_t)tagged & ~(uintptr_t)7u);
}

static void check_shared_enums_refused(void) {
    int64_t opt_none = rt_option_none();
    int64_t unit_zero = rt_enum_new(7101, 0, 0);
    int64_t unit_nil = rt_enum_new(7101, 1, TAGGED_NIL);
    int64_t unit_bool = rt_enum_new(7101, 2, TAGGED_TRUE);

    check(rt_transient_array_scope_begin() == 1, "scope begins for unit singleton");
    int64_t unit_scoped = rt_enum_new(7101, 3, 0);
    check(rt_transient_array_scope_end() == 1, "scope ends for unit singleton");

    int64_t interned = rt_enum_new(7102, 1, (42LL << 3));
    check(rt_enum_new(7102, 1, (42LL << 3)) == interned, "non-unit enum outside scope is interned");

    const int64_t shared_vals[6] = {
        opt_none, unit_zero, unit_nil, unit_bool, unit_scoped, interned
    };
    const int64_t with_shared = rt_heap_registry_count();

    for (int i = 0; i < 6; i++) {
        check(rt_realloc(obj_header(shared_vals[i]), 128) == NULL,
              "rt_realloc refuses shared enum holder");
        rt_free(obj_header(shared_vals[i]));
        check(rt_heap_ref_registered_c(shared_vals[i]) == 1,
              "rt_free keeps shared enum registered");
    }
    check(rt_heap_registry_count() == with_shared,
          "rt_free and rt_realloc keep registry count of shared enums");

    check(rt_option_none() == opt_none && rt_enum_discriminant(opt_none) >= 0,
          "rt_option_none singleton remains intact after refused rt_free");
    check(rt_enum_new(7101, 0, 0) == unit_zero && rt_enum_discriminant(unit_zero) == 0,
          "unit singleton (payload 0) remains intact after refused rt_free");
    check(rt_enum_new(7101, 1, TAGGED_NIL) == unit_nil && rt_enum_discriminant(unit_nil) == 1,
          "unit singleton (payload nil) remains intact after refused rt_free");
    check(rt_enum_new(7101, 2, TAGGED_TRUE) == unit_bool && rt_enum_discriminant(unit_bool) == 2,
          "unit singleton (payload true) remains intact after refused rt_free");
    check(rt_enum_new(7101, 3, 0) == unit_scoped && rt_enum_discriminant(unit_scoped) == 3,
          "scope-created unit singleton remains intact after refused rt_free");
    check(rt_enum_new(7102, 1, (42LL << 3)) == interned &&
              rt_enum_discriminant(interned) == 1 &&
              rt_enum_payload(interned) == (42LL << 3),
          "interned non-unit enum remains intact after refused rt_free");
}

static void check_private_scoped_enums_admitted(void) {
    const int64_t base = rt_heap_registry_count();
    check(rt_transient_array_scope_begin() == 1, "private enum scope begins");
    int64_t priv_free = rt_enum_new(7103, 1, (99LL << 3));
    check(rt_heap_registry_count() == base + 1, "private scope-born enum registers");
    rt_free(obj_header(priv_free));
    check(rt_heap_ref_registered_c(priv_free) == 0 && rt_heap_registry_count() == base,
          "rt_free unregisters and frees private scope-born enum");

    int64_t priv_move = rt_enum_new(7103, 2, (100LL << 3));
    uint8_t* moved = (uint8_t*)rt_realloc(obj_header(priv_move), 128);
    check(moved != NULL && rt_heap_registry_count() == base,
          "rt_realloc unregisters and moves private scope-born enum");
    if (moved) moved[64] = 0x5Au;
    check(rt_transient_array_scope_end() == 1, "private enum scope ends without double free");
    check(moved != NULL && moved[64] == 0x5Au, "moved block survives scope end");
    rt_free(moved);
}

static void check_pinned_closures_refused(void) {
    int64_t r0 = 0, rel0 = 0, live0 = 0;
    spl_closure_pin_stats(&r0, &rel0, &live0);
    const int64_t base = rt_heap_registry_count();

    /* 1. Unscoped closure: refused while pinned, admitted once unpinned. */
    int64_t cl = rt_closure_new(1, 1);
    rt_closure_set_capture(cl, 0, (77LL << 3));
    check(rt_heap_registry_count() == base + 1, "unscoped closure registers");
    check(rt_closure_retain(cl) == 1, "unscoped closure retains pin");

    check(rt_realloc(obj_header(cl), 128) == NULL, "rt_realloc refuses pinned unscoped closure");
    rt_free(obj_header(cl));
    check(rt_heap_ref_registered_c(cl) == 1 && rt_heap_registry_count() == base + 1,
          "rt_free refuses pinned unscoped closure");
    check(rt_closure_get_capture(cl, 0) == (77LL << 3),
          "pinned unscoped closure capture stays readable after refused rt_free");

    check(rt_closure_release(cl) == 1, "unscoped closure releases pin");
    rt_free(obj_header(cl));
    check(rt_heap_ref_registered_c(cl) == 0 && rt_heap_registry_count() == base,
          "rt_free frees unscoped closure once last pin is released");

    /* 2. Transient-scoped closure: refused while pinned before and after scope end;
     *    freed cleanly by the last rt_closure_release. */
    check(rt_transient_array_scope_begin() == 1, "pinned closure scope begins");
    int64_t scl = rt_closure_new(2, 1);
    rt_closure_set_capture(scl, 0, (88LL << 3));
    check(rt_heap_registry_count() == base + 1, "scoped closure registers");
    check(rt_closure_retain(scl) == 1, "scoped closure retains pin");

    check(rt_realloc(obj_header(scl), 128) == NULL, "rt_realloc refuses pinned scoped closure");
    rt_free(obj_header(scl));
    check(rt_heap_ref_registered_c(scl) == 1 && rt_heap_registry_count() == base + 1,
          "rt_free refuses pinned scoped closure before scope end");

    check(rt_transient_array_scope_end() == 1, "pinned closure scope ends");
    check(rt_heap_ref_registered_c(scl) == 1 && rt_closure_get_capture(scl, 0) == (88LL << 3),
          "orphaned pinned closure survives scope end");

    check(rt_realloc(obj_header(scl), 128) == NULL, "rt_realloc refuses orphaned pinned closure");
    rt_free(obj_header(scl));
    check(rt_heap_ref_registered_c(scl) == 1 && rt_heap_registry_count() == base + 1,
          "rt_free refuses orphaned pinned closure after scope end");

    check(rt_closure_release(scl) == 1, "orphaned pinned closure releases last pin");
    check(rt_heap_ref_registered_c(scl) == 0 && rt_heap_registry_count() == base,
          "last rt_closure_release frees orphaned closure");

    int64_t r1 = 0, rel1 = 0, live1 = 0;
    spl_closure_pin_stats(&r1, &rel1, &live1);
    check(live1 == live0 && (r1 - r0) == 2 && (rel1 - rel0) == 2,
          "closure pin table live count returns to baseline");
}

int main(void) {
    check_shared_enums_refused();
    check_private_scoped_enums_admitted();
    check_pinned_closures_refused();
    printf("SELFCHECK %s (%d failures)\n", failures ? "FAILED" : "PASSED", failures);
    return failures ? 1 : 0;
}
