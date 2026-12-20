/* Portable self-check for C runtime transient-scope tracking compaction.
 *
 * Verifies that freeing transient strings/objects inside a transient scope
 * compacts dead entries when the scope tracking buffer hits capacity, so
 * churn does not grow rt_core_transient_heap_scope_object_cap unboundedly,
 * while still keeping live objects intact and reclaiming them at scope end.
 */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../runtime_native.c"

void spl_panic(const char* message) {
    fprintf(stderr, "PANIC: %s\n", message ? message : "");
    fflush(stderr);
    exit(101);
}

static unsigned checks = 0;
#define CHECK(cond) do { ++checks; if (!(cond)) { \
    fprintf(stdout, "FAIL line=%d check=%u (%s)\n", __LINE__, checks, #cond); \
    return 1; \
} } while (0)

static const char* read_cstr(int64_t val) {
    RtCoreString* s = rt_core_as_string(val);
    return s ? s->data : NULL;
}

int main(void) {
    const int64_t baseline_reg = rt_heap_registry_count();

    CHECK(rt_transient_array_scope_begin() == 1);

    /* 1. 20,000 transient string alloc+free churn iterations inside one scope.
     *    Without compaction, tracking buffer doubles to 32768 entries. */
    for (int i = 0; i < 20000; i++) {
        char buf[32];
        int n = snprintf(buf, sizeof(buf), "churn_%d", i);
        CHECK(n > 0 && n < (int)sizeof(buf));
        int64_t s = rt_string_new((const uint8_t*)buf, (uint64_t)n);
        CHECK(s != rt_core_nil());
        RtCoreString* raw = rt_core_as_string(s);
        CHECK(raw != NULL);
        CHECK(rt_string_free(s) == 1);
    }
    CHECK(rt_core_transient_heap_scope_object_cap <= 256);
    CHECK(rt_core_transient_heap_scope_object_len <= 64);

    /* 2. Ping-pong concat + free alongside live sentinels (string, array, float). */
    int64_t sentinel_left = rt_string_new((const uint8_t*)"alpha_", 6);
    int64_t sentinel_right = rt_string_new((const uint8_t*)"omega", 5);
    SplArray* sentinel_arr = rt_array_new(4);
    int64_t sentinel_flt = rt_value_float(3.25);
    CHECK(sentinel_left != rt_core_nil() && sentinel_right != rt_core_nil());
    CHECK(sentinel_arr != NULL);
    CHECK(sentinel_flt != rt_core_nil());
    CHECK(rt_array_push(sentinel_arr, sentinel_left));
    CHECK(rt_array_push(sentinel_arr, sentinel_flt));

    int64_t prev = rt_core_nil();
    for (int i = 0; i < 10000; i++) {
        int64_t cur = rt_string_concat(sentinel_left, sentinel_right);
        CHECK(cur != rt_core_nil());
        if (prev != rt_core_nil()) {
            CHECK(rt_string_free(prev) == 1);
        }
        prev = cur;
    }
    CHECK(rt_core_transient_heap_scope_object_cap <= 256);

    const char* prev_txt = read_cstr(prev);
    const char* left_txt = read_cstr(sentinel_left);
    const char* right_txt = read_cstr(sentinel_right);
    CHECK(prev_txt != NULL && strcmp(prev_txt, "alpha_omega") == 0);
    CHECK(left_txt != NULL && strcmp(left_txt, "alpha_") == 0);
    CHECK(right_txt != NULL && strcmp(right_txt, "omega") == 0);
    CHECK(rt_array_len(sentinel_arr) == 2);
    CHECK(rt_value_as_float(sentinel_flt) == 3.25);

    CHECK(rt_transient_array_scope_end() == 1);
    CHECK(rt_heap_registry_count() == baseline_reg);

    printf("rt_transient_scope_compact_selfcheck: PASS (%u checks, cap=%zu, reg=%lld)\n",
           checks, rt_core_transient_heap_scope_object_cap, (long long)rt_heap_registry_count());
    return 0;
}
