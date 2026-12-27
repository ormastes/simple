/* Self-check for T1-L5:
 *   1. native_declared_list_of_u64_prints_address_2026-12-24 (D3(A): BOXED_U64)
 *   2. native_untyped_param_cast_of_unit_gives_address_2026-12-25 (D2(B): BOXED_UNIT)
 *
 * Compile with:
 *   clang -std=c11 -O2 -Wall -Wextra -D_GNU_SOURCE -DSIMPLE_RUNTIME_MEMORY_OWNER=1 \
 *     -Isrc/runtime -ffunction-sections -fdata-sections \
 *     src/runtime/test/rt_t1_l5_u64_and_boxed_unit_selfcheck.c \
 *     src/runtime/runtime_native.c src/runtime/runtime_any_ops.c \
 *     src/runtime/runtime_memory.c src/runtime/runtime_legacy_core.c \
 *     src/runtime/runtime_memtrack.c src/runtime/runtime_simd_utf8.c \
 *     src/runtime/runtime_db.c -Wl,--gc-sections -lm -lpthread -ldl
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include "runtime.h"
#include "runtime_any_ops.h"

extern int64_t rt_array_index_of(SplArray* array, int64_t value);
extern int64_t rt_array_sorted(int64_t receiver);
extern int64_t spl_erased_key_hash(int64_t key);

#define T1_L5_UNIT_NONSCALAR_BIT (UINT64_C(1) << 62)

static void expect_child_exit1(void (*fn)(void)) {
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        freopen("/dev/null", "w", stderr);
        fn();
        _exit(0);
    }
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 1);
}

static void trap_nonscalar_unit_to_int(void) {
    int64_t uid = (int64_t)(T1_L5_UNIT_NONSCALAR_BIT | (UINT64_C(16) << 48) | 9ULL);
    int64_t wrapped = rt_value_unit(uid, 0x12340);
    (void)rt_any_cast_int_checked(wrapped, 64);
}

static void trap_nonscalar_unit_as_int(void) {
    int64_t uid = (int64_t)(T1_L5_UNIT_NONSCALAR_BIT | (UINT64_C(16) << 48) | 9ULL);
    int64_t wrapped = rt_value_unit(uid, 0x12340);
    (void)rt_value_as_int(wrapped);
}

static void trap_nonscalar_unit_to_float(void) {
    int64_t uid = (int64_t)(T1_L5_UNIT_NONSCALAR_BIT | (UINT64_C(16) << 48) | 9ULL);
    int64_t wrapped = rt_value_unit(uid, 0x12340);
    (void)rt_any_cast_float_checked(wrapped, 64);
}

static void trap_multi_char_text_unit_to_int(void) {
    int64_t s = rt_string_new((const uint8_t*)"ab", 2);
    int64_t wrapped = rt_value_unit((int64_t)((UINT64_C(13) << 48) | 5ULL), s);
    (void)rt_any_cast_int_checked(wrapped, 64);
}

static void trap_registered_array_as_int(void) {
    SplArray* arr = rt_array_new(1);
    int64_t tagged = (int64_t)(((uint64_t)(uintptr_t)arr) | 1ULL);
    (void)rt_value_as_int(tagged);
}

static void trap_registered_enum_as_int(void) {
    int64_t en = rt_enum_new(77, 1, rt_value_int(5));
    (void)rt_value_as_int(en);
}

int main(void) {
    /* --- Part 1: BOXED_U64 (D3(A)) --- */
    uint64_t two63 = UINT64_C(1) << 63;
    uint64_t umax = UINT64_MAX;
    int64_t b_two63 = rt_value_u64((int64_t)two63);
    int64_t b_umax = rt_value_u64((int64_t)umax);
    int64_t b_small_u = rt_value_u64(5);

    /* String rendering never prints negative or <value:0x..>. */
    assert(strcmp(rt_interp_cstr(rt_to_string(b_two63)), "9223372036854775808") == 0);
    assert(strcmp(rt_interp_cstr(rt_to_string(b_umax)), "18446744073709551615") == 0);

    /* rt_tagged_add unsigned arithmetic, wraparound, and float promotion. */
    int64_t sum1 = rt_tagged_add(b_two63, rt_value_int(1));
    assert(rt_value_is_u64(sum1) == 1);
    assert((uint64_t)rt_value_as_u64(sum1) == two63 + 1);
    int64_t sum_wrap = rt_tagged_add(b_umax, rt_value_int(1));
    assert(rt_value_is_u64(sum_wrap) == 1);
    assert((uint64_t)rt_value_as_u64(sum_wrap) == 0);
    int64_t sum_flt = rt_tagged_add(b_two63, rt_value_float(0.5));
    assert(rt_value_is_float(sum_flt) && rt_value_as_float(sum_flt) > 9.0e18);

    /* Equality, contains, index_of, and ordering (rt_native_cmp + rt_any_*). */
    assert(rt_native_eq(b_two63, rt_value_u64((int64_t)two63)) == 1);
    assert(rt_native_eq(b_two63, rt_value_int(INT64_MIN)) == 0);
    assert(rt_native_eq(b_small_u, rt_value_int(5)) == 1);
    assert(rt_native_cmp(b_two63, -1) > 0);
    assert(rt_native_cmp(-1, b_two63) < 0);
    assert(rt_native_cmp(b_two63, rt_value_int(INT64_MIN)) > 0);
    assert(rt_native_cmp(b_two63, b_umax) < 0);

    /* Packed u64 rt_array_concat: packed+packed stays packed, packed+boxed boxes losslessly. */
    SplArray* pu1 = rt_array_new_with_cap_u64(2);
    assert(rt_typed_words_u64_push(pu1, (int64_t)two63));
    SplArray* pu2 = rt_array_new_with_cap_u64(2);
    assert(rt_typed_words_u64_push(pu2, (int64_t)umax));
    SplArray* pu_cat = rt_array_concat(pu1, pu2);
    assert(rt_array_len(pu_cat) == 2);
    assert(strcmp(rt_interp_cstr(rt_to_string((int64_t)(uintptr_t)pu_cat)),
                  "[9223372036854775808, 18446744073709551615]") == 0);

    SplArray* lst = rt_array_new(2);
    assert(rt_array_push(lst, rt_string_new((const uint8_t*)"x", 1)));
    SplArray* mixed_cat = rt_array_concat(pu1, lst);
    assert(rt_array_len(mixed_cat) == 2);
    assert(strcmp(rt_interp_cstr(rt_to_string((int64_t)(uintptr_t)mixed_cat)),
                  "[9223372036854775808, x]") == 0);
    assert(rt_contains((int64_t)(uintptr_t)mixed_cat, b_two63) == 1);
    assert(rt_array_index_of(mixed_cat, b_two63) == 0);

    /* Wide signed i64 [2^60, 2^63-1] vs packed [u64] equality. */
    int64_t wide_pos = INT64_C(1) << 61;
    SplArray* pu_wide = rt_array_new_with_cap_u64(1);
    assert(rt_typed_words_u64_push(pu_wide, wide_pos));
    SplArray* lst_wide = rt_array_new(1);
    assert(rt_array_push(lst_wide, rt_value_int_wide(wide_pos)));
    assert(rt_native_eq((int64_t)(uintptr_t)pu_wide, (int64_t)(uintptr_t)lst_wide) == 1);

    /* Mixed wide i64 + BOXED_U64 sorting via rt_array_sorted. */
    SplArray* unsort = rt_array_new(3);
    assert(rt_array_push(unsort, b_two63));
    assert(rt_array_push(unsort, rt_value_int_wide(-(INT64_C(1) << 61))));
    assert(rt_array_push(unsort, rt_value_int_wide(INT64_C(1) << 61)));
    int64_t sorted_arr = rt_array_sorted((int64_t)(uintptr_t)unsort);
    assert(strcmp(rt_interp_cstr(rt_to_string(sorted_arr)),
                  "[-2305843009213693952, 2305843009213693952, 9223372036854775808]") == 0);

    /* [S9] Fast-path rt_value_u64_compact: TAG_INT immediate for < 2^60, HeapUInt for >= 2^60. */
    int64_t compact_small = rt_value_u64_compact(42);
    assert((compact_small & 7) == 0);
    assert(rt_value_is_u64(compact_small) == 0);
    assert(rt_value_as_u64(compact_small) == 42);
    int64_t compact_big = rt_value_u64_compact((int64_t)two63);
    assert(rt_value_is_u64(compact_big) == 1);
    assert((uint64_t)rt_value_as_u64(compact_big) == two63);

    /* [S10] Unified u64 + negative i64 dynamic arithmetic (never signed fallback!). */
    int64_t sub_neg = rt_any_sub(b_two63, rt_value_int(-1));
    assert((uint64_t)rt_value_as_u64(sub_neg) == two63 + 1);
    int64_t mul_neg = rt_any_mul(rt_value_u64(3), rt_value_int(-1));
    assert((uint64_t)rt_value_as_u64(mul_neg) == UINT64_MAX - 2);
    int64_t div_neg = rt_any_div(b_umax, rt_value_int(-1));
    assert(rt_value_as_u64(div_neg) == 1);
    int64_t mod_neg = rt_any_mod(b_umax, rt_value_int(-2));
    assert(rt_value_as_u64(mod_neg) == 1);

    /* --- Part 2: [S6] RT_VALUE_HEAP_UNIT ("UNT1") & [S8] rt_value_as_int --- */
    int64_t uid_dist = (int64_t)((UINT64_C(4) << 48) | 101ULL);
    int64_t uid_wide = (int64_t)((UINT64_C(4) << 48) | 202ULL);
    int64_t uid_ratio = (int64_t)((UINT64_C(10) << 48) | 303ULL);
    int64_t uid_big = (int64_t)((UINT64_C(8) << 48) | 404ULL);
    int64_t uid_flag = (int64_t)((UINT64_C(11) << 48) | 505ULL);
    int64_t uid_name = (int64_t)((UINT64_C(13) << 48) | 606ULL);

    int64_t dist_5 = rt_value_unit(uid_dist, rt_value_int(5));
    int64_t dist_5_dup = rt_value_unit(uid_dist, rt_value_int(5));
    int64_t wide_5 = rt_value_unit(uid_wide, rt_value_int(5));
    int64_t ratio_2_9 = rt_value_unit(uid_ratio, rt_value_float(2.9));
    int64_t big_u = rt_value_unit(uid_big, b_two63);
    int64_t flag_f = rt_value_unit(uid_flag, rt_value_bool(0));
    int64_t name_a = rt_value_unit(uid_name, rt_string_new((const uint8_t*)"A", 1));
    int64_t name_empty = rt_value_unit(uid_name, rt_string_new((const uint8_t*)"", 0));

    assert(rt_value_is_unit(dist_5) == 1);
    assert(rt_value_is_unit(rt_value_int(5)) == 0);
    assert(rt_unit_type_id(dist_5) == uid_dist);
    assert(rt_unit_inner(dist_5) == rt_value_int(5));

    /* [S8] rt_value_as_int unwraps RtCoreUnit, decodes float/bool, preserves raw odd ints & nil. */
    assert(rt_value_as_int(dist_5) == 5);
    assert(rt_value_as_int(ratio_2_9) == 2);
    assert(rt_value_as_int(flag_f) == 0);
    assert(rt_value_as_int(rt_value_bool(1)) == 1);
    assert(rt_value_as_int(rt_value_bool(0)) == 0);
    assert(rt_value_as_int(rt_value_float(7.9)) == 7);
    assert(rt_value_as_int(4097) == (4097 >> 3));
    assert(rt_value_as_int(rt_value_nil()) == 0);

    assert(rt_any_cast_int_checked(dist_5, 64) == 5);
    assert(rt_any_to_int(dist_5) == 5);
    assert(rt_any_cast_int_checked(ratio_2_9, 64) == 2);
    assert((uint64_t)rt_any_cast_int_checked(big_u, -64) == two63);
    assert(rt_any_cast_int_checked(flag_f, 64) == 0);
    assert(rt_any_cast_int_checked(name_a, 64) == 65);

    assert(rt_value_as_float(rt_any_cast_float_checked(dist_5, 64)) == 5.0);
    assert(rt_value_as_float(rt_any_cast_float_checked(ratio_2_9, 64)) == 2.9);
    assert(rt_value_as_float(rt_any_cast_float_checked(big_u, 64)) == (double)two63);

    assert(rt_value_truthy(dist_5) == 1);
    assert(rt_value_truthy(flag_f) == 0);
    assert(rt_value_truthy(name_a) == 1);
    assert(rt_value_truthy(name_empty) == 0);

    assert(strcmp(rt_interp_cstr(rt_to_string(dist_5)), "5") == 0);
    assert(strcmp(rt_interp_cstr(rt_to_string(big_u)), "9223372036854775808") == 0);

    /* [S6] Decision 48 equality & dict hash: (unit_type_id, inner_tagged_val). */
    assert(rt_native_eq(dist_5, dist_5_dup) == 1);
    assert(rt_native_eq(dist_5, wide_5) == 0);
    assert(rt_native_eq(dist_5, rt_value_int(5)) == 0);
    assert(spl_erased_key_hash(dist_5) == spl_erased_key_hash(dist_5_dup));
    assert(spl_erased_key_hash(dist_5) != spl_erased_key_hash(wide_5));

    int64_t d = rt_dict_new(8);
    rt_dict_set(d, dist_5, rt_value_int(11));
    rt_dict_set(d, wide_5, rt_value_int(22));
    rt_dict_set(d, rt_value_int(5), rt_value_int(33));
    assert(rt_value_as_int(rt_dict_get(d, dist_5_dup)) == 11);
    assert(rt_value_as_int(rt_dict_get(d, wide_5)) == 22);
    assert(rt_value_as_int(rt_dict_get(d, rt_value_int(5))) == 33);

    /* Negative refusals exit cleanly with status 1 instead of leaking addresses. */
    expect_child_exit1(trap_nonscalar_unit_to_int);
    expect_child_exit1(trap_nonscalar_unit_as_int);
    expect_child_exit1(trap_nonscalar_unit_to_float);
    expect_child_exit1(trap_multi_char_text_unit_to_int);
    expect_child_exit1(trap_registered_array_as_int);
    expect_child_exit1(trap_registered_enum_as_int);

    printf("PASS rt_t1_l5_u64_and_boxed_unit_selfcheck\n");
    return 0;
}
