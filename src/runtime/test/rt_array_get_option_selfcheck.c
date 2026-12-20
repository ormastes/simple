/* Selfcheck for core-c-bootstrap array .get(i) / .at(i) / rt_array_at Option contract.
 * Covers [text], [i64] (tagged & u64-packed), [Struct] heap pointers, and tuples.
 * Compile and link against runtime.c, runtime_native.c, runtime_memory.c, runtime_memtrack.c.
 */
#include "runtime.h"
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int64_t rt_array_at(SplArray* a, int64_t idx);
extern int64_t rt_at(int64_t receiver, int64_t index);
extern int64_t rt_get(int64_t collection, int64_t idx);
extern int64_t rt_unwrap_or_self(int64_t value);
extern int64_t rt_unwrap_or_trap(int64_t value);

static unsigned checks = 0;
#define CHECK(x)                                                                 \
    do {                                                                         \
        ++checks;                                                                \
        if (!(x)) {                                                              \
            fprintf(stderr, "FAIL line=%d check=%u\n", __LINE__, checks);        \
            return 1;                                                            \
        }                                                                        \
    } while (0)

static int check_text_equals(int64_t rv, const char* expected) {
    size_t len = strlen(expected);
    return rt_string_len(rv) == (int64_t)len &&
           memcmp(rt_string_data(rv), expected, len) == 0;
}

int main(void) {
    /* 1. [text] via rt_get (tagged index) and rt_at (raw index) */
    SplArray* texts = rt_array_new(4);
    CHECK(texts != NULL);
    int64_t sx = rt_string_new((const uint8_t*)"x", 1);
    int64_t sy = rt_string_new((const uint8_t*)"y", 1);
    int64_t sz = rt_string_new((const uint8_t*)"z", 1);
    CHECK(rt_array_push(texts, sx));
    CHECK(rt_array_push(texts, sy));
    CHECK(rt_array_push(texts, sz));

    int64_t texts_rv = (int64_t)(uintptr_t)texts;
    int64_t opt0 = rt_get(texts_rv, rt_value_int(0));
    int64_t opt1 = rt_get(texts_rv, rt_value_int(1));
    int64_t opt2 = rt_get(texts_rv, rt_value_int(2));
    CHECK(rt_is_some(opt0) && !rt_is_none(opt0));
    CHECK(rt_is_some(opt1) && !rt_is_none(opt1));
    CHECK(rt_is_some(opt2) && !rt_is_none(opt2));
    CHECK(check_text_equals(rt_unwrap_or_self(opt0), "x"));
    CHECK(check_text_equals(rt_unwrap_or_self(opt1), "y"));
    CHECK(check_text_equals(rt_unwrap_or_self(opt2), "z"));
    CHECK(check_text_equals(rt_unwrap_or_trap(rt_at(texts_rv, 1)), "y"));
    CHECK(rt_is_none(rt_get(texts_rv, rt_value_int(3))));
    CHECK(rt_is_none(rt_get(texts_rv, rt_value_int(-1))));
    CHECK(rt_is_none(rt_get(texts_rv, rt_value_nil())));
    /* Raw untagged 1 must fail the tag check in rt_get (not silently index 0). */
    CHECK(rt_is_none(rt_get(texts_rv, 1)));

    /* 2. [i64] tagged slots (including sentinel 3 collision and index >= 8) */
    SplArray* ints = rt_array_new(10);
    CHECK(ints != NULL);
    for (int64_t i = 0; i < 10; i++) {
        int64_t elem = (i == 1) ? 3 : (100 + i);
        CHECK(rt_array_push(ints, rt_value_int(elem)));
    }
    int64_t ints_rv = (int64_t)(uintptr_t)ints;
    int64_t iopt0 = rt_get(ints_rv, rt_value_int(0));
    int64_t iopt1 = rt_get(ints_rv, rt_value_int(1));
    int64_t iopt8 = rt_get(ints_rv, rt_value_int(8));
    CHECK(rt_is_some(iopt0) && rt_value_unbox_int(rt_enum_payload(iopt0)) == 100);
    CHECK(rt_is_some(iopt1) && rt_value_unbox_int(rt_enum_payload(iopt1)) == 3);
    CHECK(rt_is_some(iopt8) && rt_value_unbox_int(rt_enum_payload(iopt8)) == 108);
    CHECK(rt_is_some(rt_at(ints_rv, 8)) && rt_value_unbox_int(rt_unwrap_or_trap(rt_at(ints_rv, 8))) == 108);
    CHECK(rt_is_none(rt_get(ints_rv, rt_value_int(10))));
    CHECK(rt_is_none(rt_get(ints_rv, rt_value_int(-1))));

    /* 3. [u64] packed array */
    SplArray* packed = rt_array_new_with_cap_u64(4);
    CHECK(packed != NULL);
    const int64_t big = (int64_t)((1ULL << 60) + 7);
    CHECK(rt_typed_words_u64_push(packed, 10));
    CHECK(rt_typed_words_u64_push(packed, big));
    int64_t packed_rv = (int64_t)(uintptr_t)packed;
    int64_t popt1 = rt_get(packed_rv, rt_value_int(1));
    CHECK(rt_is_some(popt1) && rt_value_as_u64(rt_enum_payload(popt1)) == big);
    CHECK(rt_is_none(rt_get(packed_rv, rt_value_int(2))));

    /* 4. [Struct] heap pointers */
    SplArray* structs = rt_array_new(3);
    CHECK(structs != NULL);
    int64_t s0 = (int64_t)(uintptr_t)rt_struct_alloc(16);
    int64_t s1 = (int64_t)(uintptr_t)rt_struct_alloc(16);
    CHECK(s0 != 0 && s1 != 0);
    CHECK(rt_array_push(structs, s0));
    CHECK(rt_array_push(structs, s1));
    int64_t structs_rv = (int64_t)(uintptr_t)structs;
    int64_t sopt0 = rt_get(structs_rv, rt_value_int(0));
    int64_t sopt1 = rt_get(structs_rv, rt_value_int(1));
    CHECK(rt_is_some(sopt0) && rt_unwrap_or_self(sopt0) == s0);
    CHECK(rt_is_some(sopt1) && rt_unwrap_or_self(sopt1) == s1);
    CHECK(rt_is_some(rt_at(structs_rv, 1)) && rt_unwrap_or_trap(rt_at(structs_rv, 1)) == s1);
    CHECK(rt_is_none(rt_get(structs_rv, rt_value_int(2))));
    CHECK(rt_is_none(rt_get(structs_rv, rt_value_int(-1))));

    /* 5. Tuple via rt_get matches Rust runtime: raw element for valid >= 0, nil otherwise */
    int64_t tup = rt_tuple_new(2);
    CHECK(tup != rt_value_nil());
    CHECK(rt_tuple_set(tup, 0, sx));
    CHECK(rt_tuple_set(tup, 1, sy));
    CHECK(check_text_equals(rt_get(tup, rt_value_int(1)), "y"));
    CHECK(rt_get(tup, rt_value_int(2)) == rt_value_nil());
    CHECK(rt_get(tup, rt_value_int(-1)) == rt_value_nil());

    printf("PASS rt_array_get_option_selfcheck checks=%u\n", checks);
    return 0;
}
