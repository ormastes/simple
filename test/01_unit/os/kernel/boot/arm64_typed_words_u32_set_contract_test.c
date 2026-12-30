/* Regression test for arm64_u32_list_write_refuses_negative_index_2026-12-26.
 * Runs the real rt_typed_words_u32_set and rt_typed_words_u32_at of the arm64
 * boot runtime with both array layouts. */
#include <stdio.h>
static int fails;
#define CHECK(c) do { if (!(c)) { fails++; printf("FAIL line %d: %s\n", __LINE__, #c); } } while (0)

int main(void) {
    RuntimeValue a = rt_array_new(4);
    for (int64_t i = 0; i < 4; i++) {
        a = rt_array_push(a, ENCODE_INT(i + 10));
    }
    CHECK(rt_typed_words_u32_at(a, 0) == 10);
    CHECK(rt_typed_words_u32_at(a, -1) == 13);
    CHECK(rt_typed_words_u32_set(a, 0, 100) == 1);
    CHECK(rt_typed_words_u32_at(a, 0) == 100);
    CHECK(rt_typed_words_u32_set(a, -1, 400) == 1);
    CHECK(rt_typed_words_u32_at(a, 3) == 400);
    CHECK(rt_typed_words_u32_at(a, -1) == 400);
    CHECK(rt_typed_words_u32_set(a, -4, 111) == 1);
    CHECK(rt_typed_words_u32_at(a, 0) == 111);
    CHECK(rt_typed_words_u32_set(a, -5, 999) == 0);
    CHECK(rt_typed_words_u32_set(a, 4, 999) == 0);
    CHECK(rt_typed_words_u32_set(a, INT64_MIN, 999) == 0);
    CHECK(rt_typed_words_u32_set(a, INT64_MAX, 999) == 0);
    CHECK(rt_typed_words_u32_at(a, 0) == 111);
    CHECK(rt_typed_words_u32_at(a, 1) == 11);
    CHECK(rt_typed_words_u32_at(a, 2) == 12);
    CHECK(rt_typed_words_u32_at(a, 3) == 400);
    CHECK(rt_typed_words_u32_set(ENCODE_INT(1), -1, 7) == 0);
#ifdef SIMPLEOS_ARM64_HOSTED_ARRAY_ABI
    _Alignas(8) RuntimeArray null_items_arr = { { HEAP_ARRAY, sizeof(RuntimeArray) }, 4, 4, NULL };
    CHECK(rt_typed_words_u32_set(ENCODE_PTR(&null_items_arr), 0, 7) == 0);
    CHECK(rt_typed_words_u32_set(ENCODE_PTR(&null_items_arr), -1, 7) == 0);
#endif
    return fails != 0;
}
