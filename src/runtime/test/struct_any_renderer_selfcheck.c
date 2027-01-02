/* rt_struct_register_any_renderer: lockless write-once render-function table
 * paired with rt_struct_type_table so rt_to_string / rt_value_to_string formats
 * structs/classes that cross into `any` (parameters, global `[any]`, `Dict<K, any>`)
 * as `Name(field: val, ...)` instead of printing raw heap addresses
 * (bug native_record_in_any_parameter_or_global_list_prints_address_2027-01-02).
 */
#include "runtime.h"
#include <stdio.h>
#include <stdint.h>
#include <string.h>

static unsigned checks;
#define CHECK(label, expression) do { \
    ++checks; \
    if (!(expression)) { fprintf(stderr, "FAIL %s check=%u\n", label, checks); return 1; } \
} while (0)

static int text_is(int64_t value, const char* want) {
    int64_t len = rt_string_len(value);
    const char* data = (const char*)rt_string_data(value);
    return data && len == (int64_t)strlen(want) && memcmp(data, want, (size_t)len) == 0;
}

static int64_t render_r(int64_t word, int64_t depth) {
    if (depth >= 8) return rt_string_new((const uint8_t*)"<R>", 3);
    int64_t* fields = (int64_t*)(uintptr_t)word;
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "R(id: %lld, w: %lld)", (long long)fields[0], (long long)fields[1]);
    return rt_string_new((const uint8_t*)buf, n > 0 ? (uint64_t)n : 0);
}

static int64_t render_cycle(int64_t word, int64_t depth) {
    if (depth >= 8) return rt_string_new((const uint8_t*)"<Cycle>", 7);
    int64_t* fields = (int64_t*)(uintptr_t)word;
    int64_t inner = rt_value_to_string(fields[0]);
    int64_t sb = rt_string_builder_new();
    rt_string_builder_push(sb, rt_string_new((const uint8_t*)"Cycle(", 6));
    rt_string_builder_push(sb, inner);
    rt_string_builder_push(sb, rt_string_new((const uint8_t*)")", 1));
    return rt_string_builder_finish(sb);
}

static int64_t render_wrong(int64_t word, int64_t depth) {
    (void)word; (void)depth;
    return rt_string_new((const uint8_t*)"WRONG", 5);
}

static int64_t render_bad_non_text(int64_t word, int64_t depth) {
    (void)word; (void)depth;
    return 0;
}

int main(void) {
    /* 1. Plain rt_alloc_ptrmap struct (not rt_struct_alloc_typed) */
    int64_t* r = (int64_t*)rt_alloc_ptrmap(16, 0);
    r[0] = 1;
    r[1] = 10;
    int64_t r_word = (int64_t)(uintptr_t)r;
    const int64_t tid_r = 0x123456789ABCLL;

    CHECK("unregistered raw ptr is not formatted", !text_is(rt_value_to_string(r_word), "R(id: 1, w: 10)"));

    rt_struct_register_any_renderer(r_word, tid_r, render_r);
    CHECK("any parameter render", text_is(rt_value_to_string(r_word), "R(id: 1, w: 10)"));
    CHECK("rt_to_string direct render", text_is(rt_to_string(r_word), "R(id: 1, w: 10)"));

    /* 2. Write-once: second registration for same tid does not overwrite */
    rt_struct_register_any_renderer(r_word, tid_r, render_wrong);
    CHECK("first registration wins", text_is(rt_value_to_string(r_word), "R(id: 1, w: 10)"));

    /* 3. Inside global/dynamic [any] array */
    SplArray* held = rt_array_new(2);
    rt_array_push(held, r_word);
    CHECK("array of any record", text_is(rt_to_string((int64_t)(uintptr_t)held), "[R(id: 1, w: 10)]"));

    /* 4. Already-typed rt_struct_alloc_typed block preserves its struct metadata */
    const uint64_t typed_flags = 0x910000000000BEEFULL;
    int64_t* r2 = (int64_t*)rt_struct_alloc_typed(16, (int64_t)typed_flags);
    r2[0] = 7;
    r2[1] = 42;
    int64_t r2_word = (int64_t)(uintptr_t)r2;
    rt_struct_register_any_renderer(r2_word, 0xCAFEBABELL, render_r);
    CHECK("typed alloc renders via existing nominal id", text_is(rt_value_to_string(r2_word), "R(id: 7, w: 42)"));
    CHECK("typed alloc keeps struct bytes query", rt_struct_type_id((int64_t)((uintptr_t)r2 | 5u)) == 16);

    /* 5. Integers remain integers (small and large) */
    CHECK("small int", text_is(rt_value_to_string(rt_value_int(42)), "42"));
    CHECK("negative int", text_is(rt_value_to_string(rt_value_int(-9)), "-9"));
    CHECK("large int >= 4096", text_is(rt_value_to_string(rt_value_int(1000000)), "1000000"));

    /* 6. Cyclic any reference terminates cleanly via depth guard */
    int64_t* cyc = (int64_t*)rt_alloc(8);
    cyc[0] = (int64_t)(uintptr_t)cyc;
    rt_struct_register_any_renderer((int64_t)(uintptr_t)cyc, 0x777777LL, render_cycle);
    int64_t cyc_txt = rt_value_to_string((int64_t)(uintptr_t)cyc);
    CHECK("cyclic render terminates as text", rt_string_len(cyc_txt) > 0);
    CHECK("cyclic render caps at depth", strstr((const char*)rt_string_data(cyc_txt), "<record>") != NULL ||
          strstr((const char*)rt_string_data(cyc_txt), "<Cycle>") != NULL);

    /* 7. Non-text renderer result falls back safely */
    int64_t* bad = (int64_t*)rt_alloc(8);
    rt_struct_register_any_renderer((int64_t)(uintptr_t)bad, 0x888888LL, render_bad_non_text);
    CHECK("non-text renderer does not crash", rt_string_len(rt_value_to_string((int64_t)(uintptr_t)bad)) > 0);

    /* 8. One allocation type number, two render ids (G<text> and G<f64>, or two
     * modules with a record of one name): each block keeps its own function. */
    const int64_t shared_flags = (int64_t)0x9100000000000777ULL;
    int64_t* g1 = (int64_t*)rt_struct_alloc_typed(16, shared_flags);
    int64_t* g2 = (int64_t*)rt_struct_alloc_typed(16, shared_flags);
    int64_t* g3 = (int64_t*)rt_struct_alloc_typed(16, shared_flags);
    g1[0] = 3; g1[1] = 4;
    rt_struct_register_any_renderer((int64_t)(uintptr_t)g1, 0xA001, render_r);
    rt_struct_register_any_renderer((int64_t)(uintptr_t)g2, 0xA002, render_wrong);
    CHECK("first instance keeps its function", text_is(rt_value_to_string((int64_t)(uintptr_t)g1), "R(id: 3, w: 4)"));
    CHECK("second instance uses its own function", text_is(rt_value_to_string((int64_t)(uintptr_t)g2), "WRONG"));
    CHECK("a block of a shared type number is never guessed",
          !text_is(rt_value_to_string((int64_t)(uintptr_t)g3), "WRONG") &&
          strncmp((const char*)rt_string_data(rt_value_to_string((int64_t)(uintptr_t)g3)), "R(", 2) != 0);
    CHECK("type number of a typed block stays", rt_struct_type_id((int64_t)((uintptr_t)g2 | 1u)) == 0x777);

    /* 9. Free unregisters pointer */
    rt_free(r);
    CHECK("freed ptr no longer renders as R", !text_is(rt_value_to_string(r_word), "R(id: 1, w: 10)"));

    printf("PASS struct_any_renderer_selfcheck checks=%u\n", checks);
    return 0;
}
