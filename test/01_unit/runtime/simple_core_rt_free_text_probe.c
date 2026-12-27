/* Probe for rt_free_keeps_registry_entry_of_text_simple_core_2026-12-24:
 * Links directly against simple_core's core_memory + core_string object files
 * and verifies that rt_free and rt_realloc on a registered text header remove
 * its string_registry entry so scope-end reclamation never reads/frees it a
 * second time and address reuse never inherits the stale string entry. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int64_t rt_string_new(const uint8_t* ptr, int64_t len);
extern int64_t rt_string_len(int64_t value);
extern int64_t rt_string_data(int64_t value);
extern int64_t rt_string_free(int64_t value);
extern int64_t string_claimed_entry_v1(int64_t ptr, int64_t claim, bool remove);
extern int64_t rt_alloc(int64_t size);
extern int64_t rt_realloc(int64_t ptr, int64_t size);
extern void rt_free(int64_t ptr);
extern int8_t rt_transient_array_scope_begin(void);
extern int8_t rt_transient_array_scope_end(void);

/* Minimal stubs for sibling simple_core modules not exercised by this probe. */
int64_t array_is_valid(int64_t a) { (void)a; return 0; }
int8_t array_object_release_candidate_v1(int64_t a) { (void)a; return 0; }
int64_t array_items(int64_t a) { (void)a; return 0; }
int64_t array_len_value(int64_t a) { (void)a; return 0; }
int64_t array_cap(int64_t a) { (void)a; return 0; }
int64_t array_flags(int64_t a) { (void)a; return 0; }
void rt_array_free(int64_t a) { (void)a; }
int64_t rt_array_get(int64_t a, int64_t i) { (void)a; (void)i; return 3; }
int64_t rt_array_index_of(int64_t a, int64_t v) { (void)a; (void)v; return -1; }
int64_t rt_array_len(int64_t a) { (void)a; return 0; }
int64_t rt_array_len_safe(int64_t a) { (void)a; return 0; }
int64_t rt_array_new(int64_t cap) { (void)cap; return 3; }
int64_t rt_array_new_with_cap_f64(int64_t cap) { (void)cap; return 3; }
int64_t rt_array_new_with_cap_u64(int64_t cap) { (void)cap; return 3; }
int8_t rt_array_push(int64_t a, int64_t v) { (void)a; (void)v; return 0; }
int64_t rt_byte_array_new(int64_t cap) { (void)cap; return 3; }
int64_t dict_header_bytes_v1(void) { return 0; }
int64_t dict_is_valid(int64_t d) { (void)d; return 0; }
void dict_reclaim_transient(int64_t p) { (void)p; }
int64_t rt_dict_contains(int64_t d, int64_t k) { (void)d; (void)k; return 0; }
int64_t rt_dict_len(int64_t d) { (void)d; return 0; }
int64_t enum_is_valid(int64_t e) { (void)e; return 0; }
void enum_reclaim_transient(int64_t p) { (void)p; }
int64_t rt_enum_discriminant(int64_t e) { (void)e; return 0; }
int64_t rt_enum_id(int64_t e) { (void)e; return 0; }
int64_t rt_enum_new(int64_t id, int64_t d, int64_t p) { (void)id; (void)d; (void)p; return 3; }
int64_t rt_enum_payload(int64_t e) { (void)e; return 3; }
int64_t closure_promotion_kind(int64_t c) { (void)c; return 0; }
void closure_reclaim_transient(int64_t p) { (void)p; }
int64_t float_is_valid(int64_t f) { (void)f; return 0; }
void float_reclaim_transient(int64_t p) { (void)p; }
int64_t numeric_box_kind(int64_t v) { (void)v; return 0; }
int64_t signed_integer_is_valid(int64_t v) { (void)v; return 0; }
int64_t snapshot_array_owner_checked(int64_t p) { (void)p; return 0; }
int64_t snapshot_box_owner(int64_t v) { (void)v; return 0; }
int64_t snapshot_integer_box_is_valid(int64_t v) { (void)v; return 0; }
void snapshot_integer_box_reclaim(int64_t p) { (void)p; }
void snapshot_owner_dispose_context_v1(int64_t s) { (void)s; }
void rt_panic(int64_t m) { (void)m; abort(); }
void rt_stdout_flush(void) { fflush(stdout); }
int64_t rt_trap_div_zero(void) { abort(); }
double rt_value_as_float(int64_t v) { (void)v; return 0.0; }
int64_t rt_value_as_int(int64_t v) { (void)v; return 0; }
uint64_t rt_value_as_u64(int64_t v) { (void)v; return 0; }
int64_t rt_value_float(double v) { (void)v; return 3; }
int64_t rt_value_int(int64_t v) { (void)v; return 3; }
int64_t rt_value_u64(uint64_t v) { (void)v; return 3; }

static int failures = 0;
static int checks = 0;

static void check(int cond, const char* msg) {
    checks++;
    if (!cond) {
        fprintf(stderr, "FAIL: %s\n", msg);
        failures++;
    } else {
        printf("  ok %s\n", msg);
    }
}

int main(void) {
    enum { SIZE = 2048 };
    uint8_t letters[SIZE];
    memset(letters, 'x', sizeof(letters));
    const int64_t length = SIZE - 17;

    /* 1. rt_free on a scope-born text must remove its string_registry entry
     *    before scope-end reclamation runs. */
    check(rt_transient_array_scope_begin() == 1, "scope1 begins");
    int64_t s1 = rt_string_new(letters, length);
    int64_t h1 = s1 & ~((int64_t)7);
    check(h1 > 0, "scope1 string allocated");
    rt_free(h1);
    check(rt_string_free(s1) == 0, "rt_string_free after rt_free is no-op");
    check(rt_transient_array_scope_end() == 1, "scope1 ends without double-free");

    /* 2. rt_realloc(hdr, 4*SIZE) on a scope-born text must remove its entry
     *    and preserve moved bytes past scope end. */
    check(rt_transient_array_scope_begin() == 1, "scope2 begins");
    int64_t s2 = rt_string_new(letters, length);
    int64_t h2 = s2 & ~((int64_t)7);
    int64_t moved = rt_realloc(h2, 4 * SIZE);
    check(moved != 0, "rt_realloc on text succeeds");
    check(rt_string_free(s2) == 0, "rt_string_free after rt_realloc is no-op");
    check(rt_transient_array_scope_end() == 1, "scope2 ends without freeing old or moved text");
    check(moved != 0 && ((const char*)(uintptr_t)moved)[16] == 'x', "moved bytes intact after scope end");
    rt_free(moved);

    /* 3. rt_realloc(hdr, 0) on a scope-born text frees once and removes entry. */
    check(rt_transient_array_scope_begin() == 1, "scope3 begins");
    int64_t s3 = rt_string_new(letters, length);
    int64_t h3 = s3 & ~((int64_t)7);
    check(rt_realloc(h3, 0) == 0, "rt_realloc(text, 0) returns 0");
    check(rt_string_free(s3) == 0, "rt_string_free after rt_realloc(0) is no-op");
    check(rt_transient_array_scope_end() == 1, "scope3 ends without double-free");

    /* 4. Address reuse: a raw block allocated at the address of an rt_free'd
     *    text must not inherit the stale string_registry entry. Warm up
     *    rt_alloc first so persistent_raw metadata tables do not perturb reuse. */
    int64_t warm = rt_alloc(SIZE);
    rt_free(warm);
    int64_t s4 = rt_string_new(letters, length);
    int64_t* h4 = (int64_t*)(uintptr_t)(s4 & ~((int64_t)7));
    int64_t saved_header = h4[0];
    rt_free((int64_t)(uintptr_t)h4);
    int64_t* blocks[512];
    int count = 0;
    do {
        blocks[count] = (int64_t*)(uintptr_t)rt_alloc(SIZE);
    } while (blocks[count++] != h4 && count < 512);
    int64_t* raw = blocks[count - 1];
    check(raw == h4, "freed text address reused by raw allocation");
    if (raw == h4) {
        memset(raw, 0, SIZE);
        raw[0] = saved_header;
        raw[1] = (int64_t)1 << 40;
        int64_t tagged = (int64_t)((uintptr_t)raw | 1);
        check(rt_string_len(tagged) < SIZE, "raw block at reused address is not read as terabyte text");
        check(rt_string_free(tagged) == 0, "raw block at reused address is not freed as text");
        check(rt_string_data(tagged) != (int64_t)((uintptr_t)raw + 16), "raw block at reused address is not decoded as heap string");
    }
    while (count > 0) {
        rt_free((int64_t)(uintptr_t)blocks[--count]);
    }

    /* 5. Generation-mismatch guard + C-string literal fallback + normal raw free. */
    int64_t s5 = rt_string_new(letters, length);
    int64_t h5 = s5 & ~((int64_t)7);
    check(string_claimed_entry_v1(h5, 999, true) == -1, "generation mismatch refuses removal");
    check(rt_string_len(s5) == length, "string stays live after refused mismatch");
    check(rt_string_free(s5) == 1, "string cleanly freed after mismatch check");
    static const char lit[] = "hello-literal";
    int64_t lit_addr = (int64_t)(uintptr_t)lit;
    check(rt_string_len(lit_addr) == 13, "C string literal length preserved");
    check(rt_string_data(lit_addr) == lit_addr, "C string literal data preserved");
    int64_t raw_small = rt_alloc(128);
    check(raw_small > 0, "normal raw alloc succeeds");
    rt_free(raw_small);

    printf("SIMPLE_CORE_RT_FREE_TEXT_PROBE %s (checks=%d failures=%d)\n",
           failures == 0 ? "PASSED" : "FAILED", checks, failures);
    return failures == 0 ? 0 : 1;
}
