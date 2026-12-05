/* Exercise the native literal-intern owner through multiple table growths. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

extern int64_t rt_string_new_literal(const uint8_t*, uint64_t);
extern int64_t rt_string_len(int64_t);
extern const uint8_t* rt_string_data(int64_t);
extern int64_t rt_string_free(int64_t);
extern int64_t rt_heap_registry_count(void);

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "FAIL line %d\n", __LINE__); return 1; } } while (0)

static const uint8_t literal[] = "literal\0tail";
static const uint8_t sites[4096][8] = {{1}};
static int64_t values[4096];

#ifdef SIMPLE_TEST_LITERAL_INTERN_ALLOC_FAILURE
/* Link this test with --wrap=calloc (disabled allocation observer).
 * Only the first literal-table growth allocation has this shape. */
extern void* __real_calloc(size_t, size_t);
static int refuse_growth;
static int refused;
void* __wrap_calloc(size_t count, size_t size) {
    if (refuse_growth && count == 512 && size == sizeof(void*)) {
        ++refused;
        return NULL;
    }
    return __real_calloc(count, size);
}

#endif

int main(int argc, char** argv) {
    (void)argv;
#ifdef SIMPLE_TEST_LITERAL_INTERN_ALLOC_FAILURE
    /* Keep the original table usable across failed first growth attempts.
     * Later successful growth must preserve every prior literal object. */
    refuse_growth = 1;
    for (int i = 0; i < 256; ++i) values[i] = rt_string_new_literal(sites[i], 8);
    CHECK(refused > 0);
    for (int i = 0; i < 256; ++i) {
        CHECK(rt_string_len(values[i]) == 8);
        CHECK(rt_string_new_literal(sites[i], 8) == values[i]);
        CHECK(!rt_string_free(values[i]));
    }
    refuse_growth = 0;
    CHECK(rt_string_len(rt_string_new_literal(sites[256], 8)) == 8);
    for (int i = 0; i < 256; ++i) {
        CHECK(rt_string_new_literal(sites[i], 8) == values[i]);
        CHECK(!rt_string_free(values[i]));
    }
#endif
    int64_t v = rt_string_new_literal(literal, sizeof(literal) - 1);
    CHECK(rt_string_len(v) == sizeof(literal) - 1);
    CHECK(memcmp(rt_string_data(v), literal, sizeof(literal) - 1) == 0);
    CHECK(rt_string_new_literal(literal, sizeof(literal) - 1) == v);
    CHECK(!rt_string_free(v));
    if (argc > 1) {
        puts("PASS single literal");
        return 0;
    }
    int64_t prefix = rt_string_new_literal(literal, 4);
    CHECK(prefix != v && rt_string_len(prefix) == 4);
    CHECK(rt_string_new_literal(literal, 4) == prefix);
    for (int i = 0; i < 4096; ++i) {
        values[i] = rt_string_new_literal(sites[i], 8);
        CHECK(rt_string_len(values[i]) == 8);
        CHECK(!memcmp(rt_string_data(values[i]), sites[i], 8));
        if (i) CHECK(values[i] != values[i - 1]);
    }
    int64_t before = rt_heap_registry_count();
    for (int pass = 0; pass < 3; ++pass) {
        for (int i = 4095; i >= 0; --i) {
            CHECK(rt_string_new_literal(sites[i], 8) == values[i]);
            CHECK(rt_string_free(values[i]) == 0);
        }
    }
    CHECK(rt_heap_registry_count() == before);
    CHECK(rt_string_new_literal(literal, sizeof(literal) - 1) == v);
    puts("PASS native literal intern identity, lengths and shared ownership");
    return 0;
}
