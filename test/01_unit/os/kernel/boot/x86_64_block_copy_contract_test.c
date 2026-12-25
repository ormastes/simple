/* Targeted contract test for simpleos_array_append_block, rt_array_slice,
 * rt_slice (stride == 1), and rt_array_concat on x86_64 baremetal runtime.
 * Built by x86_64_block_copy_contract_test.shs with the real function bodies. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

typedef int64_t V;
#define INT(v) ((V)((uint64_t)(int64_t)(v) << 3))
#define NIL ((V)3)

void *rt_object_alloc(size_t n) { return calloc(1, n); }
void serial_putchar(char c) { (void)c; }
void serial_puts(const char *s) { (void)s; }
void serial_put_hex(uint64_t v) { (void)v; }
__attribute__((noreturn)) void rt_array_range_fail(void) { abort(); }

V rt_array_new(V cap);
V rt_array_new_with_cap_u64(int64_t cap);
V rt_bytes_alloc_packed_cap(V cap);
int8_t rt_array_push(V arr, V val);
int8_t rt_array_set(V arr, V idx, V val);
V rt_array_get(V arr, V idx);
V rt_index_get(V arr, V idx);
V rt_array_slice(V arr, int64_t start, int64_t end);
V rt_slice(V collection, V start, V end, V step);
V rt_array_concat(V a, V b);
V rt_native_eq(V a, V b);
V rt_string_from_cstr(const char *s);
V rt_value_int(V i);
V rt_value_u64(V bits);
V rt_value_as_int(V v);
int simpleos_array_append_block(V dst, V src, uint64_t start, uint64_t count);

int pushes;

static int checks, fails;
#define CHECK(c) do { checks++; if (!(c)) { fails++; printf("FAIL line %d: %s\n", __LINE__, #c); } } while (0)

enum { BYTES, WORDS, SLOTS, STORAGES, LONG = 70 };

static V element(int storage, int i)
{
    if (storage == BYTES) return INT((i * 37 + 1) & 0xFF);
    if (storage == WORDS) return rt_value_u64((uint64_t)(i + 1) * 0x9E3779B97F4A7C15ULL);
    return i % 3 == 0 ? INT(-i) : i % 3 == 1 ? rt_value_int((1LL << 62) + i) : rt_string_from_cstr("abc");
}

static V filled(int storage, int count)
{
    V a = storage == BYTES ? rt_bytes_alloc_packed_cap(INT(count))
        : storage == WORDS ? rt_array_new_with_cap_u64(count)
                           : rt_array_new(INT(count));
    for (int i = 0; i < count; i++) rt_array_push(a, element(storage, i));
    return a;
}

static uint64_t length(V a) { return ((uint64_t *)(uintptr_t)(a & ~7LL))[1]; }
static uint64_t capacity(V a) { return ((uint64_t *)(uintptr_t)(a & ~7LL))[2]; }
static void *storage_of(V a) { return ((void **)(uintptr_t)(a & ~7LL))[3]; }
static int kind_of(V a) { int flags = ((uint8_t *)(uintptr_t)(a & ~7LL))[1]; return flags & 8 ? BYTES : flags & 16 ? WORDS : SLOTS; }

static int same(V got, int at, int storage, int from, int count)
{
    for (int i = 0; i < count; i++) {
        V want = element(storage, from + i);
        V have = rt_index_get(got, INT(at + i));
        if (!rt_native_eq(have, want)) return 0;
    }
    return 1;
}

static int stops(V a, V b)
{
    fflush(stdout);
    pid_t child = fork();
    if (!child) { close(2); rt_array_concat(a, b); _exit(0); }
    int status = 0;
    waitpid(child, &status, 0);
    return WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT;
}

static void test_append_block_direct(void)
{
    V b1 = filled(BYTES, 10), b2 = rt_bytes_alloc_packed_cap(INT(10));
    V w1 = filled(WORDS, 10), w2 = rt_array_new_with_cap_u64(10);
    V s1 = filled(SLOTS, 10), s2 = rt_array_new(INT(10));

    /* Refused cases return 0 without mutating dst. */
    CHECK(simpleos_array_append_block(NIL, b1, 0, 1) == 0);
    CHECK(simpleos_array_append_block(b2, NIL, 0, 1) == 0);
    CHECK(simpleos_array_append_block(b1, b1, 0, 1) == 0);
    CHECK(simpleos_array_append_block(w1, w1, 0, 1) == 0);
    CHECK(simpleos_array_append_block(s2, s1, 0, 1) == 0);
    CHECK(simpleos_array_append_block(b2, w1, 0, 1) == 0);
    CHECK(simpleos_array_append_block(w2, b1, 0, 1) == 0);
    CHECK(simpleos_array_append_block(b2, s1, 0, 1) == 0);
    CHECK(simpleos_array_append_block(b2, b1, 11, 0) == 0);
    CHECK(simpleos_array_append_block(b2, b1, 8, 3) == 0);
    CHECK(simpleos_array_append_block(b2, b1, UINT64_MAX, 1) == 0);
    CHECK(simpleos_array_append_block(b2, b1, 1, UINT64_MAX) == 0);
    CHECK(length(b2) == 0 && length(w2) == 0 && length(s2) == 0);

    /* Valid block append for bytes and words, including exact-capacity fill. */
    CHECK(simpleos_array_append_block(b2, b1, 2, 5) == 1 && length(b2) == 5);
    CHECK(same(b2, 0, BYTES, 2, 5));
    CHECK(simpleos_array_append_block(b2, b1, 0, 5) == 1 && length(b2) == 10);
    CHECK(same(b2, 5, BYTES, 0, 5));
    CHECK(simpleos_array_append_block(b2, b1, 0, 1) == 0 && length(b2) == 10);
    CHECK(capacity(b2) == 10);

    CHECK(simpleos_array_append_block(w2, w1, 3, 4) == 1 && length(w2) == 4);
    CHECK(same(w2, 0, WORDS, 3, 4));
    CHECK(simpleos_array_append_block(w2, w1, 0, 0) == 1 && length(w2) == 4);
    CHECK(simpleos_array_append_block(w2, w1, 0, 6) == 1 && length(w2) == 10);
    CHECK(same(w2, 4, WORDS, 0, 6));
    CHECK(simpleos_array_append_block(w2, w1, 0, 1) == 0 && length(w2) == 10);
}

static void test_copies(void)
{
    int bad = 0;
    for (int s = 0; s < STORAGES; s++) {
        V a = filled(s, LONG);
        for (int from = 0; from <= LONG; from++) {
            for (int to = 0; to <= LONG + 2; to++) {
                int end = to > LONG ? LONG : to;
                int count = end > from ? end - from : 0;
                V got[] = { rt_array_slice(a, from, to), rt_slice(a, from, to, 1) };
                for (int g = 0; g < 2; g++) {
                    bad += length(got[g]) != (uint64_t)count
                        || kind_of(got[g]) != s
                        || storage_of(got[g]) == storage_of(a)
                        || !same(got[g], 0, s, from, count);
                }
            }
        }
        /* The whole array is a copy: a write to one does not reach the other. */
        V whole = rt_array_slice(a, 0, LONG);
        rt_array_set(whole, 5, INT(9));
        bad += !same(a, 0, s, 0, LONG) || rt_value_as_int(rt_index_get(whole, INT(5))) != 9;
        rt_array_push(whole, INT(1));
        bad += length(whole) != LONG + 1 || length(a) != LONG;

        V back = rt_slice(a, LONG - 1, 0, -1);
        V third = rt_slice(a, 0, LONG, 3);
        V last = rt_slice(a, -4, LONG, 1);
        bad += length(back) != LONG - 1 || !rt_native_eq(rt_index_get(back, 0), element(s, LONG - 1));
        bad += length(third) != LONG / 3 + 1 || !rt_native_eq(rt_index_get(third, INT(2)), element(s, 6));
        bad += length(last) != 4 || !same(last, 0, s, LONG - 4, 4);

        for (int t = 0; t < STORAGES; t++) {
            int sizes[] = { 0, 1, 7, 8, 33, LONG };
            for (int i = 0; i < 6; i++) {
                for (int k = 0; k < 6; k++) {
                    V x = filled(s, sizes[i]), y = filled(t, sizes[k]);
                    V both = rt_array_concat(x, y);
                    bad += length(both) != (uint64_t)(sizes[i] + sizes[k]);
                    bad += kind_of(both) != (s == BYTES ? t : s);
                    bad += storage_of(both) == storage_of(x) || storage_of(both) == storage_of(y);
                    /* Text has no place in packed storage. */
                    if (s == t || (s != SLOTS && t != SLOTS))
                        bad += !same(both, 0, s, 0, sizes[i]) || !same(both, sizes[i], t, 0, sizes[k]);
                }
            }
            V x = filled(s, 3), y = filled(t, 3);
            uint64_t *len = (uint64_t *)(uintptr_t)(y & ~7LL) + 1;
            *len = UINT64_MAX - 1; bad += !stops(x, y); /* sum wraps to 1 */
            *len = 1ULL << 60; bad += !stops(x, y);     /* byte size wraps */
        }

        V twice = rt_array_concat(a, a);
        bad += !same(twice, 0, s, 0, LONG) || !same(twice, LONG, s, 0, LONG);
    }
    CHECK(!bad);
    if (bad) printf("%d bad copies\n", bad);

    V bytes = filled(BYTES, LONG), words = filled(WORDS, LONG), slots = filled(SLOTS, LONG);
    pushes = 0;
    rt_array_slice(bytes, 1, LONG);
    rt_slice(bytes, 1, LONG, 1);
    rt_array_concat(bytes, bytes);
    CHECK(pushes == 0);

    pushes = 0;
    rt_array_slice(words, 1, LONG);
    rt_slice(words, 1, LONG, 1);
    rt_array_concat(words, words);
    CHECK(pushes == 0);

    pushes = 0;
    rt_array_slice(slots, 1, LONG);
    rt_slice(slots, 1, LONG, 1);
    rt_array_concat(slots, slots);
    CHECK(pushes == 2 * (LONG - 1) + 2 * LONG);
}

int main(void)
{
    test_append_block_direct();
    test_copies();
    printf("%s x86_64 block copies: %d checks, %d failures\n", fails ? "FAIL" : "PASS", checks, fails);
    return fails != 0;
}
