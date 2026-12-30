/* Contract harness for the x86_64 freestanding array runtime. Built by
 * baremetal_rt_array_layout_contract_test.shs together with the REAL function
 * bodies extracted from baremetal_stubs.c (array owner) and rt_extras.c.
 *
 * Arrays here use the layout compiled code inlines: u64 len @8, u64 cap @16,
 * items POINTER @24, tagged int slots. */
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t RuntimeValue;
#define TAG_HEAP 1ULL
#define INT(v) ((RuntimeValue)((uint64_t)(int64_t)(v) << 3))
#define PACKED 0x08

typedef struct { uint8_t type, gc_flags; uint16_t reserved; uint32_t size; uint64_t len; char data[32]; } Str;
typedef struct { uint8_t type, gc_flags; uint16_t reserved; uint32_t size; uint64_t len, cap; void *items; } Arr;

RuntimeValue rt_contains(RuntimeValue haystack, RuntimeValue needle);
RuntimeValue rt_slice(RuntimeValue c, RuntimeValue s, RuntimeValue e, RuntimeValue step);
RuntimeValue rt_bytes_to_text(RuntimeValue arr);
RuntimeValue rt_value_clone(RuntimeValue v);
RuntimeValue rt_tuple_new(RuntimeValue len);
RuntimeValue rt_tuple_set(RuntimeValue t, RuntimeValue i, RuntimeValue v);
int64_t rt_array_write_span(RuntimeValue dst, RuntimeValue src, int64_t dst_off, int64_t src_off, int64_t count);
int64_t rt_array_fill_span(RuntimeValue dst, int64_t dst_off, int64_t count, int64_t value);
RuntimeValue rt_array_min(RuntimeValue arr);
RuntimeValue rt_array_max(RuntimeValue arr);

static char serial[4096];
void serial_putchar(char c) { size_t n = strlen(serial); if (n + 1 < sizeof serial) { serial[n] = c; serial[n + 1] = 0; } }
void serial_puts(const char *s) { while (*s) serial_putchar(*s++); }

static int checks, fails;
#define CHECK(c) do { checks++; if (!(c)) { fails++; printf("FAIL line %d: %s\n", __LINE__, #c); } } while (0)

static void *box(void *p) { return (void *)((uintptr_t)p | TAG_HEAP); }
static RuntimeValue str(const char *s) {
    Str *r = calloc(1, sizeof *r); r->type = 1; r->len = strlen(s); strcpy(r->data, s);
    return (RuntimeValue)(uintptr_t)box(r);
}
/* detached != 0: items live in a separate allocation, as after a grow. */
static RuntimeValue arr(int n, int packed, int detached) {
    size_t payload = (size_t)n * (packed ? 1 : 8);
    Arr *a = calloc(1, sizeof *a + payload + 8);
    a->type = 2; a->gc_flags = packed ? PACKED : 0; a->len = a->cap = (uint64_t)n;
    a->items = detached ? calloc(1, payload + 8) : (void *)(a + 1);
    return (RuntimeValue)(uintptr_t)box(a);
}
static Arr *A(RuntimeValue v) { return (Arr *)((uintptr_t)v & ~(uintptr_t)7); }
static RuntimeValue *slots(RuntimeValue v) { return A(v)->items; }
static uint8_t *bytes(RuntimeValue v) { return A(v)->items; }

/* used by the extracted rt_extras.c bodies */
void rt_panic(RuntimeValue m) { (void)m; abort(); }
RuntimeValue rt_array_concat(RuntimeValue a, RuntimeValue b);
RuntimeValue rt_array_clear(RuntimeValue arr);
RuntimeValue rt_array_clone(RuntimeValue arr);
RuntimeValue rt_array_slice(RuntimeValue arr, int64_t start, int64_t end);
RuntimeValue rt_array_remove(RuntimeValue arr, int64_t i);
int8_t rt_array_insert(RuntimeValue arr, int64_t i, RuntimeValue val);
RuntimeValue rt_array_sort(RuntimeValue arr);
RuntimeValue rt_array_new(RuntimeValue cap) { (void)cap; RuntimeValue v = arr(64, 0, 0); A(v)->len = 0; return v; }
RuntimeValue rt_array_new_with_cap_u64(int64_t cap) { RuntimeValue v = rt_array_new(cap); A(v)->gc_flags |= 0x10; return v; }
int8_t rt_typed_words_u64_push(RuntimeValue v, int64_t w) { slots(v)[A(v)->len++] = w; return 1; }
RuntimeValue rt_bytes_alloc_packed_cap(RuntimeValue cap) { (void)cap; RuntimeValue v = arr(64, 1, 0); A(v)->len = 0; return v; }
int8_t rt_array_push(RuntimeValue v, RuntimeValue x) {
    if (A(v)->gc_flags & PACKED) bytes(v)[A(v)->len++] = (uint8_t)(x >> 3); else slots(v)[A(v)->len++] = x;
    return 1;
}
RuntimeValue rt_array_copy(RuntimeValue v);

static void test_contains(void) {
    /* font_execution_plan_into's executable-target order: "cpu" is LAST. */
    static const char *order[] = {"cuda", "metal", "directx", "opencl", "vulkan", "rocm", "cpu"};
    for (int detached = 0; detached < 2; detached++) {
        RuntimeValue a = arr(7, 0, detached);
        for (int i = 0; i < 7; i++) slots(a)[i] = str(order[i]);
        for (int i = 0; i < 7; i++) CHECK(rt_contains(a, str(order[i])) == 1);
        CHECK(rt_contains(a, str("webgpu")) == 0);
        RuntimeValue one = arr(1, 0, detached);
        slots(one)[0] = str("cpu");
        CHECK(rt_contains(one, str("cpu")) == 1);
        CHECK(rt_contains(one, str("gpu")) == 0);
        RuntimeValue n = arr(3, 0, detached);
        slots(n)[0] = INT(10); slots(n)[1] = INT(20); slots(n)[2] = INT(30);
        CHECK(rt_contains(n, INT(30)) == 1);
        /* the header's cap word must never be compared as an element */
        A(n)->cap = (uint64_t)INT(99);
        CHECK(rt_contains(n, INT(99)) == 0);
        RuntimeValue p = arr(5, 1, detached);
        memcpy(bytes(p), "\x01\x02\x03\x04\x50", 5);
        CHECK(rt_contains(p, INT(0x50)) == 1);
        CHECK(rt_contains(p, INT(9)) == 0);
    }
    CHECK(rt_contains(arr(0, 0, 0), INT(0)) == 0);
    CHECK(rt_contains(str("simpleos"), str("leo")) == 1);
    /* A tuple is an array too. */
    RuntimeValue t = rt_tuple_new(3);
    rt_tuple_set(t, 0, INT(7)); rt_tuple_set(t, 1, str("mid")); rt_tuple_set(t, 2, str("cpu"));
    CHECK(rt_contains(t, INT(7)) == 1);
    CHECK(rt_contains(t, str("cpu")) == 1);
    CHECK(rt_contains(t, str("gpu")) == 0);
}

static void test_siblings(void) {
    RuntimeValue a = arr(5, 0, 1);
    for (int i = 0; i < 5; i++) slots(a)[i] = INT(100 + i);
    RuntimeValue s = rt_slice(a, 1, 4, 1);
    CHECK(A(s)->len == 3 && slots(s)[0] == INT(101) && slots(s)[2] == INT(103));
    RuntimeValue p = arr(4, 1, 0);
    memcpy(bytes(p), "abcd", 4);
    s = rt_slice(p, 2, 4, 1);
    CHECK(A(s)->len == 2 && (A(s)->gc_flags & PACKED) && memcmp(bytes(s), "cd", 2) == 0); /* stays packed */
    RuntimeValue b = arr(3, 0, 0);
    slots(b)[0] = INT('x'); slots(b)[1] = INT('y'); slots(b)[2] = INT('z');
    RuntimeValue tx = rt_bytes_to_text(b);
    CHECK(((Str *)A(tx))->len == 3 && memcmp(((Str *)A(tx))->data, "xyz", 3) == 0);
    RuntimeValue c = rt_value_clone(a);
    CHECK(c != a && A(c)->len == 5 && slots(c)[0] == INT(100) && slots(c)[4] == INT(104));
}

static jmp_buf stopped;
__attribute__((noreturn)) void rt_array_range_fail(void) { longjmp(stopped, 1); }

static void test_write_span(void) {
    /* FontAtlasPixels.write_glyph_rows: a [u32] glyph row into the atlas. */
    for (int detached = 0; detached < 2; detached++) {
        RuntimeValue atlas = arr(64, 0, detached), line = arr(4, 0, 0);
        for (int i = 0; i < 4; i++) slots(line)[i] = INT(0xFF000000u + (unsigned)i);
        CHECK(rt_array_write_span(atlas, line, 18, 0, 4) == 4); /* RAW count */
        CHECK(slots(atlas)[17] == 0 && slots(atlas)[22] == 0);
        for (int i = 0; i < 4; i++) CHECK(slots(atlas)[18 + i] == INT(0xFF000000u + (unsigned)i));
    }
    RuntimeValue o = arr(6, 0, 0);
    for (int i = 0; i < 6; i++) slots(o)[i] = INT(i);
    CHECK(rt_array_write_span(o, o, 1, 0, 5) == 5);      /* overlap, forward */
    CHECK(slots(o)[1] == INT(0) && slots(o)[5] == INT(4));
    CHECK(rt_array_write_span(o, o, 0, 1, 5) == 5);      /* overlap, backward */
    CHECK(slots(o)[0] == INT(0) && slots(o)[4] == INT(4));
    RuntimeValue p = arr(8, 1, 0), q = arr(8, 1, 1), w = arr(8, 0, 0);
    for (int i = 0; i < 8; i++) bytes(p)[i] = (uint8_t)(i * 8);
    CHECK(rt_array_write_span(q, p, 2, 1, 3) == 3);      /* packed -> packed */
    CHECK(bytes(q)[1] == 0 && bytes(q)[2] == 8 && bytes(q)[4] == 24 && bytes(q)[5] == 0);
    CHECK(rt_array_write_span(w, p, 0, 0, 8) == 8);      /* packed -> slots */
    CHECK(slots(w)[1] == INT(8) && slots(w)[7] == INT(56));
    memset(bytes(q), 0, 8);
    CHECK(rt_array_write_span(q, w, 0, 0, 8) == 8);      /* slots -> packed */
    CHECK(bytes(q)[1] == 8 && bytes(q)[7] == 56);
    /* refused spans write nothing, and never silently */
    RuntimeValue g = arr(4, 0, 0), src = arr(4, 0, 0);
    for (int i = 0; i < 4; i++) slots(src)[i] = INT(5);
    serial[0] = 0;
    CHECK(rt_array_write_span(g, src, 0, 0, 0) == 0);
    CHECK(serial[0] == 0);
    int64_t bad[][3] = {{1, 0, 4}, {0, 1, 4}, {-1, 0, 1}, {0, -1, 1}, {0, 0, 5}, {INT64_MAX, 0, 1}, {0, 0, INT64_MAX}};
    for (unsigned i = 0; i < sizeof bad / sizeof bad[0]; i++) {
        serial[0] = 0;
        CHECK(rt_array_write_span(g, src, bad[i][0], bad[i][1], bad[i][2]) == -1);
        CHECK(strstr(serial, "write_span") != NULL);
    }
    CHECK(rt_array_write_span(3, src, 0, 0, 1) == -1);
    CHECK(rt_array_write_span(g, 3, 0, 0, 1) == -1);
    for (int i = 0; i < 4; i++) CHECK(slots(g)[i] == 0);
}

static void test_fill_span(void) {
    RuntimeValue p = arr(8, 1, 0), w = arr(4, 0, 1);
    memset(bytes(p), 0xAA, 8);
    CHECK(rt_array_fill_span(p, 2, 4, 0) == 4);
    CHECK(bytes(p)[1] == 0xAA && bytes(p)[2] == 0 && bytes(p)[5] == 0 && bytes(p)[6] == 0xAA);
    CHECK(rt_array_fill_span(w, 1, 2, 9) == 2);
    CHECK(slots(w)[0] == 0 && slots(w)[1] == INT(9) && slots(w)[2] == INT(9) && slots(w)[3] == 0);
    /* a range that does not fit stops, and writes nothing */
    if (setjmp(stopped) == 0) { rt_array_fill_span(w, 3, 2, 1); CHECK(!"fill_span went on"); }
    CHECK(slots(w)[3] == 0);
    CHECK(rt_array_fill_span(3, 0, 1, 1) == -1);
    CHECK(rt_array_fill_span(w, 0, 0, 1) == 0);
}

static RuntimeValue flt(double d) { uint64_t u; memcpy(&u, &d, 8); return (RuntimeValue)((u & ~7ULL) | 2); }

static void test_min_max(void) {
    /* glyph outline bounds: [f64] with negative coordinates */
    static const double v[] = {3.25, -1.5, 12.0, -7.75, 0.0};
    RuntimeValue f = arr(5, 0, 1), n = arr(4, 0, 0), p = arr(3, 1, 0);
    for (int i = 0; i < 5; i++) slots(f)[i] = flt(v[i]);
    CHECK(rt_array_min(f) == flt(-7.75));
    CHECK(rt_array_max(f) == flt(12.0));
    slots(n)[0] = INT(4); slots(n)[1] = INT(-9); slots(n)[2] = INT(70); slots(n)[3] = INT(0);
    CHECK(rt_array_min(n) == INT(-9) && rt_array_max(n) == INT(70));
    bytes(p)[0] = 200; bytes(p)[1] = 3; bytes(p)[2] = 255;
    CHECK(rt_array_min(p) == INT(3) && rt_array_max(p) == INT(255));
    CHECK(rt_array_min(arr(0, 0, 0)) == 3 && rt_array_max(3) == 3);
}

/* [u8] arrays hold one byte per item, literals 8: every mix must keep its items. */
static void test_packed_concat(void) {
    for (int mix = 0; mix < 4; mix++) {
        int pa = mix & 1, pb = mix >> 1;
        RuntimeValue a = arr(9, pa, 0), b = arr(3, pb, 1);
        for (int i = 0; i < 9; i++) if (pa) bytes(a)[i] = 0xF0 + i; else slots(a)[i] = INT(0xF0 + i);
        for (int i = 0; i < 3; i++) if (pb) bytes(b)[i] = 1 + i; else slots(b)[i] = INT(1 + i);
        RuntimeValue c = rt_array_concat(a, b);
        int packed = A(c)->gc_flags & PACKED;
        CHECK(A(c)->len == 12 && !packed == !(pa && pb));
        for (int i = 0; i < 12; i++) {
            int want = i < 9 ? 0xF0 + i : i - 8;
            CHECK(packed ? bytes(c)[i] == want : slots(c)[i] == INT(want));
        }
    }
    RuntimeValue p = arr(9, 1, 1);
    for (int i = 0; i < 9; i++) bytes(p)[i] = 10 + i;
    RuntimeValue q = rt_array_clone(p);
    RuntimeValue o = rt_array_copy(p);
    bytes(o)[0] = 77;
    CHECK(o != p && bytes(p)[0] == 10 && bytes(o)[8] == 18);
    /* rt_array_copy shares an array this large; an explicit clone must not. */
    RuntimeValue big = arr((1 << 20) + 1, 1, 1);
    RuntimeValue twin = rt_array_clone(big);
    CHECK(twin != big && A(twin)->len == (1 << 20) + 1 && bytes(twin) != bytes(big));
    rt_array_clear(p);
    CHECK(A(p)->len == 0);
    CHECK((A(q)->gc_flags & PACKED) && A(q)->len == 9);
    CHECK(bytes(q)[8] == 18);
    RuntimeValue s = rt_array_slice(q, 2, 5);
    CHECK(s != 3 && A(s)->len == 3 && bytes(s)[0] == 12 && bytes(s)[2] == 14);
    CHECK(rt_array_remove(q, 1) == INT(11) && A(q)->len == 8 && bytes(q)[1] == 12 && bytes(q)[7] == 18);
    bytes(q)[0] = 200;
    rt_array_sort(q);
    CHECK(bytes(q)[0] == 12 && bytes(q)[6] == 18 && bytes(q)[7] == 200);
    RuntimeValue w = arr(3, 0, 1);
    slots(w)[0] = INT(7); slots(w)[1] = INT(300); slots(w)[2] = INT(-1);
    CHECK(rt_array_remove(w, 0) == INT(7) && slots(w)[0] == INT(300) && slots(w)[2] == 3);
    RuntimeValue x = arr(8, 0, 1); /* push of this test does not grow */
    A(x)->len = 2; slots(x)[0] = INT(300); slots(x)[1] = INT(-1);
    CHECK(rt_array_insert(x, 0, INT(7)) == 1 && A(x)->len == 3);
    CHECK(slots(x)[0] == INT(7) && slots(x)[1] == INT(300) && slots(x)[2] == INT(-1));
    CHECK(rt_array_insert(x, 4, INT(1)) == 0 && rt_array_insert(x, -1, INT(1)) == 0 && A(x)->len == 3);
    CHECK(rt_array_insert(x, 3, INT(8)) == 1 && slots(x)[3] == INT(8));
    CHECK(rt_array_insert(x, 1, INT(5)) == 1 && slots(x)[0] == INT(7) && slots(x)[1] == INT(5) && slots(x)[4] == INT(8));
    CHECK(rt_array_insert(q, 1, INT(11)) == 1 && (A(q)->gc_flags & PACKED) && A(q)->len == 9);
    CHECK(bytes(q)[0] == 12 && bytes(q)[1] == 11 && bytes(q)[2] == 13 && bytes(q)[8] == 200);
    CHECK(rt_array_insert(INT(1), 0, INT(1)) == 0);
    rt_array_sort(w);
    CHECK(slots(w)[0] == INT(-1) && slots(w)[1] == INT(300));
}

int8_t rt_array_extend_i64(RuntimeValue dst, RuntimeValue src, int64_t count);
/* Both arrays have room for 64 elements: packed bytes or tagged words, holding first, first + 1, ... */
static RuntimeValue filled(int packed, int n, int first) {
    RuntimeValue v = packed ? rt_bytes_alloc_packed_cap(0) : rt_array_new(0);
    for (int i = 0; i < n; i++) rt_array_push(v, INT(first + i));
    return v;
}
static void test_extend(void) {
    for (int mix = 0; mix < 4; mix++) {
        int pa = mix & 1, pb = mix >> 1;
        RuntimeValue a = filled(pa, 9, 0xF0), b = filled(pb, 3, 1);
        CHECK(rt_array_extend_i64(a, b, 2) == 1 && A(a)->len == 11 && A(b)->len == 3);
        for (int i = 0; i < 11; i++) {
            int want = i < 9 ? 0xF0 + i : i - 8;
            CHECK(pa ? bytes(a)[i] == want : slots(a)[i] == INT(want));
        }
        CHECK(rt_array_extend_i64(a, b, 4) == 0 && rt_array_extend_i64(a, 3, 1) == 0 && A(a)->len == 11);
        CHECK(rt_array_extend_i64(a, b, 0) == 1 && A(a)->len == 11);
        CHECK(rt_array_extend_i64(b, b, 3) == 1 && A(b)->len == 6);
        CHECK(pb ? bytes(b)[5] == 3 : slots(b)[5] == INT(3));
    }
}

RuntimeValue rt_map_new(void);
RuntimeValue rt_map_get(RuntimeValue map, RuntimeValue key);
RuntimeValue rt_map_set(RuntimeValue map, RuntimeValue key, RuntimeValue value);
RuntimeValue rt_dict_copy(RuntimeValue dict);
static void test_dict_copy(void) {
    RuntimeValue dict = rt_map_new();
    for (int i = 1; i <= 40; i++) rt_map_set(dict, INT(i), INT(i * 2));
    RuntimeValue copy = rt_dict_copy(dict);
    CHECK(copy != dict && rt_map_get(copy, INT(40)) == INT(80));
    rt_map_set(copy, INT(1), INT(9));
    CHECK(rt_map_get(dict, INT(1)) == INT(2) && rt_map_get(copy, INT(1)) == INT(9));
    RuntimeValue other = filled(0, 1, 1);
    CHECK(rt_dict_copy(3) == 3 && rt_dict_copy(other) == other);
}

/* Whatever is done to a packed [u8] and to the same numbers in slots must agree. */
static RuntimeValue at(RuntimeValue v, int i) { return A(v)->gc_flags & PACKED ? INT(bytes(v)[i]) : slots(v)[i]; }
static void same(const char *what, RuntimeValue p, RuntimeValue s) {
    int ok = p != 3 && s != 3 && A(p)->type == 2 && A(s)->type == 2 && A(p)->len == A(s)->len;
    for (int i = 0; ok && i < (int)A(s)->len; i++) ok = at(p, i) == at(s, i);
    checks++;
    if (!ok) { fails++; printf("FAIL %s differs between packed and slots\n", what); }
}
static RuntimeValue numbers(int packed) {
    static const uint8_t v[] = {9, 200, 0, 7, 255, 7, 1};
    RuntimeValue r = arr(16, packed, 1);
    A(r)->len = 7;
    for (int i = 0; i < 7; i++) if (packed) bytes(r)[i] = v[i]; else slots(r)[i] = INT(v[i]);
    return r;
}
static void test_packed_equals_slots(void) {
    RuntimeValue p = numbers(1), s = numbers(0);
    same("copy", rt_array_copy(p), rt_array_copy(s));
    same("clone", rt_array_clone(p), rt_array_clone(s));
    same("value clone", rt_value_clone(p), rt_value_clone(s));
    for (int i = 0; i <= 7; i++) for (int j = i + 1; j <= 7; j++) same("slice", rt_array_slice(p, i, j), rt_array_slice(s, i, j));
    same("concat", rt_array_concat(p, p), rt_array_concat(s, s));
    same("concat with slots", rt_array_concat(p, s), rt_array_concat(s, p));
    CHECK(rt_array_min(p) == rt_array_min(s) && rt_array_max(p) == rt_array_max(s));
    for (int i = 0; i < 256; i++) CHECK(rt_contains(p, INT(i)) == rt_contains(s, INT(i)));
    CHECK(rt_array_insert(p, 2, INT(33)) == rt_array_insert(s, 2, INT(33))); same("insert", p, s);
    CHECK(rt_array_remove(p, 4) == rt_array_remove(s, 4)); same("remove", p, s);
    CHECK(rt_array_remove(p, 7) == rt_array_remove(s, 7)); same("remove behind the end", p, s);
    rt_array_sort(p); rt_array_sort(s); same("sort", p, s);
    rt_array_clear(p); rt_array_clear(s); CHECK(A(p)->len == 0 && A(s)->len == 0);
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    if (argc > 1) {
        test_packed_equals_slots();
        printf("%d checks, %d failures\n", checks, fails);
        return fails ? 1 : 0;
    }
    test_contains(); test_siblings(); test_write_span(); test_fill_span(); test_min_max(); test_packed_concat();
    test_extend(); test_dict_copy();
    printf("%d checks, %d failures\n", checks, fails);
    return fails ? 1 : 0;
}
