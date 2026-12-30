/* Exercise the real ARM64 string ownership ABI without the hosted runtime. */
#include <stdint.h>

extern int64_t rt_string_new(int64_t data, int64_t size);
extern int64_t rt_string_new_literal(int64_t data, int64_t size);
extern int64_t rt_strlen(int64_t value);
extern int64_t rt_string_free(int64_t value);
extern int8_t rt_rc_retain(int64_t value);
extern int64_t rt_array_push(int64_t array, int64_t value);
extern int64_t rt_array_get(int64_t array, int64_t index);
extern int64_t rt_string_repeat(int64_t value, int64_t count);
extern int64_t rt_array_fill(int64_t array, int64_t value);
extern int64_t rt_array_fill_span(int64_t array, int64_t offset, int64_t count, int64_t value);
extern int64_t rt_array_new(int64_t capacity);
extern int64_t rt_object_unscoped(int64_t value);
extern int64_t rt_object_release_ok(int64_t token);
extern int64_t rt_raw_i64_to_string(int64_t raw);
extern int64_t rt_string_unscoped(int64_t value);
extern int64_t rt_string_release_fresh(int64_t value, int64_t unscoped);
extern int64_t rt_string_slice_fresh(int64_t value, int64_t start, int64_t end, int64_t step);
extern int64_t rt_string_eq(int64_t a, int64_t b);
extern int64_t rt_text_is_ascii(int64_t value);
extern int64_t __simple_rt_string_byte_at(int64_t value, int64_t index);
extern int64_t rt_value_u64(int64_t bits);
extern int64_t rt_typed_words_u32_push(int64_t array, int64_t value);
extern int64_t rt_typed_words_u32_at(int64_t array, int64_t index);
extern int64_t rt_typed_words_u32_set(int64_t array, int64_t index, int64_t value);
extern int64_t rt_typed_words_u64_push(int64_t array, int64_t value);
extern int64_t rt_typed_words_u64_at(int64_t array, int64_t index);
extern int64_t rt_u32s_from_raw(int64_t address, int64_t count);
extern int64_t rt_write_u32s_to_raw(int64_t address, int64_t array, int64_t count);
extern int64_t rt_engine2d_simd_fill_span_u32(int64_t dst, int64_t offset, int64_t count, int64_t color);
extern int64_t rt_engine2d_simd_fill_row_u32(int64_t count, int64_t color);
extern int64_t rt_engine2d_simd_blend_const_span_u32(int64_t dst, int64_t offset, int64_t count, int64_t color);
extern int64_t rt_native_eq(int64_t left, int64_t right);
extern int64_t rt_array_set(int64_t array, int64_t index, int64_t value);
extern int64_t rt_enum_new(int64_t enum_id, int64_t discriminant, int64_t payload);
extern int64_t rt_gui_set_fb_size(int64_t address, int64_t width, int64_t height);
extern int64_t rt_arm64_baremetal_read_pixels_region(int64_t self, int32_t x, int32_t y, int32_t w, int32_t h);
extern int8_t rt_typed_words_u64_set(int64_t array, int64_t index, int64_t value);
extern int64_t rt_typed_bytes_u8_unchecked(int64_t array, int64_t index);
extern int64_t rt_typed_bytes_u32_le_at(int64_t array, int64_t index);
extern int64_t rt_typed_bytes_u64_le_unchecked(int64_t array, int64_t index);
extern int64_t rt_utf8_count_codepoints(int64_t array);
extern int64_t rt_utf8_find_invalid(int64_t array);
extern int64_t rt_dma_cache_line_size(void);

/* Keep the stack clear of the runtime's large BSS and enable SIMD. */
__asm__(".text\n.global probe_start\nprobe_start:\n"
        "ldr x0,=0x7f000000\nmov sp,x0\nmov x0,#0x300000\n"
        "msr cpacr_el1,x0\nisb\nbl probe\nb .");

static void serial(const char *message)
{
    while (*message) *(volatile unsigned *)0x09000000 = *message++;
}

static int check_reuse(const char *bytes, int64_t size)
{
    int64_t first = rt_string_new((intptr_t)bytes, size);
    if (rt_strlen(first) != size || rt_string_free(first) != 1 ||
        rt_string_free(first) != 0) return 0;
    int64_t second = rt_string_new((intptr_t)bytes, size);
    return second == first && rt_strlen(second) == size && rt_string_free(second) == 1;
}

static int64_t bytes(const char *data, int64_t size)
{
    int64_t array = rt_array_new(size);
    for (int64_t i = 0; i < size; i++)
        array = rt_array_push(array, (int64_t)(uint8_t)data[i] << 3); /* tagged int */
    return array;
}
#define BYTES(s) bytes(s, sizeof(s) - 1)

static int check_fresh(void)
{
    int64_t owner = rt_string_new((intptr_t)"abcdef", 6);
    int64_t whole = rt_string_slice_fresh(owner, 0, 6, 1);
    int64_t part = rt_string_slice_fresh(owner, 2, 4, 1);
    int64_t want = rt_string_new((intptr_t)"cd", 2);
    int64_t literal = rt_string_new_literal((intptr_t)"pinned", 6);
    /* A slice is always a new string, even when it covers the receiver. */
    if (whole == owner || rt_strlen(whole) != 6 || rt_string_eq(part, want) != 8) return 0;
    if (rt_strlen(rt_string_slice_fresh(owner, 4, 2, 1)) != 0 ||
        rt_strlen(rt_string_slice_fresh(owner, 0, 6, 2)) != 0 ||
        rt_strlen(rt_string_slice_fresh(owner, -3, 99, 1)) != 6) return 0;
    if (rt_string_unscoped(literal) || rt_string_unscoped(0) || rt_string_unscoped(1)) return 0;
    if (rt_string_unscoped(part) != 1 || rt_string_release_fresh(part, 0) != 0 ||
        rt_strlen(part) != 2 || rt_string_release_fresh(part, 1) != 1 ||
        rt_string_unscoped(part) != 0 || rt_string_release_fresh(part, 1) != 0) return 0;
    return rt_strlen(owner) == 6 && rt_string_release_fresh(literal, 1) == 0;
}

static int check_bytes(void)
{
    int64_t a = BYTES("\x01\x02\x03\x84\x05\x06\x07\x88\x09");
    if (rt_typed_bytes_u8_unchecked(a, 3) != 0x84 || rt_typed_bytes_u8_unchecked(a, 9) != 0 ||
        rt_typed_bytes_u8_unchecked(a, -1) != 9 ||
        rt_typed_bytes_u32_le_at(a, -4) != 0x09880706LL || rt_typed_bytes_u8_unchecked(a, -10) != 0) return 0;
    if (rt_typed_bytes_u32_le_at(a, 0) != 0x84030201LL || rt_typed_bytes_u32_le_at(a, 5) != 0x09880706LL ||
        rt_typed_bytes_u32_le_at(a, 6) != 0 || rt_typed_bytes_u32_le_at(BYTES("abc"), 0) != 0) return 0;
    if (rt_typed_bytes_u64_le_unchecked(a, 0) != (int64_t)0x8807060584030201ULL ||
        rt_typed_bytes_u64_le_unchecked(a, 2) != 0) return 0;
    int64_t line = rt_dma_cache_line_size();
    return line >= 16 && line <= 2048 && (line & (line - 1)) == 0;
}

/* Compiled code hands text around both tagged and as a raw C string. */
static int check_byte_at(void)
{
    int64_t raw = (intptr_t)"S.DB", heap = rt_string_new(raw, 4);
    for (int64_t i = 0; i < 4; i++)
        if (__simple_rt_string_byte_at(raw, i) != "S.DB"[i] ||
            __simple_rt_string_byte_at(heap, i) != "S.DB"[i]) return 0;
    return __simple_rt_string_byte_at(raw, 4) == 0 && __simple_rt_string_byte_at(heap, 4) == 0 &&
        __simple_rt_string_byte_at(heap, -1) == 0 &&
        __simple_rt_string_byte_at(3, 0) == 0 && __simple_rt_string_byte_at(56, 0) == 0;
}

/* [u32]/[u64] slots are tagged whoever writes them; reads return raw words. */
static int check_words(void)
{
    static const uint32_t w[4] = {3u, 24u, 0x41u, 0xff000009u};
    static const uint64_t q[4] = {3u, 24u, 1ull << 62, ~0ull};
    uint32_t back[4] = {0};
    int64_t a = rt_array_new(4), b = rt_array_new(4), c = rt_array_new(4), d = rt_array_new(4);
    for (int i = 0; i < 4; i++) {
        a = rt_array_push(a, rt_value_u64(w[i]));
        b = rt_typed_words_u32_push(b, w[i]);
        c = rt_array_push(c, rt_value_u64(q[i]));
        d = rt_typed_words_u64_push(d, (int64_t)q[i]);
    }
    int64_t raw = rt_u32s_from_raw((int64_t)(uintptr_t)w, 4);
    if (rt_write_u32s_to_raw((int64_t)(uintptr_t)back, a, 4) != 4) return 0;
    for (int i = 0; i < 4; i++) {
        if (rt_typed_words_u32_at(a, i) != w[i] || rt_typed_words_u32_at(b, i) != w[i] ||
            rt_typed_words_u32_at(raw, i) != w[i] || back[i] != w[i]) return 0;
        if ((uint64_t)rt_typed_words_u64_at(c, i) != q[i] ||
            (uint64_t)rt_typed_words_u64_at(d, i) != q[i]) return 0;
        rt_typed_words_u32_set(a, i, w[3 - i]);
        rt_typed_words_u64_set(c, i, (int64_t)q[3 - i]);
        if (rt_typed_words_u32_at(a, i) != w[3 - i] || rt_array_get(a, i) != rt_value_u64(w[3 - i]) ||
            (uint64_t)rt_typed_words_u64_at(c, i) != q[3 - i]) return 0;
    }
    static uint32_t frame[2] = {0xff336698u, 0xff336699u};
    int32_t backend[5] = {0, 0, 2, 0, 1};
    rt_gui_set_fb_size((intptr_t)frame, 2, 1);
    int64_t region = rt_arm64_baremetal_read_pixels_region((intptr_t)backend, 0, 0, 2, 1);
    rt_gui_set_fb_size(0, 0, 0);
    if (rt_typed_words_u32_at(region, 0) != frame[0] || rt_array_get(region, 1) != rt_value_u64(frame[1])) return 0;
    rt_engine2d_simd_fill_span_u32(a, 0, 2, 0x18);
    rt_engine2d_simd_blend_const_span_u32(a, 1, 1, 0x01000000);
    int64_t row = rt_engine2d_simd_fill_row_u32(2, 0x18);
    return rt_typed_words_u32_at(a, 0) == 0x18 && rt_typed_words_u32_at(row, 1) == 0x18 &&
        rt_array_get(a, 1) == rt_value_u64((uint64_t)rt_typed_words_u32_at(a, 1)) &&
        rt_typed_words_u32_at(a, -1) == w[0] && rt_typed_words_u32_at(a, 4) == 0;
}

/* Arrays compare by content, including heap elements and nested arrays. */
static int check_array_equality(void)
{
    int64_t a = rt_array_new(4), b = rt_array_new(4), wide = rt_value_u64(-1);
    a = rt_array_push(a, rt_value_u64(7)); b = rt_array_push(b, rt_value_u64(7));
    if (!rt_native_eq(a, b)) return 0;
    a = rt_array_push(a, wide);
    if (rt_native_eq(a, b)) return 0;
    b = rt_array_push(b, rt_value_u64(-1));
    int64_t na = rt_array_push(rt_array_new(1), a), nb = rt_array_push(rt_array_new(1), b);
    if (!rt_native_eq(a, b) || !rt_native_eq(na, nb)) return 0;
    rt_array_set(b, 0, rt_value_u64(8));
    int64_t ca = rt_array_push(rt_array_new(1), 0), cb = rt_array_push(rt_array_new(1), 0);
    rt_array_set(ca, 0, ca);
    rt_array_set(cb, 0, cb);
    if (rt_native_eq(ca, cb)) return 0;
    int64_t ea = 0, eb = 0;
    for (int i = 0; i < 300; ++i) {
        ea = rt_enum_new(7, 1, ea);
        eb = rt_enum_new(7, 1, eb);
    }
    if (!rt_native_eq(ea, eb) || rt_native_eq(ea, rt_enum_new(7, 1, eb))) return 0;
    return !rt_native_eq(a, b) && !rt_native_eq(na, nb) &&
        !rt_native_eq(a, rt_string_new((intptr_t)"x", 1));
}

static int check_utf8(void)
{
    if (rt_text_is_ascii(rt_string_new((intptr_t)"plain", 5)) != 1 ||
        rt_text_is_ascii(rt_string_new((intptr_t)"caf\xc3\xa9", 5)) != 0) return 0;
    if (rt_utf8_find_invalid(BYTES("a\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80")) != -1 ||
        rt_utf8_count_codepoints(BYTES("a\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80")) != 4 ||
        rt_utf8_find_invalid(BYTES("")) != -1) return 0;
    /* stray continuation, overlong, surrogate, above U+10FFFF, truncated */
    return rt_utf8_find_invalid(BYTES("a\x80")) == 1 && rt_utf8_find_invalid(BYTES("\xc0\xaf")) == 0 &&
        rt_utf8_find_invalid(BYTES("\xe0\x80\x80")) == 0 && rt_utf8_find_invalid(BYTES("ab\xed\xa0\x80")) == 2 &&
        rt_utf8_find_invalid(BYTES("\xf4\x90\x80\x80")) == 0 && rt_utf8_find_invalid(BYTES("\xe2\x82")) == 0;
}

void probe(void)
{
    static const char literal[] = "cached string";
    static const char large[8192] = "large string";
    if (!check_reuse("short string", sizeof("short string") - 1)) return;
    serial("ARM64 STRING SHORT REUSE OK\n");
    if (!check_reuse(large, sizeof(large))) return;
    serial("ARM64 STRING LARGE REUSE OK\n");

    int64_t cached = rt_string_new_literal((intptr_t)literal, sizeof(literal) - 1);
    if (rt_strlen(cached) != sizeof(literal) - 1 || rt_string_free(cached) != 0 ||
        rt_string_new_literal((intptr_t)literal, sizeof(literal) - 1) != cached ||
        rt_strlen(cached) != sizeof(literal) - 1) return;
    serial("ARM64 STRING LITERAL OK\n");

    int64_t shared = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    if (!rt_rc_retain(shared) || rt_string_free(shared) != 0 ||
        rt_strlen(shared) != sizeof(literal) - 1 || rt_string_free(shared) != 1 ||
        rt_string_free(shared) != 0) return;
    serial("ARM64 STRING RETAIN OK\n");

    int64_t array = rt_array_new(1);
    if (rt_string_free(0) != 0 || rt_string_free(1) != 0 ||
        rt_string_free((intptr_t)literal) != 0 || rt_string_free(array) != 0) return;
    serial("ARM64 STRING INVALID FREE OK\n");

    int64_t element = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    array = rt_array_push(array, element);
    if (rt_string_free(element) || rt_array_get(array, 0) != element ||
        rt_strlen(element) != sizeof(literal) - 1) return;
    int64_t original = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    int64_t alias = rt_string_repeat(original, 8); /* tagged 1 */
    if (alias != original || rt_string_free(original) ||
        rt_strlen(alias) != sizeof(literal) - 1 || !rt_string_free(alias)) return;
    serial("ARM64 STRING ALIASES OK\n");

    int64_t fill = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    rt_array_fill(array, fill);
    if (rt_string_free(fill) || rt_array_get(array, 0) != fill) return;
    int64_t span = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    if (rt_array_fill_span(array, 0, 1, span) || rt_string_free(span) ||
        rt_array_get(array, 0) != span || rt_strlen(span) != sizeof(literal) - 1) return;
    int64_t unused = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    if (rt_array_fill_span(array, 0, 0, unused) ||
        rt_array_fill_span(array, 0, 2, unused) != -1 ||
        rt_array_get(array, 0) != span || rt_string_free(unused) != 1) return;
    serial("ARM64 STRING FILLS OK\n");

    /* No scopes on this guest: a heap value is unowned (1), anything else has
     * no token (0), and only the unowned token admits a release. */
    if (rt_object_unscoped(array) != 1 || rt_object_unscoped(0) != 0 ||
        rt_object_unscoped(1) != 0 || rt_object_unscoped(array + 1) != 0 ||
        rt_object_release_ok(1) != 1 || rt_object_release_ok(0) != 0 ||
        rt_object_release_ok(-1) != 0 || rt_object_release_ok(3) != 0) return;
    serial("ARM64 STRING OBJECT TOKENS OK\n");

    /* Nine or more digits make the reversal loop worth merging or vectorizing. */
    static const char digits[] = "-1234567890123456789";
    int64_t expected = rt_string_new((intptr_t)digits, sizeof(digits) - 1);
    int64_t number = rt_raw_i64_to_string(-1234567890123456789);
    if (rt_strlen(number) != sizeof(digits) - 1 || !rt_string_eq(number, expected)) return;
    serial("ARM64 STRING INTEGER OK\n");

    if (!check_fresh()) return;
    serial("ARM64 STRING FRESH SLICES OK\n");
    if (!check_bytes()) return;
    serial("ARM64 STRING TYPED BYTES OK\n");
    if (!check_utf8()) return;
    serial("ARM64 STRING UTF8 OK\n");
    if (!check_byte_at()) return;
    serial("ARM64 STRING BYTE AT OK\n");
    if (!check_words()) return;
    serial("ARM64 STRING TYPED WORDS OK\n");
    if (!check_array_equality()) return;
    serial("ARM64 STRING ARRAY EQUALITY OK\n");

    register uint64_t off __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(off) : : "memory");
}
