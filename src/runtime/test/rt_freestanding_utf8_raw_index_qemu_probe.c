/* Freestanding UTF-8 / raw-index ABI regression probe for QEMU targets.
 *
 * Linked directly against each architecture's real freestanding C runtime
 * object (ARM32, AArch64, RISC-V64) and executed inside QEMU without libc.
 * Reports exact PASS/FAIL markers over target UART and powers off cleanly.
 */

#include <stdint.h>
#include <stddef.h>

typedef int64_t spl_i64;
typedef uint64_t spl_u64;
typedef uint32_t spl_u32;
typedef uint8_t spl_u8;

#define SPL_TAG_MASK 0x7ULL
#define SPL_TAG_INT  0x0ULL
#define SPL_TAG_HEAP 0x1ULL
#define SPL_NIL      3LL
#define SPL_INT(v)   ((spl_i64)(((spl_u64)(spl_i64)(v) << 3) | SPL_TAG_INT))

extern spl_i64 rt_string_new(spl_i64 data, spl_i64 len);
extern spl_i64 rt_string_len(spl_i64 str);
extern spl_i64 rt_string_data(spl_i64 str);
extern spl_i64 rt_string_char_at(spl_i64 str, spl_i64 idx);
extern spl_i64 rt_string_chars(spl_i64 str);
extern spl_i64 rt_char_from_code(spl_i64 code);
extern spl_i64 rt_index_get(spl_i64 coll, spl_i64 idx);
extern spl_i64 rt_index_set(spl_i64 coll, spl_i64 idx, spl_i64 val);
extern spl_i64 rt_array_new(spl_i64 cap);
extern spl_i64 rt_array_len(spl_i64 arr);
extern spl_i64 rt_array_get(spl_i64 arr, spl_i64 idx);

#if defined(PROBE_PUSH_RETURNS_BOOL)
extern int8_t rt_array_push(spl_i64 arr, spl_i64 val);
#elif defined(PROBE_PUSH_RETURNS_I64_BOOL)
extern spl_i64 rt_array_push(spl_i64 arr, spl_i64 val);
#else
extern spl_i64 rt_array_push(spl_i64 arr, spl_i64 val);
#endif

#if defined(PROBE_HAS_ARRAY_SET_I8)
extern int8_t rt_array_set(spl_i64 arr, spl_i64 idx, spl_i64 val);
#else
extern spl_i64 rt_array_set(spl_i64 arr, spl_i64 idx, spl_i64 val);
#endif

#if defined(PROBE_HAS_ARRAY_SET_TEXT)
extern spl_i64 rt_array_set_text(spl_i64 arr, spl_i64 idx, spl_i64 val);
#endif

#if defined(PROBE_HAS_BYTE_ARRAY_NEW_LEN)
extern spl_i64 rt_byte_array_new_len(spl_i64 len);
#endif

#if defined(PROBE_SLICE_3ARG)
extern spl_i64 rt_slice(spl_i64 value, spl_i64 start, spl_i64 end);
#else
extern spl_i64 rt_slice(spl_i64 value, spl_i64 start, spl_i64 end, spl_i64 step);
#endif

#if defined(__riscv)
static void uart_putc_raw(char c) {
    volatile uint8_t *uart = (volatile uint8_t *)0x10000000UL;
    while ((uart[5] & 0x20u) == 0u) {}
    uart[0] = (uint8_t)c;
}
static void target_shutdown(void) {
    /* Try OpenSBI SRST shutdown first, then SiFive test device. */
    register spl_u64 a0 __asm__("a0") = 0;
    register spl_u64 a1 __asm__("a1") = 0;
    register spl_u64 a6 __asm__("a6") = 0;
    register spl_u64 a7 __asm__("a7") = 0x53525354ULL;
    __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a6), "r"(a7) : "memory");
    *(volatile uint32_t *)0x100000UL = 0x5555u;
    for (;;) __asm__ volatile("wfi");
}
#elif defined(__aarch64__)
static void uart_putc_raw(char c) {
    volatile uint32_t *fr = (volatile uint32_t *)0x09000018UL;
    volatile uint32_t *dr = (volatile uint32_t *)0x09000000UL;
    while ((*fr & (1u << 5)) != 0u) {}
    *dr = (uint32_t)(uint8_t)c;
}
static void target_shutdown(void) {
    /* AArch64 SYS_EXIT takes a pointer to the reason and exit status. */
    const spl_u64 exit_args[] = {0x20026ULL, 0};
    register spl_u64 x0 __asm__("x0") = 0x18ULL;
    register const spl_u64 *x1 __asm__("x1") = exit_args;
    __asm__ volatile("hlt #0xf000" :: "r"(x0), "r"(x1) : "memory");
    register spl_u64 psci __asm__("x0") = 0x84000008ULL;
    __asm__ volatile("hvc #0" :: "r"(psci) : "memory");
    for (;;) __asm__ volatile("wfe");
}
#elif defined(__arm__)
static void uart_putc_raw(char c) {
    volatile uint32_t *fr = (volatile uint32_t *)0x09000018u;
    volatile uint32_t *dr = (volatile uint32_t *)0x09000000u;
    while ((*fr & (1u << 5)) != 0u) {}
    *dr = (uint32_t)(uint8_t)c;
}
static void target_shutdown(void) {
    /* ARM semihosting SYS_EXIT (0x18), ADP_Stopped_ApplicationExit (0x20026). */
    register uint32_t r0 __asm__("r0") = 0x18u;
    register uint32_t r1 __asm__("r1") = 0x20026u;
    __asm__ volatile("svc #0x123456" :: "r"(r0), "r"(r1) : "memory");
    register uint32_t psci __asm__("r0") = 0x84000008u;
    __asm__ volatile("hvc #0" :: "r"(psci) : "memory");
    for (;;) __asm__ volatile("wfe");
}
#endif

static void puts_raw(const char *s) {
    while (*s) {
        if (*s == '\n') uart_putc_raw('\r');
        uart_putc_raw(*s++);
    }
}

static void put_dec(spl_i64 v) {
    char buf[24];
    int i = 0;
    uint64_t uv;
    if (v < 0) {
        uart_putc_raw('-');
        uv = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        uv = (uint64_t)v;
    }
    if (uv == 0) {
        uart_putc_raw('0');
        return;
    }
    while (uv > 0) {
        buf[i++] = (char)('0' + (uv % 10ULL));
        uv /= 10ULL;
    }
    while (i > 0) uart_putc_raw(buf[--i]);
}

static int g_failures = 0;

static void check_true(const char *name, int cond, spl_i64 got, spl_i64 exp) {
    if (!cond) {
        g_failures++;
        puts_raw("FAIL ");
        puts_raw(name);
        puts_raw(" got=");
        put_dec(got);
        puts_raw(" exp=");
        put_dec(exp);
        puts_raw("\n");
    }
}

static int str_eq_bytes(spl_i64 str_val, const uint8_t *expected, spl_i64 exp_len) {
    spl_i64 len = rt_string_len(str_val);
    if (len != exp_len) return 0;
    if (exp_len == 0) return 1;
    const uint8_t *p = (const uint8_t *)(uintptr_t)rt_string_data(str_val);
    if (!p) return 0;
    for (spl_i64 i = 0; i < exp_len; i++) {
        if (p[i] != expected[i]) return 0;
    }
    return 1;
}

static spl_i64 push_elem(spl_i64 arr, spl_i64 val) {
#if defined(PROBE_PUSH_RETURNS_BOOL) || defined(PROBE_PUSH_RETURNS_I64_BOOL)
    (void)rt_array_push(arr, val);
    return arr;
#else
    return rt_array_push(arr, val);
#endif
}

static spl_i64 make_array(spl_i64 cap) {
#if defined(PROBE_ARRAY_NEW_TAGGED)
    return rt_array_new(SPL_INT(cap));
#else
    return rt_array_new(cap);
#endif
}

static void check_char_code(const char *name, spl_i64 code, const uint8_t *expected, spl_i64 exp_len) {
    spl_i64 s = rt_char_from_code(code);
    spl_i64 got_len = rt_string_len(s);
    int ok = (s != SPL_NIL) && str_eq_bytes(s, expected, exp_len);
    check_true(name, ok, got_len, exp_len);
}

void spl_start(void) {
    puts_raw("[probe] start ");
    puts_raw(PROBE_LANE_NAME);
    puts_raw("\n");

    /* 1. Scalar boundaries for rt_char_from_code (RAW codepoints, incl. low-3-bit-zero '0'=48, '8'=56). */
    {
        const uint8_t b_nul[]   = { 0x00 };
        const uint8_t b_zero[]  = { '0' };
        const uint8_t b_eight[] = { '8' };
        const uint8_t b_7f[]    = { 0x7F };
        const uint8_t b_80[]    = { 0xC2, 0x80 };
        const uint8_t b_e9[]    = { 0xC3, 0xA9 };
        const uint8_t b_7ff[]   = { 0xDF, 0xBF };
        const uint8_t b_800[]   = { 0xE0, 0xA0, 0x80 };
        const uint8_t b_2014[]  = { 0xE2, 0x80, 0x94 };
        const uint8_t b_d7ff[]  = { 0xED, 0x9F, 0xBF };
        const uint8_t b_e000[]  = { 0xEE, 0x80, 0x80 };
        const uint8_t b_ffff[]  = { 0xEF, 0xBF, 0xBF };
        const uint8_t b_10000[] = { 0xF0, 0x90, 0x80, 0x80 };
        const uint8_t b_1f600[] = { 0xF0, 0x9F, 0x98, 0x80 };
        const uint8_t b_10ffff[]= { 0xF4, 0x8F, 0xBF, 0xBF };
        const uint8_t b_empty[] = { 0 };

        check_char_code("chr_0",       0,        b_nul,    1);
        check_char_code("chr_48",      48,       b_zero,   1);
        check_char_code("chr_56",      56,       b_eight,  1);
        check_char_code("chr_7f",      0x7F,     b_7f,     1);
        check_char_code("chr_80",      0x80,     b_80,     2);
        check_char_code("chr_e9",      0xE9,     b_e9,     2);
        check_char_code("chr_7ff",     0x7FF,    b_7ff,    2);
        check_char_code("chr_800",     0x800,    b_800,    3);
        check_char_code("chr_2014",    0x2014,   b_2014,   3);
        check_char_code("chr_d7ff",    0xD7FF,   b_d7ff,   3);
        check_char_code("chr_e000",    0xE000,   b_e000,   3);
        check_char_code("chr_ffff",    0xFFFF,   b_ffff,   3);
        check_char_code("chr_10000",   0x10000,  b_10000,  4);
        check_char_code("chr_1f600",   0x1F600,  b_1f600,  4);
        check_char_code("chr_10ffff",  0x10FFFF, b_10ffff, 4);

        check_char_code("chr_neg1",    -1,       b_empty,  0);
        check_char_code("chr_d800",    0xD800,   b_empty,  0);
        check_char_code("chr_dfff",    0xDFFF,   b_empty,  0);
        check_char_code("chr_110000",  0x110000, b_empty,  0);
    }

    /* 2. Multi-byte UTF-8 splitting & raw/tagged string indexing (including index 8). */
    {
        /* "a" (1) + U+00E9 (2) + U+2014 (3) + U+1F600 (4) + "z" (1) = 11 bytes, 5 chars */
        const uint8_t mb[] = {
            'a',
            0xC3, 0xA9,
            0xE2, 0x80, 0x94,
            0xF0, 0x9F, 0x98, 0x80,
            'z'
        };
        spl_i64 s = rt_string_new((spl_i64)(uintptr_t)mb, (spl_i64)sizeof(mb));
        check_true("mb_len", rt_string_len(s) == 11, rt_string_len(s), 11);

        spl_i64 chars = rt_string_chars(s);
        check_true("chars_len", rt_array_len(chars) == 5, rt_array_len(chars), 5);
        check_true("chars_0", str_eq_bytes(rt_array_get(chars, 0), mb + 0, 1), rt_string_len(rt_array_get(chars, 0)), 1);
        check_true("chars_1", str_eq_bytes(rt_array_get(chars, 1), mb + 1, 2), rt_string_len(rt_array_get(chars, 1)), 2);
        check_true("chars_2", str_eq_bytes(rt_array_get(chars, 2), mb + 3, 3), rt_string_len(rt_array_get(chars, 2)), 3);
        check_true("chars_3", str_eq_bytes(rt_array_get(chars, 3), mb + 6, 4), rt_string_len(rt_array_get(chars, 3)), 4);
        check_true("chars_4", str_eq_bytes(rt_array_get(chars, 4), mb + 10, 1), rt_string_len(rt_array_get(chars, 4)), 1);

        /* Truncated multi-byte lead at end falls back to 1-byte slices. */
        const uint8_t trunc_utf8[] = { 'x', 0xF0, 0x9F };
        spl_i64 ts = rt_string_new((spl_i64)(uintptr_t)trunc_utf8, 3);
        spl_i64 tchars = rt_string_chars(ts);
        check_true("trunc_chars_len", rt_array_len(tchars) == 3, rt_array_len(tchars), 3);
        check_true("trunc_c1", str_eq_bytes(rt_array_get(tchars, 1), trunc_utf8 + 1, 1), rt_string_len(rt_array_get(tchars, 1)), 1);
        check_true("trunc_c2", str_eq_bytes(rt_array_get(tchars, 2), trunc_utf8 + 2, 1), rt_string_len(rt_array_get(tchars, 2)), 1);

        /* Raw rt_string_char_at counts code points (2026-12-30 owner decision)
         * and returns empty text for negative / out-of-range indices. */
        check_true("char_at_0", str_eq_bytes(rt_string_char_at(s, 0), mb + 0, 1), rt_string_len(rt_string_char_at(s, 0)), 1);
        check_true("char_at_1", str_eq_bytes(rt_string_char_at(s, 1), mb + 1, 2), rt_string_len(rt_string_char_at(s, 1)), 2);
        check_true("char_at_2", str_eq_bytes(rt_string_char_at(s, 2), mb + 3, 3), rt_string_len(rt_string_char_at(s, 2)), 3);
        check_true("char_at_3", str_eq_bytes(rt_string_char_at(s, 3), mb + 6, 4), rt_string_len(rt_string_char_at(s, 3)), 4);
        check_true("char_at_4", str_eq_bytes(rt_string_char_at(s, 4), mb + 10, 1), rt_string_len(rt_string_char_at(s, 4)), 1);
        check_true("char_at_oob_cp", rt_string_len(rt_string_char_at(s, 5)) == 0, rt_string_len(rt_string_char_at(s, 5)), 0);
        check_true("char_at_oob", rt_string_len(rt_string_char_at(s, 11)) == 0, rt_string_len(rt_string_char_at(s, 11)), 0);
        check_true("char_at_neg", rt_string_len(rt_string_char_at(s, -1)) == 0, rt_string_len(rt_string_char_at(s, -1)), 0);
        const uint8_t asc[] = "0123456789a";
        spl_i64 as_str = rt_string_new((spl_i64)(uintptr_t)asc, 11);
        check_true("char_at_ascii_8", str_eq_bytes(rt_string_char_at(as_str, 8), asc + 8, 1), rt_string_len(rt_string_char_at(as_str, 8)), 1);

        /* Tagged rt_index_get on string at 0, 8, 10, oob */
        check_true("str_idx_0", str_eq_bytes(rt_index_get(s, SPL_INT(0)), mb + 0, 1), rt_string_len(rt_index_get(s, SPL_INT(0))), 1);
        check_true("str_idx_8", str_eq_bytes(rt_index_get(s, SPL_INT(8)), mb + 8, 1), rt_string_len(rt_index_get(s, SPL_INT(8))), 1);
        check_true("str_idx_10", str_eq_bytes(rt_index_get(s, SPL_INT(10)), mb + 10, 1), rt_string_len(rt_index_get(s, SPL_INT(10))), 1);
        check_true("str_idx_oob", rt_index_get(s, SPL_INT(11)) == SPL_NIL, rt_index_get(s, SPL_INT(11)), SPL_NIL);

        /* Substring / rt_slice with bound = 8 (classic rt_index_arg shift trap) */
        const char subj[] = "{\"role\":\"user\",\"k\":1}";
        spl_i64 js = rt_string_new((spl_i64)(uintptr_t)subj, (spl_i64)(sizeof(subj) - 1));
#if defined(PROBE_SLICE_3ARG)
        spl_i64 sl = rt_slice(js, SPL_INT(1), SPL_INT(8));
        spl_i64 sl2 = rt_slice(js, SPL_INT(8), SPL_INT(16));
#else
        spl_i64 sl = rt_slice(js, 1, 8, 1);
        spl_i64 sl2 = rt_slice(js, 8, 16, 1);
#endif
        check_true("slice_1_8", str_eq_bytes(sl, (const uint8_t *)"\"role\":", 7), rt_string_len(sl), 7);
        check_true("slice_8_16", str_eq_bytes(sl2, (const uint8_t *)"\"user\",\"", 8), rt_string_len(sl2), 8);
    }

    /* 3. Array raw-index and tagged-index semantics across indices 0..19 (incl. 8 and 16). */
    {
        spl_i64 arr = make_array(4);
        for (spl_i64 i = 0; i < 20; i++) {
            arr = push_elem(arr, SPL_INT(100 + i));
        }
        check_true("arr_len_20", rt_array_len(arr) == 20, rt_array_len(arr), 20);
        check_true("arr_get_0",  rt_array_get(arr, 0) == SPL_INT(100),  rt_array_get(arr, 0),  SPL_INT(100));
        check_true("arr_get_7",  rt_array_get(arr, 7) == SPL_INT(107),  rt_array_get(arr, 7),  SPL_INT(107));
        check_true("arr_get_8",  rt_array_get(arr, 8) == SPL_INT(108),  rt_array_get(arr, 8),  SPL_INT(108));
        check_true("arr_get_16", rt_array_get(arr, 16) == SPL_INT(116), rt_array_get(arr, 16), SPL_INT(116));
        check_true("arr_get_19", rt_array_get(arr, 19) == SPL_INT(119), rt_array_get(arr, 19), SPL_INT(119));

        check_true("idx_get_8",  rt_index_get(arr, SPL_INT(8)) == SPL_INT(108),  rt_index_get(arr, SPL_INT(8)),  SPL_INT(108));
        check_true("idx_get_16", rt_index_get(arr, SPL_INT(16)) == SPL_INT(116), rt_index_get(arr, SPL_INT(16)), SPL_INT(116));

        (void)rt_array_set(arr, 8, SPL_INT(888));
        (void)rt_array_set(arr, 16, SPL_INT(1616));
        check_true("arr_set_1_untouched",  rt_array_get(arr, 1) == SPL_INT(101),  rt_array_get(arr, 1),  SPL_INT(101));
        check_true("arr_set_2_untouched",  rt_array_get(arr, 2) == SPL_INT(102),  rt_array_get(arr, 2),  SPL_INT(102));
        check_true("arr_set_8_updated",    rt_array_get(arr, 8) == SPL_INT(888),  rt_array_get(arr, 8),  SPL_INT(888));
        check_true("arr_set_16_updated",   rt_array_get(arr, 16) == SPL_INT(1616),rt_array_get(arr, 16), SPL_INT(1616));

        (void)rt_index_set(arr, SPL_INT(8), SPL_INT(808));
        check_true("idx_set_8_updated", rt_array_get(arr, 8) == SPL_INT(808), rt_array_get(arr, 8), SPL_INT(808));

#if defined(PROBE_HAS_ARRAY_SET_TEXT)
        spl_i64 s8 = rt_string_new((spl_i64)(uintptr_t)"ok8", 3);
        (void)rt_array_set_text(arr, 8, s8);
        check_true("arr_set_text_8", str_eq_bytes(rt_array_get(arr, 8), (const uint8_t *)"ok8", 3), rt_string_len(rt_array_get(arr, 8)), 3);
        check_true("arr_set_text_1_untouched", rt_array_get(arr, 1) == SPL_INT(101), rt_array_get(arr, 1), SPL_INT(101));
#endif

#if defined(PROBE_HAS_BYTE_ARRAY_NEW_LEN)
        spl_i64 ba8 = rt_byte_array_new_len(8);
        spl_i64 ba16 = rt_byte_array_new_len(16);
        check_true("byte_arr_len_8",  rt_array_len(ba8) == 8,  rt_array_len(ba8),  8);
        check_true("byte_arr_len_16", rt_array_len(ba16) == 16, rt_array_len(ba16), 16);
#endif
    }

    if (g_failures == 0) {
        puts_raw("QEMU_UTF8_RAW_INDEX_PASS lane=");
        puts_raw(PROBE_LANE_NAME);
        puts_raw("\n");
    } else {
        puts_raw("QEMU_UTF8_RAW_INDEX_FAIL lane=");
        puts_raw(PROBE_LANE_NAME);
        puts_raw(" failures=");
        put_dec(g_failures);
        puts_raw("\n");
    }

    target_shutdown();
}
