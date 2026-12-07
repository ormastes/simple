/* Freestanding static Linux parity oracle for lexical candidate-mask kernels
 * and runtime dispatcher (zero libc sysroot).
 *
 * Supports x86-64 (syscall), RISC-V 64 (ecall), and AArch64 (svc #0).
 * Verifies bit-exact parity of all 9 candidate masks + byte_count + unused
 * tail-bit zeroing across lengths {0, 1, 31, 32, 33, 63, 64, 65, 513, 4096}
 * and unaligned offsets 0..31 with realistic Simple syntax and trailing
 * sentinel bytes. */
#include <stdint.h>
#include <stddef.h>
#include "../runtime_simd_lexical.h"

#if defined(__riscv) && defined(__riscv_vector)
#include <riscv_vector.h>
#endif

/* ---- Minimal freestanding Linux syscalls ---- */

static long sys_write(int fd, const void *buf, size_t count) {
#if defined(__x86_64__)
    long ret;
    __asm__ volatile(
        "syscall"
        : "=a"(ret)
        : "0"(1L), "D"((long)fd), "S"(buf), "d"(count)
        : "rcx", "r11", "memory");
    return ret;
#elif defined(__riscv)
    register long a0 __asm__("a0") = (long)fd;
    register long a1 __asm__("a1") = (long)buf;
    register long a2 __asm__("a2") = (long)count;
    register long a7 __asm__("a7") = 64L;
    __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a7) : "memory");
    return a0;
#elif defined(__aarch64__)
    register long x0 __asm__("x0") = (long)fd;
    register long x1 __asm__("x1") = (long)buf;
    register long x2 __asm__("x2") = (long)count;
    register long x8 __asm__("x8") = 64L;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x8) : "memory");
    return x0;
#else
    (void)fd; (void)buf; (void)count;
    return -1;
#endif
}

__attribute__((noreturn))
static void sys_exit(int code) {
#if defined(__x86_64__)
    __asm__ volatile(
        "syscall"
        :
        : "a"(60L), "D"((long)code)
        : "rcx", "r11", "memory");
#elif defined(__riscv)
    register long a0 __asm__("a0") = (long)code;
    register long a7 __asm__("a7") = 93L;
    __asm__ volatile("ecall" : : "r"(a0), "r"(a7));
#elif defined(__aarch64__)
    register long x0 __asm__("x0") = (long)code;
    register long x8 __asm__("x8") = 93L;
    __asm__ volatile("svc #0" : : "r"(x0), "r"(x8));
#endif
    __builtin_unreachable();
}

void *memset(void *dst, int c, size_t n) {
    uint8_t *p = (uint8_t *)dst;
    for (size_t i = 0u; i < n; ++i) p[i] = (uint8_t)c;
    return dst;
}

void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) d[i] = s[i];
    return dst;
}

static size_t fs_strlen(const char *s) {
    size_t n = 0u;
    while (s[n]) ++n;
    return n;
}

static void print_str(const char *s) {
    (void)sys_write(1, s, fs_strlen(s));
}

static void print_u64(uint64_t v) {
    char buf[24];
    size_t n = 0u;
    do {
        buf[n++] = (char)('0' + (v % 10u));
        v /= 10u;
    } while (v);
    for (size_t i = 0u; i < n / 2u; ++i) {
        char t = buf[i];
        buf[i] = buf[n - 1u - i];
        buf[n - 1u - i] = t;
    }
    (void)sys_write(1, buf, n);
}

static uint64_t g_checks = 0u;

static void fail_at(const char *msg, uint64_t ctx, uint64_t got, uint64_t want) {
    print_str("FAIL ");
    print_str(msg);
    print_str(" ctx=");
    print_u64(ctx);
    print_str(" got=");
    print_u64(got);
    print_str(" want=");
    print_u64(want);
    print_str("\n");
    sys_exit(1);
}

#define CHECK_EQ(cond, msg, ctx, got, want) \
    do { ++g_checks; if (!(cond)) fail_at((msg), (uint64_t)(ctx), (uint64_t)(got), (uint64_t)(want)); } while (0)

/* Realistic Simple syntax snippet covering strings, escapes, line/block
 * comments, CRLF, braces, all structural delimiters, and UTF-8 high bytes. */
static const uint8_t SAMPLE_SYNTAX[] =
    "fn lex_demo(x: [i64], y: text) -> {bool}:\r\n"
    "    # line comment with 'quote' and \"dq\" and {braces}\n"
    "    val s = \"esc:\\\"\\\\\\n\\t\" + 'a' + /* * / */ [1, 2]\n"
    "    /* UTF-8 high bytes: \xC3\xA9 \xF0\x9F\xA6\x80 */ (x[0]:y)\r\n";

static void fill_realistic_input(uint8_t *buf, size_t len) {
    const size_t slen = sizeof(SAMPLE_SYNTAX) - 1u;
    for (size_t i = 0u; i < len; ++i) {
        if (i < 256u) {
            /* Ensure first 256 bytes cover every 0x00..0xFF byte value interleaved
             * with realistic syntax. */
            buf[i] = (i & 1u) ? SAMPLE_SYNTAX[i % slen] : (uint8_t)i;
        } else {
            buf[i] = SAMPLE_SYNTAX[i % slen];
        }
    }
}

static void check_blocks_equal(
        const SimpleLexicalBlockMasksV1 *got,
        const SimpleLexicalBlockMasksV1 *want,
        size_t nblocks,
        uint64_t ctx) {
    for (size_t b = 0u; b < nblocks; ++b) {
        const uint64_t bctx = ctx * 1000u + (uint64_t)b;
        CHECK_EQ(got[b].byte_count == want[b].byte_count, "byte_count", bctx, got[b].byte_count, want[b].byte_count);
        CHECK_EQ(got[b].byte_count <= 32u, "byte_count_bound", bctx, got[b].byte_count, 32u);
        const uint32_t wmask = (got[b].byte_count == 32u)
            ? UINT32_C(0xFFFFFFFF)
            : ((UINT32_C(1) << got[b].byte_count) - 1u);
        CHECK_EQ(got[b].single_quote == want[b].single_quote, "single_quote", bctx, got[b].single_quote, want[b].single_quote);
        CHECK_EQ(got[b].double_quote == want[b].double_quote, "double_quote", bctx, got[b].double_quote, want[b].double_quote);
        CHECK_EQ(got[b].backslash == want[b].backslash, "backslash", bctx, got[b].backslash, want[b].backslash);
        CHECK_EQ(got[b].hash == want[b].hash, "hash", bctx, got[b].hash, want[b].hash);
        CHECK_EQ(got[b].newline == want[b].newline, "newline", bctx, got[b].newline, want[b].newline);
        CHECK_EQ(got[b].slash == want[b].slash, "slash", bctx, got[b].slash, want[b].slash);
        CHECK_EQ(got[b].star == want[b].star, "star", bctx, got[b].star, want[b].star);
        CHECK_EQ(got[b].braces == want[b].braces, "braces", bctx, got[b].braces, want[b].braces);
        CHECK_EQ(got[b].structural_delimiters == want[b].structural_delimiters,
                 "structural_delimiters", bctx, got[b].structural_delimiters, want[b].structural_delimiters);
        CHECK_EQ((got[b].braces & got[b].structural_delimiters) == got[b].braces,
                 "braces_subset", bctx, got[b].braces, got[b].structural_delimiters);
        /* Verify unused high bits in partial tail blocks are strictly zero. */
        CHECK_EQ((got[b].single_quote & wmask) == got[b].single_quote, "tail_sq", bctx, got[b].single_quote, wmask);
        CHECK_EQ((got[b].double_quote & wmask) == got[b].double_quote, "tail_dq", bctx, got[b].double_quote, wmask);
        CHECK_EQ((got[b].backslash & wmask) == got[b].backslash, "tail_bs", bctx, got[b].backslash, wmask);
        CHECK_EQ((got[b].hash & wmask) == got[b].hash, "tail_hash", bctx, got[b].hash, wmask);
        CHECK_EQ((got[b].newline & wmask) == got[b].newline, "tail_nl", bctx, got[b].newline, wmask);
        CHECK_EQ((got[b].slash & wmask) == got[b].slash, "tail_slash", bctx, got[b].slash, wmask);
        CHECK_EQ((got[b].star & wmask) == got[b].star, "tail_star", bctx, got[b].star, wmask);
        CHECK_EQ((got[b].braces & wmask) == got[b].braces, "tail_braces", bctx, got[b].braces, wmask);
        CHECK_EQ((got[b].structural_delimiters & wmask) == got[b].structural_delimiters,
                 "tail_structural", bctx, got[b].structural_delimiters, wmask);
    }
}

static uint8_t g_in_buf[4096u + 96u];
static SimpleLexicalBlockMasksV1 g_want[128];
static SimpleLexicalBlockMasksV1 g_got_kernel[128];
static SimpleLexicalBlockMasksV1 g_got_span[128];

void _start(void) {
    static const size_t LENGTHS[] = { 0u, 1u, 31u, 32u, 33u, 63u, 64u, 65u, 513u, 4096u };
    const size_t nlengths = sizeof(LENGTHS) / sizeof(LENGTHS[0]);

    /* Verify small-input bypass queries (< 64 returns scalar; >= 64 returns host provider). */
    const int64_t pid = simple_lexical_provider_id();
    CHECK_EQ(simple_lexical_abi_version() == SIMPLE_LEXICAL_ABI_VERSION, "abi_version", 0u,
             simple_lexical_abi_version(), SIMPLE_LEXICAL_ABI_VERSION);
    CHECK_EQ(simple_lexical_last_dispatch_provider(0) == SIMPLE_LEX_PROVIDER_SCALAR, "bypass_0", 0u,
             simple_lexical_last_dispatch_provider(0), SIMPLE_LEX_PROVIDER_SCALAR);
    CHECK_EQ(simple_lexical_last_dispatch_provider(63) == SIMPLE_LEX_PROVIDER_SCALAR, "bypass_63", 0u,
             simple_lexical_last_dispatch_provider(63), SIMPLE_LEX_PROVIDER_SCALAR);
    CHECK_EQ(simple_lexical_last_dispatch_provider(64) == pid, "dispatch_64", 0u,
             simple_lexical_last_dispatch_provider(64), pid);

    /* Sweep all required lengths across unaligned offsets 0..31. */
    for (size_t off = 0u; off < 32u; ++off) {
        for (size_t li = 0u; li < nlengths; ++li) {
            const size_t len = LENGTHS[li];
            const size_t nblocks = simple_lexical_block_count(len);
            /* Poison surrounding bytes with delimiters/quotes to catch any over-read. */
            memset(g_in_buf, '"', sizeof(g_in_buf));
            if (len > 0u) {
                fill_realistic_input(g_in_buf + off, len);
            }
            const uint8_t *src = (len == 0u) ? (const uint8_t *)0 : (g_in_buf + off);

            memset(g_want, 0xA5, sizeof(g_want));
            memset(g_got_kernel, 0x5A, sizeof(g_got_kernel));
            memset(g_got_span, 0x3C, sizeof(g_got_span));

            const int rc_sc = simple_lexical_classify_scalar(src, len, g_want, 128u);
#if !defined(SIMPLE_LEXICAL_LEVELLED)
            const int rc_kn = simple_lexical_classify_kernel(src, len, g_got_kernel, 128u);
#endif
            const int64_t rc_sp = simple_lexical_classify_span(
                src, (int64_t)len, g_got_span, 128);

            const uint64_t ctx = (uint64_t)off * 100000u + (uint64_t)len;
            CHECK_EQ(rc_sc == 0, "rc_scalar", ctx, (uint64_t)rc_sc, 0u);
#if !defined(SIMPLE_LEXICAL_LEVELLED)
            CHECK_EQ(rc_kn == 0, "rc_kernel", ctx, (uint64_t)rc_kn, 0u);
#endif
            CHECK_EQ(rc_sp == (int64_t)nblocks, "rc_span", ctx, (uint64_t)rc_sp, nblocks);

#if !defined(SIMPLE_LEXICAL_LEVELLED)
            check_blocks_equal(g_got_kernel, g_want, nblocks, ctx * 2u);
#endif
            check_blocks_equal(g_got_span, g_want, nblocks, ctx * 2u + 1u);
        }
    }

    char reason[64];
    (void)simple_lexical_provider_reason(reason, (int64_t)sizeof(reason));

    print_str("SIMD_LEX_QEMU_PARITY=pass");
#if defined(__x86_64__)
    print_str(" arch=x86_64");
#elif defined(__riscv)
    print_str(" arch=riscv64");
#elif defined(__aarch64__)
    print_str(" arch=aarch64");
#endif
    print_str(" provider=");
    print_str(simple_lexical_provider_name(pid));
    print_str(" reason=");
    print_str(reason);
    print_str(" kernel_provider=");
    print_str(simple_lexical_provider_name((int64_t)simple_lexical_kernel_provider_id()));
#if defined(__riscv) && defined(__riscv_vector)
    print_str(" vlmax_e8=");
    print_u64((uint64_t)__riscv_vsetvlmax_e8m1());
#endif
    print_str(" checks=");
    print_u64(g_checks);
    print_str("\n");
    sys_exit(0);
}
