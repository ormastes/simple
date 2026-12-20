/* Baseline-compiled level dispatcher for the levelled vector provider. It
 * owns simple_{bitmap,http}_kernel (what bitmap_provider.c calls) and forwards
 * to the highest admitted per-level kernel object. This TU must stay at the
 * architecture baseline: it only probes CPU/OS state and branches.
 *
 * Probe sources (no libc headers needed, so every target compiles):
 *   x86_64 any OS : CPUID + XGETBV (user-mode legal, incl. SimpleOS); macOS
 *                   enables AVX-512 state lazily, so L4 uses hw.optional sysctls
 *   aarch64       : Linux getauxval / FreeBSD elf_aux_info; macOS, Windows and
 *                   SimpleOS have mandatory NEON => L1 (SVE unprobed: scaffold)
 *   riscv64       : Linux getauxval / FreeBSD elf_aux_info 'V'; SimpleOS and
 *                   others => 0 until the kernel exports hwcaps (scaffold) */
#include "vector_level_private.h"
#include <stdatomic.h>

#if defined(_MSC_VER) && !defined(__clang__) && defined(_M_X64)
#include <intrin.h>
#elif (defined(__x86_64__) || defined(_M_X64)) && (defined(__GNUC__) || defined(__clang__))
#include <cpuid.h>
#endif

#if (defined(__aarch64__) || defined(__riscv)) && defined(__linux__)
extern unsigned long getauxval(unsigned long type);
#if defined(__riscv)
extern int prctl(int option, ...);
#endif
static unsigned long hwcap(int second) { return getauxval(second ? 26 : 16); }
#define SIMPLE_VECTOR_HAVE_HWCAP 1
#elif (defined(__aarch64__) || defined(__riscv)) && defined(__FreeBSD__)
extern int elf_aux_info(int aux, void *buf, int buflen);
static unsigned long hwcap(int second) {
    unsigned long value = 0;
    return elf_aux_info(second ? 26 : 25, &value, (int)sizeof(value)) == 0 ? value : 0;
}
#define SIMPLE_VECTOR_HAVE_HWCAP 1
#endif

#if defined(__x86_64__) && defined(__APPLE__)
extern int sysctlbyname(const char *name, void *old, unsigned long *oldlen, void *nw, unsigned long nwlen);
static int darwin_flag(const char *name) {
    int value = 0;
    unsigned long size = sizeof(value);
    return sysctlbyname(name, &value, &size, 0, 0) == 0 && value != 0;
}
#endif

/* Why the admitted level is what it is (simple_vector_level_reason). Packed
 * as code (bits 0..7) | detail << 8 and stored before the level's release
 * store, so any reader that observed the level observes its reason. */
static atomic_ullong selected_reason;
#define DENY(level, code, detail) do { \
    *reason = (unsigned long long)(code) | ((unsigned long long)(detail) << 8); \
    return (level); } while (0)
/* Non-x86 details (cpu-missing / os:) — small integers, x86 features are >= 256. */
enum { A64_ASIMD = 1, A64_SVE, A64_SVE2, RV_V };
enum { OS_OSXSAVE_OFF = 1, OS_DARWIN_AVX512_OFF, OS_SVE_UNPROBED, OS_NO_HWCAP,
    OS_RVV_OFF, OS_UNSUPPORTED_ARCH };

#if defined(__x86_64__) || defined(_M_X64)
/* cpu-missing detail = (register tag << 8) | bit; named by feature_name(). */
enum { X86_C1 = 1, X86_B7 = 2, X86_CE = 3 };
#define X86_FEATURE(reg, bit) ((unsigned long long)(reg) << 8 | (bit))
static int x86_missing(unsigned int have, unsigned int need, int reg, unsigned long long *detail) {
    const unsigned int gap = need & ~have;
    if (!gap) return 0;
#if defined(_MSC_VER) && !defined(__clang__)
    unsigned long idx = 0;
    _BitScanForward(&idx, gap);
    *detail = X86_FEATURE(reg, (unsigned)idx);
#else
    *detail = X86_FEATURE(reg, (unsigned)__builtin_ctz(gap));
#endif
    return 1;
}
#endif

static int probe_level(unsigned long long *reason) {
#if (defined(__x86_64__) || defined(_M_X64)) && ((defined(__GNUC__) || defined(__clang__)) || defined(_MSC_VER))
    unsigned int a = 0, b = 0, c1 = 0, d = 0, b7 = 0, c7 = 0, ce = 0;
    unsigned long long gap = 0;
#if defined(_MSC_VER) && !defined(__clang__)
    int regs[4] = {0, 0, 0, 0};
    __cpuid(regs, 0);
    const unsigned int max_leaf = (unsigned int)regs[0];
    if (max_leaf < 1) DENY(0, SIMPLE_VECTOR_REASON_CPU_MISSING, 0);
    __cpuid(regs, 1);
    a = (unsigned int)regs[0]; b = (unsigned int)regs[1];
    c1 = (unsigned int)regs[2]; d = (unsigned int)regs[3];
    if (max_leaf >= 7) {
        __cpuidex(regs, 7, 0);
        b7 = (unsigned int)regs[1]; c7 = (unsigned int)regs[2];
    }
    __cpuid(regs, (int)0x80000000u);
    if ((unsigned int)regs[0] >= 0x80000001u) {
        __cpuid(regs, (int)0x80000001u);
        ce = (unsigned int)regs[2];
    }
#else
    if (!__get_cpuid(1, &a, &b, &c1, &d)) DENY(0, SIMPLE_VECTOR_REASON_CPU_MISSING, 0);
    if (__get_cpuid_max(0, 0) >= 7) __cpuid_count(7, 0, a, b7, c7, d);
    if (__get_cpuid_max(0x80000000u, 0) >= 0x80000001u) __cpuid(0x80000001u, a, b, ce, d);
#endif
    /* Level 1: SSE2 is architectural on x86-64. */
    const unsigned int v2_c1 = (1u << 0) | (1u << 9) | (1u << 13) | (1u << 19) | (1u << 20) | (1u << 23);
    if (x86_missing(c1, v2_c1, X86_C1, &gap) || x86_missing(ce, 1u, X86_CE, &gap))
        DENY(1, SIMPLE_VECTOR_REASON_CPU_MISSING, gap);
    /* OSXSAVE gates the xgetbv below; it mirrors CR4.OSXSAVE, an OS decision. */
    if (!(c1 & (1u << 27))) DENY(2, SIMPLE_VECTOR_REASON_OS, OS_OSXSAVE_OFF);
    /* FMA MOVBE XSAVE AVX F16C; BMI1 AVX2 BMI2; LZCNT. */
    const unsigned int v3_c1 = (1u << 12) | (1u << 22) | (1u << 26) | (1u << 28) | (1u << 29);
    const unsigned int v3_b7 = (1u << 3) | (1u << 5) | (1u << 8);
    if (x86_missing(c1, v3_c1, X86_C1, &gap) || x86_missing(b7, v3_b7, X86_B7, &gap) ||
            x86_missing(ce, 1u << 5, X86_CE, &gap))
        DENY(2, SIMPLE_VECTOR_REASON_CPU_MISSING, gap);
#if defined(_MSC_VER) && !defined(__clang__)
    const unsigned long long xcr0 = (unsigned long long)_xgetbv(0);
#else
    unsigned int xlo = 0, xhi = 0;
    __asm__ volatile("xgetbv" : "=a"(xlo), "=d"(xhi) : "c"(0));
    const unsigned long long xcr0 = ((unsigned long long)xhi << 32) | xlo;
#endif
    if ((xcr0 & 0x6u) != 0x6u) DENY(2, SIMPLE_VECTOR_REASON_XCR0, 0x6u & ~xcr0); /* XMM+YMM */
    const unsigned int v4_b7 = (1u << 16) | (1u << 17) | (1u << 28) | (1u << 30) | (1u << 31);
    if (x86_missing(b7, v4_b7, X86_B7, &gap)) DENY(3, SIMPLE_VECTOR_REASON_CPU_MISSING, gap);
#if defined(__APPLE__)
    if (!darwin_flag("hw.optional.avx512f") || !darwin_flag("hw.optional.avx512bw") ||
            !darwin_flag("hw.optional.avx512dq") || !darwin_flag("hw.optional.avx512vl") ||
            !darwin_flag("hw.optional.avx512cd"))
        DENY(3, SIMPLE_VECTOR_REASON_OS, OS_DARWIN_AVX512_OFF);
#else
    if ((xcr0 & 0xe6u) != 0xe6u) /* opmask + ZMM_Hi256 + Hi16_ZMM */
        DENY(3, SIMPLE_VECTOR_REASON_XCR0, 0xe6u & ~xcr0);
#endif
    DENY(4, SIMPLE_VECTOR_REASON_MAX, 0);
#elif defined(__aarch64__)
#if defined(SIMPLE_VECTOR_HAVE_HWCAP)
    const unsigned long h = hwcap(0), h2 = hwcap(1);
    if (!(h & (1ul << 1))) DENY(0, SIMPLE_VECTOR_REASON_CPU_MISSING, A64_ASIMD);   /* HWCAP_ASIMD */
    if (!(h & (1ul << 22))) DENY(1, SIMPLE_VECTOR_REASON_CPU_MISSING, A64_SVE);    /* HWCAP_SVE */
    if (!(h2 & (1ul << 1))) DENY(2, SIMPLE_VECTOR_REASON_CPU_MISSING, A64_SVE2);   /* HWCAP2_SVE2 */
    DENY(3, SIMPLE_VECTOR_REASON_MAX, 0);
#elif defined(__APPLE__) || defined(_WIN32) || defined(__simpleos__)
    DENY(1, SIMPLE_VECTOR_REASON_OS, OS_SVE_UNPROBED);
#else
    DENY(0, SIMPLE_VECTOR_REASON_OS, OS_NO_HWCAP);
#endif
#elif defined(__riscv) && __riscv_xlen == 64 && defined(SIMPLE_VECTOR_HAVE_HWCAP)
    if (!(hwcap(0) & (1ul << ('V' - 'A')))) DENY(0, SIMPLE_VECTOR_REASON_CPU_MISSING, RV_V);
#if defined(__linux__)
    /* Linux >= 6.5 may disable V per process: PR_RISCV_V_GET_CONTROL (70),
     * current-state field 1 = OFF. Older kernels (-1) predate the control. */
    const int control = prctl(70, 0, 0, 0, 0);
    if (control >= 0 && (control & 3) == 1) DENY(0, SIMPLE_VECTOR_REASON_OS, OS_RVV_OFF);
#endif
    DENY(1, SIMPLE_VECTOR_REASON_MAX, 0);
#elif defined(__riscv) && __riscv_xlen == 64
    DENY(0, SIMPLE_VECTOR_REASON_OS, OS_NO_HWCAP);
#else
    DENY(0, SIMPLE_VECTOR_REASON_OS, OS_UNSUPPORTED_ARCH);
#endif
}

static atomic_int selected_level = -1;

int simple_vector_selected_level(void) {
    int level = atomic_load_explicit(&selected_level, memory_order_acquire);
    if (level >= 0) return level;
    unsigned long long reason = 0;
    level = probe_level(&reason);
#if defined(SIMPLE_VECTOR_FORCE_NO_AVX512) && (defined(__x86_64__) || defined(_M_X64))
    if (level > 3) { level = 3; reason = SIMPLE_VECTOR_REASON_BUILD; }
#endif
    if (level > SIMPLE_VECTOR_MAX_LEVEL) {
        level = SIMPLE_VECTOR_MAX_LEVEL;
        reason = SIMPLE_VECTOR_REASON_CAP | (unsigned long long)SIMPLE_VECTOR_MAX_LEVEL << 8;
    }
    atomic_store_explicit(&selected_reason, reason, memory_order_relaxed);
    atomic_store_explicit(&selected_level, level, memory_order_release);
    return level;
}

/* Bounded, libc-free text: keeps buf NUL-terminated within size. */
struct reason_text { char *buf; size_t size, len; };
static void put_str(struct reason_text *t, const char *s) {
    for (; *s; ++s, ++t->len)
        if (t->len + 1 < t->size) { t->buf[t->len] = *s; t->buf[t->len + 1] = 0; }
}
static void put_num(struct reason_text *t, unsigned long long v, unsigned base) {
    char digits[24], one[2] = {0, 0};
    int n = 0;
    do { digits[n++] = "0123456789abcdef"[v % base]; v /= base; } while (v);
    if (base == 16) put_str(t, "0x");
    while (n) { one[0] = digits[--n]; put_str(t, one); }
}

static const char *feature_name(unsigned long long detail) {
    switch (detail) {
#if defined(__x86_64__) || defined(_M_X64)
    case 0: return "cpuid";
    case X86_FEATURE(X86_C1, 0): return "sse3";
    case X86_FEATURE(X86_C1, 9): return "ssse3";
    case X86_FEATURE(X86_C1, 12): return "fma";
    case X86_FEATURE(X86_C1, 13): return "cx16";
    case X86_FEATURE(X86_C1, 19): return "sse4.1";
    case X86_FEATURE(X86_C1, 20): return "sse4.2";
    case X86_FEATURE(X86_C1, 22): return "movbe";
    case X86_FEATURE(X86_C1, 23): return "popcnt";
    case X86_FEATURE(X86_C1, 26): return "xsave";
    case X86_FEATURE(X86_C1, 28): return "avx";
    case X86_FEATURE(X86_C1, 29): return "f16c";
    case X86_FEATURE(X86_B7, 3): return "bmi1";
    case X86_FEATURE(X86_B7, 5): return "avx2";
    case X86_FEATURE(X86_B7, 8): return "bmi2";
    case X86_FEATURE(X86_B7, 16): return "avx512f";
    case X86_FEATURE(X86_B7, 17): return "avx512dq";
    case X86_FEATURE(X86_B7, 28): return "avx512cd";
    case X86_FEATURE(X86_B7, 30): return "avx512bw";
    case X86_FEATURE(X86_B7, 31): return "avx512vl";
    case X86_FEATURE(X86_CE, 0): return "lahf-sahf";
    case X86_FEATURE(X86_CE, 5): return "lzcnt";
#endif
    case A64_ASIMD: return "asimd";
    case A64_SVE: return "sve";
    case A64_SVE2: return "sve2";
    case RV_V: return "v";
    }
    return "unknown";
}

static const char *os_name(unsigned long long detail) {
    switch (detail) {
    case OS_OSXSAVE_OFF: return "osxsave-off";
    case OS_DARWIN_AVX512_OFF: return "darwin-avx512-sysctl-off";
    case OS_SVE_UNPROBED: return "sve-unprobed";
    case OS_NO_HWCAP: return "no-hwcap-probe";
    case OS_RVV_OFF: return "rvv-disabled-prctl";
    case OS_UNSUPPORTED_ARCH: return "unsupported-arch";
    }
    return "unknown";
}

int simple_vector_level_reason(char *buf, size_t size) {
    (void)simple_vector_selected_level();
    const unsigned long long packed = atomic_load_explicit(&selected_reason, memory_order_relaxed);
    const int code = (int)(packed & 0xffu);
    const unsigned long long detail = packed >> 8;
    struct reason_text t = { buf, buf ? size : 0, 0 };
    if (t.size) buf[0] = 0;
    switch (code) {
    case SIMPLE_VECTOR_REASON_MAX: put_str(&t, "max"); break;
    case SIMPLE_VECTOR_REASON_CPU_MISSING: put_str(&t, "cpu-missing:"); put_str(&t, feature_name(detail)); break;
    case SIMPLE_VECTOR_REASON_XCR0: put_str(&t, "xcr0:"); put_num(&t, detail, 16); break;
    case SIMPLE_VECTOR_REASON_CAP: put_str(&t, "cap:"); put_num(&t, detail, 10); break;
    case SIMPLE_VECTOR_REASON_OS: put_str(&t, "os:"); put_str(&t, os_name(detail)); break;
    case SIMPLE_VECTOR_REASON_BUILD: put_str(&t, "build:force-no-avx512"); break;
    }
    return code;
}

/* Only levels <= SIMPLE_VECTOR_MAX_LEVEL are referenced, so a capped DSO links
 * (and carries) no kernel object above its cap. */
#if defined(__x86_64__) || defined(_M_X64)
#define ARCH_LEVELS 4
#elif defined(__aarch64__)
#define ARCH_LEVELS 3
#elif defined(__riscv) && __riscv_xlen == 64
#define ARCH_LEVELS 1
#else
#define ARCH_LEVELS 0
#endif
#define HAS_LEVEL(n) (ARCH_LEVELS >= (n) && SIMPLE_VECTOR_MAX_LEVEL >= (n))
#if HAS_LEVEL(4)
#define CASE4(fn, ...) case 4: return fn##_l4(__VA_ARGS__);
#else
#define CASE4(fn, ...)
#endif
#if HAS_LEVEL(3)
#define CASE3(fn, ...) case 3: return fn##_l3(__VA_ARGS__);
#else
#define CASE3(fn, ...)
#endif
#if HAS_LEVEL(2)
#define CASE2(fn, ...) case 2: return fn##_l2(__VA_ARGS__);
#else
#define CASE2(fn, ...)
#endif
#if HAS_LEVEL(1)
#define CASE1(fn, ...) case 1: return fn##_l1(__VA_ARGS__);
#else
#define CASE1(fn, ...)
#endif
#define DISPATCH(fn, ...) switch (simple_vector_selected_level()) { \
    CASE4(fn, __VA_ARGS__) CASE3(fn, __VA_ARGS__) CASE2(fn, __VA_ARGS__) \
    CASE1(fn, __VA_ARGS__) default: return UINT64_MAX; }

uint64_t simple_bitmap_kernel(uint32_t op, const uint32_t *left,
        const uint32_t *right, uint32_t *output, size_t words) {
    (void)op; (void)left; (void)right; (void)output; (void)words;
    DISPATCH(simple_bitmap_kernel, op, left, right, output, words)
}

uint64_t simple_http_kernel(uint32_t op, const uint8_t *input, size_t bytes,
        uint8_t needle, int64_t *found) {
    (void)op; (void)input; (void)bytes; (void)needle;
    *found = -1;
    DISPATCH(simple_http_kernel, op, input, bytes, needle, found)
}
