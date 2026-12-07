/*
 * SIMD Text Dispatch — shared header for runtime_simd_*.c files
 *
 * Provides:
 *   - CPU feature detection (cpuid for x86_64, getauxval for ARM)
 *   - SimdTextDispatch function-pointer table
 *   - Platform detection macros (SSE2/AVX2/NEON)
 *   - RtCoreString typedef + tag helpers (duplicated from runtime_native.c
 *     so each TU gets its own static-inline copy without symbol conflicts)
 *
 * Build: cc -c -fPIC -O2 -std=gnu11 -I. file.c
 */

#ifndef RUNTIME_SIMD_DISPATCH_H
#define RUNTIME_SIMD_DISPATCH_H

#include <stdint.h>
#include <stddef.h>

int64_t rt_parser_mask_call_u8x32(int64_t function_address,
                                  int64_t source_address,
                                  int64_t first, int64_t second);
int64_t rt_parser_lexical_mask_call_u8x32(int64_t function_address,
                                          int64_t source_address,
                                          int64_t needle);
#include <stdbool.h>
#if !defined(SIMPLE_SIMD_ENGINE2D_FREESTANDING)
#  include <string.h>
#endif

/* ================================================================
 * ML-KEM native SIMD NTT — kernel entry points
 * ================================================================
 * Defined in runtime_simd_dispatch.c. These MUST be declared before use:
 * rt_mlkem_ntt_simd_batch returns a 64-bit pointer, so an implicit
 * declaration makes C default it to `int`, and the caller truncates the
 * returned pointer to 32 bits (gcc emits `cltq`) — the dereference then
 * segfaults. See the header note in
 * scripts/check/build-mlkem-simd-c-lane.shs.
 */

#ifndef SPL_ARRAY_FWD_DECLARED
#define SPL_ARRAY_FWD_DECLARED
typedef struct SplArray SplArray;
#endif

SplArray* rt_mlkem_ntt_simd_batch(SplArray* coefficients, bool inverse);
int64_t   rt_mlkem_ntt_simd_backend(void); /* 0=none, 1=AVX2, 2=NEON, 3=RVV */
int64_t   rt_mlkem_ntt_simd_hits(void);
int64_t   rt_mlkem_ntt_simd_observed_rvv_vlen_bits(void);
int64_t   rt_mlkem_ntt_simd_reset(void);
int64_t   rt_mlkem_modq_avx2_selfcheck(void);

/* ================================================================
 * Platform Detection Macros
 * ================================================================ */

/* x86_64 SSE2 — guaranteed on all x86-64 */
#if defined(__x86_64__) || defined(_M_X64)
#  define SIMD_HAS_X86 1
#  define SIMD_HAS_SSE2 1
#else
#  define SIMD_HAS_X86 0
#  define SIMD_HAS_SSE2 0
#endif

/* x86_64 AVX2 — runtime-detected via cpuid */
/* SIMPLE_RUNTIME_DISABLE_AVX2 is a build-only test override that excludes
 * AVX2 code. SIMPLE_RUNTIME_FORCE_NO_AVX2 keeps AVX2 code compiled but disables
 * its runtime selection. */
#if (defined(__x86_64__) || defined(_M_X64)) && \
    !(defined(__clang__) && defined(_MSC_VER)) && \
    !defined(SIMPLE_RUNTIME_DISABLE_AVX2)
#  define SIMD_CAN_AVX2 1
#else
/* clang-cl (__clang__ AND _MSC_VER) is excluded deliberately.
 *
 * The AVX2 routines rely on per-function `__attribute__((target("avx2")))` so
 * the rest of the translation unit stays at the baseline ISA and
 * `simd_detect_avx2()` chooses at runtime. Under -fms-compatibility clang-cl
 * does not honour that attribute for enabling intrinsics, so the AVX2 bodies
 * fail to compile: `use of undeclared identifier '__m256i'`
 * (runtime_simd_utf8.c) and `unknown type name '__m256i'`
 * (runtime_simd_dispatch.c).
 *
 * `/arch:AVX2` would fix the compile and is NOT used: it licenses the compiler
 * to emit AVX2 anywhere in the TU, including the scalar fallbacks that exist
 * precisely for CPUs without AVX2, converting a clean runtime-dispatch design
 * into a crash on pre-Haswell hardware.
 *
 * Real MSVC cl.exe is NOT excluded -- it permits AVX2 intrinsics irrespective
 * of /arch -- and neither is the GNU-driver clang, which honours the attribute.
 * Only the clang-cl combination is affected.
 *
 * Cost: Windows MSVC-lane builds take the scalar UTF-8 paths
 * (scalar_utf8_count_codepoints / _validate / _find_invalid). Correct, slower.
 * Recorded rather than silently accepted:
 * doc/08_tracking/bug/windows_clang_cl_avx2_target_attribute_2026-08-31.md
 */
#  define SIMD_CAN_AVX2 0
#endif

/* x86_64 AVX-512 — runtime-detected via cpuid + XCR0 (0xE6) */
#if (defined(__x86_64__) || defined(_M_X64)) && \
    !(defined(__clang__) && defined(_MSC_VER)) && \
    !defined(SIMPLE_RUNTIME_DISABLE_AVX2) && \
    !defined(SIMPLE_RUNTIME_DISABLE_AVX512)
#  define SIMD_CAN_AVX512 1
#else
#  define SIMD_CAN_AVX512 0
#endif

/* ARM NEON — compile-time on aarch64, runtime on armv7 */
#if defined(__aarch64__) || defined(_M_ARM64)
#  define SIMD_HAS_NEON 1
#elif defined(__ARM_NEON) || defined(__ARM_NEON__)
#  define SIMD_HAS_NEON 1
#else
#  define SIMD_HAS_NEON 0
#endif

/* ================================================================
 * CPU Feature Detection
 * ================================================================ */

/* AVX-512 execution needs the OS to preserve XMM, YMM, opmask, ZMM_hi256,
 * and hi16_ZMM state.  Keep this pure predicate shared with the native
 * selfcheck so each missing prerequisite can be tested without executing
 * XGETBV on a host where that instruction is not enabled. */
static inline bool simd_x86_avx512_os_state_usable_from_raw(
        uint32_t cpuid_leaf1_ecx, uint64_t xcr0) {
    const uint32_t xsave_osxsave = (1U << 26) | (1U << 27);
    const uint64_t xmm_ymm_opmask_zmm = UINT64_C(0xE6);
    return (cpuid_leaf1_ecx & xsave_osxsave) == xsave_osxsave &&
           (xcr0 & xmm_ymm_opmask_zmm) == xmm_ymm_opmask_zmm;
}

/* Stateless AVX-512 feature bits: bit 0 = AVX-512F, bit 1 = AVX-512BW,
 * bit 2 = AVX-512DQ+CD+VL. Kept separate from simd_x86_features_from_raw
 * so existing 3-bit query contracts stay unchanged. */
static inline unsigned simd_x86_avx512_features_from_raw(
        uint32_t max_leaf, uint32_t leaf1_ecx, uint32_t leaf7_ebx, uint64_t xcr0) {
    if (max_leaf < 7) return 0;
    if ((leaf1_ecx & (1U << 28)) == 0) return 0; /* AVX */
    if (!simd_x86_avx512_os_state_usable_from_raw(leaf1_ecx, xcr0)) return 0;
    if ((leaf7_ebx & (1U << 16)) == 0) return 0; /* AVX512F */
    unsigned features = 1U;
    if ((leaf7_ebx & (1U << 30)) != 0) features |= 2U; /* AVX512BW */
    const uint32_t dq_cd_vl = (1U << 17) | (1U << 28) | (1U << 31);
    if ((leaf7_ebx & dq_cd_vl) == dq_cd_vl) features |= 4U;
    return features;
}

#if SIMD_HAS_X86 || defined(__i386__)
/* _MSC_VER FIRST: clang-cl defines __clang__ *and* _MSC_VER, so testing the
 * GNU branch first pulled in GCC's <cpuid.h>, whose 5-argument `__cpuid` macro
 * then collided with the 2-argument `__cpuid` function that MSVC's <intrin.h>
 * declares ("too few arguments provided to function-like macro invocation").
 * runtime_native.c's own cpuid guard already orders these correctly; this one
 * did not. On GCC/real-clang _MSC_VER is never defined, so those builds are
 * byte-identical. */
#  if defined(_MSC_VER)
#    include <intrin.h>
#  elif defined(__GNUC__) || defined(__clang__)
#    include <cpuid.h>
#  endif
#endif

#if defined(__linux__) && (defined(__arm__) || defined(__aarch64__))
#  include <sys/auxv.h>
#  ifndef HWCAP_NEON
#    define HWCAP_NEON (1 << 12)
#  endif
#endif

/* Stateless usable-feature bits, independent of compiled kernel policy.
 * Leaf availability and OS-owned state are part of the public query ABI. */
static inline unsigned simd_x86_features_from_raw(uint32_t max_leaf,
        uint32_t leaf1_ecx, uint32_t leaf1_edx, uint32_t leaf7_ebx,
        uint64_t xcr0) {
    if (max_leaf < 1) return 0;
    unsigned features = (leaf1_edx & (1U << 25)) ? 1U : 0U;
    const uint32_t avx_state = (1U << 26) | (1U << 27) | (1U << 28);
    if ((leaf1_ecx & avx_state) == avx_state && (xcr0 & 6U) == 6U) {
        features |= 2U;
        if (max_leaf >= 7 && (leaf7_ebx & (1U << 5))) features |= 4U;
    }
    return features;
}

#if (defined(__x86_64__) || defined(__i386__)) && \
        (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
static inline unsigned simd_gnu_x86_usable_features(void) {
    const unsigned max_leaf = __get_cpuid_max(0, NULL);
    unsigned eax = 0, ebx = 0, ecx = 0, edx = 0;
    if (max_leaf < 1 || !__get_cpuid(1, &eax, &ebx, &ecx, &edx)) return 0;
    const unsigned leaf1_ecx = ecx, leaf1_edx = edx;
    const unsigned avx_state = (1U << 26) | (1U << 27) | (1U << 28);
    uint64_t xcr0 = 0;
    /* Never execute XGETBV until hardware and OSXSAVE admit the instruction. */
    if ((leaf1_ecx & avx_state) == avx_state) {
        unsigned lo = 0, hi = 0;
        __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
        xcr0 = ((uint64_t)hi << 32) | lo;
    }
    unsigned leaf7_ebx = 0;
    if (max_leaf >= 7 && __get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx))
        leaf7_ebx = ebx;
    return simd_x86_features_from_raw(max_leaf, leaf1_ecx, leaf1_edx, leaf7_ebx, xcr0);
}

static inline unsigned simd_gnu_x86_avx512_features(void) {
    const unsigned max_leaf = __get_cpuid_max(0, NULL);
    unsigned eax = 0, ebx = 0, ecx = 0, edx = 0;
    if (max_leaf < 7 || !__get_cpuid(1, &eax, &ebx, &ecx, &edx)) return 0;
    const unsigned leaf1_ecx = ecx;
    const unsigned avx_state = (1U << 26) | (1U << 27) | (1U << 28);
    if ((leaf1_ecx & avx_state) != avx_state) return 0;
    unsigned lo = 0, hi = 0;
    __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
    const uint64_t xcr0 = ((uint64_t)hi << 32) | lo;
    unsigned leaf7_ebx = 0;
    if (__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx))
        leaf7_ebx = ebx;
    return simd_x86_avx512_features_from_raw(max_leaf, leaf1_ecx, leaf7_ebx, xcr0);
}
#endif

static inline int simd_detect_avx2(void) {
#if defined(SIMPLE_RUNTIME_FORCE_NO_AVX2)
    return 0;
#elif SIMD_CAN_AVX2
#  if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
    return (simd_gnu_x86_usable_features() & 4U) != 0;
#  elif defined(_MSC_VER)
    int info[4];
    __cpuid(info, 1);
    if (!(info[2] & (1 << 27)) || !(info[2] & (1 << 28))) return 0;
    if ((_xgetbv(0) & 0x6) != 0x6) return 0;
    __cpuidex(info, 7, 0);
    return (info[1] & (1 << 5)) ? 1 : 0;
#  else
    return 0;
#  endif
#else
    return 0;
#endif
}

static inline unsigned simd_detect_avx512_bits(void) {
#if defined(SIMPLE_RUNTIME_FORCE_NO_AVX512) || defined(SIMPLE_RUNTIME_FORCE_NO_X86_XSTATE)
    return 0;
#elif SIMD_CAN_AVX512
#  if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
    return simd_gnu_x86_avx512_features();
#  elif defined(_MSC_VER)
    int info[4];
    __cpuid(info, 0);
    const uint32_t max_leaf = (uint32_t)info[0];
    if (max_leaf < 7) return 0;
    __cpuid(info, 1);
    const uint32_t leaf1_ecx = (uint32_t)info[2];
    const uint32_t avx_state = (1U << 26) | (1U << 27) | (1U << 28);
    if ((leaf1_ecx & avx_state) != avx_state) return 0;
    const uint64_t xcr0 = (uint64_t)_xgetbv(0);
    __cpuidex(info, 7, 0);
    return simd_x86_avx512_features_from_raw(max_leaf, leaf1_ecx, (uint32_t)info[1], xcr0);
#  else
    return 0;
#  endif
#else
    return 0;
#endif
}

static inline int simd_detect_avx512f(void) {
    return (simd_detect_avx512_bits() & 1U) != 0;
}

static inline int simd_detect_avx512bw(void) {
    return (simd_detect_avx512_bits() & 3U) == 3U;
}

static inline int simd_detect_neon(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return 1; /* NEON is mandatory on aarch64 */
#elif defined(__linux__) && defined(__arm__)
    unsigned long hwcap = getauxval(AT_HWCAP);
    return (hwcap & HWCAP_NEON) ? 1 : 0;
#else
    return 0;
#endif
}

/* ================================================================
 * RtCoreString — duplicated from runtime_native.c for TU isolation
 * ================================================================ */

#define RT_VALUE_TAG_MASK_SIMD       0x7ULL
#define RT_VALUE_TAG_HEAP_SIMD       0x1ULL
#define RT_VALUE_HEAP_STRING_SIMD    0x53545231U

typedef struct RtCoreStringSimd {
    uint32_t kind;
    uint32_t reserved;
    uint64_t len;
    char data[];
} RtCoreStringSimd;

static inline RtCoreStringSimd* simd_as_string(int64_t value) {
    if ((((uint64_t)value) & RT_VALUE_TAG_MASK_SIMD) != RT_VALUE_TAG_HEAP_SIMD)
        return NULL;
    RtCoreStringSimd* s = (RtCoreStringSimd*)(uintptr_t)(((uint64_t)value) & ~RT_VALUE_TAG_MASK_SIMD);
    if (!s || s->kind != RT_VALUE_HEAP_STRING_SIMD) return NULL;
    return s;
}

/* ================================================================
 * Reserved-Word Cache Bit Layout (shared contract, all runtime TUs)
 *
 * The low nibble of `reserved` is owned by RT_CORE_STRING_FLAG_*
 * (SHARED=1, TRANSIENT=2, SESSION=4, ASCII=8), read and mutated with
 * atomics; cache bits MUST NOT overlap them. The previous layout stored
 * the cp count in bits [29:0], which collided with the flag bits: a
 * cached count of 8 set the ASCII memo on a non-ASCII string, flag bits
 * 1/2/4 corrupted the count, and a cache write (r &= ~mask) cleared the
 * SHARED/TRANSIENT/SESSION flags. See doc/08_tracking/bug/
 * rt_text_slice_cp_index_quadratic_scv_prime_hang_2026-11-12.md.
 *
 *   Bit  3       = all-ASCII memo (== RT_CORE_STRING_FLAG_ASCII;
 *                  positive-only: set once a scan proves all-ASCII)
 *   Bit 30       = cp-count-valid
 *   Bits [29:4]  = codepoint count, 26 bits (max 67,108,863 codepoints,
 *                  ~256 MiB of 4-byte UTF-8). Strings at/above the cap
 *                  simply never cache; they keep the pre-fix O(n) cost.
 * ================================================================ */

#define RT_STR_RESERVED_ASCII_MEMO    (1U << 3)
#define RT_STR_CACHE_CP_VALID         (1U << 30)
#define RT_STR_CACHE_CP_SHIFT         4
#define RT_STR_CACHE_CP_FIELD         (0x3FFFFFFU << RT_STR_CACHE_CP_SHIFT)
#define RT_STR_CACHE_CP_MAX           0x3FFFFFFU  /* 67,108,863 */

/* Legacy aliases so existing call sites keep compiling with the same names. */
#define SIMD_CACHE_FLAG_IS_ASCII      RT_STR_RESERVED_ASCII_MEMO
#define SIMD_CACHE_FLAG_CPCOUNT_VALID RT_STR_CACHE_CP_VALID

/* ================================================================
 * SimdTextDispatch — function-pointer table for text operations
 * ================================================================ */

typedef struct {
    int64_t (*utf8_count_codepoints)(const uint8_t*, uint64_t);
    int     (*utf8_validate)(const uint8_t*, uint64_t);
    int64_t (*utf8_find_invalid)(const uint8_t*, uint64_t);
    int64_t (*str_search)(const uint8_t*, uint64_t, const uint8_t*, uint64_t);
    int     (*is_ascii)(const uint8_t*, uint64_t);
    void    (*to_upper_ascii)(const uint8_t*, uint8_t*, uint64_t);
    void    (*to_lower_ascii)(const uint8_t*, uint8_t*, uint64_t);
    int     (*str_equal)(const uint8_t*, uint64_t, const uint8_t*, uint64_t);
} SimdTextDispatch;

extern SimdTextDispatch g_simd_text;

void simd_text_init(void);

/* Levelled text provider route (owner: runtime_simd_utf8.c). Text SIMD runs
 * only inside the admitted per-CPU-level provider DSO; this binary keeps the
 * scalar baseline. simd_text_provider_call returns 1 and stores the result
 * when the provider ran the opcode (SIMPLE_VECTOR_TEXT_*), 0 when the caller
 * must use its scalar path. Spans shorter than SIMD_TEXT_PROVIDER_MIN_BYTES
 * stay scalar: the wire call costs more than the kernel saves there. */
#define SIMD_TEXT_PROVIDER_MIN_BYTES 64u
enum {
    SIMD_TEXT_PROVIDER_ADMITTED = 0,
    SIMD_TEXT_PROVIDER_NOT_CONFIGURED = 1,
    SIMD_TEXT_PROVIDER_PATH_DENIED = 2,
    SIMD_TEXT_PROVIDER_PIN_INVALID = 3,
    SIMD_TEXT_PROVIDER_ARTIFACT_MISSING = 4,
    SIMD_TEXT_PROVIDER_DIGEST_MISMATCH = 5,
    SIMD_TEXT_PROVIDER_LOAD_FAILED = 6,
    SIMD_TEXT_PROVIDER_DIGEST_UNSTABLE = 7,
    SIMD_TEXT_PROVIDER_SYMBOL_MISSING = 8,
    SIMD_TEXT_PROVIDER_QUERY_REFUSED = 9,
    SIMD_TEXT_PROVIDER_NO_SIMD_LEVEL = 10,
    SIMD_TEXT_PROVIDER_SELF_TEST_FAILED = 11,
    SIMD_TEXT_PROVIDER_EXE_DIR_UNKNOWN = 12
};
int simd_text_provider_call(uint32_t op, const uint8_t* a, uint64_t n,
                            const uint8_t* b, uint64_t bn, uint8_t* out,
                            int64_t* result);
/* Which route runs: admitted provider level (0 = scalar) and the reason. */
int64_t simd_text_provider_level(void);
int64_t simd_text_provider_status(void);

/* ================================================================
 * SimdCryptoDispatch — function-pointer table for crypto operations
 *
 * Scalar fallbacks initialized at startup; upgraded when AES-NI,
 * SHA-NI, PCLMULQDQ, or NEON crypto extensions are detected.
 * ================================================================ */

typedef struct {
    void (*aes_encrypt_block)(const uint8_t* in, uint8_t* out, const uint8_t* round_keys, int rounds);
    void (*aes_decrypt_block)(const uint8_t* in, uint8_t* out, const uint8_t* round_keys, int rounds);
    void (*sha256_compress)(uint32_t state[8], const uint8_t* block);
    void (*chacha20_block)(uint32_t out[16], const uint32_t in[16]);
    uint32_t (*crc32_update)(uint32_t crc, const uint8_t* data, uint64_t len);
    void (*ghash_multiply)(uint8_t* result, const uint8_t* h, const uint8_t* x);
} SimdCryptoDispatch;

extern SimdCryptoDispatch g_simd_crypto;

void simd_crypto_init(void);

/* ================================================================
 * Feature detection for crypto extensions
 * ================================================================ */

static inline int simd_detect_aesni(void) {
#if SIMD_HAS_X86
#  if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
    unsigned int eax, ebx, ecx, edx;
    if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) return 0;
    return (ecx & (1U << 25)) ? 1 : 0;
#  elif defined(_MSC_VER)
    int info[4];
    __cpuid(info, 1);
    return (info[2] & (1 << 25)) ? 1 : 0;
#  else
    return 0;
#  endif
#else
    return 0;
#endif
}

static inline int simd_detect_sha_ni(void) {
#if SIMD_HAS_X86
#  if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
    unsigned int eax, ebx, ecx, edx;
    if (!__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx)) return 0;
    return (ebx & (1U << 29)) ? 1 : 0;
#  elif defined(_MSC_VER)
    int info[4];
    __cpuidex(info, 7, 0);
    return (info[1] & (1 << 29)) ? 1 : 0;
#  else
    return 0;
#  endif
#else
    return 0;
#endif
}

static inline int simd_detect_pclmulqdq(void) {
#if SIMD_HAS_X86
#  if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
    unsigned int eax, ebx, ecx, edx;
    if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) return 0;
    return (ecx & (1U << 1)) ? 1 : 0;
#  elif defined(_MSC_VER)
    int info[4];
    __cpuid(info, 1);
    return (info[2] & (1 << 1)) ? 1 : 0;
#  else
    return 0;
#  endif
#else
    return 0;
#endif
}

#endif /* RUNTIME_SIMD_DISPATCH_H */
