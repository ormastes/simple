#ifndef RUNTIME_SIMD_LEXICAL_H
#define RUNTIME_SIMD_LEXICAL_H
/* Runtime-dispatched cross-ISA lexical candidate-mask span API.
 *
 * Compiled at baseline architecture ISA (-march=x86-64, -march=rv64gc,
 * -march=armv8-a). Probes CPU/OS capabilities lazily without static
 * constructors or TLS, and dispatches spans >= 64 bytes to NEON (ARM64),
 * AVX2/SSE2 (x86-64 via CPUID+XCR0), RVV (RISC-V via HWCAP+'V' + prctl),
 * or portable scalar fallback. Spans < 64 bytes bypass SIMD setup. */
#include <stdint.h>
#include <stddef.h>
#include "providers/vector/lexical_mask_kernel_private.h"

#define SIMPLE_LEXICAL_ABI_VERSION UINT64_C(1)

#ifdef __cplusplus
extern "C" {
#endif

uint64_t simple_lexical_abi_version(void);

/* Returns SIMPLE_LEX_PROVIDER_* (0=scalar, 1=sse2, 2=avx2, 3=avx512, 4=neon, 5=rvv). */
int64_t simple_lexical_provider_id(void);

/* Returns the provider ID that simple_lexical_classify_span dispatches to for
 * a span of `len` bytes (returns SIMPLE_LEX_PROVIDER_SCALAR for len < 64). */
int64_t simple_lexical_last_dispatch_provider(int64_t len);

/* Human-readable static provider name for `provider_id`. */
const char *simple_lexical_provider_name(int64_t provider_id);

/* Writes NUL-terminated diagnostic reason string (e.g. "neon", "avx2",
 * "sse2:cpu-missing:avx2") into `buf` (truncated safely to `size`) and returns
 * the full untruncated reason string length (excluding NUL). */
int64_t simple_lexical_provider_reason(char *buf, int64_t size);

/* WFFI-friendly (buf, cap, out_len) reason query for `sffi_call_i64_into_bytes`.
 * Returns simple_lexical_provider_id() on success, or -1 on invalid args. */
int64_t simple_lexical_provider_reason_bytes(char *buf, int64_t cap, int64_t *out_len);

/* Classifies `bytes[0..len)` into ceil(len/32) SimpleLexicalBlockMasksV1 records.
 * Returns the number of blocks written (>= 0) on success, or -1 on invalid args. */
int64_t simple_lexical_classify_span(
    const uint8_t *bytes,
    int64_t len,
    SimpleLexicalBlockMasksV1 *out_blocks,
    int64_t out_blocks_cap);

/* Raw integer-address entry point for spl_wffi_call_i64 callers. */
int64_t simple_lexical_classify_span_ptr(
    int64_t bytes_addr,
    int64_t len,
    int64_t out_addr,
    int64_t out_blocks_cap);

#ifdef __cplusplus
}
#endif

#endif /* RUNTIME_SIMD_LEXICAL_H */
