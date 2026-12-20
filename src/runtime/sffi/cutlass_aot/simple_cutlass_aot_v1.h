#ifndef SIMPLE_CUTLASS_AOT_V1_H
#define SIMPLE_CUTLASS_AOT_V1_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum { SIMPLE_CUTLASS_AOT_ABI_V1 = 1, SIMPLE_CUTLASS_MAX_DIMENSION_V1 = 32768 };
enum {
    SIMPLE_CUTLASS_OK = 0,
    SIMPLE_CUTLASS_BAD_ABI = 1,
    SIMPLE_CUTLASS_BAD_DESCRIPTOR = 2,
    SIMPLE_CUTLASS_BAD_SPANS = 3,
    SIMPLE_CUTLASS_CANNOT_IMPLEMENT = 4,
    SIMPLE_CUTLASS_BAD_WORKSPACE = 5,
    SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT = 6,
    SIMPLE_CUTLASS_BAD_STREAM = 7,
    SIMPLE_CUTLASS_INITIALIZE_FAILED = 8,
    SIMPLE_CUTLASS_LAUNCH_UNCERTAIN = 9
};
enum {
    SIMPLE_CUTLASS_PRE_SUBMISSION = 0,
    SIMPLE_CUTLASS_LAUNCH_ATTEMPTED = 1,
    SIMPLE_CUTLASS_ENQUEUED = 2
};

/* Private SM121 contract: compact positive row-major FP16 A/B, FP32 output
 * and accumulator, GEMM alpha=1 / beta=0, finite input, no ReLU or split-K.
 * The caller admits buffer provenance, context, generation, and ownership.
 * The plan check consumes addresses and capacities as integers only. */
typedef struct SimpleCutlassGemmV1 {
    uint32_t struct_size;
    uint32_t abi_version;
    uint32_t m;
    uint32_t n;
    uint32_t k;
    uint32_t reserved;
    uint64_t a_address;
    uint64_t b_address;
    uint64_t d_address;
    uint64_t a_capacity_bytes;
    uint64_t b_capacity_bytes;
    uint64_t d_capacity_bytes;
} SimpleCutlassGemmV1;

/* The caller activates expected_context on this thread before submit.
 * stream=0 requests that context's legacy stream. A nonzero stream must
 * be an admitted explicit CUstream from the same context. The caller keeps
 * the explicit stream, device buffers, and module alive through retirement.
 * Workspace capacity and address are zero when inspect reports no workspace. */
typedef struct SimpleCutlassSubmitV1 {
    uint32_t struct_size;
    uint32_t abi_version;
    uint64_t expected_context;
    uint64_t stream;
    uint64_t workspace_address;
    uint64_t workspace_capacity_bytes;
} SimpleCutlassSubmitV1;

typedef struct SimpleCutlassGemmResultV1 {
    uint32_t struct_size;
    uint32_t abi_version;
    int32_t status;
    int32_t cutlass_status;
    int32_t cuda_driver_status;
    uint32_t phase;
    uint64_t workspace_bytes;
} SimpleCutlassGemmResultV1;

/* Exact V1 struct sizes/version are required, including on the result input.
 * Only phase=ENQUEUED means accepted by CUDA, and neither launch phase
 * means terminal. LAUNCH_UNCERTAIN requires caller-owned unknown retirement. */
__attribute__((visibility("default")))
int32_t simple_cutlass_gemm_inspect_v1(
    const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result);

__attribute__((visibility("default")))
int32_t simple_cutlass_gemm_submit_v1(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *submit,
    SimpleCutlassGemmResultV1 *result);

#ifdef __cplusplus
}
#endif
#endif
