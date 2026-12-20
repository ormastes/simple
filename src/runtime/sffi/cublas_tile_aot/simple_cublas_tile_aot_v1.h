#ifndef SIMPLE_CUBLAS_TILE_AOT_V1_H
#define SIMPLE_CUBLAS_TILE_AOT_V1_H

#include "../cutlass_aot/simple_cutlass_aot_relu_v1.h"

#ifdef __cplusplus
extern "C" {
#endif

enum {
    SIMPLE_CUBLAS_TILE_PLAIN_V1 = 1,
    SIMPLE_CUBLAS_TILE_RELU_V1 = 2,
    SIMPLE_CUBLAS_TILE_PRIVATE_PLAIN_WORKSPACE_BYTES_V1 = 32u * 1024u * 1024u
};

typedef struct SimpleCuBlasLtPrepareV1 {
    uint32_t struct_size;
    uint32_t abi_version;
    uint32_t m;
    uint32_t n;
    uint32_t k;
    uint32_t operations;
    uint64_t expected_context;
    uint64_t stream;
} SimpleCuBlasLtPrepareV1;

/* The caller exclusively owns a live current context and stream and keeps
 * both, the child, and all accepted graph/buffer uses pinned through retire.
 * Submit accepts cuMemAlloc/cuMemAllocPitch spans owned by that context.
 * Prepare needs an idle stream outside capture, with no concurrent capture
 * or destruction by another owner. Re-prepare accepts the same ready plan;
 * a different shape or operation mask needs a successful retire first.
 *
 * workspace_bytes is caller-supplied workspace (always zero). The private
 * plain workspace uses SIMPLE_CUBLAS_TILE_PRIVATE_PLAIN_WORKSPACE_BYTES_V1.
 * The legacy cutlass_status field carries raw cublasStatus_t for this child.
 * PRE_SUBMISSION means this call enqueued no workload. */
__attribute__((visibility("default")))
int32_t rt_tile_aot_executor_prepare_v1(
    const SimpleCuBlasLtPrepareV1 *prepare, SimpleCutlassGemmResultV1 *result);

/* Optional graph path. Starts THREAD_LOCAL capture on an idle prepared
 * explicit stream after validating its live CUDA identity. Captured Tile
 * submissions must use this capture and the original owner route. The
 * caller ends capture and keeps the image, graph and live operand
 * allocations pinned through graph retirement. A failed begin never admits
 * captured work. If CUDA refuses its cleanup, keep the route pinned and
 * resolve the capture state before attempting retire. */
__attribute__((visibility("default")))
int32_t rt_tile_aot_executor_begin_capture_v1(
    const SimpleCutlassSubmitV1 *submit, SimpleCutlassGemmResultV1 *result);

/* Only call after all graph uses have been destroyed, on the original live
 * owner route. Every non-OK result retains the owner's pins. A capture or
 * pending-work refusal made before any resource release can be retried on
 * the same route once idle. A failure during destruction quarantines the
 * remaining resources: repeating a possibly effective destroy is unsafe.
 * LAUNCH_UNCERTAIN with PRE_SUBMISSION reports ambiguous cleanup here. */
__attribute__((visibility("default")))
int32_t rt_tile_aot_executor_retire_v1(
    uint64_t context, uint64_t stream, SimpleCutlassGemmResultV1 *result);

#ifdef __cplusplus
}
#endif
#endif
