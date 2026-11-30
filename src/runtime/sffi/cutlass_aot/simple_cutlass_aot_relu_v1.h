#ifndef SIMPLE_CUTLASS_AOT_RELU_V1_H
#define SIMPLE_CUTLASS_AOT_RELU_V1_H

#include "simple_cutlass_aot_v1.h"

#ifdef __cplusplus
extern "C" {
#endif

/* SFFI addon with compact vector-alignment-one FP16/F32 operands. The same
 * records, reserved==0 convention, workspace and acceptance rules apply
 * to both entry pairs. The authenticated caller owns the exact-integral
 * FP32 numerical preflight and context/buffer provenance. */
__attribute__((visibility("default")))
int32_t rt_tile_aot_gemm_inspect_v1(
    const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result);

__attribute__((visibility("default")))
int32_t rt_tile_aot_gemm_submit_v1(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *submit,
    SimpleCutlassGemmResultV1 *result);

__attribute__((visibility("default")))
int32_t rt_tile_aot_gemm_relu_inspect_v1(
    const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result);

__attribute__((visibility("default")))
int32_t rt_tile_aot_gemm_relu_submit_v1(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *submit,
    SimpleCutlassGemmResultV1 *result);

#ifdef __cplusplus
}
#endif
#endif
