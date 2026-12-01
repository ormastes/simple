#include "simple_cutlass_aot_v1.h"

static int64_t inspections;
static int64_t submissions;

int32_t simple_cutlass_gemm_inspect_v1(
    const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    ++inspections;
    if (gemm->struct_size != sizeof(*gemm) ||
        gemm->abi_version != SIMPLE_CUTLASS_AOT_ABI_V1 ||
        gemm->m != 1 || gemm->n != 1 || gemm->k != 1 ||
        gemm->a_capacity_bytes != 4 || gemm->b_capacity_bytes != 4 ||
        gemm->d_capacity_bytes != 4 ||
        result->struct_size != sizeof(*result) ||
        result->abi_version != SIMPLE_CUTLASS_AOT_ABI_V1) {
        return SIMPLE_CUTLASS_BAD_ABI;
    }
    result->status = SIMPLE_CUTLASS_OK;
    result->phase = SIMPLE_CUTLASS_PRE_SUBMISSION;
    result->workspace_bytes = 0;
    return SIMPLE_CUTLASS_OK;
}

int32_t simple_cutlass_gemm_submit_v1(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *submit,
    SimpleCutlassGemmResultV1 *result) {
    ++submissions;
    if (submit->struct_size != sizeof(*submit) ||
        submit->abi_version != SIMPLE_CUTLASS_AOT_ABI_V1 ||
        submit->expected_context != 4 || submit->stream != 0 ||
        gemm->a_address != 1 || gemm->b_address != 2 || gemm->d_address != 3) {
        return SIMPLE_CUTLASS_BAD_ABI;
    }
    result->status = SIMPLE_CUTLASS_LAUNCH_UNCERTAIN;
    result->phase = SIMPLE_CUTLASS_LAUNCH_ATTEMPTED;
    return SIMPLE_CUTLASS_LAUNCH_UNCERTAIN;
}

int64_t fixture_tile_inspections(void) { return inspections; }
int64_t fixture_tile_submissions(void) { return submissions; }
