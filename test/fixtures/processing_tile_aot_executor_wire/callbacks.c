#include "sffi/cublas_tile_aot/simple_cublas_tile_aot_v1.h"

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#ifdef NDEBUG
#error This fixture requires native assertions.
#endif

_Static_assert(sizeof(SimpleCuBlasLtPrepareV1) == 40, "prepare packet");
_Static_assert(offsetof(SimpleCuBlasLtPrepareV1, expected_context) == 24, "context offset");
_Static_assert(offsetof(SimpleCuBlasLtPrepareV1, stream) == 32, "stream offset");
_Static_assert(sizeof(SimpleCutlassGemmResultV1) == 32, "result packet");
_Static_assert(offsetof(SimpleCutlassGemmResultV1, phase) == 20, "phase offset");

static const uint64_t context = UINT64_C(0x1234567890123456);

static void inspect_result(const SimpleCutlassGemmResultV1 *result) {
    assert(result->struct_size == sizeof(*result) && result->abi_version == 1);
    assert(result->status == -1 && result->phase == UINT32_MAX && result->workspace_bytes == 0);
    assert(result->cutlass_status == -1 && result->cuda_driver_status == -1);
}

static void reply(SimpleCutlassGemmResultV1 *result, int32_t status, uint32_t phase) {
    result->status = status;
    result->phase = phase;
    result->cutlass_status = 0;
    result->cuda_driver_status = 0;
}

static void inspect(const SimpleCuBlasLtPrepareV1 *request, const SimpleCutlassGemmResultV1 *result) {
    assert(request->struct_size == sizeof(*request) && request->abi_version == 1);
    assert(request->expected_context == context && request->stream == 0);
    inspect_result(result);
}

static int32_t plain(const SimpleCuBlasLtPrepareV1 *request, SimpleCutlassGemmResultV1 *result) {
    inspect(request, result);
    assert(request->m == 47 && request->n == 65539 && request->k == 131071);
    assert(request->operations == SIMPLE_CUBLAS_TILE_PLAIN_V1);
    reply(result, SIMPLE_CUTLASS_OK, SIMPLE_CUTLASS_PRE_SUBMISSION);
    return result->status;
}

static int32_t relu(const SimpleCuBlasLtPrepareV1 *request, SimpleCutlassGemmResultV1 *result) {
    inspect(request, result);
    assert(request->m == 61 && request->n == 8195 && request->k == 262147);
    assert(request->operations == SIMPLE_CUBLAS_TILE_RELU_V1);
    reply(result, SIMPLE_CUTLASS_INITIALIZE_FAILED, SIMPLE_CUTLASS_PRE_SUBMISSION);
    return result->status;
}

int64_t rt_fixture_tile_executor_prepare_address(int64_t mode) {
    if (mode == SIMPLE_CUBLAS_TILE_PLAIN_V1) return (int64_t)(uintptr_t)plain;
    if (mode == SIMPLE_CUBLAS_TILE_RELU_V1) return (int64_t)(uintptr_t)relu;
    return 0;
}

static int32_t retire(uint64_t expected_context, uint64_t stream, SimpleCutlassGemmResultV1 *result) {
    static unsigned calls;
    assert(expected_context == context && stream == 0);
    inspect_result(result);
    reply(result, SIMPLE_CUTLASS_OK, SIMPLE_CUTLASS_PRE_SUBMISSION);
    switch (++calls) {
    case 1:
        break;
    case 2:
        result->status = SIMPLE_CUTLASS_LAUNCH_UNCERTAIN;
        break;
    case 3:
        result->status = SIMPLE_CUTLASS_INITIALIZE_FAILED;
        return SIMPLE_CUTLASS_OK;
    case 4:
        result->workspace_bytes = 64;
        break;
    case 5:
        result->cuda_driver_status = 999;
        break;
    default:
        assert(0 && "unexpected retirement call");
    }
    return result->status;
}

int64_t rt_fixture_tile_executor_retire_address(void) {
    return (int64_t)(uintptr_t)retire;
}

static int submit_route_matches(const SimpleCutlassSubmitV1 *request) {
    return request->struct_size == sizeof(*request) && request->abi_version == 1 &&
        request->expected_context == context && request->stream == 0 &&
        request->workspace_address == 0 && request->workspace_capacity_bytes == 0;
}

int64_t rt_fixture_tile_executor_submit_route_matches(int64_t address) {
    return submit_route_matches((const SimpleCutlassSubmitV1 *)(uintptr_t)address);
}

static int32_t submit(const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *request,
        SimpleCutlassGemmResultV1 *result) {
    static unsigned calls;
    assert(gemm->struct_size == sizeof(*gemm) && gemm->abi_version == 1);
    assert(submit_route_matches(request));
    inspect_result(result);
    switch (++calls) {
    case 1:
        reply(result, SIMPLE_CUTLASS_OK, SIMPLE_CUTLASS_ENQUEUED);
        break;
    case 2:
        reply(result, SIMPLE_CUTLASS_BAD_STREAM, SIMPLE_CUTLASS_PRE_SUBMISSION);
        break;
    case 3:
        reply(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN, SIMPLE_CUTLASS_PRE_SUBMISSION);
        break;
    case 4:
        reply(result, SIMPLE_CUTLASS_OK, SIMPLE_CUTLASS_ENQUEUED);
        result->cutlass_status = 13;
        break;
    case 5:
        return SIMPLE_CUTLASS_BAD_STREAM;
    case 6:
        reply(result, SIMPLE_CUTLASS_BAD_STREAM, SIMPLE_CUTLASS_ENQUEUED);
        break;
    case 7:
        reply(result, SIMPLE_CUTLASS_OK, SIMPLE_CUTLASS_PRE_SUBMISSION);
        break;
    default:
        assert(0 && "unexpected submit call");
    }
    return result->status;
}

int64_t rt_fixture_tile_executor_submit_address(void) {
    return (int64_t)(uintptr_t)submit;
}
