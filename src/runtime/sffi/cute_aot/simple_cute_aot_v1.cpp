// Optional fixed 5x3x1 CuTe producer under the existing signed Tile AOT ABI.
#include "../cutlass_aot/simple_cutlass_aot_relu_v1.h"

#include <cuda.h>
#include "cute_kernel_symbols.h"
#include <cuda_runtime_api.h>

static_assert(sizeof(void *) == sizeof(uint64_t));
static_assert(sizeof(uint16_t) == 2 && alignof(uint16_t) == 2);
static_assert(sizeof(float) == 4 && alignof(float) == 4);
static_assert(sizeof(SimpleCutlassGemmV1) == 72);
static_assert(sizeof(SimpleCutlassSubmitV1) == 40);
static_assert(sizeof(SimpleCutlassGemmResultV1) == 32);

extern "C" void SIMPLE_CUTE_PLAIN_ENTRY(const uint16_t *, const uint16_t *, float *);
extern "C" void SIMPLE_CUTE_RELU_ENTRY(const uint16_t *, const uint16_t *, float *);

namespace {

constexpr unsigned int threads_per_block = 128;
constexpr uint32_t rows = 5;
constexpr uint32_t cols = 3;
constexpr uint32_t inner = 1;

template <typename T>
bool is_v1(const T *record) {
    return record && record->struct_size == sizeof(T) &&
        record->abi_version == SIMPLE_CUTLASS_AOT_ABI_V1;
}

int32_t finish(SimpleCutlassGemmResultV1 *result, int32_t status) {
    result->status = status;
    return status;
}

bool contains_span(uint64_t address, uint64_t capacity, uint64_t bytes) {
    return address != 0 && bytes <= capacity && capacity <= UINT64_MAX - address;
}

bool overlaps(uint64_t a, uint64_t a_bytes, uint64_t b, uint64_t b_bytes) {
    return a < b + b_bytes && b < a + a_bytes;
}

int32_t inspect(const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    if (!is_v1(result)) return SIMPLE_CUTLASS_BAD_ABI;
    result->cutlass_status = 0;
    result->cuda_driver_status = CUDA_SUCCESS;
    result->phase = SIMPLE_CUTLASS_PRE_SUBMISSION;
    result->workspace_bytes = 0;
    if (!is_v1(gemm)) return finish(result, SIMPLE_CUTLASS_BAD_ABI);
    if (gemm->reserved || gemm->m != rows || gemm->n != cols || gemm->k != inner)
        return finish(result, SIMPLE_CUTLASS_BAD_DESCRIPTOR);

    constexpr uint64_t a_bytes = rows * inner * sizeof(uint16_t);
    constexpr uint64_t b_bytes = inner * cols * sizeof(uint16_t);
    constexpr uint64_t d_bytes = rows * cols * sizeof(float);
    if (!contains_span(gemm->a_address, gemm->a_capacity_bytes, a_bytes) ||
        !contains_span(gemm->b_address, gemm->b_capacity_bytes, b_bytes) ||
        !contains_span(gemm->d_address, gemm->d_capacity_bytes, d_bytes) ||
        overlaps(gemm->a_address, a_bytes, gemm->d_address, d_bytes) ||
        overlaps(gemm->b_address, b_bytes, gemm->d_address, d_bytes))
        return finish(result, SIMPLE_CUTLASS_BAD_SPANS);
    if (gemm->a_address % alignof(uint16_t) || gemm->b_address % alignof(uint16_t) ||
        gemm->d_address % alignof(float))
        return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    return finish(result, SIMPLE_CUTLASS_OK);
}

int32_t submit(const void *kernel, const SimpleCutlassGemmV1 *gemm,
    const SimpleCutlassSubmitV1 *request, SimpleCutlassGemmResultV1 *result) {
    const auto inspected = inspect(gemm, result);
    if (inspected != SIMPLE_CUTLASS_OK) return inspected;
    if (!is_v1(request)) return finish(result, SIMPLE_CUTLASS_BAD_ABI);
    if (request->workspace_address || request->workspace_capacity_bytes)
        return finish(result, SIMPLE_CUTLASS_BAD_WORKSPACE);

    CUcontext current = nullptr;
    const auto current_status = cuCtxGetCurrent(&current);
    result->cuda_driver_status = current_status;
    if (current_status != CUDA_SUCCESS || !current ||
        reinterpret_cast<uint64_t>(current) != request->expected_context)
        return finish(result, SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);

    cudaStream_t stream = cudaStreamLegacy;
    if (request->stream != 0) {
        const auto explicit_stream = reinterpret_cast<CUstream>(request->stream);
        if (explicit_stream == CU_STREAM_LEGACY || explicit_stream == CU_STREAM_PER_THREAD)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
        CUcontext stream_context = nullptr;
        const auto stream_status = cuStreamGetCtx(explicit_stream, &stream_context);
        result->cuda_driver_status = stream_status;
        if (stream_status != CUDA_SUCCESS || stream_context != current)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
        stream = explicit_stream;
    }

    auto left = reinterpret_cast<const uint16_t *>(gemm->a_address);
    auto output = reinterpret_cast<float *>(gemm->d_address);
    auto right = reinterpret_cast<const uint16_t *>(gemm->b_address);
    void *args[] = {&left, &right, &output};
    result->phase = SIMPLE_CUTLASS_LAUNCH_ATTEMPTED;
    const auto launched = cudaLaunchKernel(kernel, dim3(1), dim3(threads_per_block),
        args, 0, stream);
    // The existing producer-status wire slot carries cudaError_t for CuTe.
    result->cutlass_status = int32_t(launched);
    if (launched != cudaSuccess) return finish(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    result->phase = SIMPLE_CUTLASS_ENQUEUED;
    return finish(result, SIMPLE_CUTLASS_OK);
}

} // namespace

int32_t rt_tile_aot_gemm_inspect_v1(
    const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    return inspect(gemm, result);
}

int32_t rt_tile_aot_gemm_submit_v1(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *request,
    SimpleCutlassGemmResultV1 *result) {
    return submit(reinterpret_cast<const void *>(SIMPLE_CUTE_PLAIN_ENTRY),
        gemm, request, result);
}

int32_t rt_tile_aot_gemm_relu_inspect_v1(
    const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    return inspect(gemm, result);
}

int32_t rt_tile_aot_gemm_relu_submit_v1(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *request,
    SimpleCutlassGemmResultV1 *result) {
    return submit(reinterpret_cast<const void *>(SIMPLE_CUTE_RELU_ENTRY),
        gemm, request, result);
}
