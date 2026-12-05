#include "simple_cutlass_aot_v1.h"

#include <cuda.h>
#include <cuda_runtime.h>
#include "cutlass/gemm/device/gemm.h"

static_assert(sizeof(void *) == sizeof(uint64_t), "64-bit host required");

namespace {
// Exact operator from CUTLASS v4.3.5 unit 128x128x64_64x64x64.
using ElementOutput = float;
using ElementAccumulator = float;
using Gemm = cutlass::gemm::device::Gemm<
    cutlass::half_t, cutlass::layout::RowMajor, cutlass::half_t,
    cutlass::layout::RowMajor, ElementOutput, cutlass::layout::RowMajor,
    ElementAccumulator, cutlass::arch::OpClassTensorOp, cutlass::arch::Sm80,
    cutlass::gemm::GemmShape<128, 128, 64>,
    cutlass::gemm::GemmShape<64, 64, 64>, cutlass::gemm::GemmShape<16, 8, 16>,
    cutlass::epilogue::thread::LinearCombination<
        ElementOutput, 128 / cutlass::sizeof_bits<ElementOutput>::value,
        ElementAccumulator, ElementAccumulator>,
    cutlass::gemm::threadblock::GemmIdentityThreadblockSwizzle<>, 3>;

template <typename T>
bool is_v1(const T *value) {
    return value && value->abi_version == SIMPLE_CUTLASS_AOT_ABI_V1 &&
        value->struct_size == sizeof(T);
}

int32_t finish(SimpleCutlassGemmResultV1 *result, int32_t status) {
    result->status = status;
    return status;
}

bool within_span(uint64_t address, uint64_t capacity, uint64_t required) {
    return address != 0 && required <= capacity && capacity <= UINT64_MAX - address;
}

bool overlaps(uint64_t a, uint64_t a_length, uint64_t b, uint64_t b_length) {
    return a < b + b_length && b < a + a_length;
}

Gemm::Arguments arguments(const SimpleCutlassGemmV1 &gemm) {
    const int m = int(gemm.m), n = int(gemm.n), k = int(gemm.k);
    auto a = reinterpret_cast<const cutlass::half_t *>(gemm.a_address);
    auto b = reinterpret_cast<const cutlass::half_t *>(gemm.b_address);
    auto d = reinterpret_cast<float *>(gemm.d_address);
    return {{m, n, k}, {a, k}, {b, n}, {d, n}, {d, n}, {1.0f, 0.0f}};
}
}

int32_t simple_cutlass_gemm_inspect_v1(
    const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    if (!is_v1(result)) return SIMPLE_CUTLASS_BAD_ABI;
    result->cutlass_status = int32_t(cutlass::Status::kSuccess);
    result->cuda_driver_status = int32_t(CUDA_SUCCESS);
    result->phase = SIMPLE_CUTLASS_PRE_SUBMISSION;
    result->workspace_bytes = 0;
    if (!is_v1(gemm)) return finish(result, SIMPLE_CUTLASS_BAD_ABI);
    if (gemm->reserved || !gemm->m || !gemm->n || !gemm->k ||
        gemm->m > SIMPLE_CUTLASS_MAX_DIMENSION_V1 ||
        gemm->n > SIMPLE_CUTLASS_MAX_DIMENSION_V1 ||
        gemm->k > SIMPLE_CUTLASS_MAX_DIMENSION_V1)
        return finish(result, SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    const uint64_t a_size = uint64_t(gemm->m) * gemm->k * 2;
    const uint64_t b_size = uint64_t(gemm->k) * gemm->n * 2;
    const uint64_t d_size = uint64_t(gemm->m) * gemm->n * 4;
    if (!within_span(gemm->a_address, gemm->a_capacity_bytes, a_size) ||
        !within_span(gemm->b_address, gemm->b_capacity_bytes, b_size) ||
        !within_span(gemm->d_address, gemm->d_capacity_bytes, d_size) ||
        overlaps(gemm->d_address, d_size, gemm->a_address, a_size) ||
        overlaps(gemm->d_address, d_size, gemm->b_address, b_size))
        return finish(result, SIMPLE_CUTLASS_BAD_SPANS);
    const auto args = arguments(*gemm);
    const auto status = Gemm::can_implement(args);
    result->cutlass_status = int32_t(status);
    if (status != cutlass::Status::kSuccess)
        return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    result->workspace_bytes = Gemm::get_workspace_size(args);
    return finish(result, SIMPLE_CUTLASS_OK);
}

int32_t simple_cutlass_gemm_submit_v1(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *submit,
    SimpleCutlassGemmResultV1 *result) {
    const auto inspected = simple_cutlass_gemm_inspect_v1(gemm, result);
    if (inspected != SIMPLE_CUTLASS_OK) return inspected;
    if (!is_v1(submit)) return finish(result, SIMPLE_CUTLASS_BAD_ABI);
    if (result->workspace_bytes || submit->workspace_address || submit->workspace_capacity_bytes)
        return finish(result, SIMPLE_CUTLASS_BAD_WORKSPACE);

    CUcontext current = nullptr;
    const auto driver_status = cuCtxGetCurrent(&current);
    result->cuda_driver_status = int32_t(driver_status);
    if (driver_status != CUDA_SUCCESS || !current ||
        reinterpret_cast<uint64_t>(current) != submit->expected_context)
        return finish(result, SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);

    cudaStream_t stream = cudaStreamLegacy;
    if (submit->stream != 0) {
        const auto explicit_stream = reinterpret_cast<CUstream>(submit->stream);
        if (explicit_stream == CU_STREAM_LEGACY || explicit_stream == CU_STREAM_PER_THREAD)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
        CUcontext stream_context = nullptr;
        const auto stream_status = cuStreamGetCtx(explicit_stream, &stream_context);
        result->cuda_driver_status = int32_t(stream_status);
        if (stream_status != CUDA_SUCCESS || stream_context != current)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
        stream = explicit_stream;
    }

    Gemm op;
    const auto initialized = op.initialize(arguments(*gemm), nullptr, stream);
    result->cutlass_status = int32_t(initialized);
    if (initialized != cutlass::Status::kSuccess)
        return finish(result, SIMPLE_CUTLASS_INITIALIZE_FAILED);

    result->phase = SIMPLE_CUTLASS_LAUNCH_ATTEMPTED;
    const auto launched = op.run(stream);
    result->cutlass_status = int32_t(launched);
    if (launched != cutlass::Status::kSuccess)
        return finish(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    result->phase = SIMPLE_CUTLASS_ENQUEUED;
    return finish(result, SIMPLE_CUTLASS_OK);
}
