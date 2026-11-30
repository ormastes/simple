#include "simple_cutlass_aot_relu_v1.h"

#include <type_traits>

#include <cuda.h>
#include <cuda_runtime.h>
#include "cutlass/epilogue/thread/linear_combination_relu.h"
#include "cutlass/gemm/device/gemm.h"

static_assert(sizeof(void *) == sizeof(uint64_t), "64-bit host required");
static_assert(sizeof(SimpleCutlassGemmV1) == 72);
static_assert(sizeof(SimpleCutlassSubmitV1) == 40);
static_assert(sizeof(SimpleCutlassGemmResultV1) == 32);

namespace {

// Use one element per access for both epilogues. Compact, odd K/N are
// handled by CUTLASS's predicated iterators, including 3x1 times 1x1.
using Plain = cutlass::epilogue::thread::LinearCombination<float, 1, float, float>;
using Relu = cutlass::epilogue::thread::LinearCombinationRelu<float, 1, float, float>;

template <bool Activate>
using Gemm = cutlass::gemm::device::Gemm<
    cutlass::half_t, cutlass::layout::RowMajor,
    cutlass::half_t, cutlass::layout::RowMajor,
    float, cutlass::layout::RowMajor, float,
    cutlass::arch::OpClassSimt, cutlass::arch::Sm80,
    cutlass::gemm::GemmShape<64, 64, 32>, cutlass::gemm::GemmShape<8, 64, 32>,
    cutlass::gemm::GemmShape<1, 1, 1>, std::conditional_t<Activate, Relu, Plain>,
    cutlass::gemm::threadblock::GemmIdentityThreadblockSwizzle<>, 2, 1, 1>;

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

template <bool Activate>
typename Gemm<Activate>::Arguments arguments(const SimpleCutlassGemmV1 &gemm) {
    const int m = int(gemm.m), n = int(gemm.n), k = int(gemm.k);
    auto a = reinterpret_cast<const cutlass::half_t *>(gemm.a_address);
    auto b = reinterpret_cast<const cutlass::half_t *>(gemm.b_address);
    auto d = reinterpret_cast<float *>(gemm.d_address);
    return {{m, n, k}, {a, k}, {b, n}, {d, n}, {d, n}, {1.0f, 0.0f}};
}

template <bool Activate>
int32_t inspect(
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
    // The raw packet accepts byte capacities but device loads still require
    // each base address to have its scalar element alignment.
    if ((gemm->a_address & 1u) || (gemm->b_address & 1u) || (gemm->d_address & 3u))
        return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    const auto args = arguments<Activate>(*gemm);
    const auto status = Gemm<Activate>::can_implement(args);
    result->cutlass_status = int32_t(status);
    if (status != cutlass::Status::kSuccess)
        return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    result->workspace_bytes = Gemm<Activate>::get_workspace_size(args);
    return finish(result, SIMPLE_CUTLASS_OK);
}

template <bool Activate>
int32_t submit(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *request,
    SimpleCutlassGemmResultV1 *result) {
    const auto inspected = inspect<Activate>(gemm, result);
    if (inspected != SIMPLE_CUTLASS_OK) return inspected;
    if (!is_v1(request)) return finish(result, SIMPLE_CUTLASS_BAD_ABI);
    if (result->workspace_bytes || request->workspace_address || request->workspace_capacity_bytes)
        return finish(result, SIMPLE_CUTLASS_BAD_WORKSPACE);

    CUcontext current = nullptr;
    const auto driver_status = cuCtxGetCurrent(&current);
    result->cuda_driver_status = int32_t(driver_status);
    if (driver_status != CUDA_SUCCESS || !current ||
        reinterpret_cast<uint64_t>(current) != request->expected_context)
        return finish(result, SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);

    cudaStream_t stream = cudaStreamLegacy;
    if (request->stream != 0) {
        const auto explicit_stream = reinterpret_cast<CUstream>(request->stream);
        if (explicit_stream == CU_STREAM_LEGACY || explicit_stream == CU_STREAM_PER_THREAD)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
        CUcontext stream_context = nullptr;
        const auto stream_status = cuStreamGetCtx(explicit_stream, &stream_context);
        result->cuda_driver_status = int32_t(stream_status);
        if (stream_status != CUDA_SUCCESS || stream_context != current)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
        stream = explicit_stream;
    }

    Gemm<Activate> op;
    const auto initialized = op.initialize(arguments<Activate>(*gemm), nullptr, stream);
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


} // namespace

int32_t rt_tile_aot_gemm_inspect_v1(
    const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    return inspect<false>(gemm, result);
}

int32_t rt_tile_aot_gemm_submit_v1(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *request,
    SimpleCutlassGemmResultV1 *result) {
    return submit<false>(gemm, request, result);
}

int32_t rt_tile_aot_gemm_relu_inspect_v1(
    const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    return inspect<true>(gemm, result);
}

int32_t rt_tile_aot_gemm_relu_submit_v1(
    const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *request,
    SimpleCutlassGemmResultV1 *result) {
    return submit<true>(gemm, request, result);
}
