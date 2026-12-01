#include "gb10_cutlass_1024_v1.h"
#include "gb10_cutlass_1024_entry.inc"

#include <cstddef>
#include <new>
#include <type_traits>
#include "cutlass/gemm/device/gemm.h"

extern "C" const unsigned char _binary_gb10_cutlass_1024_cubin_start[];

namespace {
using Half = cutlass::half_t;
using Row = cutlass::layout::RowMajor;
using Swizzle = cutlass::gemm::threadblock::GemmIdentityThreadblockSwizzle<>;
constexpr int stages = SIMPLE_CUTLASS_1024_STAGES;
static_assert(stages == 2 || stages == 3);
using Operator = cutlass::gemm::device::Gemm<
    Half, Row, Half, Row, float, Row, float,
    cutlass::arch::OpClassTensorOp, cutlass::arch::Sm80,
    cutlass::gemm::GemmShape<64, 128, 32>,
    cutlass::gemm::GemmShape<32, 64, 32>, cutlass::gemm::GemmShape<16, 8, 16>,
    cutlass::epilogue::thread::LinearCombination<float, 4, float, float>,
    Swizzle, stages, 8, 8, false>;
using Kernel = Operator::GemmKernel;
using Params = Kernel::Params;

constexpr int extent = 1024;
constexpr int shared_bytes = sizeof(Kernel::SharedStorage);
static_assert(std::is_trivially_copyable_v<Params>);
// The sole argument has size 0x170 in the exact screened cubin's KPARAM_INFO.
static_assert(sizeof(Params) == 0x170);
static_assert(Kernel::kThreadCount == 128 && shared_bytes == (stages == 2 ? 24576 : 36864));
} // namespace

CUresult simple_cutlass_1024_load(CUmodule &image, CUfunction &kernel) noexcept {
    auto status = cuModuleLoadData(&image, _binary_gb10_cutlass_1024_cubin_start);
    if (status != CUDA_SUCCESS) return status;
    status = cuModuleGetFunction(&kernel, image, gb10_cutlass_1024_entry);
    if (status != CUDA_SUCCESS) return status;
    size_t offset = 0, bytes = 0;
    status = cuFuncGetParamInfo(kernel, 0, &offset, &bytes);
    if (status != CUDA_SUCCESS) return status;
    if (offset != 0 || bytes != sizeof(Params)) return CUDA_ERROR_INVALID_IMAGE;
    status = cuFuncGetParamInfo(kernel, 1, &offset, &bytes);
    if (status != CUDA_ERROR_INVALID_VALUE)
        return status == CUDA_SUCCESS ? CUDA_ERROR_INVALID_IMAGE : status;
    int binary = 0, threads = 0, shared = 0;
    status = cuFuncGetAttribute(&binary, CU_FUNC_ATTRIBUTE_BINARY_VERSION, kernel);
    if (status != CUDA_SUCCESS) return status;
    status = cuFuncGetAttribute(&threads, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK, kernel);
    if (status != CUDA_SUCCESS) return status;
    status = cuFuncGetAttribute(&shared, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, kernel);
    if (status != CUDA_SUCCESS) return status;
    if (binary != 121 || threads < Kernel::kThreadCount || shared < shared_bytes)
        return CUDA_ERROR_INVALID_IMAGE;
    return CUDA_SUCCESS;
}

CUresult simple_cutlass_1024_issue(CUfunction kernel, CUstream stream,
        uint64_t a, uint64_t b, uint64_t out) noexcept {
    const cutlass::gemm::GemmCoord problem{extent, extent, extent};
    const Swizzle swizzle;
    const auto tiled = swizzle.get_tiled_shape(problem, {64, 128, 32}, 1);
    const auto grid = swizzle.get_grid_shape(tiled);
    alignas(Params) unsigned char parameter_storage[sizeof(Params)]{};
    auto *params = new (parameter_storage) Params(problem, tiled,
        {reinterpret_cast<Half *>(a), extent}, {reinterpret_cast<Half *>(b), extent},
        {reinterpret_cast<float *>(out), extent}, {reinterpret_cast<float *>(out), extent},
        {1.0f, 0.0f}, nullptr);
    void *arguments[] = {params};
    return cuLaunchKernel(kernel, grid.x, grid.y, grid.z, Kernel::kThreadCount, 1, 1,
        shared_bytes, stream, arguments, nullptr);
}
