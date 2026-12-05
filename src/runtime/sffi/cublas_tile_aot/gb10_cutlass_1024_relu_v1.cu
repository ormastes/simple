#include "gb10_cutlass_1024_relu_entry.inc"
extern "C" const unsigned char _binary_gb10_cutlass_1024_relu_cubin_start[];
#include <new>
#include <type_traits>
#include "gb10_cutlass_1024_relu_operator_v1.h"
#include "gb10_cutlass_1024_relu_v1.h"

CUresult issue_fused_1024(CUfunction function, CUstream stream,
        uint64_t a, uint64_t b, uint64_t output) noexcept {
    using namespace gb10_relu1024;
    // The caller owns exact live 1024² spans and the current route.
    if (!function || !stream || !a || !b || !output || ((a | b | output) & 15))
        return CUDA_ERROR_INVALID_VALUE;
    const cutlass::gemm::GemmCoord problem{extent, extent, extent};
    const Swizzle swizzle;
    const auto tiled = swizzle.get_tiled_shape(problem, {64, 128, 32}, 1);
    const auto grid = swizzle.get_grid_shape(tiled);
    static_assert(std::is_trivially_copyable_v<Params>);
    alignas(Params) unsigned char bytes[sizeof(Params)]{};
    auto* params = new (bytes) Params(problem, tiled,
        {reinterpret_cast<Half*>(a), extent}, {reinterpret_cast<Half*>(b), extent},
        {reinterpret_cast<float*>(output), extent}, {reinterpret_cast<float*>(output), extent},
        {1.0f, 0.0f}, nullptr);
    void* args[]{params};
    return cuLaunchKernel(function, grid.x, grid.y, grid.z, lanes, 1, 1,
        shared, stream, args, nullptr);
}

CUresult simple_cutlass_1024_relu_load(CUmodule &image, CUfunction &kernel) noexcept {
    auto status = cuModuleLoadData(&image, _binary_gb10_cutlass_1024_relu_cubin_start);
    if (status != CUDA_SUCCESS) return status;
    status = cuModuleGetFunction(&kernel, image, entry);
    if (status != CUDA_SUCCESS) return status;

    int binary = 0, max_threads = 0, shared = 0, registers = 0;
    status = cuFuncGetAttribute(&binary, CU_FUNC_ATTRIBUTE_BINARY_VERSION, kernel);
    if (status != CUDA_SUCCESS) return status;
    status = cuFuncGetAttribute(&max_threads, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK, kernel);
    if (status != CUDA_SUCCESS) return status;
    status = cuFuncGetAttribute(&shared, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, kernel);
    if (status != CUDA_SUCCESS) return status;
    status = cuFuncGetAttribute(&registers, CU_FUNC_ATTRIBUTE_NUM_REGS, kernel);
    if (status != CUDA_SUCCESS) return status;
    if (binary != 121 || max_threads < int(gb10_relu1024::lanes) || shared < int(gb10_relu1024::shared) || registers != 163)
        return CUDA_ERROR_INVALID_IMAGE;

    size_t offset = 0, bytes = 0;
    status = cuFuncGetParamInfo(kernel, 0, &offset, &bytes);
    if (status != CUDA_SUCCESS) return status;
    if (offset != 0 || bytes != sizeof(gb10_relu1024::Params)) return CUDA_ERROR_INVALID_IMAGE;
    status = cuFuncGetParamInfo(kernel, 1, &offset, &bytes);
    return status == CUDA_ERROR_INVALID_VALUE ? CUDA_SUCCESS :
        status == CUDA_SUCCESS ? CUDA_ERROR_INVALID_IMAGE : status;
}
