// Run against the actual fixed-shape CuTe addon. Executable-exported CUDA functions
// replace only the driver's context queries and the runtime kernel launch.
#include <cstring>
#include "simple_cutlass_aot_relu_v1.h"
#include <cuda.h>
#include <cuda_runtime_api.h>
#include <dlfcn.h>
#include <cstdio>

namespace {

const auto context = reinterpret_cast<CUcontext>(0x100);
const auto other = reinterpret_cast<CUcontext>(0x200);
const auto explicit_stream = reinterpret_cast<CUstream>(0x300);
CUcontext current = context;
CUcontext stream_context = context;
CUresult current_status = CUDA_SUCCESS;
CUresult stream_status = CUDA_SUCCESS;
cudaError_t launch_status = cudaSuccess;
cudaStream_t observed_stream = nullptr;
SimpleCutlassGemmResultV1 *active_result = nullptr;
unsigned launches = 0;
const void *seen_kernel = nullptr;
bool bad_launch = false;
uintptr_t address_arg(const void *arg) {
    uintptr_t address;
    std::memcpy(&address, arg, sizeof(address));
    return address;
}

#define REQUIRE(expr) do { \
    if (!(expr)) { std::fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #expr); return 1; } \
} while (0)

} // namespace

extern "C" CUresult CUDAAPI cuCtxGetCurrent(CUcontext *out) {
    *out = current;
    return current_status;
}

extern "C" CUresult CUDAAPI cuStreamGetCtx(CUstream stream, CUcontext *out) {
    if (stream != explicit_stream) return CUDA_ERROR_INVALID_HANDLE;
    *out = stream_context;
    return stream_status;
}

extern "C" cudaError_t CUDARTAPI cudaLaunchKernel(const void *kernel, dim3 grid, dim3 block,
    void **args, size_t shared, cudaStream_t stream) {
    ++launches;
    seen_kernel = kernel;
    observed_stream = stream;
    bad_launch |= !kernel || grid.x != 1 || grid.y != 1 || grid.z != 1 ||
        block.x != 128 || block.y != 1 || block.z != 1 || shared != 0 ||
        !active_result || active_result->phase != SIMPLE_CUTLASS_LAUNCH_ATTEMPTED ||
        address_arg(args[0]) != 0x10000 ||
        address_arg(args[1]) != 0x20000 ||
        address_arg(args[2]) != 0x30000;
    return launch_status;
}

int main(int argc, char **argv) {
    REQUIRE(argc == 2);
    void *image = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!image) std::fprintf(stderr, "%s\n", dlerror());
    REQUIRE(image);
    using Submit = decltype(&rt_tile_aot_gemm_submit_v1);
    const auto plain = reinterpret_cast<Submit>(
        dlvsym(image, "rt_tile_aot_gemm_submit_v1", "SIMPLE_TILE_AOT_1.0"));
    const auto relu = reinterpret_cast<Submit>(
        dlvsym(image, "rt_tile_aot_gemm_relu_submit_v1", "SIMPLE_TILE_AOT_1.0"));
    REQUIRE(plain && relu);
    REQUIRE(!dlsym(image, "kernel_cutlass_row_tile_kernel_tensorptrf16gmemo51_tensorptrf16gmemo31_tensorptrf32gmemo5331_0") &&
        !dlsym(image, "kernel_cutlass_row_tile_plain_kernel_tensorptrf16gmemo51_tensorptrf16gmemo31_tensorptrf32gmemo5331_0"));

    const SimpleCutlassGemmV1 gemm = {
        sizeof(gemm), SIMPLE_CUTLASS_AOT_ABI_V1, 5, 3, 1, 0,
        0x10000, 0x20000, 0x30000, 10, 6, 60,
    };
    SimpleCutlassSubmitV1 request = {
        sizeof(request), SIMPLE_CUTLASS_AOT_ABI_V1,
        reinterpret_cast<uint64_t>(context), 0, 0, 0,
    };
    SimpleCutlassGemmResultV1 result = {};
    result.struct_size = sizeof(result);
    result.abi_version = SIMPLE_CUTLASS_AOT_ABI_V1;
    active_result = &result;

    using Inspect = decltype(&rt_tile_aot_gemm_inspect_v1);
    const auto inspect_plain = reinterpret_cast<Inspect>(
        dlvsym(image, "rt_tile_aot_gemm_inspect_v1", "SIMPLE_TILE_AOT_1.0"));
    const auto inspect_relu = reinterpret_cast<Inspect>(
        dlvsym(image, "rt_tile_aot_gemm_relu_inspect_v1", "SIMPLE_TILE_AOT_1.0"));
    REQUIRE(inspect_plain && inspect_relu);
    REQUIRE(inspect_plain(&gemm, &result) == SIMPLE_CUTLASS_OK);
    REQUIRE(inspect_relu(&gemm, &result) == SIMPLE_CUTLASS_OK);
    auto narrower = gemm;
    narrower.m = 4;
    REQUIRE(inspect_plain(&narrower, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    REQUIRE(plain(&narrower, &request, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    narrower = gemm;
    narrower.n = 2;
    REQUIRE(inspect_relu(&narrower, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    REQUIRE(relu(&narrower, &request, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    narrower = gemm;
    narrower.k = 2;
    REQUIRE(inspect_plain(&narrower, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    narrower = gemm;
    narrower.d_capacity_bytes = 56;
    REQUIRE(inspect_relu(&narrower, &result) == SIMPLE_CUTLASS_BAD_SPANS);
    narrower = gemm;
    narrower.b_address |= 1;
    REQUIRE(inspect_relu(&narrower, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    narrower = gemm;
    narrower.d_address = gemm.a_address;
    REQUIRE(inspect_plain(&narrower, &result) == SIMPLE_CUTLASS_BAD_SPANS);
    auto overflowing = gemm;
    overflowing.a_capacity_bytes = UINT64_MAX;
    REQUIRE(plain(&overflowing, &request, &result) == SIMPLE_CUTLASS_BAD_SPANS);
    REQUIRE(launches == 0 && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);

    current = other;
    REQUIRE(plain(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);
    current = nullptr;
    REQUIRE(relu(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);
    current = context;
    current_status = CUDA_ERROR_NOT_INITIALIZED;
    REQUIRE(plain(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);
    REQUIRE(result.cuda_driver_status == CUDA_ERROR_NOT_INITIALIZED);
    current_status = CUDA_SUCCESS;
    request.stream = reinterpret_cast<uint64_t>(CU_STREAM_LEGACY);
    REQUIRE(plain(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    request.stream = reinterpret_cast<uint64_t>(CU_STREAM_PER_THREAD);
    REQUIRE(relu(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    request.stream = reinterpret_cast<uint64_t>(explicit_stream);
    stream_context = other;
    REQUIRE(relu(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    stream_context = context;
    stream_status = CUDA_ERROR_INVALID_HANDLE;
    REQUIRE(plain(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    REQUIRE(result.cuda_driver_status == CUDA_ERROR_INVALID_HANDLE);
    stream_status = CUDA_SUCCESS;
    REQUIRE(launches == 0 && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);

    request.stream = 0;
    REQUIRE(plain(&gemm, &request, &result) == SIMPLE_CUTLASS_OK);
    REQUIRE(launches == 1 && observed_stream == cudaStreamLegacy);
    REQUIRE(result.phase == SIMPLE_CUTLASS_ENQUEUED);
    const auto plain_kernel = seen_kernel;
    request.stream = reinterpret_cast<uint64_t>(explicit_stream);
    launch_status = cudaErrorLaunchFailure;
    REQUIRE(relu(&gemm, &request, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    REQUIRE(launches == 2 && observed_stream == explicit_stream);
    REQUIRE(result.phase == SIMPLE_CUTLASS_LAUNCH_ATTEMPTED);
    REQUIRE(result.cutlass_status == cudaErrorLaunchFailure);
    REQUIRE(seen_kernel != plain_kernel && !bad_launch && result.workspace_bytes == 0);
    REQUIRE(dlclose(image) == 0);
    std::puts("PASS CuTe fixed-shape ABI, plain/ReLU mock launches, context, stream, and no-replay phase");
    return 0;
}
