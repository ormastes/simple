// Run against the actual TileLang addon. Executable-exported CUDA functions
// replace only the driver's context queries and the runtime kernel launch.
#include <cstring>
#include <array>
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
constexpr unsigned tile_rows = 32;
unsigned expected_m = 7, expected_n = 11, expected_k = 13;
bool expected_aligned = false;
uintptr_t expected_a = 0x10000, expected_b = 0x20000, expected_d = 0x30000;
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
    bad_launch |= !kernel || grid.x != (expected_n + 63) / 64 ||
        grid.y != (expected_m + tile_rows - 1) / tile_rows || grid.z != 1 ||
        block.x != 128 || block.y != 1 || block.z != 1 ||
        shared != 64 * (tile_rows + 64) * (expected_aligned ? 3 : 1) ||
        !active_result || active_result->phase != SIMPLE_CUTLASS_LAUNCH_ATTEMPTED ||
        address_arg(args[0]) != expected_a || address_arg(args[1]) != expected_d ||
        address_arg(args[2]) != expected_b;
    if (!expected_aligned)
        bad_launch |= *static_cast<unsigned *>(args[3]) != expected_n ||
            *static_cast<unsigned *>(args[4]) != expected_k || *static_cast<unsigned *>(args[5]) != expected_m;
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
    REQUIRE(!dlsym(image, "ordered_tile_kernel") && !dlsym(image, "tilelang_ordered_plain_kernel"));

    const SimpleCutlassGemmV1 gemm = {
        sizeof(gemm), SIMPLE_CUTLASS_AOT_ABI_V1, 7, 11, 13, 0,
        0x10000, 0x20000, 0x30000, 182, 286, 308,
    };
    SimpleCutlassSubmitV1 request = {
        sizeof(request), SIMPLE_CUTLASS_AOT_ABI_V1,
        reinterpret_cast<uint64_t>(context), 0, 0, 0,
    };
    SimpleCutlassGemmResultV1 result = {};
    result.struct_size = sizeof(result);
    result.abi_version = SIMPLE_CUTLASS_AOT_ABI_V1;
    active_result = &result;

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
    const auto odd_relu = seen_kernel;
    launch_status = cudaSuccess;
    expected_a = 0x100000;
    expected_b = 0x500000;
    expected_d = 0x900000;
    expected_aligned = true;
    const void *previous_plain = plain_kernel;
    const void *previous_relu = odd_relu;
    for (unsigned side : std::array{128u, 256u, 512u, 1024u}) {
        expected_m = expected_n = expected_k = side;
        auto aligned = gemm;
        aligned.m = aligned.n = aligned.k = side;
        aligned.a_capacity_bytes = aligned.b_capacity_bytes = 2 * side * side;
        aligned.d_capacity_bytes = 4 * side * side;
        aligned.a_address = expected_a;
        aligned.b_address = expected_b;
        aligned.d_address = expected_d;
        REQUIRE(plain(&aligned, &request, &result) == SIMPLE_CUTLASS_OK);
        REQUIRE(seen_kernel != previous_plain && seen_kernel != previous_relu);
        previous_plain = seen_kernel;
        REQUIRE(relu(&aligned, &request, &result) == SIMPLE_CUTLASS_OK);
        REQUIRE(seen_kernel != previous_plain && seen_kernel != previous_relu);
        previous_relu = seen_kernel;
        if (side == 1024) {
            expected_aligned = false;
            expected_a += 2;
            aligned.a_address = expected_a;
            REQUIRE(relu(&aligned, &request, &result) == SIMPLE_CUTLASS_OK);
            REQUIRE(seen_kernel == odd_relu);
        }
    }
    REQUIRE(!bad_launch && launches == 11);
    REQUIRE(dlclose(image) == 0);
    std::puts("PASS TileLang plain/ReLU launch ABI, context/stream and no-replay phase using mocked CUDA");
    return 0;
}
