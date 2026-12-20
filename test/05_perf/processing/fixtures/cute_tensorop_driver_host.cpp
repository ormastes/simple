#include "cute_tensorop_driver.hpp"

#include <cassert>
#include <cstdio>
#include <cstring>

namespace {

const auto context = reinterpret_cast<CUcontext>(0x10);
const auto stream = reinterpret_cast<CUstream>(0x20);
const auto module = reinterpret_cast<CUmodule>(0x30);
const auto function = reinterpret_cast<CUfunction>(0x40);
CUcontext current = context;
CUstreamCaptureStatus capture = CU_STREAM_CAPTURE_STATUS_NONE;
CUresult stream_query = CUDA_SUCCESS;
CUresult unload_status = CUDA_SUCCESS;
CUresult launch_status = CUDA_SUCCESS;
int optin_capacity = 66560;
int thread_capacity = 256;
bool bad_param = false;
unsigned loads = 0, unloads = 0, launches = 0;

} // namespace

extern "C" CUresult CUDAAPI cuCtxGetCurrent(CUcontext* out) { *out = current; return CUDA_SUCCESS; }
extern "C" CUresult CUDAAPI cuCtxGetDevice(CUdevice* out) { *out = 0; return CUDA_SUCCESS; }
extern "C" CUresult CUDAAPI cuStreamGetCtx(CUstream observed, CUcontext* out) {
    assert(observed == stream);
    *out = context;
    return CUDA_SUCCESS;
}
extern "C" CUresult CUDAAPI cuDeviceGetAttribute(int* out, CUdevice_attribute attr, CUdevice device) {
    assert(device == 0);
    switch (attr) {
        case CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR: *out = 12; return CUDA_SUCCESS;
        case CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR: *out = 1; return CUDA_SUCCESS;
        case CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN: *out = optin_capacity; return CUDA_SUCCESS;
        default: return CUDA_ERROR_INVALID_VALUE;
    }
}
extern "C" CUresult CUDAAPI cuModuleLoad(CUmodule* out, const char* path) {
    assert(path && *path);
    ++loads;
    *out = module;
    return CUDA_SUCCESS;
}
extern "C" CUresult CUDAAPI cuModuleGetFunction(CUfunction* out, CUmodule observed, const char* name) {
    assert(observed == module && std::strcmp(name, cute_tensorop::entry) == 0);
    *out = function;
    return CUDA_SUCCESS;
}
extern "C" CUresult CUDAAPI cuFuncGetParamInfo(CUfunction observed, std::size_t index,
                                               std::size_t* offset, std::size_t* width) {
    assert(observed == function);
    constexpr std::array<std::size_t, 4> expected_widths{8, 8, 8, 4};
    if (index >= expected_widths.size()) return CUDA_ERROR_INVALID_VALUE;
    *offset = index * 8;
    *width = bad_param && index == 3 ? 8 : expected_widths[index];
    return CUDA_SUCCESS;
}
extern "C" CUresult CUDAAPI cuFuncGetAttribute(int* out, CUfunction_attribute attr, CUfunction observed) {
    assert(observed == function);
    switch (attr) {
        case CU_FUNC_ATTRIBUTE_BINARY_VERSION: *out = 121; return CUDA_SUCCESS;
        case CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK: *out = thread_capacity; return CUDA_SUCCESS;
        case CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES: *out = 1024; return CUDA_SUCCESS;
        default: return CUDA_ERROR_INVALID_VALUE;
    }
}
extern "C" CUresult CUDAAPI cuFuncSetAttribute(CUfunction observed, CUfunction_attribute attr, int value) {
    assert(observed == function && attr == CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES && value == 65536);
    return CUDA_SUCCESS;
}
extern "C" CUresult CUDAAPI cuLaunchKernel(CUfunction observed, unsigned gx, unsigned gy, unsigned gz,
        unsigned bx, unsigned by, unsigned bz, unsigned shared, CUstream queue, void** args, void** extra) {
    assert(observed == function && queue == stream && extra == nullptr);
    assert(gx == 64 && gy == 1 && gz == 1 && bx == 128 && by == 1 && bz == 1 && shared == 65536);
    assert(*static_cast<CUdeviceptr*>(args[0]) == 0x1000);
    assert(*static_cast<CUdeviceptr*>(args[1]) == 0x2000);
    assert(*static_cast<CUdeviceptr*>(args[2]) == 0x3000);
    assert(*static_cast<unsigned*>(args[3]) == 8);
    ++launches;
    return launch_status;
}
extern "C" CUresult CUDAAPI cuStreamIsCapturing(CUstream observed, CUstreamCaptureStatus* out) {
    assert(observed == stream);
    *out = capture;
    return CUDA_SUCCESS;
}
extern "C" CUresult CUDAAPI cuStreamQuery(CUstream observed) { assert(observed == stream); return stream_query; }
extern "C" CUresult CUDAAPI cuModuleUnload(CUmodule observed) {
    assert(observed == module);
    ++unloads;
    return unload_status;
}

int main() {
    cute_tensorop::Operands captured{0x1000, 0x2000, 0x3000};
    const auto expected = captured;
    unsigned raster = 8;
    void* pointers[]{&captured[0], &captured[1], &captured[2], &raster};
    CUDA_KERNEL_NODE_PARAMS node{};
    node.kernelParams = pointers;
    assert(cute_tensorop::graph_arguments_match(node, expected));
    captured[1] = 0x4000;
    assert(!cute_tensorop::graph_arguments_match(node, expected));
    captured = expected;
    raster = 4;
    assert(!cute_tensorop::graph_arguments_match(node, expected));
    raster = 8;
    std::array<unsigned char, 28> packed{};
    std::memcpy(packed.data(), captured.data(), 24);
    std::memcpy(packed.data() + 24, &raster, sizeof(raster));
    std::size_t packed_size = packed.size();
    void* extra[]{CU_LAUNCH_PARAM_BUFFER_SIZE, &packed_size, CU_LAUNCH_PARAM_BUFFER_POINTER,
                  packed.data(), CU_LAUNCH_PARAM_END};
    node.extra = extra;
    assert(!cute_tensorop::graph_arguments_match(node, expected));
    node.kernelParams = nullptr;
    assert(cute_tensorop::graph_arguments_match(node, expected));
    packed_size = 27;
    assert(!cute_tensorop::graph_arguments_match(node, expected));
    packed_size = packed.size();
    packed[16] ^= 1;
    assert(!cute_tensorop::graph_arguments_match(node, expected));

    cute_tensorop::Kernel kernel;
    assert(kernel.launch(stream, 0x1000, 0x2000, 0x3000) == CUDA_ERROR_INVALID_VALUE);
    current = nullptr;
    assert(kernel.prepare("fixture.cubin", context, stream) == CUDA_ERROR_INVALID_CONTEXT && loads == 0);
    current = context;
    bad_param = true;
    assert(kernel.prepare("fixture.cubin", context, stream) == CUDA_ERROR_INVALID_IMAGE && unloads == 1);
    bad_param = false;
    optin_capacity = 66559;
    assert(kernel.prepare("fixture.cubin", context, stream) == CUDA_ERROR_NOT_SUPPORTED && unloads == 2);
    optin_capacity = 66560;
    assert(kernel.prepare("fixture.cubin", context, stream) == CUDA_SUCCESS && loads == 3);
    assert(kernel.launch(stream, 0x1002, 0x2000, 0x3000) == CUDA_ERROR_INVALID_VALUE && launches == 0);
    assert(kernel.launch(stream, 0x1000, 0x2000, 0x3000) == CUDA_SUCCESS && launches == 1);
    capture = CU_STREAM_CAPTURE_STATUS_ACTIVE;
    assert(kernel.launch(stream, 0x1000, 0x2000, 0x3000) == CUDA_SUCCESS && launches == 2);
    assert(kernel.close_after_drain() == CUDA_ERROR_NOT_READY && unloads == 2);
    capture = CU_STREAM_CAPTURE_STATUS_NONE;
    stream_query = CUDA_ERROR_NOT_READY;
    assert(kernel.close_after_drain() == CUDA_ERROR_NOT_READY && unloads == 2);
    stream_query = CUDA_SUCCESS;
    assert(kernel.close_after_drain() == CUDA_SUCCESS && unloads == 3);
    assert(kernel.close_after_drain() == CUDA_SUCCESS && unloads == 3);
    assert(kernel.prepare("fixture.cubin", context, stream) == CUDA_SUCCESS);
    launch_status = CUDA_ERROR_LAUNCH_FAILED;
    assert(kernel.launch(stream, 0x1000, 0x2000, 0x3000) == CUDA_ERROR_LAUNCH_FAILED && launches == 3);
    unload_status = CUDA_ERROR_UNKNOWN;
    assert(kernel.close_after_drain() == CUDA_ERROR_UNKNOWN && unloads == 4);
    assert(kernel.close_after_drain() == CUDA_ERROR_UNKNOWN && unloads == 4);
    assert(kernel.launch(stream, 0x1000, 0x2000, 0x3000) == CUDA_ERROR_INVALID_VALUE && launches == 3);
    unload_status = CUDA_SUCCESS;
    thread_capacity = 127;
    cute_tensorop::Kernel constrained;
    assert(constrained.prepare("fixture.cubin", context, stream) == CUDA_ERROR_NOT_SUPPORTED && unloads == 5);
    std::puts("PASS CuTe TensorOp Driver packet, admission, capture and retirement (host mocks)");
}
