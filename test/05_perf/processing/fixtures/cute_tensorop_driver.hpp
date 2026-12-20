// Test-only CUDA Driver owner for the pinned CuTe DSL 4.4.1 1024³ artifact.
#pragma once

#include <cuda.h>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <utility>

namespace cute_tensorop {

inline constexpr unsigned side = 1024;
inline constexpr unsigned grid = 64;
inline constexpr unsigned lanes = 128;
inline constexpr unsigned shared = 65536;
inline constexpr unsigned raster_factor = 8;
inline constexpr std::array<std::size_t, 4> argument_widths{8, 8, 8, 4};
using Operands = std::array<CUdeviceptr, 3>;
inline constexpr char entry[] =
    "kernel_cutlass_kernel_tensorop_gemmTensorOpGemm_object_at__"
    "tensorptrf16gmemalign16o102410241102410_tensorptrf16gmemalign16o102410241110240_"
    "tensorptrf32gmemalign16o102410241102410_S233o0o8_0";

inline bool graph_arguments_match(const CUDA_KERNEL_NODE_PARAMS& node, const Operands& expected) {
    Operands actual{};
    unsigned raster{};
    static_assert(sizeof(CUdeviceptr) == 8 && sizeof(unsigned) == 4);
    if (node.kernelParams && !node.extra) {
        for (std::size_t index = 0; index < actual.size(); ++index) {
            if (!node.kernelParams[index]) return false;
            std::memcpy(&actual[index], node.kernelParams[index], sizeof(CUdeviceptr));
        }
        if (!node.kernelParams[3]) return false;
        std::memcpy(&raster, node.kernelParams[3], sizeof(raster));
    } else if (node.extra && !node.kernelParams) {
        const void* buffer = nullptr;
        const void* size = nullptr;
        for (std::size_t index = 0; index < 4; index += 2) {
            if (node.extra[index] == CU_LAUNCH_PARAM_BUFFER_POINTER && !buffer)
                buffer = node.extra[index + 1];
            else if (node.extra[index] == CU_LAUNCH_PARAM_BUFFER_SIZE && !size)
                size = node.extra[index + 1];
            else return false;
        }
        if (node.extra[4] != CU_LAUNCH_PARAM_END || !buffer || !size) return false;
        std::size_t bytes{};
        std::memcpy(&bytes, size, sizeof(bytes));
        if (bytes < 24 + sizeof(raster)) return false;
        std::memcpy(actual.data(), buffer, 24);
        std::memcpy(&raster, static_cast<const unsigned char*>(buffer) + 24, sizeof(raster));
    } else return false;
    return actual == expected && raster == raster_factor;
}

class Kernel {
    CUmodule module_{};
    CUfunction function_{};
    CUcontext context_{};
    CUstream stream_{};
    CUresult unload_failure_ = CUDA_SUCCESS;

public:
    Kernel() = default;
    Kernel(const Kernel&) = delete;
    Kernel& operator=(const Kernel&) = delete;
    CUfunction function() const { return function_; }

    CUresult prepare(const char* cubin, CUcontext context, CUstream stream) {
        if (module_ || !cubin || !context || !stream) return CUDA_ERROR_INVALID_VALUE;
        CUcontext current{}, owner{};
        CUresult status = cuCtxGetCurrent(&current);
        if (status != CUDA_SUCCESS) return status;
        if (current != context) return CUDA_ERROR_INVALID_CONTEXT;
        status = cuStreamGetCtx(stream, &owner);
        if (status != CUDA_SUCCESS) return status;
        if (owner != current) return CUDA_ERROR_INVALID_CONTEXT;
        CUdevice device{};
        status = cuCtxGetDevice(&device);
        if (status != CUDA_SUCCESS) return status;
        for (auto [attr, expected] : std::array{
                std::pair{CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, 12},
                std::pair{CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, 1}}) {
            int value{};
            status = cuDeviceGetAttribute(&value, attr, device);
            if (status != CUDA_SUCCESS) return status;
            if (value != expected) return CUDA_ERROR_NOT_SUPPORTED;
        }

        status = cuModuleLoad(&module_, cubin);
        if (status != CUDA_SUCCESS) return status;
        context_ = current;
        stream_ = stream;
        status = admit(device);
        if (status == CUDA_SUCCESS) return status;
        const auto release = close_after_drain();
        return release == CUDA_SUCCESS ? status : release;
    }

    CUresult launch(CUstream stream, CUdeviceptr a, CUdeviceptr b, CUdeviceptr c) const {
        if (!function_ || !stream || stream != stream_ || !a || !b || !c ||
            ((a | b | c) & 15u) != 0) return CUDA_ERROR_INVALID_VALUE;
        CUcontext current{};
        const auto status = cuCtxGetCurrent(&current);
        if (status != CUDA_SUCCESS) return status;
        if (current != context_) return CUDA_ERROR_INVALID_CONTEXT;
        unsigned raster = raster_factor;
        void* args[] = {&a, &b, &c, &raster};
        return cuLaunchKernel(function_, grid, 1, 1, lanes, 1, 1, shared, stream, args, nullptr);
    }

    CUresult close_after_drain() {
        if (!module_) return CUDA_SUCCESS;
        if (unload_failure_ != CUDA_SUCCESS) return unload_failure_;
        CUcontext current{};
        auto status = cuCtxGetCurrent(&current);
        if (status != CUDA_SUCCESS) return status;
        if (current != context_) return CUDA_ERROR_INVALID_CONTEXT;
        CUstreamCaptureStatus capture{};
        status = cuStreamIsCapturing(stream_, &capture);
        if (status != CUDA_SUCCESS) return status;
        if (capture != CU_STREAM_CAPTURE_STATUS_NONE) return CUDA_ERROR_NOT_READY;
        status = cuStreamQuery(stream_);
        if (status != CUDA_SUCCESS) return status;
        status = cuModuleUnload(module_);
        if (status == CUDA_SUCCESS) {
            module_ = nullptr;
            function_ = nullptr;
            stream_ = nullptr;
            context_ = nullptr;
        } else {
            // A failed unload does not prove that the old handle remains valid.
            function_ = nullptr;
            unload_failure_ = status;
        }
        return status;
    }

private:
    CUresult admit(CUdevice device) {
        CUfunction bound{};
        auto status = cuModuleGetFunction(&bound, module_, entry);
        if (status != CUDA_SUCCESS) return status;
        std::size_t offset{}, bytes{};
        for (std::size_t i = 0; i < argument_widths.size(); ++i) {
            status = cuFuncGetParamInfo(bound, i, &offset, &bytes);
            if (status != CUDA_SUCCESS) return status;
            if (offset != i * 8 || bytes != argument_widths[i]) return CUDA_ERROR_INVALID_IMAGE;
        }
        if (cuFuncGetParamInfo(bound, argument_widths.size(), &offset, &bytes) != CUDA_ERROR_INVALID_VALUE)
            return CUDA_ERROR_INVALID_IMAGE;
        int version{}, threads{}, static_shared{}, opt_in{};
        status = cuFuncGetAttribute(&version, CU_FUNC_ATTRIBUTE_BINARY_VERSION, bound);
        if (status != CUDA_SUCCESS) return status;
        status = cuFuncGetAttribute(&threads, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK, bound);
        if (status != CUDA_SUCCESS) return status;
        status = cuFuncGetAttribute(&static_shared, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, bound);
        if (status != CUDA_SUCCESS) return status;
        status = cuDeviceGetAttribute(&opt_in, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, device);
        if (status != CUDA_SUCCESS) return status;
        // The driver reports capacity. The pinned graph still launches exactly lanes threads.
        if (version != 121 || threads < int(lanes) || static_shared < 0 ||
            opt_in < int(shared) || static_shared > opt_in - int(shared)) return CUDA_ERROR_NOT_SUPPORTED;
        status = cuFuncSetAttribute(bound, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, shared);
        if (status == CUDA_SUCCESS) function_ = bound;
        return status;
    }
};

} // namespace cute_tensorop
