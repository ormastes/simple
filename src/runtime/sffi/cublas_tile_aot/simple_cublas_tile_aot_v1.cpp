#include "simple_cublas_tile_aot_v1.h"

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS
#include "gb10_cutlass_1024_v1.h"
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS_RELU
#include "gb10_cutlass_1024_relu_v1.h"
#endif

#include <cuda.h>
#include <cublasLt.h>
#include <cublas_v2.h>
#include <cuda_runtime_api.h>

#include <array>
#include <cstddef>
#include <cstring>
#include <limits>
#include <mutex>
#include <optional>

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_ORDERED_RAGGED
#include "gb10_ordered_ragged/fragments.hpp"
extern "C" const unsigned char _binary_gb10_ordered_ragged_cubin_start[];
#endif

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_128_TENSOROP_RELU
extern "C" const unsigned char _binary_gb10_tensorop_128_relu_cubin_start[];
#endif

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_256_TENSOROP_RELU
extern "C" const unsigned char _binary_gb10_tensorop_256_relu_cubin_start[];
#endif

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA
extern "C" const unsigned char _binary_gb10_tma_512_cubin_start[];
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA_RELU
extern "C" const unsigned char _binary_gb10_tma_512_relu_cubin_start[];
#endif

static_assert(SIMPLE_CUTLASS_MAX_DIMENSION_V1 > 0);
static_assert(SIMPLE_CUTLASS_MAX_DIMENSION_V1 <= std::numeric_limits<int>::max());
static_assert(uint64_t(SIMPLE_CUTLASS_MAX_DIMENSION_V1) * SIMPLE_CUTLASS_MAX_DIMENSION_V1 <=
    std::numeric_limits<uint64_t>::max() / sizeof(float));
static_assert(sizeof(SimpleCuBlasLtPrepareV1) == 40);
static_assert(offsetof(SimpleCuBlasLtPrepareV1, expected_context) == 24);
static_assert(sizeof(SimpleCutlassGemmV1) == 72);
static_assert(sizeof(SimpleCutlassSubmitV1) == 40);
static_assert(sizeof(SimpleCutlassGemmResultV1) == 32);

namespace {
constexpr uint32_t supported_operations = SIMPLE_CUBLAS_TILE_PLAIN_V1 | SIMPLE_CUBLAS_TILE_RELU_V1;
constexpr size_t plain_workspace_bytes = SIMPLE_CUBLAS_TILE_PRIVATE_PLAIN_WORKSPACE_BYTES_V1;
constexpr uint32_t relu_fp16_alignment = 2;
constexpr uint32_t relu_fp32_alignment = 4;
constexpr float alpha = 1.0f;
constexpr float beta = 0.0f;

struct RouteIdentity {
    unsigned long long context_id = 0;
    unsigned long long stream_id = 0;
    std::optional<cuuint64_t> capture_id;
};

struct PreparedTile {
    SimpleCuBlasLtPrepareV1 request{};
    RouteIdentity identity{};
    std::optional<cuuint64_t> capture_id;
    bool ready = false;
    bool teardown_uncertain = false;
    int32_t teardown_library_status = CUBLAS_STATUS_SUCCESS;
    int32_t teardown_driver_status = CUDA_SUCCESS;
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS
    CUmodule native_1024_image = nullptr;
    CUfunction native_1024_kernel = nullptr;
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA
    CUmodule native_fixed_image = nullptr;
    CUfunction native_fixed_kernel = nullptr;
#endif
    cublasHandle_t plain = nullptr;
    CUdeviceptr plain_workspace = 0;
    cublasLtHandle_t lt = nullptr;
    cublasLtMatmulDesc_t relu = nullptr;
    cublasLtMatrixLayout_t transposed_b = nullptr;
    cublasLtMatrixLayout_t transposed_a = nullptr;
    cublasLtMatrixLayout_t transposed_output = nullptr;
    cublasLtMatmulPreference_t preference = nullptr;
    cublasLtMatmulAlgo_t relu_algorithm{};
#ifdef SIMPLE_CUBLAS_TILE_GB10_ODD_PLAIN_LT
    cublasLtMatmulDesc_t tuned_plain = nullptr;
    std::optional<cublasLtMatmulAlgo_t> tuned_plain_algorithm;
#endif
};

// The caller pins the live route and its graph/buffer resources. The lock
// serializes plan lookup, cuBLAS submission and teardown within this child;
// no caller callback runs under the lock. No CUDA calls run at library unload.
std::mutex plans_lock;
std::array<PreparedTile, 8> plans{};

template <typename T>
bool is_v1(const T *value) {
    return value && value->abi_version == SIMPLE_CUTLASS_AOT_ABI_V1 &&
        value->struct_size == sizeof(T);
}

bool initialize_result(SimpleCutlassGemmResultV1 *result) {
    if (!is_v1(result)) return false;
    result->status = SIMPLE_CUTLASS_OK;
    result->cutlass_status = CUBLAS_STATUS_SUCCESS;
    result->cuda_driver_status = CUDA_SUCCESS;
    result->phase = SIMPLE_CUTLASS_PRE_SUBMISSION;
    result->workspace_bytes = 0;
    return true;
}

int32_t finish(SimpleCutlassGemmResultV1 *result, int32_t status) {
    result->status = status;
    return status;
}

bool valid_dimensions(uint32_t m, uint32_t n, uint32_t k) {
    return m != 0 && n != 0 && k != 0 && m <= SIMPLE_CUTLASS_MAX_DIMENSION_V1 &&
        n <= SIMPLE_CUTLASS_MAX_DIMENSION_V1 && k <= SIMPLE_CUTLASS_MAX_DIMENSION_V1;
}

bool within_span(uint64_t base, uint64_t available, uint64_t required) {
    return base != 0 && available >= required && available <= UINT64_MAX - base;
}

bool overlaps(uint64_t a, uint64_t a_bytes, uint64_t b, uint64_t b_bytes) {
    return a < b + b_bytes && b < a + a_bytes;
}

struct OperandSpan {
    uint64_t address;
    uint64_t capacity;
    uint64_t required;
};

std::array<OperandSpan, 3> operand_spans(const SimpleCutlassGemmV1 &gemm) {
    return {{
        {gemm.a_address, gemm.a_capacity_bytes, uint64_t(gemm.m) * gemm.k * sizeof(uint16_t)},
        {gemm.b_address, gemm.b_capacity_bytes, uint64_t(gemm.k) * gemm.n * sizeof(uint16_t)},
        {gemm.d_address, gemm.d_capacity_bytes, uint64_t(gemm.m) * gemm.n * sizeof(float)},
    }};
}

int32_t inspect(const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    if (!initialize_result(result)) return SIMPLE_CUTLASS_BAD_ABI;
    if (!is_v1(gemm)) return finish(result, SIMPLE_CUTLASS_BAD_ABI);
    if (gemm->reserved || !valid_dimensions(gemm->m, gemm->n, gemm->k))
        return finish(result, SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    const auto [a, b, d] = operand_spans(*gemm);
    if (!within_span(a.address, a.capacity, a.required) ||
        !within_span(b.address, b.capacity, b.required) ||
        !within_span(d.address, d.capacity, d.required) ||
        overlaps(d.address, d.required, a.address, a.required) ||
        overlaps(d.address, d.required, b.address, b.required))
        return finish(result, SIMPLE_CUTLASS_BAD_SPANS);
    if ((gemm->a_address % relu_fp16_alignment) || (gemm->b_address % relu_fp16_alignment) ||
        (gemm->d_address % relu_fp32_alignment))
        return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    return SIMPLE_CUTLASS_OK;
}

CUstream driver_stream(uint64_t stream) {
    return stream ? reinterpret_cast<CUstream>(stream) : CU_STREAM_LEGACY;
}

cudaStream_t cuda_stream(uint64_t stream) {
    return reinterpret_cast<cudaStream_t>(driver_stream(stream));
}

enum class RouteAccess { Ordinary, CapturedSubmit };

int32_t validate_route(uint64_t context, uint64_t stream, RouteAccess access, RouteIdentity &identity,
        SimpleCutlassGemmResultV1 *result) {
    if (!context) return finish(result, SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);
    CUcontext current = nullptr;
    result->cuda_driver_status = cuCtxGetCurrent(&current);
    if (result->cuda_driver_status != CUDA_SUCCESS || reinterpret_cast<uintptr_t>(current) != context)
        return finish(result, SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);
    result->cuda_driver_status = cuCtxGetId(current, &identity.context_id);
    if (result->cuda_driver_status != CUDA_SUCCESS)
        return finish(result, SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);

    const auto exact_stream = driver_stream(stream);
    if (stream) {
        if (exact_stream == CU_STREAM_LEGACY || exact_stream == CU_STREAM_PER_THREAD)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
        CUcontext stream_context = nullptr;
        result->cuda_driver_status = cuStreamGetCtx(exact_stream, &stream_context);
        if (result->cuda_driver_status != CUDA_SUCCESS || stream_context != current)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
    }
    CUstreamCaptureStatus capture{};
    cuuint64_t capture_id = 0;
    result->cuda_driver_status = cuStreamGetCaptureInfo(exact_stream, &capture, &capture_id,
        nullptr, nullptr, nullptr, nullptr);
    if (result->cuda_driver_status != CUDA_SUCCESS || capture == CU_STREAM_CAPTURE_STATUS_INVALIDATED)
        return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
    if (capture == CU_STREAM_CAPTURE_STATUS_ACTIVE) {
        if (access != RouteAccess::CapturedSubmit)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
        identity.capture_id = capture_id;
        return SIMPLE_CUTLASS_OK;
    }
    result->cuda_driver_status = cuStreamGetId(exact_stream, &identity.stream_id);
    if (result->cuda_driver_status != CUDA_SUCCESS)
        return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
    return SIMPLE_CUTLASS_OK;
}

int32_t match_route(const PreparedTile &plan, const RouteIdentity &identity, SimpleCutlassGemmResultV1 *result) {
    if (plan.identity.context_id != identity.context_id)
        return finish(result, SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);
    if (identity.capture_id) {
        if (identity.capture_id != plan.capture_id)
            return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
        return SIMPLE_CUTLASS_OK;
    }
    if (plan.identity.stream_id != identity.stream_id)
        return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
    return SIMPLE_CUTLASS_OK;
}

int32_t require_idle_stream(uint64_t stream, SimpleCutlassGemmResultV1 *result) {
    const auto exact_stream = driver_stream(stream);
    result->cuda_driver_status = cuStreamQuery(exact_stream);
    if (result->cuda_driver_status != CUDA_SUCCESS)
        return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
    return SIMPLE_CUTLASS_OK;
}

int32_t validate_live_spans(const SimpleCutlassGemmV1 &gemm, uint64_t expected_context,
        SimpleCutlassGemmResultV1 *result) {
    const auto context = reinterpret_cast<CUcontext>(expected_context);
    for (auto span : operand_spans(gemm)) {
        CUcontext owner = nullptr;
        result->cuda_driver_status = cuPointerGetAttribute(&owner, CU_POINTER_ATTRIBUTE_CONTEXT, span.address);
        if (result->cuda_driver_status != CUDA_SUCCESS || owner != context)
            return finish(result, SIMPLE_CUTLASS_BAD_SPANS);

        CUdeviceptr allocation = 0;
        size_t allocation_bytes = 0;
        result->cuda_driver_status = cuMemGetAddressRange(&allocation, &allocation_bytes, span.address);
        if (result->cuda_driver_status != CUDA_SUCCESS || span.address < allocation)
            return finish(result, SIMPLE_CUTLASS_BAD_SPANS);
        const auto offset = span.address - allocation;
        if (offset > allocation_bytes || span.capacity > allocation_bytes - offset)
            return finish(result, SIMPLE_CUTLASS_BAD_SPANS);
    }
    return SIMPLE_CUTLASS_OK;
}

PreparedTile *find_plan(uint64_t context, uint64_t stream) {
    for (auto &plan : plans) {
        if (plan.request.expected_context == context && plan.request.stream == stream) return &plan;
    }
    return nullptr;
}

bool plain_prepare(PreparedTile &plan, SimpleCutlassGemmResultV1 *result) {
    result->cutlass_status = cublasCreate(&plan.plain);
    if (result->cutlass_status != CUBLAS_STATUS_SUCCESS) return false;
    result->cutlass_status = cublasSetStream(plan.plain, cuda_stream(plan.request.stream));
    if (result->cutlass_status != CUBLAS_STATUS_SUCCESS) return false;
    result->cuda_driver_status = cuMemAlloc(&plan.plain_workspace, plain_workspace_bytes);
    if (result->cuda_driver_status != CUDA_SUCCESS) return false;
    result->cutlass_status = cublasSetWorkspace(plan.plain,
        reinterpret_cast<void *>(plan.plain_workspace), plain_workspace_bytes);
    return result->cutlass_status == CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t setup_lt(PreparedTile &plan, cublasLtMatmulDesc_t &descriptor,
        cublasLtEpilogue_t epilogue, size_t workspace, uint32_t fp16_alignment,
        uint32_t fp32_alignment) {
    const auto &shape = plan.request;
    auto status = CUBLAS_STATUS_SUCCESS;
    if (!plan.lt) {
        status = cublasLtCreate(&plan.lt);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
    }
    status = cublasLtMatmulDescCreate(&descriptor, CUBLAS_COMPUTE_32F, CUDA_R_32F);
    if (status != CUBLAS_STATUS_SUCCESS) return status;
    status = cublasLtMatmulDescSetAttribute(descriptor, CUBLASLT_MATMUL_DESC_EPILOGUE,
        &epilogue, sizeof(epilogue));
    if (status != CUBLAS_STATUS_SUCCESS) return status;
    if (!plan.preference) {
        // Compact row-major D=A*B is compact column-major D^T=B^T*A^T.
        status = cublasLtMatrixLayoutCreate(&plan.transposed_b, CUDA_R_16F, shape.n, shape.k, shape.n);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        status = cublasLtMatrixLayoutCreate(&plan.transposed_a, CUDA_R_16F, shape.k, shape.m, shape.k);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        status = cublasLtMatrixLayoutCreate(&plan.transposed_output, CUDA_R_32F, shape.n, shape.m, shape.n);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        status = cublasLtMatmulPreferenceCreate(&plan.preference);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
    }
    status = cublasLtMatmulPreferenceSetAttribute(plan.preference, CUBLASLT_MATMUL_PREF_MAX_WORKSPACE_BYTES,
        &workspace, sizeof(workspace));
    if (status != CUBLAS_STATUS_SUCCESS) return status;
    const cublasLtMatmulPreferenceAttributes_t alignments[] = {
        CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_A_BYTES, CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_B_BYTES,
        CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_C_BYTES, CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_D_BYTES
    };
    for (size_t i = 0; i < 4; ++i) {
        const uint32_t bytes = i < 2 ? fp16_alignment : fp32_alignment;
        status = cublasLtMatmulPreferenceSetAttribute(plan.preference, alignments[i], &bytes, sizeof(bytes));
        if (status != CUBLAS_STATUS_SUCCESS) return status;
    }
    return CUBLAS_STATUS_SUCCESS;
}

bool relu_prepare(PreparedTile &plan, SimpleCutlassGemmResultV1 *result) {
    result->cutlass_status = setup_lt(plan, plan.relu, CUBLASLT_EPILOGUE_RELU, 0,
        relu_fp16_alignment, relu_fp32_alignment);
    if (result->cutlass_status != CUBLAS_STATUS_SUCCESS) return false;

    std::array<cublasLtMatmulHeuristicResult_t, 8> choices{};
    int count = 0;
    result->cutlass_status = cublasLtMatmulAlgoGetHeuristic(plan.lt, plan.relu,
        plan.transposed_b, plan.transposed_a, plan.transposed_output, plan.transposed_output,
        plan.preference, static_cast<int>(choices.size()), choices.data(), &count);
    if (result->cutlass_status != CUBLAS_STATUS_SUCCESS) return false;
    if (count < 0 || size_t(count) > choices.size()) {
        result->cutlass_status = CUBLAS_STATUS_INTERNAL_ERROR;
        return false;
    }
    for (int i = 0; i < count; ++i) {
        const auto &choice = choices[i];
        if (choice.state != CUBLAS_STATUS_SUCCESS || choice.workspaceSize != 0) continue;
        uint64_t numerical_flags = 0;
        uint32_t split_k = 0;
        size_t flags_written = 0;
        size_t split_written = 0;
        if (cublasLtMatmulAlgoCapGetAttribute(&choice.algo, CUBLASLT_ALGO_CAP_NUMERICAL_IMPL_FLAGS,
                &numerical_flags, sizeof(numerical_flags), &flags_written) != CUBLAS_STATUS_SUCCESS ||
            cublasLtMatmulAlgoConfigGetAttribute(&choice.algo, CUBLASLT_ALGO_CONFIG_SPLITK_NUM,
                &split_k, sizeof(split_k), &split_written) != CUBLAS_STATUS_SUCCESS ||
            flags_written != sizeof(numerical_flags) || split_written != sizeof(split_k) ||
            (numerical_flags & CUBLASLT_NUMERICAL_IMPL_FLAGS_ACCUMULATOR_TYPE_MASK) !=
                CUBLASLT_NUMERICAL_IMPL_FLAGS_ACCUMULATOR_32F || split_k > 1)
            continue;
        plan.relu_algorithm = choice.algo;
        return true;
    }
    result->cutlass_status = CUBLAS_STATUS_NOT_SUPPORTED;
    return false;
}

#ifdef SIMPLE_CUBLAS_TILE_GB10_ODD_PLAIN_LT
constexpr uint32_t tuned_plain_alignment = 256;

enum class PlainProfileShape { None, Odd, Cube256, Cube128 };

PlainProfileShape tuned_plain_shape(const SimpleCuBlasLtPrepareV1 &shape) {
    if (!(shape.operations & SIMPLE_CUBLAS_TILE_PLAIN_V1))
        return PlainProfileShape::None;
    if (shape.m == 257 && shape.n == 769 && shape.k == 511)
        return PlainProfileShape::Odd;
#ifdef SIMPLE_CUBLAS_TILE_GB10_MEASURED_PLAIN_LT
    if (shape.m == 128 && shape.n == 128 && shape.k == 128)
        return PlainProfileShape::Cube128;
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_ODD_256_PLAIN_LT
    if (shape.m == 256 && shape.n == 256 && shape.k == 256)
        return PlainProfileShape::Cube256;
#endif
    return PlainProfileShape::None;
}

bool admits_tuned_device() {
    if (cublasLtGetVersion() != 130101) return false;
    int version = 0, major = 0, minor = 0;
    CUdevice device{};
    char name[64]{};
    return cuDriverGetVersion(&version) == CUDA_SUCCESS && version == 13000 &&
        cuCtxGetDevice(&device) == CUDA_SUCCESS &&
        cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, device) == CUDA_SUCCESS &&
        cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, device) == CUDA_SUCCESS &&
        major == 12 && minor == 1 &&
        cuDeviceGetName(name, sizeof(name), device) == CUDA_SUCCESS && std::strcmp(name, "NVIDIA GB10") == 0;
}

template <typename T>
bool tuned_config(const cublasLtMatmulAlgo_t &algo, cublasLtMatmulAlgoConfigAttributes_t key, T &value) {
    size_t written = 0;
    return cublasLtMatmulAlgoConfigGetAttribute(&algo, key, &value, sizeof(value), &written) ==
        CUBLAS_STATUS_SUCCESS && written == sizeof(value);
}

bool matches_measured_cube(const cublasLtMatmulAlgo_t &algo) {
    uint32_t tile = 0, stages = 0, swizzle = 0, custom = 0;
    uint16_t inner = 0, cluster = 0;
    return tuned_config(algo, CUBLASLT_ALGO_CONFIG_TILE_ID, tile) && tile == 317 &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_STAGES_ID, stages) && stages == 35 &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_CTA_SWIZZLING, swizzle) && swizzle == 0 &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_CUSTOM_OPTION, custom) && custom == 29 &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_INNER_SHAPE_ID, inner) && inner == 0 &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_CLUSTER_SHAPE_ID, cluster) && cluster == 0;
}

#ifdef SIMPLE_CUBLAS_TILE_GB10_MEASURED_PLAIN_LT
bool matches_measured_cube128(const cublasLtMatmulAlgo_t &algo, bool seed) {
    uint32_t tile = 0, stages = 0, swizzle = 0, custom = 0;
    uint16_t inner = 0, cluster = 0;
    const uint32_t expected_tile = seed ? CUBLASLT_MATMUL_TILE_16x32 : CUBLASLT_MATMUL_TILE_32x32;
    return tuned_config(algo, CUBLASLT_ALGO_CONFIG_TILE_ID, tile) && tile == expected_tile &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_STAGES_ID, stages) && stages == 35 &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_CTA_SWIZZLING, swizzle) && swizzle == 0 &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_CUSTOM_OPTION, custom) && custom == 2 &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_INNER_SHAPE_ID, inner) && inner == 0 &&
        tuned_config(algo, CUBLASLT_ALGO_CONFIG_CLUSTER_SHAPE_ID, cluster) && cluster == 0;
}

bool set_measured_cube128_tile(cublasLtMatmulAlgo_t &algo) {
    size_t required = 0, written = 0;
    std::array<uint32_t, 768> supported{};
    if (cublasLtMatmulAlgoCapGetAttribute(&algo, CUBLASLT_ALGO_CAP_TILE_IDS, nullptr, 0, &required) !=
            CUBLAS_STATUS_SUCCESS || required == 0 || required % sizeof(uint32_t) || required > sizeof(supported) ||
        cublasLtMatmulAlgoCapGetAttribute(&algo, CUBLASLT_ALGO_CAP_TILE_IDS, supported.data(), required, &written) !=
            CUBLAS_STATUS_SUCCESS || written != required)
        return false;
    constexpr uint32_t measured_tile = CUBLASLT_MATMUL_TILE_32x32;
    for (size_t i = 0; i < written / sizeof(uint32_t); ++i)
        if (supported[i] == measured_tile)
            return cublasLtMatmulAlgoConfigSetAttribute(&algo, CUBLASLT_ALGO_CONFIG_TILE_ID,
                &measured_tile, sizeof(measured_tile)) == CUBLAS_STATUS_SUCCESS;
    return false;
}
#endif

bool admit_tuned_choice(const PreparedTile &plan, const cublasLtMatmulHeuristicResult_t &choice,
        PlainProfileShape shape
#ifdef SIMPLE_CUBLAS_TILE_GB10_MEASURED_PLAIN_LT
        , bool cube128_seed = false
#endif
        ) {
    uint64_t flags = 0;
    size_t flags_written = 0;
    int32_t id = -1, split_k = 0;
    uint32_t reduction = 0;
#ifdef SIMPLE_CUBLAS_TILE_GB10_MEASURED_PLAIN_LT
    const bool cube128 = shape == PlainProfileShape::Cube128;
    const bool cube = shape == PlainProfileShape::Cube256 || cube128;
#else
    const bool cube = shape == PlainProfileShape::Cube256;
#endif
    // The 256³ holdout used the full config key 67:317:35:1:0:0:29:0:0.
    if (choice.state != CUBLAS_STATUS_SUCCESS || choice.workspaceSize != 0 ||
        cublasLtMatmulAlgoCapGetAttribute(&choice.algo, CUBLASLT_ALGO_CAP_NUMERICAL_IMPL_FLAGS,
            &flags, sizeof(flags), &flags_written) != CUBLAS_STATUS_SUCCESS || flags_written != sizeof(flags) ||
        !(flags & CUBLASLT_NUMERICAL_IMPL_FLAGS_INPUT_16F) ||
        (flags & CUBLASLT_NUMERICAL_IMPL_FLAGS_ACCUMULATOR_TYPE_MASK) !=
            CUBLASLT_NUMERICAL_IMPL_FLAGS_ACCUMULATOR_32F ||
        !tuned_config(choice.algo, CUBLASLT_ALGO_CONFIG_ID, id) || id != (cube ? 67 : 24) ||
        !tuned_config(choice.algo, CUBLASLT_ALGO_CONFIG_SPLITK_NUM, split_k) || split_k < 0 || split_k > 1 ||
        !tuned_config(choice.algo, CUBLASLT_ALGO_CONFIG_REDUCTION_SCHEME, reduction) ||
        reduction != CUBLASLT_REDUCTION_SCHEME_NONE ||
#ifdef SIMPLE_CUBLAS_TILE_GB10_MEASURED_PLAIN_LT
        (cube && (split_k != 1 || !(cube128 ? matches_measured_cube128(choice.algo, cube128_seed) :
                                         matches_measured_cube(choice.algo)))))
#else
        (cube && (split_k != 1 || !matches_measured_cube(choice.algo))))
#endif
        return false;
    cublasLtMatmulHeuristicResult_t checked{};
    return cublasLtMatmulAlgoCheck(plan.lt, plan.tuned_plain, plan.transposed_b, plan.transposed_a,
            plan.transposed_output, plan.transposed_output, &choice.algo, &checked) == CUBLAS_STATUS_SUCCESS &&
        checked.state == CUBLAS_STATUS_SUCCESS && checked.workspaceSize == 0;
}

bool prepare_tuned_plain(PreparedTile &plan, SimpleCutlassGemmResultV1 *result) {
    const auto shape = tuned_plain_shape(plan.request);
    if (shape == PlainProfileShape::None || !admits_tuned_device()) return true;
    result->cutlass_status = setup_lt(plan, plan.tuned_plain, CUBLASLT_EPILOGUE_DEFAULT,
        plain_workspace_bytes, tuned_plain_alignment, tuned_plain_alignment);
    if (result->cutlass_status == CUBLAS_STATUS_NOT_SUPPORTED) {
        result->cutlass_status = CUBLAS_STATUS_SUCCESS;
        return true;
    }
    if (result->cutlass_status != CUBLAS_STATUS_SUCCESS) return false;

    std::array<cublasLtMatmulHeuristicResult_t, 16> choices{};
#ifdef SIMPLE_CUBLAS_TILE_GB10_MEASURED_PLAIN_LT
    const bool cube = shape == PlainProfileShape::Cube256 || shape == PlainProfileShape::Cube128;
#else
    const bool cube = shape == PlainProfileShape::Cube256;
#endif
    const int limit = cube ? static_cast<int>(choices.size()) : 8;
    int count = 0;
    const auto status = cublasLtMatmulAlgoGetHeuristic(plan.lt, plan.tuned_plain,
        plan.transposed_b, plan.transposed_a, plan.transposed_output, plan.transposed_output,
        plan.preference, limit, choices.data(), &count);
    if (status == CUBLAS_STATUS_NOT_SUPPORTED) return true;
    if (status != CUBLAS_STATUS_SUCCESS) {
        result->cutlass_status = status;
        return false;
    }
    if (count < 0 || count > limit) return true;
    constexpr int odd_ordinal = 3;
    const int first = cube ? 0 : odd_ordinal;
    const int end = cube ? count : (count > odd_ordinal ? odd_ordinal + 1 : first);
    for (int index = first; index < end; ++index) {
        if (admit_tuned_choice(plan, choices[index], shape)) {
            plan.tuned_plain_algorithm = choices[index].algo;
            break;
        }
    }
#ifdef SIMPLE_CUBLAS_TILE_GB10_MEASURED_PLAIN_LT
    // The exact 128³ holdout derived 67:11:35:1:0:0:2:0:0 from the
    // admitted 16x32 seed by changing only the advertised tile attribute.
    if (shape == PlainProfileShape::Cube128 && !plan.tuned_plain_algorithm) {
        for (int index = 0; index < count; ++index) {
            if (!admit_tuned_choice(plan, choices[index], shape, true)) continue;
            auto configured = choices[index];
            if (set_measured_cube128_tile(configured.algo) && admit_tuned_choice(plan, configured, shape)) {
                plan.tuned_plain_algorithm = configured.algo;
                break;
            }
        }
    }
#endif
    return true;
}
#endif

template <typename T>
bool drop_resource(T &resource, cublasStatus_t (*destroy)(T), SimpleCutlassGemmResultV1 *result) {
    if (!resource) return true;
    const auto status = destroy(resource);
    if (status != CUBLAS_STATUS_SUCCESS) {
        result->cutlass_status = status;
        return false;
    }
    resource = nullptr;
    return true;
}

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS
bool prepare_native_1024(const SimpleCuBlasLtPrepareV1 &request) {
    return request.operations == SIMPLE_CUBLAS_TILE_PLAIN_V1 &&
        request.m == 1024 && request.n == 1024 && request.k == 1024 && admits_tuned_device();
}

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS_RELU
bool wants_native_1024_relu(const SimpleCuBlasLtPrepareV1 &request) {
    return request.operations == SIMPLE_CUBLAS_TILE_RELU_V1 &&
        request.m == 1024 && request.n == 1024 && request.k == 1024;
}
#endif

bool drop_native_1024(PreparedTile &plan, SimpleCutlassGemmResultV1 *result) {
    if (!plan.native_1024_image) return true;
    result->cuda_driver_status = cuModuleUnload(plan.native_1024_image);
    if (result->cuda_driver_status != CUDA_SUCCESS) return false;
    plan.native_1024_image = nullptr;
    plan.native_1024_kernel = nullptr;
    return true;
}
#endif

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_ORDERED_RAGGED
bool wants_native_ordered(const SimpleCuBlasLtPrepareV1 &request) {
    return (request.operations == SIMPLE_CUBLAS_TILE_PLAIN_V1 || request.operations == SIMPLE_CUBLAS_TILE_RELU_V1) &&
        request.m == ragged::m && request.n == ragged::n && request.k == ragged::k;
}

#endif

#if defined(SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_ORDERED_RAGGED) || \
    defined(SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_256_TENSOROP_RELU)
CUresult load_native_three_pointer(PreparedTile &plan, const unsigned char *image,
        const char *entry, int threads, int static_shared, int registers) {
    auto status = cuModuleLoadData(&plan.native_fixed_image, image);
    if (status != CUDA_SUCCESS) return status;
    status = cuModuleGetFunction(&plan.native_fixed_kernel, plan.native_fixed_image, entry);
    if (status != CUDA_SUCCESS) return status;

    constexpr std::array attributes{
        CU_FUNC_ATTRIBUTE_BINARY_VERSION, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK,
        CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, CU_FUNC_ATTRIBUTE_NUM_REGS};
    const std::array values{121, threads, static_shared, registers};
    for (size_t index = 0; index < attributes.size(); ++index) {
        int actual = 0;
        status = cuFuncGetAttribute(&actual, attributes[index], plan.native_fixed_kernel);
        if (status != CUDA_SUCCESS) return status;
        if (attributes[index] == CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK) {
            if (actual < values[index]) return CUDA_ERROR_INVALID_IMAGE;
        } else if (actual != values[index]) {
            return CUDA_ERROR_INVALID_IMAGE;
        }
    }
    for (size_t index = 0; index < 3; ++index) {
        size_t offset = 0, bytes = 0;
        status = cuFuncGetParamInfo(plan.native_fixed_kernel, index, &offset, &bytes);
        if (status != CUDA_SUCCESS) return status;
        if (offset != index * sizeof(CUdeviceptr) || bytes != sizeof(CUdeviceptr))
            return CUDA_ERROR_INVALID_IMAGE;
    }
    size_t offset = 0, bytes = 0;
    return cuFuncGetParamInfo(plan.native_fixed_kernel, 3, &offset, &bytes) == CUDA_ERROR_INVALID_VALUE ?
        CUDA_SUCCESS : CUDA_ERROR_INVALID_IMAGE;
}

int32_t submit_native_three_pointer(PreparedTile &plan, const SimpleCutlassGemmV1 &gemm, CUstream stream,
        SimpleCutlassGemmResultV1 *result, unsigned blocks_x, unsigned blocks_y, unsigned threads) {
    CUdeviceptr a = gemm.a_address, b = gemm.b_address, out = gemm.d_address;
    void *arguments[]{&a, &b, &out};
    result->phase = SIMPLE_CUTLASS_LAUNCH_ATTEMPTED;
    result->cuda_driver_status = cuLaunchKernel(plan.native_fixed_kernel, blocks_x, blocks_y, 1,
        threads, 1, 1, 0, stream, arguments, nullptr);
    if (result->cuda_driver_status != CUDA_SUCCESS) {
        plan.ready = false;
        return finish(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    }
    result->phase = SIMPLE_CUTLASS_ENQUEUED;
    return finish(result, SIMPLE_CUTLASS_OK);
}
#endif

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_ORDERED_RAGGED
CUresult load_native_ordered(PreparedTile &plan) {
    const char *entry = plan.request.operations == SIMPLE_CUBLAS_TILE_RELU_V1 ?
        "processing_exact_33x47x29_ordered_relu_f16_f32" : "processing_exact_33x47x29_ordered_f16_f32";
    return load_native_three_pointer(plan, _binary_gb10_ordered_ragged_cubin_start, entry,
        ragged::lanes, 0, 39);
}
#endif

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_256_TENSOROP_RELU
constexpr unsigned native_tensorop_blocks = 32;
constexpr unsigned native_tensorop_threads = 128;
constexpr uint64_t native_tensorop_alignment = 16;

bool wants_native_tensorop_relu(const SimpleCuBlasLtPrepareV1 &request) {
    if (request.operations != SIMPLE_CUBLAS_TILE_RELU_V1 ||
        request.m != request.n || request.m != request.k)
        return false;
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_128_TENSOROP_RELU
    if (request.m == 128) return true;
#endif
    return request.m == 256;
}

CUresult load_native_tensorop_relu(PreparedTile &plan) {
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_128_TENSOROP_RELU
    if (plan.request.m == 128)
        return load_native_three_pointer(plan, _binary_gb10_tensorop_128_relu_cubin_start,
            "simple_f16_128_ordered_relu_16x32", native_tensorop_threads, 9216, 34);
#endif
    return load_native_three_pointer(plan, _binary_gb10_tensorop_256_relu_cubin_start,
        "simple_f16_256_triple32x64_relu", native_tensorop_threads, 18432, 62);
}
#endif

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA
constexpr uint32_t native_512_extent = 512;
constexpr uint32_t native_512_alignment = 256;
constexpr unsigned native_512_blocks = 48;
constexpr unsigned native_512_threads = 128;
static_assert(sizeof(CUtensorMap) == 128 && alignof(CUtensorMap) >= 64);

bool wants_native_512(const SimpleCuBlasLtPrepareV1 &request) {
    return (request.operations == SIMPLE_CUBLAS_TILE_PLAIN_V1
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA_RELU
        || request.operations == SIMPLE_CUBLAS_TILE_RELU_V1
#endif
        ) && request.m == native_512_extent && request.n == native_512_extent && request.k == native_512_extent;
}

CUresult load_native_512(PreparedTile &plan) {
    const unsigned char *image = _binary_gb10_tma_512_cubin_start;
    const char *entry = "gb10_f16_512_tma_six_column_tiles";
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA_RELU
    if (plan.request.operations == SIMPLE_CUBLAS_TILE_RELU_V1) {
        image = _binary_gb10_tma_512_relu_cubin_start;
        entry = "gb10_f16_512_tma_six_column_tiles_relu";
    }
#endif
    auto status = cuModuleLoadData(&plan.native_fixed_image, image);
    if (status != CUDA_SUCCESS) return status;
    status = cuModuleGetFunction(&plan.native_fixed_kernel, plan.native_fixed_image, entry);
    if (status != CUDA_SUCCESS) return status;

    const auto kernel = plan.native_fixed_kernel;
    constexpr std::array attributes{
        CU_FUNC_ATTRIBUTE_BINARY_VERSION, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK,
        CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, CU_FUNC_ATTRIBUTE_NUM_REGS};
    constexpr std::array values{121, int(native_512_threads), 40976, 102};
    for (size_t index = 0; index < attributes.size(); ++index) {
        int actual = 0;
        status = cuFuncGetAttribute(&actual, attributes[index], kernel);
        if (status != CUDA_SUCCESS) return status;
        if (actual != values[index]) return CUDA_ERROR_INVALID_IMAGE;
    }
    for (size_t index = 0; index < 5; ++index) {
        size_t offset = 0, bytes = 0;
        status = cuFuncGetParamInfo(kernel, index, &offset, &bytes);
        if (status != CUDA_SUCCESS) return status;
        if (offset != index * sizeof(CUtensorMap) || bytes != (index < 4 ? sizeof(CUtensorMap) : sizeof(CUdeviceptr)))
            return CUDA_ERROR_INVALID_IMAGE;
    }
    size_t offset = 0, bytes = 0;
    if (cuFuncGetParamInfo(kernel, 5, &offset, &bytes) != CUDA_ERROR_INVALID_VALUE)
        return CUDA_ERROR_INVALID_IMAGE;
    return CUDA_SUCCESS;
}

bool drop_native_fixed(PreparedTile &plan, SimpleCutlassGemmResultV1 *result) {
    if (!plan.native_fixed_image) return true;
    result->cuda_driver_status = cuModuleUnload(plan.native_fixed_image);
    if (result->cuda_driver_status != CUDA_SUCCESS) return false;
    plan.native_fixed_image = nullptr;
    plan.native_fixed_kernel = nullptr;
    return true;
}

CUresult encode_native_512(CUtensorMap &map, uint64_t address, cuuint32_t columns, CUtensorMapSwizzle swizzle) {
    constexpr std::array<cuuint64_t, 2> extents{native_512_extent, native_512_extent};
    constexpr std::array<cuuint64_t, 1> row_strides{native_512_extent * sizeof(uint16_t)};
    constexpr std::array<cuuint32_t, 2> element_strides{1, 1};
    const std::array<cuuint32_t, 2> box{columns, 64};
    return cuTensorMapEncodeTiled(&map, CU_TENSOR_MAP_DATA_TYPE_FLOAT16, 2, reinterpret_cast<void *>(address),
        extents.data(), row_strides.data(), box.data(), element_strides.data(), CU_TENSOR_MAP_INTERLEAVE_NONE,
        swizzle, CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
}

int32_t submit_native_512(PreparedTile &plan, const SimpleCutlassGemmV1 &gemm, CUstream stream,
        SimpleCutlassGemmResultV1 *result) {
    if ((gemm.a_address | gemm.b_address | gemm.d_address) % native_512_alignment)
        return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);

    // cuLaunchKernel copies the four by-value descriptors and output pointer.
    // The route owns the referenced allocation leases for GPU/graph lifetime.
    std::array<CUtensorMap, 4> maps{};
    constexpr std::array<cuuint32_t, 4> widths{64, 64, 16, 32};
    for (size_t index = 0; index < maps.size(); ++index) {
        result->cuda_driver_status = encode_native_512(maps[index], index == 0 ? gemm.a_address : gemm.b_address,
            widths[index], index < 2 ? CU_TENSOR_MAP_SWIZZLE_128B : CU_TENSOR_MAP_SWIZZLE_NONE);
        if (result->cuda_driver_status != CUDA_SUCCESS)
            return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    }

    CUdeviceptr output = gemm.d_address;
    void *arguments[]{&maps[0], &maps[1], &maps[2], &maps[3], &output};
    result->phase = SIMPLE_CUTLASS_LAUNCH_ATTEMPTED;
    result->cuda_driver_status = cuLaunchKernel(plan.native_fixed_kernel, native_512_blocks, 1, 1,
        native_512_threads, 1, 1, 0, stream, arguments, nullptr);
    if (result->cuda_driver_status != CUDA_SUCCESS) {
        plan.ready = false;
        return finish(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    }
    result->phase = SIMPLE_CUTLASS_ENQUEUED;
    return SIMPLE_CUTLASS_OK;
}
#endif

bool drop_plan(PreparedTile &plan, SimpleCutlassGemmResultV1 *result) {
    plan.ready = false;
    if (plan.teardown_uncertain) {
        result->cutlass_status = plan.teardown_library_status;
        result->cuda_driver_status = plan.teardown_driver_status;
        return false;
    }
    result->cutlass_status = CUBLAS_STATUS_SUCCESS;
    result->cuda_driver_status = CUDA_SUCCESS;
    const bool destroyed =
        drop_resource(plan.preference, cublasLtMatmulPreferenceDestroy, result) &&
        drop_resource(plan.transposed_output, cublasLtMatrixLayoutDestroy, result) &&
        drop_resource(plan.transposed_a, cublasLtMatrixLayoutDestroy, result) &&
        drop_resource(plan.transposed_b, cublasLtMatrixLayoutDestroy, result) &&
        drop_resource(plan.relu, cublasLtMatmulDescDestroy, result) &&
#ifdef SIMPLE_CUBLAS_TILE_GB10_ODD_PLAIN_LT
        drop_resource(plan.tuned_plain, cublasLtMatmulDescDestroy, result) &&
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS
        drop_native_1024(plan, result) &&
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA
        drop_native_fixed(plan, result) &&
#endif
        drop_resource(plan.lt, cublasLtDestroy, result) &&
        drop_resource(plan.plain, cublasDestroy, result);
    if (!destroyed || (plan.plain_workspace &&
            (result->cuda_driver_status = cuMemFree(plan.plain_workspace)) != CUDA_SUCCESS)) {
        // Failed destruction has no documented no-effect guarantee. Do not
        // repeat it on a possibly released handle. Keep the owner pinned.
        plan.teardown_uncertain = true;
        plan.teardown_library_status = result->cutlass_status;
        plan.teardown_driver_status = result->cuda_driver_status;
        return false;
    }
    plan = {};
    return true;
}

int32_t submit(const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *request,
               SimpleCutlassGemmResultV1 *result, uint32_t operation) {
    const int32_t checked = inspect(gemm, result);
    if (checked != SIMPLE_CUTLASS_OK) return checked;
    if (!is_v1(request)) return finish(result, SIMPLE_CUTLASS_BAD_ABI);
    if (request->workspace_address || request->workspace_capacity_bytes)
        return finish(result, SIMPLE_CUTLASS_BAD_WORKSPACE);
    RouteIdentity identity{};
    const auto route = validate_route(request->expected_context, request->stream,
        RouteAccess::CapturedSubmit, identity, result);
    if (route != SIMPLE_CUTLASS_OK) return route;
    const std::lock_guard lock(plans_lock);
    auto *plan = find_plan(request->expected_context, request->stream);
    if (!plan) return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    const auto owner = match_route(*plan, identity, result);
    if (owner != SIMPLE_CUTLASS_OK) return owner;
    if (!plan->ready || !(plan->request.operations & operation) ||
        plan->request.m != gemm->m || plan->request.n != gemm->n || plan->request.k != gemm->k)
        return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    const auto spans = validate_live_spans(*gemm, request->expected_context, result);
    if (spans != SIMPLE_CUTLASS_OK) return spans;

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA
    if (plan->native_fixed_kernel) {
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_256_TENSOROP_RELU
        if (wants_native_tensorop_relu(plan->request)) {
            if ((gemm->a_address | gemm->b_address | gemm->d_address) & (native_tensorop_alignment - 1))
                return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
            return submit_native_three_pointer(*plan, *gemm, driver_stream(request->stream), result,
                native_tensorop_blocks, 1, native_tensorop_threads);
        }
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_ORDERED_RAGGED
        if (wants_native_ordered(plan->request))
            return submit_native_three_pointer(*plan, *gemm, driver_stream(request->stream), result,
                ragged::x_tiles, ragged::y_tiles, ragged::lanes);
#endif
#ifndef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA_RELU
        if (operation != SIMPLE_CUBLAS_TILE_PLAIN_V1)
            return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
#endif
        return submit_native_512(*plan, *gemm, driver_stream(request->stream), result);
    }
#endif

#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS
    if (plan->native_1024_kernel) {
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS_RELU
        if (operation != plan->request.operations ||
#else
        if (operation != SIMPLE_CUBLAS_TILE_PLAIN_V1 ||
#endif
            (gemm->a_address | gemm->b_address | gemm->d_address) % simple_cutlass_1024_alignment)
            return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        result->phase = SIMPLE_CUTLASS_LAUNCH_ATTEMPTED;
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS_RELU
        if (operation == SIMPLE_CUBLAS_TILE_RELU_V1) {
            result->cuda_driver_status = issue_fused_1024(plan->native_1024_kernel,
                driver_stream(request->stream), gemm->a_address, gemm->b_address, gemm->d_address);
        } else
#endif
        result->cuda_driver_status = simple_cutlass_1024_issue(plan->native_1024_kernel,
            driver_stream(request->stream), gemm->a_address, gemm->b_address, gemm->d_address);
        if (result->cuda_driver_status != CUDA_SUCCESS) {
            plan->ready = false;
            return finish(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        }
        result->phase = SIMPLE_CUTLASS_ENQUEUED;
        return SIMPLE_CUTLASS_OK;
    }
#endif
    const auto a = reinterpret_cast<const void *>(gemm->a_address);
    const auto b = reinterpret_cast<const void *>(gemm->b_address);
    const auto d = reinterpret_cast<void *>(gemm->d_address);
    result->phase = SIMPLE_CUTLASS_LAUNCH_ATTEMPTED;
#ifdef SIMPLE_CUBLAS_TILE_GB10_ODD_PLAIN_LT
    if (operation == SIMPLE_CUBLAS_TILE_PLAIN_V1 && plan->tuned_plain_algorithm &&
        (gemm->a_address | gemm->b_address | gemm->d_address) % tuned_plain_alignment == 0) {
        result->cutlass_status = cublasLtMatmul(plan->lt, plan->tuned_plain, &alpha,
            b, plan->transposed_b, a, plan->transposed_a, &beta,
            d, plan->transposed_output, d, plan->transposed_output,
            &*plan->tuned_plain_algorithm, nullptr, 0, cuda_stream(request->stream));
    } else
#endif
    if (operation == SIMPLE_CUBLAS_TILE_PLAIN_V1) {
        result->cutlass_status = cublasGemmEx(plan->plain, CUBLAS_OP_N, CUBLAS_OP_N,
            gemm->n, gemm->m, gemm->k, &alpha, b, CUDA_R_16F, gemm->n, a, CUDA_R_16F, gemm->k,
            &beta, d, CUDA_R_32F, gemm->n, CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT);
    } else {
        result->cutlass_status = cublasLtMatmul(plan->lt, plan->relu, &alpha,
            b, plan->transposed_b, a, plan->transposed_a, &beta,
            d, plan->transposed_output, d, plan->transposed_output,
            &plan->relu_algorithm, nullptr, 0, cuda_stream(request->stream));
    }
    if (result->cutlass_status != CUBLAS_STATUS_SUCCESS) {
        plan->ready = false;
        return finish(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    }
    result->phase = SIMPLE_CUTLASS_ENQUEUED;
    return SIMPLE_CUTLASS_OK;
}
} // namespace

int32_t rt_tile_aot_executor_prepare_v1(const SimpleCuBlasLtPrepareV1 *request,
        SimpleCutlassGemmResultV1 *result) {
    if (!initialize_result(result)) return SIMPLE_CUTLASS_BAD_ABI;
    if (!is_v1(request)) return finish(result, SIMPLE_CUTLASS_BAD_ABI);
    if (!valid_dimensions(request->m, request->n, request->k) ||
        !request->operations || (request->operations & ~supported_operations))
        return finish(result, SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    RouteIdentity identity{};
    const auto route = validate_route(request->expected_context, request->stream,
        RouteAccess::Ordinary, identity, result);
    if (route != SIMPLE_CUTLASS_OK) return route;
    const std::lock_guard lock(plans_lock);
    const auto idle = require_idle_stream(request->stream, result);
    if (idle != SIMPLE_CUTLASS_OK) return idle;
    if (const auto *existing = find_plan(request->expected_context, request->stream)) {
        const auto owner = match_route(*existing, identity, result);
        if (owner != SIMPLE_CUTLASS_OK) return owner;
        if (existing->teardown_uncertain) {
            result->cutlass_status = existing->teardown_library_status;
            result->cuda_driver_status = existing->teardown_driver_status;
            return finish(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        }
        const auto &shape = existing->request;
        if (existing->ready && shape.m == request->m && shape.n == request->n &&
            shape.k == request->k && shape.operations == request->operations)
            return SIMPLE_CUTLASS_OK;
        return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    }
    for (auto &plan : plans) {
        if (plan.request.expected_context) continue;
        plan.request = *request;
        plan.identity = identity;
        bool prepared;
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_256_TENSOROP_RELU
        if (wants_native_tensorop_relu(*request)) {
            if (!admits_tuned_device()) {
                plan = {};
                return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
            }
            result->cuda_driver_status = load_native_tensorop_relu(plan);
            prepared = result->cuda_driver_status == CUDA_SUCCESS;
        } else
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_ORDERED_RAGGED
        if (wants_native_ordered(*request)) {
            if (!admits_tuned_device()) {
                plan = {};
                return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
            }
            result->cuda_driver_status = load_native_ordered(plan);
            prepared = result->cuda_driver_status == CUDA_SUCCESS;
        } else
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_512_TMA
        if (wants_native_512(*request)) {
            if (!admits_tuned_device()) {
                plan = {};
                return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
            }
            result->cuda_driver_status = load_native_512(plan);
            prepared = result->cuda_driver_status == CUDA_SUCCESS;
        } else
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS_RELU
        if (wants_native_1024_relu(*request)) {
            if (!admits_tuned_device()) {
                plan = {};
                return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
            }
            result->cuda_driver_status = simple_cutlass_1024_relu_load(plan.native_1024_image, plan.native_1024_kernel);
            prepared = result->cuda_driver_status == CUDA_SUCCESS;
        } else
#endif
#ifdef SIMPLE_CUBLAS_TILE_GB10_CANDIDATE_1024_CUTLASS
        if (prepare_native_1024(*request)) {
            result->cuda_driver_status = simple_cutlass_1024_load(plan.native_1024_image, plan.native_1024_kernel);
            prepared = result->cuda_driver_status == CUDA_SUCCESS;
        } else
#endif
        {
            prepared = (!(request->operations & SIMPLE_CUBLAS_TILE_PLAIN_V1) || plain_prepare(plan, result)) &&
                (!(request->operations & SIMPLE_CUBLAS_TILE_RELU_V1) || relu_prepare(plan, result));
        }
#ifdef SIMPLE_CUBLAS_TILE_GB10_ODD_PLAIN_LT
        prepared = prepared && prepare_tuned_plain(plan, result);
#endif
        if (!prepared) {
            const auto library_status = result->cutlass_status;
            const auto driver_status = result->cuda_driver_status;
            const auto failure = library_status == CUBLAS_STATUS_NOT_SUPPORTED ?
                SIMPLE_CUTLASS_CANNOT_IMPLEMENT : SIMPLE_CUTLASS_INITIALIZE_FAILED;
            if (!drop_plan(plan, result)) return finish(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
            result->cutlass_status = library_status;
            result->cuda_driver_status = driver_status;
            return finish(result, failure);
        }
        plan.ready = true;
        return SIMPLE_CUTLASS_OK;
    }
    return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
}

int32_t rt_tile_aot_executor_begin_capture_v1(const SimpleCutlassSubmitV1 *request,
        SimpleCutlassGemmResultV1 *result) {
    if (!initialize_result(result)) return SIMPLE_CUTLASS_BAD_ABI;
    if (!is_v1(request)) return finish(result, SIMPLE_CUTLASS_BAD_ABI);
    if (request->workspace_address || request->workspace_capacity_bytes)
        return finish(result, SIMPLE_CUTLASS_BAD_WORKSPACE);
    if (!request->stream) return finish(result, SIMPLE_CUTLASS_BAD_STREAM);

    RouteIdentity identity{};
    const auto route = validate_route(request->expected_context, request->stream,
        RouteAccess::Ordinary, identity, result);
    if (route != SIMPLE_CUTLASS_OK) return route;
    const std::lock_guard lock(plans_lock);
    auto *plan = find_plan(request->expected_context, request->stream);
    if (!plan || !plan->ready) return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    const auto owner = match_route(*plan, identity, result);
    if (owner != SIMPLE_CUTLASS_OK) return owner;
    const auto idle = require_idle_stream(request->stream, result);
    if (idle != SIMPLE_CUTLASS_OK) return idle;

    plan->capture_id.reset();
    const auto stream = driver_stream(request->stream);
    result->cuda_driver_status = cuStreamBeginCapture(stream, CU_STREAM_CAPTURE_MODE_THREAD_LOCAL);
    if (result->cuda_driver_status != CUDA_SUCCESS)
        return finish(result, SIMPLE_CUTLASS_BAD_STREAM);

    CUstreamCaptureStatus capture{};
    cuuint64_t capture_id = 0;
    result->cuda_driver_status = cuStreamGetCaptureInfo(stream, &capture, &capture_id,
        nullptr, nullptr, nullptr, nullptr);
    if (result->cuda_driver_status == CUDA_SUCCESS && capture == CU_STREAM_CAPTURE_STATUS_ACTIVE) {
        plan->capture_id = capture_id;
        return SIMPLE_CUTLASS_OK;
    }

    // The child never admits a capture it could not identify. End it only
    // after our own BeginCapture succeeded, before any submissions occurred.
    CUgraph empty_graph = nullptr;
    const auto ended = cuStreamEndCapture(stream, &empty_graph);
    if (ended == CUDA_SUCCESS && empty_graph) {
        const auto released = cuGraphDestroy(empty_graph);
        if (released != CUDA_SUCCESS) result->cuda_driver_status = released;
    } else if (ended != CUDA_SUCCESS) {
        result->cuda_driver_status = ended;
    }
    return finish(result, SIMPLE_CUTLASS_BAD_STREAM);
}

int32_t rt_tile_aot_executor_retire_v1(uint64_t context, uint64_t stream,
        SimpleCutlassGemmResultV1 *result) {
    if (!initialize_result(result)) return SIMPLE_CUTLASS_BAD_ABI;
    RouteIdentity identity{};
    const auto route = validate_route(context, stream, RouteAccess::Ordinary, identity, result);
    if (route != SIMPLE_CUTLASS_OK) return route;
    const std::lock_guard lock(plans_lock);
    auto *plan = find_plan(context, stream);
    if (!plan) return finish(result, SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    const auto owner = match_route(*plan, identity, result);
    if (owner != SIMPLE_CUTLASS_OK) return owner;
    // Only the matching owner can close the plan. Capture and pending
    // refusal happen before resource teardown and are safe to retry.
    plan->ready = false;
    const auto idle = require_idle_stream(stream, result);
    if (idle != SIMPLE_CUTLASS_OK) return idle;
    if (!drop_plan(*plan, result)) return finish(result, SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    return SIMPLE_CUTLASS_OK;
}

int32_t rt_tile_aot_gemm_inspect_v1(const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    return inspect(gemm, result);
}

int32_t rt_tile_aot_gemm_relu_inspect_v1(const SimpleCutlassGemmV1 *gemm, SimpleCutlassGemmResultV1 *result) {
    return inspect(gemm, result);
}

int32_t rt_tile_aot_gemm_submit_v1(const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *request,
        SimpleCutlassGemmResultV1 *result) {
    return submit(gemm, request, result, SIMPLE_CUBLAS_TILE_PLAIN_V1);
}

int32_t rt_tile_aot_gemm_relu_submit_v1(const SimpleCutlassGemmV1 *gemm, const SimpleCutlassSubmitV1 *request,
        SimpleCutlassGemmResultV1 *result) {
    return submit(gemm, request, result, SIMPLE_CUBLAS_TILE_RELU_V1);
}
