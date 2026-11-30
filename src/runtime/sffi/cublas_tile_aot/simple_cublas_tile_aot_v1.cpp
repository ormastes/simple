#include "simple_cublas_tile_aot_v1.h"

#include <cuda.h>
#include <cublasLt.h>
#include <cublas_v2.h>
#include <cuda_runtime_api.h>

#include <array>
#include <cstddef>
#include <limits>
#include <mutex>
#include <optional>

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
    cublasHandle_t plain = nullptr;
    CUdeviceptr plain_workspace = 0;
    cublasLtHandle_t lt = nullptr;
    cublasLtMatmulDesc_t relu = nullptr;
    cublasLtMatrixLayout_t transposed_b = nullptr;
    cublasLtMatrixLayout_t transposed_a = nullptr;
    cublasLtMatrixLayout_t transposed_output = nullptr;
    cublasLtMatmulPreference_t preference = nullptr;
    cublasLtMatmulAlgo_t relu_algorithm{};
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

bool relu_prepare(PreparedTile &plan, SimpleCutlassGemmResultV1 *result) {
    const auto &shape = plan.request;
    const cublasLtEpilogue_t epilogue = CUBLASLT_EPILOGUE_RELU;
    const size_t maximum_workspace = 0;
    const cublasStatus_t setup = [&]() -> cublasStatus_t {
        auto status = cublasLtCreate(&plan.lt);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        status = cublasLtMatmulDescCreate(&plan.relu, CUBLAS_COMPUTE_32F, CUDA_R_32F);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        status = cublasLtMatmulDescSetAttribute(plan.relu, CUBLASLT_MATMUL_DESC_EPILOGUE,
            &epilogue, sizeof(epilogue));
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        // Compact row-major D=A*B is compact column-major D^T=B^T*A^T.
        status = cublasLtMatrixLayoutCreate(&plan.transposed_b, CUDA_R_16F, shape.n, shape.k, shape.n);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        status = cublasLtMatrixLayoutCreate(&plan.transposed_a, CUDA_R_16F, shape.k, shape.m, shape.k);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        status = cublasLtMatrixLayoutCreate(&plan.transposed_output, CUDA_R_32F, shape.n, shape.m, shape.n);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        status = cublasLtMatmulPreferenceCreate(&plan.preference);
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        status = cublasLtMatmulPreferenceSetAttribute(plan.preference, CUBLASLT_MATMUL_PREF_MAX_WORKSPACE_BYTES,
            &maximum_workspace, sizeof(maximum_workspace));
        if (status != CUBLAS_STATUS_SUCCESS) return status;
        const cublasLtMatmulPreferenceAttributes_t alignments[] = {
            CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_A_BYTES, CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_B_BYTES,
            CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_C_BYTES, CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_D_BYTES
        };
        for (size_t i = 0; i < 4; ++i) {
            const uint32_t bytes = i < 2 ? relu_fp16_alignment : relu_fp32_alignment;
            status = cublasLtMatmulPreferenceSetAttribute(plan.preference, alignments[i], &bytes, sizeof(bytes));
            if (status != CUBLAS_STATUS_SUCCESS) return status;
        }
        return CUBLAS_STATUS_SUCCESS;
    }();
    result->cutlass_status = setup;
    if (setup != CUBLAS_STATUS_SUCCESS) return false;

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

    const auto a = reinterpret_cast<const void *>(gemm->a_address);
    const auto b = reinterpret_cast<const void *>(gemm->b_address);
    const auto d = reinterpret_cast<void *>(gemm->d_address);
    result->phase = SIMPLE_CUTLASS_LAUNCH_ATTEMPTED;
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
        if (((request->operations & SIMPLE_CUBLAS_TILE_PLAIN_V1) && !plain_prepare(plan, result)) ||
            ((request->operations & SIMPLE_CUBLAS_TILE_RELU_V1) && !relu_prepare(plan, result))) {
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
