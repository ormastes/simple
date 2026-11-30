// Host fault injection against the exact Linux child DSO. No physical CUDA calls.
enum Fault {
    BeginCapture = 1, CaptureInfo = 2, CaptureEnd = 4, EmptyGraphDestroy = 8,
    WorkspaceSetup = 16, WorkspaceFree = 32, ReluHeuristic = 64, ReluDescriptorDestroy = 128,
};

enum Counter {
    Create, AssignWorkspace, Launch, Destroy, Free, Stream, Begin, End,
    DestroyGraph, ReluCreate, ReluDestroyStep, ReluLaunch,
};

#ifdef SIMPLE_CUBLAS_TILE_HOST_INTERPOSER
#include <cuda.h>
#include <cublas_v2.h>
#include <cublasLt.h>
#include <cassert>
#include <cstddef>
#include <cstdint>

namespace {
int creates, workspaces, launches, destroys, frees, stream_declarations;
bool fail_launch, fail_destroy;
unsigned faults;
int begins, ends, graph_destroys, relu_creates, relu_destroy_steps, relu_launches;
int relu_layouts;
unsigned relu_preferences;
unsigned long long context_epoch = 1, stream_epoch = 1;
bool capture, pending, foreign_span;
cuuint64_t capture_epoch = 0;
size_t span_bytes = 80;
constexpr uintptr_t context_id = 0xA000, stream_id = 0xA001;
constexpr CUdeviceptr workspace = 0x100000;
cublasHandle_t handle = reinterpret_cast<cublasHandle_t>(0x123000);
}
extern "C" int fixture_count(int index) {
    const int values[] = {creates, workspaces, launches, destroys, frees, stream_declarations,
        begins, ends, graph_destroys, relu_creates, relu_destroy_steps, relu_launches};
    return values[index];
}
extern "C" void fixture_faults(unsigned requested) { faults = requested; }
extern "C" void fixture_fail(int launch, int destroy) {
    fail_launch = launch != 0;
    fail_destroy = destroy != 0;
}
CUresult cuCtxGetCurrent(CUcontext *context) {
    *context = reinterpret_cast<CUcontext>(context_id);
    return CUDA_SUCCESS;
}
CUresult cuStreamGetCtx(CUstream stream, CUcontext *context) {
    *context = reinterpret_cast<CUcontext>(stream == reinterpret_cast<CUstream>(stream_id) ? context_id : 0xB000);
    return CUDA_SUCCESS;
}
extern "C" void fixture_route(int context, int stream, int capturing, int busy, int foreign, size_t span) {
    context_epoch = context;
    stream_epoch = stream;
    if (capturing && !capture) ++capture_epoch;
    capture = capturing != 0;
    pending = busy != 0;
    foreign_span = foreign != 0;
    span_bytes = span;
}
CUresult cuCtxGetId(CUcontext context, unsigned long long *identity) {
    assert(context == reinterpret_cast<CUcontext>(context_id));
    *identity = context_epoch;
    return CUDA_SUCCESS;
}
CUresult cuStreamGetId(CUstream stream, unsigned long long *identity) {
    assert(stream == reinterpret_cast<CUstream>(stream_id));
    if (capture) return CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED;
    *identity = stream_epoch;
    return CUDA_SUCCESS;
}
CUresult cuStreamGetCaptureInfo(CUstream stream, CUstreamCaptureStatus *status, cuuint64_t *id,
        CUgraph *, const CUgraphNode **, const CUgraphEdgeData **, size_t *) {
    assert(stream == reinterpret_cast<CUstream>(stream_id));
    if (capture && (faults & CaptureInfo)) return CUDA_ERROR_INVALID_HANDLE;
    *status = capture ? CU_STREAM_CAPTURE_STATUS_ACTIVE : CU_STREAM_CAPTURE_STATUS_NONE;
    if (capture && id) *id = capture_epoch;
    return CUDA_SUCCESS;
}
CUresult cuStreamBeginCapture(CUstream stream, CUstreamCaptureMode mode) {
    assert(stream == reinterpret_cast<CUstream>(stream_id));
    assert(mode == CU_STREAM_CAPTURE_MODE_THREAD_LOCAL && !capture && !pending);
    ++begins;
    if (faults & BeginCapture) return CUDA_ERROR_INVALID_VALUE;
    ++capture_epoch;
    capture = true;
    return CUDA_SUCCESS;
}
CUresult cuStreamEndCapture(CUstream stream, CUgraph *graph) {
    assert(stream == reinterpret_cast<CUstream>(stream_id));
    assert(capture);
    ++ends;
    if (faults & CaptureEnd) return CUDA_ERROR_UNKNOWN;
    capture = false;
    *graph = reinterpret_cast<CUgraph>(0xCAFE);
    return CUDA_SUCCESS;
}
CUresult cuGraphDestroy(CUgraph graph) {
    assert(graph == reinterpret_cast<CUgraph>(0xCAFE));
    ++graph_destroys;
    return faults & EmptyGraphDestroy ? CUDA_ERROR_ILLEGAL_STATE : CUDA_SUCCESS;
}
CUresult cuStreamQuery(CUstream stream) {
    assert(stream == reinterpret_cast<CUstream>(stream_id));
    return pending ? CUDA_ERROR_NOT_READY : CUDA_SUCCESS;
}
CUresult cuPointerGetAttribute(void *data, CUpointer_attribute attribute, CUdeviceptr address) {
    assert(attribute == CU_POINTER_ATTRIBUTE_CONTEXT);
    assert(address == 0x10000 || address == 0x20000 || address == 0x30000);
    *static_cast<CUcontext *>(data) = reinterpret_cast<CUcontext>(foreign_span ? 0xB000 : context_id);
    return CUDA_SUCCESS;
}
CUresult cuMemGetAddressRange(CUdeviceptr *base, size_t *size, CUdeviceptr address) {
    assert(address == 0x10000 || address == 0x20000 || address == 0x30000);
    *base = address - 16;
    *size = span_bytes;
    return CUDA_SUCCESS;
}
CUresult cuMemAlloc(CUdeviceptr *value, size_t bytes) {
    assert(bytes == 32u * 1024u * 1024u);
    *value = workspace;
    return CUDA_SUCCESS;
}
CUresult cuMemFree(CUdeviceptr value) {
    assert(value == workspace);
    ++frees;
    return faults & WorkspaceFree ? CUDA_ERROR_UNKNOWN : CUDA_SUCCESS;
}
cublasStatus_t cublasCreate(cublasHandle_t *value) {
    *value = handle;
    ++creates;
    return CUBLAS_STATUS_SUCCESS;
}
cublasStatus_t cublasSetStream(cublasHandle_t value, cudaStream_t stream) {
    assert(value == handle && stream == reinterpret_cast<cudaStream_t>(stream_id));
    ++stream_declarations;
    return CUBLAS_STATUS_SUCCESS;
}
cublasStatus_t cublasSetWorkspace(cublasHandle_t value, void *pointer, size_t bytes) {
    assert(value == handle && reinterpret_cast<uintptr_t>(pointer) == workspace);
    assert(bytes == 32u * 1024u * 1024u && stream_declarations == creates);
    ++workspaces;
    return faults & WorkspaceSetup ? CUBLAS_STATUS_ALLOC_FAILED : CUBLAS_STATUS_SUCCESS;
}
cublasStatus_t cublasDestroy(cublasHandle_t value) {
    assert(value == handle);
    ++destroys;
    return fail_destroy ? CUBLAS_STATUS_INTERNAL_ERROR : CUBLAS_STATUS_SUCCESS;
}
cublasStatus_t cublasGemmEx(cublasHandle_t value, cublasOperation_t ta, cublasOperation_t tb,
        int m, int n, int k, const void *alpha, const void *a, cudaDataType a_type, int lda,
        const void *b, cudaDataType b_type, int ldb, const void *beta, void *out,
        cudaDataType out_type, int ldc, cublasComputeType_t compute, cublasGemmAlgo_t algorithm) {
    assert(value == handle && ta == CUBLAS_OP_N && tb == CUBLAS_OP_N && m == 3 && n == 5 && k == 1);
    assert(a == reinterpret_cast<void *>(0x20000) && b == reinterpret_cast<void *>(0x10000));
    assert(out == reinterpret_cast<void *>(0x30000) && lda == 3 && ldb == 1 && ldc == 3);
    assert(*static_cast<const float *>(alpha) == 1.0f && *static_cast<const float *>(beta) == 0.0f);
    assert(a_type == CUDA_R_16F && b_type == CUDA_R_16F && out_type == CUDA_R_32F);
    assert(compute == CUBLAS_COMPUTE_32F && algorithm == CUBLAS_GEMM_DEFAULT);
    ++launches;
    return fail_launch ? CUBLAS_STATUS_EXECUTION_FAILED : CUBLAS_STATUS_SUCCESS;
}

namespace {
const auto lt_handle = reinterpret_cast<cublasLtHandle_t>(0x1001);
const auto lt_desc = reinterpret_cast<cublasLtMatmulDesc_t>(0x1002);
const auto lt_preference = reinterpret_cast<cublasLtMatmulPreference_t>(0x1003);
const auto lt_right = reinterpret_cast<cublasLtMatrixLayout_t>(0x1004);
const auto lt_left = reinterpret_cast<cublasLtMatrixLayout_t>(0x1005);
const auto lt_output = reinterpret_cast<cublasLtMatrixLayout_t>(0x1006);
int teardown_stage;
bool relu_epilogue;

void record_lt_destroy(int expected) {
    assert(teardown_stage++ == expected);
    ++relu_destroy_steps;
}
}

cublasStatus_t cublasLtCreate(cublasLtHandle_t* result) {
    teardown_stage = relu_layouts = 0;
    relu_preferences = 0;
    relu_epilogue = false;
    ++relu_creates;
    *result = lt_handle;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtDestroy(cublasLtHandle_t value) {
    assert(value == lt_handle);
    record_lt_destroy(5);
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulDescCreate(cublasLtMatmulDesc_t* result, cublasComputeType_t compute, cudaDataType_t scale) {
    assert(compute == CUBLAS_COMPUTE_32F && scale == CUDA_R_32F);
    *result = lt_desc;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulDescSetAttribute(cublasLtMatmulDesc_t desc, cublasLtMatmulDescAttributes_t attr,
        const void* data, size_t bytes) {
    assert(desc == lt_desc && attr == CUBLASLT_MATMUL_DESC_EPILOGUE && bytes == sizeof(cublasLtEpilogue_t));
    assert(*static_cast<const cublasLtEpilogue_t*>(data) == CUBLASLT_EPILOGUE_RELU);
    relu_epilogue = true;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulDescDestroy(cublasLtMatmulDesc_t desc) {
    assert(desc == lt_desc);
    record_lt_destroy(4);
    return faults & ReluDescriptorDestroy ? CUBLAS_STATUS_INTERNAL_ERROR : CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatrixLayoutCreate(cublasLtMatrixLayout_t* result, cudaDataType type,
        uint64_t rows, uint64_t cols, int64_t stride) {
    assert(relu_layouts < 3);
    const cublasLtMatrixLayout_t layouts[]{lt_right, lt_left, lt_output};
    const uint64_t expected_rows[]{3, 1, 3}, expected_columns[]{1, 5, 5};
    assert(type == (relu_layouts == 2 ? CUDA_R_32F : CUDA_R_16F));
    assert(rows == expected_rows[relu_layouts] && cols == expected_columns[relu_layouts] && stride == int64_t(rows));
    *result = layouts[relu_layouts++];
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatrixLayoutDestroy(cublasLtMatrixLayout_t desc) {
    assert((desc == lt_output && teardown_stage == 1) || (desc == lt_left && teardown_stage == 2) ||
        (desc == lt_right && teardown_stage == 3));
    record_lt_destroy(teardown_stage);
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulPreferenceCreate(cublasLtMatmulPreference_t* result) {
    *result = lt_preference;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulPreferenceSetAttribute(cublasLtMatmulPreference_t preference,
        cublasLtMatmulPreferenceAttributes_t attr, const void* data, size_t bytes) {
    assert(preference == lt_preference);
    if (attr == CUBLASLT_MATMUL_PREF_MAX_WORKSPACE_BYTES) {
        assert(bytes == sizeof(size_t) && *static_cast<const size_t*>(data) == 0);
        relu_preferences |= 1u;
        return CUBLAS_STATUS_SUCCESS;
    }
    const cublasLtMatmulPreferenceAttributes_t alignment[]{CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_A_BYTES,
        CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_B_BYTES, CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_C_BYTES,
        CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_D_BYTES};
    for (unsigned i = 0; i < 4; ++i) {
        if (attr != alignment[i]) continue;
        assert(bytes == sizeof(uint32_t) && *static_cast<const uint32_t*>(data) == (i < 2 ? 2u : 4u));
        relu_preferences |= 1u << (i + 1);
        return CUBLAS_STATUS_SUCCESS;
    }
    assert(false);
    return CUBLAS_STATUS_INVALID_VALUE;
}

cublasStatus_t cublasLtMatmulPreferenceDestroy(cublasLtMatmulPreference_t preference) {
    assert(preference == lt_preference);
    record_lt_destroy(0);
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulAlgoGetHeuristic(cublasLtHandle_t handle, cublasLtMatmulDesc_t desc,
        cublasLtMatrixLayout_t a, cublasLtMatrixLayout_t b, cublasLtMatrixLayout_t c, cublasLtMatrixLayout_t d,
        cublasLtMatmulPreference_t preference, int limit, cublasLtMatmulHeuristicResult_t* result, int* count) {
    assert(handle == lt_handle && desc == lt_desc && relu_epilogue);
    assert(a == lt_right && b == lt_left && c == lt_output && d == lt_output);
    assert(preference == lt_preference && relu_preferences == 31u && limit >= 2);
    result[0].state = CUBLAS_STATUS_SUCCESS;
    result[0].workspaceSize = 64; // Reject a superficially valid workspace-using candidate.
    result[1].state = CUBLAS_STATUS_SUCCESS;
    result[1].workspaceSize = 0;
    *count = 2;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulAlgoCapGetAttribute(const cublasLtMatmulAlgo_t*, cublasLtMatmulAlgoCapAttributes_t attr,
        void* data, size_t size, size_t* written) {
    assert(attr == CUBLASLT_ALGO_CAP_NUMERICAL_IMPL_FLAGS && size == sizeof(uint64_t));
    *static_cast<uint64_t*>(data) = CUBLASLT_NUMERICAL_IMPL_FLAGS_ACCUMULATOR_32F;
    *written = faults & ReluHeuristic ? 0 : size;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulAlgoConfigGetAttribute(const cublasLtMatmulAlgo_t*, cublasLtMatmulAlgoConfigAttributes_t attr,
        void* data, size_t size, size_t* written) {
    assert(attr == CUBLASLT_ALGO_CONFIG_SPLITK_NUM && size == sizeof(uint32_t));
    *static_cast<uint32_t*>(data) = 1;
    *written = size;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmul(cublasLtHandle_t handle, cublasLtMatmulDesc_t desc, const void* alpha,
        const void* a, cublasLtMatrixLayout_t a_desc, const void* b, cublasLtMatrixLayout_t b_desc,
        const void* beta, const void* c, cublasLtMatrixLayout_t c_desc, void* d, cublasLtMatrixLayout_t d_desc,
        const cublasLtMatmulAlgo_t* algorithm, void* workspace, size_t bytes, cudaStream_t stream) {
    assert(handle == lt_handle && desc == lt_desc && relu_epilogue && algorithm);
    assert(a_desc == lt_right && b_desc == lt_left && c_desc == lt_output && d_desc == lt_output);
    assert(a == reinterpret_cast<void*>(0x20000) && b == reinterpret_cast<void*>(0x10000));
    assert(c == d && d == reinterpret_cast<void*>(0x30000) && stream == reinterpret_cast<cudaStream_t>(stream_id));
    assert(*static_cast<const float*>(alpha) == 1.0f && *static_cast<const float*>(beta) == 0.0f);
    assert(!workspace && bytes == 0);
    ++relu_launches;
    return CUBLAS_STATUS_SUCCESS;
}
#else
#include "simple_cublas_tile_aot_v1.h"

#include <cassert>
#include <cstdio>
#include <cstring>
#include <cuda.h>
#include <cublas_v2.h>
#include <dlfcn.h>

template <typename T>
T symbol(void *library, const char *name) {
    auto value = dlvsym(library, name, "SIMPLE_TILE_AOT_1.0");
    assert(value);
    return reinterpret_cast<T>(value);
}

int main(int argc, char **argv) {
    assert(argc == 2 || argc == 3);
    auto counts = reinterpret_cast<int (*)(int)>(dlsym(RTLD_DEFAULT, "fixture_count"));
    auto fail = reinterpret_cast<void (*)(int, int)>(dlsym(RTLD_DEFAULT, "fixture_fail"));
    auto route = reinterpret_cast<void (*)(int, int, int, int, int, size_t)>(
        dlsym(RTLD_DEFAULT, "fixture_route"));
    auto faults = reinterpret_cast<void (*)(unsigned)>(dlsym(RTLD_DEFAULT, "fixture_faults"));
    assert(counts && fail && route && faults);
    auto *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    assert(lib);
    auto prepare = symbol<decltype(&rt_tile_aot_executor_prepare_v1)>(lib, "rt_tile_aot_executor_prepare_v1");
    auto begin_capture = symbol<decltype(&rt_tile_aot_executor_begin_capture_v1)>(
        lib, "rt_tile_aot_executor_begin_capture_v1");
    auto retire = symbol<decltype(&rt_tile_aot_executor_retire_v1)>(lib, "rt_tile_aot_executor_retire_v1");
    auto submit = symbol<decltype(&rt_tile_aot_gemm_submit_v1)>(lib, "rt_tile_aot_gemm_submit_v1");
    auto relu = symbol<decltype(&rt_tile_aot_gemm_relu_submit_v1)>(lib, "rt_tile_aot_gemm_relu_submit_v1");
    auto inspect = symbol<decltype(&rt_tile_aot_gemm_inspect_v1)>(lib, "rt_tile_aot_gemm_inspect_v1");
    const SimpleCutlassGemmV1 gemm{72, 1, 5, 3, 1, 0, 0x10000, 0x20000, 0x30000, 12, 8, 60};
    const SimpleCutlassSubmitV1 submit_record{40, 1, 0xA000, 0xA001, 0, 0};
    SimpleCutlassGemmResultV1 result{32, 1, 0, 0, 0, 0, 0};
    SimpleCuBlasLtPrepareV1 plan{40, 1, 5, 3, 1, SIMPLE_CUBLAS_TILE_PLAIN_V1, 0xA000, 0xA001};
    if (argc == 3 && std::strcmp(argv[2], "capture-faults") == 0) {
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        faults(BeginCapture);
        assert(begin_capture(&submit_record, &result) == SIMPLE_CUTLASS_BAD_STREAM);
        assert(result.cuda_driver_status == CUDA_ERROR_INVALID_VALUE && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(counts(Begin) == 1 && counts(End) == 0 && counts(DestroyGraph) == 0);

        faults(CaptureInfo);
        assert(begin_capture(&submit_record, &result) == SIMPLE_CUTLASS_BAD_STREAM);
        assert(result.cuda_driver_status == CUDA_ERROR_INVALID_HANDLE && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(counts(Begin) == 2 && counts(End) == 1 && counts(DestroyGraph) == 1);
        faults(CaptureInfo | EmptyGraphDestroy);
        assert(begin_capture(&submit_record, &result) == SIMPLE_CUTLASS_BAD_STREAM);
        assert(result.cuda_driver_status == CUDA_ERROR_ILLEGAL_STATE && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(counts(Begin) == 3 && counts(End) == 2 && counts(DestroyGraph) == 2);

        faults(CaptureInfo | CaptureEnd);
        assert(begin_capture(&submit_record, &result) == SIMPLE_CUTLASS_BAD_STREAM);
        assert(result.cuda_driver_status == CUDA_ERROR_UNKNOWN && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(counts(Begin) == 4 && counts(End) == 3 && counts(DestroyGraph) == 2);
        faults(0);
        assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_BAD_STREAM);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_BAD_STREAM);
        assert(counts(Launch) == 0 && counts(Destroy) == 0 && counts(Free) == 0);
        route(1, 1, 0, 0, 0, 80); // simulate owner resolving the unsuccessful empty capture
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(Destroy) == 1 && counts(Free) == 1);
        std::puts("PASS capture failure, graph cleanup statuses, no admission, and retained owner");
        return 0;
    }

    if (argc == 3 && std::strcmp(argv[2], "rollback-faults") == 0) {
        faults(WorkspaceSetup);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_INITIALIZE_FAILED);
        assert(result.cutlass_status == CUBLAS_STATUS_ALLOC_FAILED && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(counts(Create) == 1 && counts(AssignWorkspace) == 1 && counts(Destroy) == 1 && counts(Free) == 1);
        assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        faults(0);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);

        faults(WorkspaceSetup | WorkspaceFree);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(result.cuda_driver_status == CUDA_ERROR_UNKNOWN && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        faults(0);
        assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(result.cuda_driver_status == CUDA_ERROR_UNKNOWN && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(counts(Create) == 3 && counts(Destroy) == 3 && counts(Free) == 3 && counts(Launch) == 0);
        std::puts("PASS partial prepare rollback, cleanup failure diagnostic, and no duplicate retire");
        return 0;
    }

    if (argc == 3 && std::strcmp(argv[2], "relu") == 0) {
        plan.operations = SIMPLE_CUBLAS_TILE_RELU_V1;
        faults(ReluHeuristic);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(result.cutlass_status == CUBLAS_STATUS_NOT_SUPPORTED && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(counts(ReluCreate) == 1 && counts(ReluDestroyStep) == 6 && counts(ReluLaunch) == 0);
        faults(0);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK && result.workspace_bytes == 0);
        assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(relu(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_OK && result.phase == SIMPLE_CUTLASS_ENQUEUED);
        assert(counts(ReluLaunch) == 1 && counts(Launch) == 0);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(ReluCreate) == 2 && counts(ReluDestroyStep) == 12);

        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        faults(ReluDescriptorDestroy);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(result.cutlass_status == CUBLAS_STATUS_INTERNAL_ERROR && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        faults(0);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(result.cutlass_status == CUBLAS_STATUS_INTERNAL_ERROR && counts(ReluDestroyStep) == 17);
        assert(relu(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(counts(ReluCreate) == 3 && counts(ReluLaunch) == 1 && counts(Free) == 0);
        std::puts("PASS hosted ReLU descriptors, heuristic rejection, dispatch ABI, and ordered teardown");
        return 0;
    }

    assert(argc == 2);
    auto maximum = gemm;
    maximum.m = maximum.n = maximum.k = SIMPLE_CUTLASS_MAX_DIMENSION_V1;
    maximum.a_address = 0x100000000000;
    maximum.b_address = 0x200000000000;
    maximum.d_address = 0x300000000000;
    const uint64_t elements = uint64_t(maximum.m) * maximum.m;
    maximum.a_capacity_bytes = maximum.b_capacity_bytes = elements * 2;
    maximum.d_capacity_bytes = elements * 4;
    assert(inspect(&maximum, &result) == 0 && result.workspace_bytes == 0);
    ++maximum.m;
    assert(inspect(&maximum, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT && counts(0) == 0);
    route(1, 1, 1, 0, 0, 80);
    assert(prepare(&plan, &result) == SIMPLE_CUTLASS_BAD_STREAM && counts(0) == 0);
    assert(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
    route(1, 1, 0, 1, 0, 80);
    assert(prepare(&plan, &result) == SIMPLE_CUTLASS_BAD_STREAM && counts(0) == 0);
    assert(result.cuda_driver_status == CUDA_ERROR_NOT_READY);
    route(1, 1, 0, 0, 0, 80);
    assert(prepare(&plan, &result) == 0 && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
    assert(prepare(&plan, &result) == 0 && counts(0) == 1 && counts(1) == 1);
    auto wrong = plan;
    wrong.n = 4;
    assert(prepare(&wrong, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    auto mismatched = submit_record;
    mismatched.stream = 0xB001;
    assert(submit(&gemm, &mismatched, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    assert(relu(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    route(2, 1, 0, 0, 0, 80);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);
    assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_BAD_CURRENT_CONTEXT);
    route(1, 2, 0, 0, 0, 80);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    route(1, 1, 0, 0, 1, 80);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_BAD_SPANS);
    route(1, 1, 0, 0, 0, 75);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_BAD_SPANS);
    assert(counts(2) == 0 && counts(3) == 0 && counts(4) == 0);
    route(1, 1, 1, 0, 0, 76);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    assert(result.cuda_driver_status == CUDA_SUCCESS && counts(2) == 0);
    route(1, 1, 0, 0, 0, 76);
    assert(begin_capture(&submit_record, &result) == 0 && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
    assert(begin_capture(&submit_record, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    route(1, 1, 1, 0, 1, 76);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_BAD_SPANS && counts(2) == 0);
    route(1, 1, 1, 0, 0, 76);
    for (int i = 0; i < 4; ++i) {
        assert(submit(&gemm, &submit_record, &result) == 0 && result.phase == SIMPLE_CUTLASS_ENQUEUED);
        assert(counts(0) == 1 && counts(1) == 1 && counts(3) == 0 && counts(4) == 0);
    }
    assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    route(1, 1, 0, 0, 0, 76);
    route(1, 1, 1, 0, 0, 76);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_BAD_STREAM && counts(2) == 4);
    route(1, 1, 0, 1, 0, 76);
    assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_BAD_STREAM);
    assert(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION && result.cuda_driver_status == CUDA_ERROR_NOT_READY);
    assert(counts(3) == 0 && counts(4) == 0);
    route(1, 1, 0, 0, 0, 76);
    assert(retire(plan.expected_context, plan.stream, &result) == 0);
    assert(counts(2) == 4 && counts(3) == 1 && counts(4) == 1);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);

    assert(prepare(&plan, &result) == 0);
    fail(1, 0);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    assert(result.phase == SIMPLE_CUTLASS_LAUNCH_ATTEMPTED);
    assert(submit(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT && counts(2) == 5);
    fail(0, 0);
    assert(retire(plan.expected_context, plan.stream, &result) == 0 && counts(4) == 2);

    assert(prepare(&plan, &result) == 0);
    fail(0, 1);
    assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    assert(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION && result.cutlass_status == CUBLAS_STATUS_INTERNAL_ERROR);
    assert(prepare(&plan, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
    assert(counts(3) == 3 && counts(4) == 2);
    std::puts("PASS hosted identity, spans, graph-phase checks, exact GemmEx and retirement retention");
}
#endif
