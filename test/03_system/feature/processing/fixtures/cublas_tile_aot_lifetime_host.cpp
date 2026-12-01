// Host fault injection against the exact Linux child DSO. No physical CUDA calls.
enum Fault {
    BeginCapture = 1, CaptureInfo = 2, CaptureEnd = 4, EmptyGraphDestroy = 8,
    WorkspaceSetup = 16, WorkspaceFree = 32, ReluHeuristic = 64, ReluDescriptorDestroy = 128,
    TunedFixture = 256, TunedVersionMismatch = 512, TunedDescriptorRefusal = 1024, TunedMixed = 2048,
    TunedCube = 4096, TunedWrongCubeKey = 8192, TunedNearCube = 16384,
    TunedCube128 = 32768, Tuned128NoTile = 65536, Tuned128Direct = 131072,
    Native1024BadParams = 262144, Native1024BadIssue = 524288, Native1024BadUnload = 1048576,
    Native512Fixture = 2097152, Native512BadParams = 4194304, Native512BadEncode = 8388608,
    Native512AlternateSpans = 16777216, Native512Relu = 33554432,
    OrderedRagged = 67108864, OrderedRaggedRelu = 134217728, Native256Relu = 268435456, Native1024Relu = 536870912, Native128Relu = 1073741824,
};

enum Counter {
    Create, AssignWorkspace, Launch, Destroy, Free, Stream, Begin, End,
    DestroyGraph, ReluCreate, ReluDestroyStep, ReluLaunch, NativeLoad, NativeIssue, NativeUnload, TensorMapEncode,
};

#ifdef SIMPLE_CUBLAS_TILE_HOST_INTERPOSER
#include <cuda.h>
#include <cublas_v2.h>
#include <cublasLt.h>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <cstring>

namespace {
int creates, workspaces, launches, destroys, frees, stream_declarations;
bool fail_launch, fail_destroy;
unsigned faults;
int begins, ends, graph_destroys, relu_creates, relu_destroy_steps, relu_launches;
int relu_layouts;
int native_loads, native_launches, native_unloads, map_encodes;
unsigned maps_for_launch;
constexpr uintptr_t tma_span_shift = 0x100000;
unsigned relu_preferences;
unsigned long long context_epoch = 1, stream_epoch = 1;
bool capture, pending, foreign_span;
cuuint64_t capture_epoch = 0;
size_t span_bytes = 80;
constexpr uintptr_t context_id = 0xA000, stream_id = 0xA001;
constexpr CUdeviceptr workspace = 0x100000;
constexpr uintptr_t tuned_a = 0x400000, tuned_b = 0x800000, tuned_out = 0xa00000;

bool valid_operand(CUdeviceptr address) {
    if (faults & Native512AlternateSpans)
        return address == tuned_a + tma_span_shift || address == tuned_b + tma_span_shift || address == tuned_out;
    if (faults & TunedFixture)
        return address == tuned_a || address == tuned_a + 2 || address == tuned_b || address == tuned_out;
    return address == 0x10000 || address == 0x20000 || address == 0x30000;
}
cublasHandle_t handle = reinterpret_cast<cublasHandle_t>(0x123000);
}
extern "C" int fixture_count(int index) {
    const int values[] = {creates, workspaces, launches, destroys, frees, stream_declarations,
        begins, ends, graph_destroys, relu_creates, relu_destroy_steps, relu_launches, native_loads, native_launches, native_unloads, map_encodes};
    return values[index];
}
extern "C" void fixture_faults(unsigned requested) { faults = requested; }
extern "C" void fixture_fail(int launch, int destroy) {
    fail_launch = launch != 0;
    fail_destroy = destroy != 0;
}
CUresult cuModuleLoadData(CUmodule *module, const void *image) {
    assert(!capture && !pending && std::memcmp(image, "\177ELF", 4) == 0);
    ++native_loads;
    *module = reinterpret_cast<CUmodule>(0xBB00);
    return CUDA_SUCCESS;
}
CUresult cuModuleGetFunction(CUfunction *kernel, CUmodule module, const char *entry) {
    assert(module == reinterpret_cast<CUmodule>(0xBB00));
    if (faults & OrderedRagged) {
        const auto expected = faults & OrderedRaggedRelu ? "processing_exact_33x47x29_ordered_relu_f16_f32" :
            "processing_exact_33x47x29_ordered_f16_f32";
        assert(std::strcmp(entry, expected) == 0);
        *kernel = reinterpret_cast<CUfunction>(0xBB03);
    } else if (faults & Native128Relu) {
        assert(std::strcmp(entry, "simple_f16_128_ordered_relu_16x32") == 0);
        *kernel = reinterpret_cast<CUfunction>(0xBB05);
    } else if (faults & Native256Relu) {
        assert(std::strcmp(entry, "simple_f16_256_triple32x64_relu") == 0);
        *kernel = reinterpret_cast<CUfunction>(0xBB04);
    } else if (faults & Native512Fixture) {
        const auto expected = faults & Native512Relu ? "gb10_f16_512_tma_six_column_tiles_relu" :
            "gb10_f16_512_tma_six_column_tiles";
        assert(std::strcmp(entry, expected) == 0);
        *kernel = reinterpret_cast<CUfunction>(0xBB02);
    } else {
        assert(std::strstr(entry, "GemmShapeILi64ELi128ELi32E"));
        assert(std::strstr(entry, SIMPLE_TEST_1024_STAGES == 2 ? "MmaPipelined" : "MmaMultistage"));
        assert((std::strstr(entry, "OrderedRelu") != nullptr) == ((faults & Native1024Relu) != 0));
        *kernel = reinterpret_cast<CUfunction>(0xBB01);
    }
    return CUDA_SUCCESS;
}
CUresult cuFuncGetParamInfo(CUfunction kernel, size_t index, size_t *offset, size_t *bytes) {
    if (kernel == reinterpret_cast<CUfunction>(0xBB03) ||
        kernel == reinterpret_cast<CUfunction>(0xBB04) ||
        kernel == reinterpret_cast<CUfunction>(0xBB05)) {
        if (index >= 3) return CUDA_ERROR_INVALID_VALUE;
        *offset = index * 8;
        *bytes = faults & Native512BadParams ? 7 : 8;
        return CUDA_SUCCESS;
    }
    if (kernel == reinterpret_cast<CUfunction>(0xBB02)) {
        if (index >= 5) return CUDA_ERROR_INVALID_VALUE;
        *offset = index * 128;
        *bytes = index == 4 ? 8 : (faults & Native512BadParams ? 127 : 128);
        return CUDA_SUCCESS;
    }
    assert(kernel == reinterpret_cast<CUfunction>(0xBB01));
    if (index != 0) return CUDA_ERROR_INVALID_VALUE;
    *offset = 0;
    *bytes = faults & Native1024BadParams ? 367 : 368;
    return CUDA_SUCCESS;
}
CUresult cuFuncGetAttribute(int *value, CUfunction_attribute attribute, CUfunction kernel) {
    const bool ordered = kernel == reinterpret_cast<CUfunction>(0xBB03);
    const bool fused128 = kernel == reinterpret_cast<CUfunction>(0xBB05);
    const bool fused256 = kernel == reinterpret_cast<CUfunction>(0xBB04);
    assert(ordered || fused128 || fused256 || kernel == reinterpret_cast<CUfunction>(0xBB01) || kernel == reinterpret_cast<CUfunction>(0xBB02));
    switch (attribute) {
    case CU_FUNC_ATTRIBUTE_BINARY_VERSION: *value = 121; break;
    case CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK: *value = ordered ? 64 : (fused128 || fused256) ? 256 : 128; break;
    case CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES: *value = 36864; break;
    case CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES: *value = ordered ? 0 : fused128 ? 9216 : fused256 ? 18432 : 40976; break;
    case CU_FUNC_ATTRIBUTE_NUM_REGS: *value = ordered ? 39 : fused128 ? 34 : fused256 ? 62 : faults & Native1024Relu ? 163 : 102; break;
    default: assert(false); return CUDA_ERROR_INVALID_VALUE;
    }
    return CUDA_SUCCESS;
}
CUresult cuTensorMapEncodeTiled(CUtensorMap *map, CUtensorMapDataType dtype, cuuint32_t rank,
        void *base, const cuuint64_t *extents, const cuuint64_t *strides, const cuuint32_t *box,
        const cuuint32_t *elements, CUtensorMapInterleave interleave, CUtensorMapSwizzle swizzle,
        CUtensorMapL2promotion promotion, CUtensorMapFloatOOBfill fill) {
    assert(faults & Native512Fixture);
    assert(map && reinterpret_cast<uintptr_t>(map) % 64 == 0);
    assert(dtype == CU_TENSOR_MAP_DATA_TYPE_FLOAT16 && rank == 2);
    assert(extents[0] == 512 && extents[1] == 512 && strides[0] == 1024);
    assert(elements[0] == 1 && elements[1] == 1 && box[1] == 64);
    assert(interleave == CU_TENSOR_MAP_INTERLEAVE_NONE && promotion == CU_TENSOR_MAP_L2_PROMOTION_NONE &&
        fill == CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
    ++map_encodes;
    if (faults & Native512BadEncode) return CUDA_ERROR_INVALID_VALUE;
    constexpr unsigned widths[]{64, 64, 16, 32};
    const auto index = maps_for_launch++;
    assert(index < 4 && box[0] == widths[index]);
    assert(swizzle == (index < 2 ? CU_TENSOR_MAP_SWIZZLE_128B : CU_TENSOR_MAP_SWIZZLE_NONE));
    const auto shift = faults & Native512AlternateSpans ? tma_span_shift : 0;
    const uint64_t expected = (index == 0 ? tuned_a : tuned_b) + shift;
    assert(reinterpret_cast<uintptr_t>(base) == expected);
    std::memcpy(map, &expected, sizeof(expected));
    return CUDA_SUCCESS;
}
CUresult cuLaunchKernel(CUfunction kernel, unsigned gx, unsigned gy, unsigned gz,
        unsigned bx, unsigned by, unsigned bz, unsigned shared, CUstream stream,
        void **parameters, void **extra) {
    if (kernel == reinterpret_cast<CUfunction>(0xBB03) || kernel == reinterpret_cast<CUfunction>(0xBB04) ||
        kernel == reinterpret_cast<CUfunction>(0xBB05)) {
        const bool tensorop = kernel != reinterpret_cast<CUfunction>(0xBB03);
        assert(stream == reinterpret_cast<CUstream>(stream_id));
        assert(gx == (tensorop ? 32u : 33u) && gy == 1 && gz == 1 && bx == (tensorop ? 128u : 64u) && by == 1 && bz == 1 && shared == 0);
        assert(parameters && !extra);
        const auto shift = faults & Native512AlternateSpans ? tma_span_shift : 0;
        assert(*static_cast<const CUdeviceptr *>(parameters[0]) == tuned_a + shift);
        assert(*static_cast<const CUdeviceptr *>(parameters[1]) == tuned_b + shift);
        assert(*static_cast<const CUdeviceptr *>(parameters[2]) == tuned_out);
        ++native_launches;
        return faults & Native1024BadIssue ? CUDA_ERROR_UNKNOWN : CUDA_SUCCESS;
    }
    if (kernel == reinterpret_cast<CUfunction>(0xBB02)) {
        assert(stream == reinterpret_cast<CUstream>(stream_id));
        assert(gx == 48 && gy == 1 && gz == 1 && bx == 128 && by == 1 && bz == 1 && shared == 0);
        assert(maps_for_launch == 4 && parameters && !extra);
        const auto shift = faults & Native512AlternateSpans ? tma_span_shift : 0;
        for (unsigned index = 0; index < 4; ++index) {
            uint64_t base = 0;
            std::memcpy(&base, parameters[index], sizeof(base));
            assert(base == (index == 0 ? tuned_a : tuned_b) + shift);
        }
        assert(*static_cast<const CUdeviceptr *>(parameters[4]) == tuned_out);
        maps_for_launch = 0;
        ++native_launches;
        return faults & Native1024BadIssue ? CUDA_ERROR_UNKNOWN : CUDA_SUCCESS;
    }
    assert(kernel == reinterpret_cast<CUfunction>(0xBB01) && stream == reinterpret_cast<CUstream>(stream_id));
    assert(gx == 16 && gy == 8 && gz == 1 && bx == 128 && by == 1 && bz == 1 && shared == (SIMPLE_TEST_1024_STAGES == 2 ? 24576u : 36864u));
    assert(parameters && parameters[0] && !extra);
    const auto *data = static_cast<const unsigned char*>(parameters[0]);
    unsigned left = 0, right = 0, output = 0;
    for (size_t offset = 0; offset + sizeof(uint64_t) <= 368; offset += sizeof(uint64_t)) {
        uint64_t word = 0;
        std::memcpy(&word, data + offset, sizeof(word));
        left += word == tuned_a;
        right += word == tuned_b;
        output += word == tuned_out;
    }
    assert(left == 1 && right == 1 && output == 2);
    ++native_launches;
    return faults & Native1024BadIssue ? CUDA_ERROR_UNKNOWN : CUDA_SUCCESS;
}
CUresult cuModuleUnload(CUmodule module) {
    assert(module == reinterpret_cast<CUmodule>(0xBB00) && !capture && !pending);
    ++native_unloads;
    return faults & Native1024BadUnload ? CUDA_ERROR_UNKNOWN : CUDA_SUCCESS;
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
    assert(valid_operand(address));
    *static_cast<CUcontext *>(data) = reinterpret_cast<CUcontext>(foreign_span ? 0xB000 : context_id);
    return CUDA_SUCCESS;
}
CUresult cuMemGetAddressRange(CUdeviceptr *base, size_t *size, CUdeviceptr address) {
    assert(valid_operand(address));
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
    assert(value == handle && ta == CUBLAS_OP_N && tb == CUBLAS_OP_N);
    if (faults & TunedFixture) {
        if (faults & TunedCube) {
            const int extent = faults & TunedCube128 ? 128 : 256;
            const int expected_k = faults & TunedNearCube ? extent - 1 : extent;
            assert(m == extent && n == extent && k == expected_k && lda == extent && ldb == expected_k && ldc == extent);
        } else {
            assert(m == 769 && n == 257 && k == 511 && lda == 769 && ldb == 511 && ldc == 769);
        }
        assert(a == reinterpret_cast<void *>(tuned_b) &&
            (b == reinterpret_cast<void *>(tuned_a) || b == reinterpret_cast<void *>(tuned_a + 2)));
        assert(out == reinterpret_cast<void *>(tuned_out));
    } else {
        assert(m == 3 && n == 5 && k == 1 && lda == 3 && ldb == 1 && ldc == 3);
        assert(a == reinterpret_cast<void *>(0x20000) && b == reinterpret_cast<void *>(0x10000));
        assert(out == reinterpret_cast<void *>(0x30000));
    }
    assert(*static_cast<const float *>(alpha) == 1.0f && *static_cast<const float *>(beta) == 0.0f);
    assert(a_type == CUDA_R_16F && b_type == CUDA_R_16F && out_type == CUDA_R_32F);
    assert(compute == CUBLAS_COMPUTE_32F && algorithm == CUBLAS_GEMM_DEFAULT);
    ++launches;
    return fail_launch ? CUBLAS_STATUS_EXECUTION_FAILED : CUBLAS_STATUS_SUCCESS;
}

namespace {
const auto lt_handle = reinterpret_cast<cublasLtHandle_t>(0x1001);
const auto lt_desc = reinterpret_cast<cublasLtMatmulDesc_t>(0x1002);
const auto lt_extra_desc = reinterpret_cast<cublasLtMatmulDesc_t>(0x1007);
const auto lt_preference = reinterpret_cast<cublasLtMatmulPreference_t>(0x1003);
const auto lt_right = reinterpret_cast<cublasLtMatrixLayout_t>(0x1004);
const auto lt_left = reinterpret_cast<cublasLtMatrixLayout_t>(0x1005);
const auto lt_output = reinterpret_cast<cublasLtMatrixLayout_t>(0x1006);
int teardown_stage;
bool correct_epilogue, correct_extra_epilogue;
unsigned descriptors;

bool tuned() { return (faults & TunedFixture) != 0; }
bool mixed() { return (faults & TunedMixed) != 0; }
bool plain_descriptor(cublasLtMatmulDesc_t desc) {
    return tuned() && desc == (mixed() ? lt_extra_desc : lt_desc);
}
bool tuning_preferences() {
    return tuned() && (!mixed() || descriptors == 2);
}
bool has_epilogue(cublasLtMatmulDesc_t desc) {
    return desc == lt_desc ? correct_epilogue : desc == lt_extra_desc && correct_extra_epilogue;
}

void record_lt_destroy(int expected) {
    assert(teardown_stage++ == expected);
    ++relu_destroy_steps;
}
}

cublasStatus_t cublasLtCreate(cublasLtHandle_t* result) {
    teardown_stage = relu_layouts = 0;
    relu_preferences = 0;
    correct_epilogue = correct_extra_epilogue = false;
    descriptors = 0;
    ++relu_creates;
    *result = lt_handle;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtDestroy(cublasLtHandle_t value) {
    assert(value == lt_handle);
    record_lt_destroy(mixed() ? 6 : 5);
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulDescCreate(cublasLtMatmulDesc_t* result, cublasComputeType_t compute, cudaDataType_t scale) {
    assert(compute == CUBLAS_COMPUTE_32F && scale == CUDA_R_32F);
    assert(descriptors < (mixed() ? 2u : 1u));
    *result = descriptors++ == 0 ? lt_desc : lt_extra_desc;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulDescSetAttribute(cublasLtMatmulDesc_t desc, cublasLtMatmulDescAttributes_t attr,
        const void* data, size_t bytes) {
    assert((desc == lt_desc || (mixed() && desc == lt_extra_desc)) &&
        attr == CUBLASLT_MATMUL_DESC_EPILOGUE && bytes == sizeof(cublasLtEpilogue_t));
    assert(*static_cast<const cublasLtEpilogue_t*>(data) ==
        (plain_descriptor(desc) ? CUBLASLT_EPILOGUE_DEFAULT : CUBLASLT_EPILOGUE_RELU));
    (desc == lt_desc ? correct_epilogue : correct_extra_epilogue) = true;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulDescDestroy(cublasLtMatmulDesc_t desc) {
    assert(desc == lt_desc || (mixed() && desc == lt_extra_desc));
    record_lt_destroy(desc == lt_desc ? 4 : 5);
    return faults & ReluDescriptorDestroy ? CUBLAS_STATUS_INTERNAL_ERROR : CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatrixLayoutCreate(cublasLtMatrixLayout_t* result, cudaDataType type,
        uint64_t rows, uint64_t cols, int64_t stride) {
    assert(relu_layouts < 3);
    const cublasLtMatrixLayout_t layouts[]{lt_right, lt_left, lt_output};
    const uint64_t expected_rows[]{tuned() ? 769u : 3u, tuned() ? 511u : 1u, tuned() ? 769u : 3u};
    const uint64_t expected_columns[]{tuned() ? 511u : 1u, tuned() ? 257u : 5u, tuned() ? 257u : 5u};
    assert(type == (relu_layouts == 2 ? CUDA_R_32F : CUDA_R_16F));
    if (faults & TunedCube) {
        const uint64_t extent = faults & TunedCube128 ? 128u : 256u;
        assert(!(faults & TunedNearCube) && rows == extent && cols == extent);
    } else {
        assert(rows == expected_rows[relu_layouts] && cols == expected_columns[relu_layouts]);
    }
    assert(stride == int64_t(rows));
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
        assert(bytes == sizeof(size_t) && *static_cast<const size_t*>(data) == (tuning_preferences() ? 32u * 1024u * 1024u : 0u));
        relu_preferences |= 1u;
        return CUBLAS_STATUS_SUCCESS;
    }
    const cublasLtMatmulPreferenceAttributes_t alignment[]{CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_A_BYTES,
        CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_B_BYTES, CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_C_BYTES,
        CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_D_BYTES};
    for (unsigned i = 0; i < 4; ++i) {
        if (attr != alignment[i]) continue;
        assert(bytes == sizeof(uint32_t) && *static_cast<const uint32_t*>(data) == (tuning_preferences() ? 256u : (i < 2 ? 2u : 4u)));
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
    assert(handle == lt_handle && has_epilogue(desc));
    assert(a == lt_right && b == lt_left && c == lt_output && d == lt_output);
    assert(preference == lt_preference && relu_preferences == 31u && limit >= 2);
    result[0].state = CUBLAS_STATUS_SUCCESS;
    result[0].workspaceSize = 64; // Reject a superficially valid workspace-using candidate.
    result[1].state = CUBLAS_STATUS_SUCCESS;
    result[1].workspaceSize = 0;
    *count = 2;
    if (plain_descriptor(desc)) {
        if (faults & TunedCube) {
            assert(limit == 16);
            // Both rows share ID 67 and meet numerical flags. Only the
            // second row carries the exact custom option from the holdout.
            result[0].state = result[1].state = CUBLAS_STATUS_SUCCESS;
            result[0].workspaceSize = result[1].workspaceSize = 0;
            result[0].algo.data[0] = result[1].algo.data[0] = 67;
            if (faults & TunedCube128) {
                // Refuse a same-ID candidate with wrong tuning. The other
                // candidate is either the exact tile or the explicit seed.
                result[0].algo.data[1] = 3;
                result[0].algo.data[2] = CUBLASLT_MATMUL_TILE_32x32;
                result[1].algo.data[1] = faults & TunedWrongCubeKey ? 3 : 2;
                result[1].algo.data[2] = faults & Tuned128Direct ?
                    CUBLASLT_MATMUL_TILE_32x32 : CUBLASLT_MATMUL_TILE_16x32;
            } else {
                result[0].algo.data[1] = 28;
                result[1].algo.data[1] = faults & TunedWrongCubeKey ? 30 : 29;
            }
        } else {
            assert(limit == 8);
            result[3].state = CUBLAS_STATUS_SUCCESS;
            result[3].workspaceSize = 0;
            result[3].algo.data[0] = 24;
            *count = 4;
        }
    }
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulAlgoCapGetAttribute(const cublasLtMatmulAlgo_t* algo, cublasLtMatmulAlgoCapAttributes_t attr,
        void* data, size_t size, size_t* written) {
    if (attr == CUBLASLT_ALGO_CAP_TILE_IDS) {
        assert((faults & TunedCube128) && !(faults & Tuned128Direct) &&
            algo->data[2] == CUBLASLT_MATMUL_TILE_16x32);
        *written = sizeof(uint32_t);
        if (data) {
            assert(size == sizeof(uint32_t));
            *static_cast<uint32_t*>(data) = faults & Tuned128NoTile ?
                CUBLASLT_MATMUL_TILE_64x64 : CUBLASLT_MATMUL_TILE_32x32;
        } else {
            assert(size == 0);
        }
        return CUBLAS_STATUS_SUCCESS;
    }
    assert(attr == CUBLASLT_ALGO_CAP_NUMERICAL_IMPL_FLAGS && size == sizeof(uint64_t));
    *static_cast<uint64_t*>(data) = CUBLASLT_NUMERICAL_IMPL_FLAGS_ACCUMULATOR_32F |
        (tuned() ? CUBLASLT_NUMERICAL_IMPL_FLAGS_INPUT_16F : 0);
    *written = faults & ReluHeuristic ? 0 : size;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulAlgoConfigGetAttribute(const cublasLtMatmulAlgo_t* algo,
        cublasLtMatmulAlgoConfigAttributes_t attr, void* data, size_t size, size_t* written) {
    *written = size;
    switch (attr) {
    case CUBLASLT_ALGO_CONFIG_ID:
        assert(tuned() && size == sizeof(int32_t));
        *static_cast<int32_t*>(data) = static_cast<int32_t>(algo->data[0]);
        break;
    case CUBLASLT_ALGO_CONFIG_SPLITK_NUM:
        assert(size == sizeof(int32_t));
        // Signed and unsigned probes both read the four-byte value 1.
        *static_cast<int32_t*>(data) = 1;
        break;
    case CUBLASLT_ALGO_CONFIG_REDUCTION_SCHEME:
        assert(tuned() && size == sizeof(uint32_t));
        *static_cast<uint32_t*>(data) = CUBLASLT_REDUCTION_SCHEME_NONE;
        break;
    case CUBLASLT_ALGO_CONFIG_TILE_ID:
    case CUBLASLT_ALGO_CONFIG_STAGES_ID:
    case CUBLASLT_ALGO_CONFIG_CTA_SWIZZLING:
    case CUBLASLT_ALGO_CONFIG_CUSTOM_OPTION:
        assert((faults & TunedCube) && size == sizeof(uint32_t));
        if (attr == CUBLASLT_ALGO_CONFIG_TILE_ID)
            *static_cast<uint32_t*>(data) = faults & TunedCube128 ? static_cast<uint32_t>(algo->data[2]) : 317;
        if (attr == CUBLASLT_ALGO_CONFIG_STAGES_ID) *static_cast<uint32_t*>(data) = 35;
        if (attr == CUBLASLT_ALGO_CONFIG_CTA_SWIZZLING) *static_cast<uint32_t*>(data) = 0;
        if (attr == CUBLASLT_ALGO_CONFIG_CUSTOM_OPTION)
            *static_cast<uint32_t*>(data) = static_cast<uint32_t>(algo->data[1]);
        break;
    case CUBLASLT_ALGO_CONFIG_INNER_SHAPE_ID:
    case CUBLASLT_ALGO_CONFIG_CLUSTER_SHAPE_ID:
        assert((faults & TunedCube) && size == sizeof(uint16_t));
        *static_cast<uint16_t*>(data) = 0;
        break;
    default:
        assert(false);
    }
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmulAlgoConfigSetAttribute(cublasLtMatmulAlgo_t* algo,
        cublasLtMatmulAlgoConfigAttributes_t attr, const void* data, size_t size) {
    assert((faults & TunedCube128) && !(faults & (Tuned128NoTile | Tuned128Direct)));
    assert(algo->data[0] == 67 && algo->data[1] == 2 && algo->data[2] == CUBLASLT_MATMUL_TILE_16x32);
    assert(attr == CUBLASLT_ALGO_CONFIG_TILE_ID && size == sizeof(uint32_t));
    assert(*static_cast<const uint32_t*>(data) == CUBLASLT_MATMUL_TILE_32x32);
    algo->data[2] = CUBLASLT_MATMUL_TILE_32x32;
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasLtMatmul(cublasLtHandle_t handle, cublasLtMatmulDesc_t desc, const void* alpha,
        const void* a, cublasLtMatrixLayout_t a_desc, const void* b, cublasLtMatrixLayout_t b_desc,
        const void* beta, const void* c, cublasLtMatrixLayout_t c_desc, void* d, cublasLtMatrixLayout_t d_desc,
        const cublasLtMatmulAlgo_t* algorithm, void* workspace, size_t bytes, cudaStream_t stream) {
    assert(handle == lt_handle && has_epilogue(desc) && algorithm);
    assert(a_desc == lt_right && b_desc == lt_left && c_desc == lt_output && d_desc == lt_output);
    assert(a == reinterpret_cast<void*>(tuned() ? tuned_b : 0x20000) &&
        b == reinterpret_cast<void*>(tuned() ? tuned_a : 0x10000));
    assert(c == d && d == reinterpret_cast<void*>(tuned() ? tuned_out : 0x30000) &&
        stream == reinterpret_cast<cudaStream_t>(stream_id));
    if (plain_descriptor(desc)) {
        if (faults & TunedCube128)
            assert(algorithm->data[0] == 67 && algorithm->data[1] == 2 && algorithm->data[2] == CUBLASLT_MATMUL_TILE_32x32);
        else if (faults & TunedCube) assert(algorithm->data[0] == 67 && algorithm->data[1] == 29);
        else assert(algorithm->data[0] == 24);
    }
    assert(*static_cast<const float*>(alpha) == 1.0f && *static_cast<const float*>(beta) == 0.0f);
    assert(!workspace && bytes == 0);
    ++relu_launches;
    return fail_launch ? CUBLAS_STATUS_EXECUTION_FAILED : CUBLAS_STATUS_SUCCESS;
}

size_t cublasLtGetVersion() { return faults & TunedVersionMismatch ? 130102 : 130101; }
CUresult cuDriverGetVersion(int* version) {
    *version = 13000;
    return CUDA_SUCCESS;
}
CUresult cuCtxGetDevice(CUdevice* device) {
    *device = 0;
    return CUDA_SUCCESS;
}
CUresult cuDeviceGetAttribute(int* value, CUdevice_attribute attribute, CUdevice device) {
    assert(device == 0);
    if (attribute == CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR) *value = 12;
    else {
        assert(attribute == CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR);
        *value = 1;
    }
    return CUDA_SUCCESS;
}
CUresult cuDeviceGetName(char* name, int capacity, CUdevice device) {
    assert(capacity > 10 && device == 0);
    std::strcpy(name, "NVIDIA GB10");
    return CUDA_SUCCESS;
}
cublasStatus_t cublasLtMatmulAlgoCheck(cublasLtHandle_t handle, cublasLtMatmulDesc_t desc,
        cublasLtMatrixLayout_t a, cublasLtMatrixLayout_t b, cublasLtMatrixLayout_t c,
        cublasLtMatrixLayout_t d, const cublasLtMatmulAlgo_t* algo,
        cublasLtMatmulHeuristicResult_t* result) {
    assert(handle == lt_handle && plain_descriptor(desc) && has_epilogue(desc));
    if (faults & TunedCube128)
        assert(algo->data[0] == 67 && algo->data[1] == 2 &&
            (algo->data[2] == CUBLASLT_MATMUL_TILE_32x32 || algo->data[2] == CUBLASLT_MATMUL_TILE_16x32));
    else if (faults & TunedCube) assert(algo->data[0] == 67 && algo->data[1] == 29);
    else assert(algo->data[0] == 24);
    assert(a == lt_right && b == lt_left && c == lt_output && d == lt_output);
    result->state = CUBLAS_STATUS_SUCCESS;
    result->workspaceSize = 0;
    return faults & TunedDescriptorRefusal ? CUBLAS_STATUS_NOT_SUPPORTED : CUBLAS_STATUS_SUCCESS;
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

    if (argc == 3 && std::strcmp(argv[2], "tuned-plain") == 0) {
        const SimpleCutlassGemmV1 tuned{72, 1, 257, 769, 511, 0, 0x400000, 0x800000, 0xa00000,
            257 * 511 * 2, 511 * 769 * 2, 257 * 769 * 4};
        plan.m = tuned.m;
        plan.n = tuned.n;
        plan.k = tuned.k;
        route(1, 1, 0, 0, 0, 1024 * 1024);
        faults(TunedFixture);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(begin_capture(&submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(submit(&tuned, &submit_record, &result) == SIMPLE_CUTLASS_OK &&
            result.phase == SIMPLE_CUTLASS_ENQUEUED);
        assert(counts(ReluLaunch) == 1 && counts(Launch) == 0);
        route(1, 1, 0, 0, 0, 1024 * 1024);
        auto offset = tuned;
        offset.a_address += 2;
        assert(submit(&offset, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(ReluLaunch) == 1 && counts(Launch) == 1);

        fail(1, 0);
        assert(submit(&tuned, &submit_record, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN &&
            result.phase == SIMPLE_CUTLASS_LAUNCH_ATTEMPTED);
        fail(0, 0);
        assert(submit(&tuned, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(counts(ReluLaunch) == 2 && counts(Launch) == 1);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);

        faults(TunedFixture | TunedDescriptorRefusal);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(submit(&tuned, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(ReluCreate) == 2 && counts(ReluDestroyStep) == 12 && counts(ReluLaunch) == 2 &&
            counts(Launch) == 2);

        faults(TunedFixture | TunedVersionMismatch);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(submit(&tuned, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(ReluCreate) == 2 && counts(ReluLaunch) == 2 && counts(Launch) == 3 && counts(Free) == 3);
        faults(TunedFixture | TunedMixed);
        plan.operations |= SIMPLE_CUBLAS_TILE_RELU_V1;
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(submit(&tuned, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(relu(&tuned, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(ReluCreate) == 3 && counts(ReluDestroyStep) == 19 && counts(ReluLaunch) == 4 &&
            counts(Launch) == 3 && counts(Free) == 4);
        std::puts("PASS hosted tuned plain dispatch, capture, fallback, uncertain launch, and shared ReLU retirement");
        return 0;
    }

    if (argc == 3 && (std::strcmp(argv[2], "cube-tuned") == 0 ||
            std::strcmp(argv[2], "cube-default") == 0)) {
        const bool expected_tuned = std::strcmp(argv[2], "cube-tuned") == 0;
        const SimpleCutlassGemmV1 cube{72, 1, 256, 256, 256, 0, 0x400000, 0x800000, 0xa00000,
            256 * 256 * 2, 256 * 256 * 2, 256 * 256 * 4};
        plan.m = cube.m;
        plan.n = cube.n;
        plan.k = cube.k;
        route(1, 1, 0, 0, 0, 1024 * 1024);

        faults(TunedFixture | TunedCube);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(submit(&cube, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(ReluCreate) == int(expected_tuned) && counts(ReluLaunch) == int(expected_tuned));
        assert(counts(Launch) == int(!expected_tuned));

        faults(TunedFixture | TunedCube | TunedWrongCubeKey);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(submit(&cube, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(ReluCreate) == 2 * int(expected_tuned) && counts(ReluLaunch) == int(expected_tuned));
        assert(counts(Launch) == 1 + int(!expected_tuned));

        faults(TunedFixture | TunedCube | TunedNearCube);
        auto nearby = cube;
        --nearby.k;
        --plan.k;
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(submit(&nearby, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(ReluCreate) == 2 * int(expected_tuned) && counts(ReluLaunch) == int(expected_tuned));
        assert(counts(Launch) == 2 + int(!expected_tuned) && counts(Free) == 3);
        std::puts("PASS hosted exact 256 cube profile selection, mismatched key fallback, and extent isolation");
        return 0;
    }

    if (argc == 3 && std::strcmp(argv[2], "cube128-tuned") == 0) {
        const SimpleCutlassGemmV1 cube{72, 1, 128, 128, 128, 0, 0x400000, 0x800000, 0xa00000,
            128 * 128 * 2, 128 * 128 * 2, 128 * 128 * 4};
        plan.m = cube.m;
        plan.n = cube.n;
        plan.k = cube.k;
        route(1, 1, 0, 0, 0, 1024 * 1024);
        const auto issue = [&](unsigned fault, bool expect_tuned) {
            const auto direct_before = counts(Launch);
            const auto tuned_before = counts(ReluLaunch);
            faults(TunedFixture | TunedCube | TunedCube128 | fault);
            assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
            assert(submit(&cube, &submit_record, &result) == SIMPLE_CUTLASS_OK);
            assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
            assert(counts(Launch) == direct_before + int(!expect_tuned));
            assert(counts(ReluLaunch) == tuned_before + int(expect_tuned));
        };
        issue(0, true);
        issue(Tuned128Direct, true);
        issue(Tuned128NoTile, false);
        issue(TunedWrongCubeKey, false);
        issue(TunedDescriptorRefusal, false);
        faults(TunedFixture | TunedCube | TunedCube128 | TunedNearCube);
        auto nearby = cube;
        --nearby.k;
        --plan.k;
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(submit(&nearby, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(ReluLaunch) == 2 && counts(Launch) == 4 && counts(Free) == 6);
        std::puts("PASS hosted exact 128 cube explicit and direct keys, refused capabilities, and extent isolation");
        return 0;
    }

    const bool fused_1024 = argc == 3 && std::strcmp(argv[2], "cube1024-native-relu") == 0;
    if (fused_1024 || (argc == 3 && std::strcmp(argv[2], "cube1024-native") == 0)) {
        const auto submit_selected = fused_1024 ? relu : submit;
        const auto submit_other = fused_1024 ? submit : relu;
        const unsigned native_fixture = TunedFixture | (fused_1024 ? unsigned(Native1024Relu) : 0u);
        if (fused_1024) plan.operations = SIMPLE_CUBLAS_TILE_RELU_V1;
        const SimpleCutlassGemmV1 cube{72, 1, 1024, 1024, 1024, 0, 0x400000, 0x800000, 0xa00000,
            1024 * 1024 * 2, 1024 * 1024 * 2, 1024 * 1024 * 4};
        plan.m = cube.m;
        plan.n = cube.n;
        plan.k = cube.k;
        route(1, 1, 0, 0, 0, 5u * 1024 * 1024);
        faults(native_fixture | Native1024BadParams);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_INITIALIZE_FAILED);
        assert(result.cuda_driver_status == CUDA_ERROR_INVALID_IMAGE && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(counts(NativeLoad) == 1 && counts(NativeUnload) == 1 && counts(NativeIssue) == 0);

        faults(native_fixture);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK && counts(NativeLoad) == 2);
        assert(counts(Create) == 0 && counts(AssignWorkspace) == 0);
        assert(submit_other(&cube, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION && counts(NativeIssue) == 0);
        auto unaligned = cube;
        unaligned.a_address += 2;
        assert(submit_selected(&unaligned, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION && counts(NativeIssue) == 0);
        auto foreign = cube;
        --foreign.k;
        assert(submit_selected(&foreign, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(begin_capture(&submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(submit_selected(&cube, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(result.phase == SIMPLE_CUTLASS_ENQUEUED && counts(NativeIssue) == 1);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_BAD_STREAM);
        route(1, 1, 0, 0, 0, 5u * 1024 * 1024);
        faults(native_fixture | Native1024BadIssue);
        assert(submit_selected(&cube, &submit_record, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(result.phase == SIMPLE_CUTLASS_LAUNCH_ATTEMPTED && counts(NativeIssue) == 2);
        assert(submit_selected(&cube, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        faults(native_fixture | Native1024BadUnload);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(counts(NativeUnload) == 2 && counts(Launch) == 0 && counts(Free) == 0);
        std::puts(fused_1024 ?
            "PASS hosted 1024 fused CUTLASS Params, cross-export refusal, capture and uncertain retirement" :
            "PASS hosted 1024 native binding, zero workspace, exact launch envelope and uncertain retirement");
        return 0;
    }

    const bool fused_ordered = argc == 3 && std::strcmp(argv[2], "ordered-ragged-relu") == 0;
    const bool fused256 = argc == 3 && std::strcmp(argv[2], "cube256-native-relu") == 0;
    const bool fused128 = argc == 3 && std::strcmp(argv[2], "cube128-native-relu") == 0;
    const bool tensorop = fused128 || fused256;
    if (tensorop || fused_ordered || (argc == 3 && std::strcmp(argv[2], "ordered-ragged") == 0)) {
        const unsigned fixture = TunedFixture | (fused128 ? unsigned(Native128Relu) : fused256 ? unsigned(Native256Relu) :
            unsigned(OrderedRagged) | (fused_ordered ? unsigned(OrderedRaggedRelu) : 0u));
        const auto issue = (fused_ordered || tensorop) ? relu : submit;
        const auto other = (fused_ordered || tensorop) ? submit : relu;
        if (fused_ordered || tensorop) plan.operations = SIMPLE_CUBLAS_TILE_RELU_V1;
        const uint32_t side = fused128 ? 128 : 256;
        const SimpleCutlassGemmV1 gemm = tensorop ? SimpleCutlassGemmV1{72, 1, side, side, side, 0,
            0x400000, 0x800000, 0xa00000, side * side * 2, side * side * 2, side * side * 4} :
            SimpleCutlassGemmV1{72, 1, 33, 47, 29, 0, 0x400000, 0x800000, 0xa00000,
            33 * 29 * 2, 29 * 47 * 2, 33 * 47 * 4};
        plan.m = gemm.m;
        plan.n = gemm.n;
        plan.k = gemm.k;
        route(1, 1, 0, 0, 0, 5u * 1024 * 1024);
        faults(fixture | TunedVersionMismatch);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT && counts(NativeLoad) == 0);
        faults(fixture | Native512BadParams);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_INITIALIZE_FAILED);
        assert(result.cuda_driver_status == CUDA_ERROR_INVALID_IMAGE && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(counts(NativeLoad) == 1 && counts(NativeUnload) == 1);
        faults(fixture);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK && counts(NativeLoad) == 2);
        auto adjacent = gemm;
        ++adjacent.n;
        assert(issue(&adjacent, &submit_record, &result) != SIMPLE_CUTLASS_OK);
        assert(other(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION && counts(NativeIssue) == 0);
        route(1, 1, 0, 0, 1, 5u * 1024 * 1024);
        assert(issue(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_BAD_SPANS);
        route(1, 1, 0, 0, 0, 5u * 1024 * 1024);
        if (tensorop) {
            auto unaligned = gemm;
            unaligned.a_address += 2;
            assert(issue(&unaligned, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
            assert(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION && counts(NativeIssue) == 0);
        }
        assert(begin_capture(&submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(issue(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(result.phase == SIMPLE_CUTLASS_ENQUEUED && result.workspace_bytes == 0);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_BAD_STREAM);
        route(1, 1, 0, 0, 1, 5u * 1024 * 1024);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(NativeUnload) == 2);
        route(1, 1, 0, 0, 0, 5u * 1024 * 1024);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        auto alternate = gemm;
        alternate.a_address += 0x100000;
        alternate.b_address += 0x100000;
        faults(fixture | Native512AlternateSpans);
        assert(issue(&alternate, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        faults(fixture | Native1024BadIssue);
        assert(issue(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(result.phase == SIMPLE_CUTLASS_LAUNCH_ATTEMPTED && counts(NativeIssue) == 3);
        assert(issue(&gemm, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        faults(fixture | Native1024BadUnload);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(counts(NativeUnload) == 3 && counts(Create) == 0 && counts(AssignWorkspace) == 0 && counts(TensorMapEncode) == 0);
        std::puts(fused128 ? "PASS hosted 128 TensorOp ReLU argument and lifetime contract" : fused256 ? "PASS hosted 256 TensorOp ReLU argument and lifetime contract" : fused_ordered ? "PASS hosted ordered ragged ReLU argument and lifetime contract" :
            "PASS hosted ordered ragged plain argument and lifetime contract");
        return 0;
    }

    const bool fused_tma = argc == 3 && std::strcmp(argv[2], "cube512-tma-relu") == 0;
    if (fused_tma || (argc == 3 && std::strcmp(argv[2], "cube512-tma") == 0)) {
        const unsigned tma_fixture = Native512Fixture | (fused_tma ? unsigned(Native512Relu) : 0u);
        const auto submit_selected = fused_tma ? relu : submit;
        const auto submit_other = fused_tma ? submit : relu;
        if (fused_tma) plan.operations = SIMPLE_CUBLAS_TILE_RELU_V1;
        const SimpleCutlassGemmV1 cube{72, 1, 512, 512, 512, 0, 0x400000, 0x800000, 0xa00000,
            512 * 512 * 2, 512 * 512 * 2, 512 * 512 * 4};
        plan.m = cube.m;
        plan.n = cube.n;
        plan.k = cube.k;
        route(1, 1, 0, 0, 0, 5u * 1024 * 1024);

        faults(TunedFixture | tma_fixture | TunedVersionMismatch);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(counts(NativeLoad) == 0 && counts(Create) == 0);
        faults(TunedFixture | tma_fixture | Native512BadParams);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_INITIALIZE_FAILED);
        assert(result.cuda_driver_status == CUDA_ERROR_INVALID_IMAGE && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
        assert(counts(NativeLoad) == 1 && counts(NativeUnload) == 1);
        faults(TunedFixture | tma_fixture);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK && counts(NativeLoad) == 2);
        auto unaligned = cube;
        unaligned.a_address += 2;
        assert(submit_selected(&unaligned, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(submit_other(&cube, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION && counts(TensorMapEncode) == 0);
        route(1, 1, 0, 0, 1, 5u * 1024 * 1024);
        assert(submit_selected(&cube, &submit_record, &result) == SIMPLE_CUTLASS_BAD_SPANS);
        assert(counts(TensorMapEncode) == 0);
        route(1, 1, 0, 0, 0, 5u * 1024 * 1024);
        faults(TunedFixture | tma_fixture | Native512BadEncode);
        assert(submit_selected(&cube, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION && counts(NativeIssue) == 0);
        faults(TunedFixture | tma_fixture);
        assert(begin_capture(&submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(submit_selected(&cube, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(result.phase == SIMPLE_CUTLASS_ENQUEUED && result.workspace_bytes == 0);
        assert(counts(NativeIssue) == 1 && counts(TensorMapEncode) == 5 && counts(Launch) == 0);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_BAD_STREAM);
        route(1, 1, 0, 0, 1, 5u * 1024 * 1024);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(NativeUnload) == 2);
        route(1, 1, 0, 0, 0, 5u * 1024 * 1024);
        assert(prepare(&plan, &result) == SIMPLE_CUTLASS_OK);

        auto alternate = cube;
        alternate.a_address += 0x100000;
        alternate.b_address += 0x100000;
        faults(TunedFixture | tma_fixture | Native512AlternateSpans);
        assert(submit_selected(&alternate, &submit_record, &result) == SIMPLE_CUTLASS_OK);
        assert(counts(NativeIssue) == 2 && counts(TensorMapEncode) == 9);
        faults(TunedFixture | tma_fixture | Native1024BadIssue);
        assert(submit_selected(&cube, &submit_record, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(result.phase == SIMPLE_CUTLASS_LAUNCH_ATTEMPTED && counts(NativeIssue) == 3);
        assert(submit_selected(&cube, &submit_record, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
        assert(counts(TensorMapEncode) == 13);
        faults(TunedFixture | tma_fixture | Native1024BadUnload);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(retire(plan.expected_context, plan.stream, &result) == SIMPLE_CUTLASS_LAUNCH_UNCERTAIN);
        assert(counts(NativeUnload) == 3 && counts(Create) == 0 && counts(AssignWorkspace) == 0 && counts(Free) == 0);
        std::puts(fused_tma ?
            "PASS hosted 512 fused TMA exact ReLU entry, live maps, cross-export rejection and lifetime" :
            "PASS hosted 512 TMA native scopes, live map addresses, exact launch and conservative failure lifecycle");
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
