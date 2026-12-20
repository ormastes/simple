#define _POSIX_C_SOURCE 200809L
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "simple_gpu_provider_abi_v1.h"

static uint64_t checksum_v1(const uint8_t *bytes, uint64_t length) {
    uint64_t value = UINT64_C(14695981039346656037), i;
    for (i = 0; i < length; i++) { value ^= bytes[i]; value *= UINT64_C(1099511628211); }
    return value;
}

#ifdef SIMPLE_GPU_ABI_PROVIDER
#ifdef SIMPLE_GPU_ABI_CUDA_TEST
#define TEST_BACKEND SIMPLE_GPU_BACKEND_CUDA
#else
#define TEST_BACKEND SIMPLE_GPU_BACKEND_VULKAN
#endif
static SimpleGpuOperationV1 operations[SIMPLE_GPU_OP_COUNT];
static SimpleGpuProviderAbiV1 table;
static uint8_t resource_bytes[64];
static uint64_t resource_size;
static int64_t operation_stub(void) { return 1; }
static SimpleGpuStatusV1 shutdown_v1(void) { return SIMPLE_GPU_STATUS_OK; }
static SimpleGpuStatusV1 session_open_v1(uint64_t backend, uint64_t device,
        SimpleGpuHandleV1 *out) {
    if (backend != TEST_BACKEND || device != 3 || !out)
        return SIMPLE_GPU_STATUS_INVALID;
    *out = 101; return SIMPLE_GPU_STATUS_OK;
}
static SimpleGpuStatusV1 session_close_v1(SimpleGpuHandleV1 session) {
    return session == 101 ? SIMPLE_GPU_STATUS_OK : SIMPLE_GPU_STATUS_INVALID;
}
static SimpleGpuStatusV1 resource_alloc_v1(SimpleGpuHandleV1 session,
        const SimpleGpuResourceDescV1 *desc, SimpleGpuHandleV1 *out) {
    uint64_t i;
    if (session != 101 || !desc || !out || desc->struct_size != sizeof(*desc) ||
            desc->size_bytes == 0 || desc->size_bytes > sizeof(resource_bytes))
        return SIMPLE_GPU_STATUS_INVALID;
    resource_size = desc->size_bytes;
    for (i = 0; i < resource_size; i++) resource_bytes[i] = (uint8_t)(i + 1);
    *out = 202; return SIMPLE_GPU_STATUS_OK;
}
static SimpleGpuStatusV1 resource_release_v1(SimpleGpuHandleV1 session,
        SimpleGpuHandleV1 resource) {
    if (session != 101 || resource != 202) return SIMPLE_GPU_STATUS_INVALID;
    resource_size = 0; return SIMPLE_GPU_STATUS_OK;
}
static SimpleGpuStatusV1 submit_v1(SimpleGpuHandleV1 session,
        const SimpleGpuSubmitV1 *request, SimpleGpuHandleV1 *out) {
    if (session != 101 || !request || !out || request->struct_size != sizeof(*request) ||
            !request->data || request->length != 4 || request->correlation_id != 909)
        return SIMPLE_GPU_STATUS_INVALID;
    if (request->output_resource != 202) return SIMPLE_GPU_STATUS_INVALID;
    *out = 303; return SIMPLE_GPU_STATUS_OK;
}
static SimpleGpuStatusV1 wait_v1(SimpleGpuHandleV1 session,
        SimpleGpuHandleV1 completion, uint64_t timeout_ns, SimpleGpuReceiptV1 *receipt) {
    if (session != 101 || completion != 303 || !timeout_ns || !receipt)
        return SIMPLE_GPU_STATUS_INVALID;
    *receipt = (SimpleGpuReceiptV1){sizeof(*receipt), SIMPLE_GPU_STATUS_OK,
        909, 7001, 3, 202, checksum_v1(resource_bytes, resource_size), 77};
    return SIMPLE_GPU_STATUS_OK;
}
static SimpleGpuStatusV1 readback_v1(SimpleGpuHandleV1 session,
        SimpleGpuHandleV1 resource, SimpleGpuBytesV1 *bytes) {
    if (session != 101 || resource != 202 || !bytes || !bytes->data ||
            bytes->length < resource_size) return SIMPLE_GPU_STATUS_INVALID;
    memcpy(bytes->data, resource_bytes, resource_size);
    bytes->length = resource_size;
    return SIMPLE_GPU_STATUS_OK;
}
static SimpleGpuStatusV1 completion_release_v1(SimpleGpuHandleV1 session,
        SimpleGpuHandleV1 completion) {
    return session == 101 && completion == 303 ?
        SIMPLE_GPU_STATUS_OK : SIMPLE_GPU_STATUS_INVALID;
}
#ifdef SIMPLE_GPU_ABI_CUDA_TEST
int64_t rt_cuda_provider_device_count(void) {
    return getenv("SIMPLE_TEST_CUDA_NO_DEVICE") ? 0 : 2;
}
int64_t rt_cuda_device_get(int64_t ordinal) {
    if (ordinal != 0) return -1;
    return getenv("SIMPLE_TEST_CUDA_WRONG_HANDLE") ? 3 : 0;
}
int64_t rt_cuda_device_identity(int64_t device) {
    if (device != 0 || getenv("SIMPLE_TEST_CUDA_NO_IDENTITY")) return 0;
    return 9271;
}
static _Thread_local int64_t current = 41, prior, created;
int64_t rt_cuda_ctx_create(int64_t device) {
    if (device != 0 || created != 0 || prior != 0) return -17;
    prior = current;
    current = created = 89;
    return getenv("SIMPLE_TEST_CUDA_CONTEXT_CREATE_ERROR") ? -17 : created;
}
int64_t rt_cuda_ctx_destroy(int64_t context) {
    if (context != created || current == created || prior != 0 ||
            getenv("SIMPLE_TEST_CUDA_CONTEXT_DESTROY_ERROR")) return -17;
    created = 0;
    if (getenv("SIMPLE_TEST_CUDA_STACK_WRONG_PRIOR")) current = 29;
    return 0;
}
/* Presence sentinels only. This hosted loader fixture never calls these
 * operation functions and does not implement CUDA execution. */
int64_t rt_cuda_ctx_synchronize(void) { return -7; }
int64_t rt_cuda_sync(void) { return -7; }
int64_t rt_cuda_mem_alloc(int64_t size) { (void)size; return -7; }
int64_t rt_cuda_mem_free(int64_t address) { (void)address; return -7; }
int64_t rt_cuda_memcpy_htod(int64_t dst, int64_t src, int64_t size) {
    (void)dst; (void)src; (void)size; return -7;
}
int64_t rt_cuda_memcpy_dtoh(int64_t dst, int64_t src, int64_t size) {
    (void)dst; (void)src; (void)size; return -7;
}
int64_t rt_cuda_memset_d32(int64_t dst, int64_t word, int64_t count) {
    (void)dst; (void)word; (void)count; return -7;
}
int64_t rt_cuda_module_load_data(const uint8_t *ptx, uint64_t length) {
    (void)ptx; (void)length; return -7;
}
int64_t rt_cuda_module_unload(int64_t module) { (void)module; return -7; }
#ifndef SIMPLE_GPU_ABI_CUDA_NO_TEXT_LAUNCH
int64_t rt_cuda_launch_kernel(int64_t module, const uint8_t *name, uint64_t length,
        int64_t gx, int64_t gy, int64_t gz, int64_t bx, int64_t by, int64_t bz, int64_t args) {
    (void)module; (void)name; (void)length; (void)gx; (void)gy; (void)gz;
    (void)bx; (void)by; (void)bz; (void)args; return -7;
}
#endif
#ifndef SIMPLE_GPU_ABI_CUDA_NO_CONTEXT_SCOPE
int64_t simple_cuda_processing_context_stack_v1(int64_t action, int64_t context) {
    if (action == 0) return getenv("SIMPLE_TEST_CUDA_STACK_UNAVAILABLE") ? -1 : 1;
    if (action == 1)
        return getenv("SIMPLE_TEST_CUDA_STACK_CURRENT_ERROR") ? -17 :
            (getenv("SIMPLE_TEST_CUDA_STACK_INTERVENING") ? 111 : current);
    if (action == 2 && (context == 73 || (created > 0 && context == created)) && prior == 0) {
        prior = current;
        current = context;
        return getenv("SIMPLE_TEST_CUDA_STACK_PUSH_ERROR") ? -17 : 0;
    }
    if (action == 3 && prior != 0) {
        int64_t popped = current;
        current = prior;
        prior = 0;
        if (getenv("SIMPLE_TEST_CUDA_STACK_WRONG_PRIOR")) current = 29;
        return popped;
    }
    return -17;
}
#endif
#endif

__attribute__((visibility("default")))
const SimpleGpuProviderAbiV1 *simple_gpu_provider_query_v1(void) {
    static int initialized;
    if (!initialized) {
        operations[0] = operation_stub;
        table = (SimpleGpuProviderAbiV1){sizeof(table),
            SIMPLE_GPU_PROVIDER_ABI_MAJOR, SIMPLE_GPU_PROVIDER_ABI_MINOR,
            TEST_BACKEND,
            SIMPLE_GPU_CAP_DEVICE_READBACK | SIMPLE_GPU_CAP_ASYNC_COMPLETION,
            7001, SIMPLE_GPU_OP_COUNT, 0, operations, shutdown_v1,
            session_open_v1, session_close_v1, submit_v1, wait_v1, readback_v1,
            resource_alloc_v1, resource_release_v1, completion_release_v1};
        initialized = 1;
    }
    return &table;
}
#else
int64_t rt_gpu_provider_loaded(int64_t);
int64_t rt_gpu_provider_identity(int64_t);
int64_t rt_gpu_provider_capability_bits(int64_t);
int64_t rt_gpu_provider_generation(int64_t);
int64_t rt_gpu_provider_session_open(int64_t, int64_t);
int64_t rt_gpu_provider_session_close(int64_t, int64_t);
int64_t rt_gpu_provider_resource_alloc(int64_t, int64_t, int64_t, int64_t, int64_t);
int64_t rt_gpu_provider_resource_release(int64_t, int64_t, int64_t);
int64_t rt_gpu_provider_submit_raw(int64_t, int64_t, int64_t, int64_t, int64_t,
        int64_t, int64_t);
int64_t rt_gpu_provider_wait_raw(int64_t, int64_t, int64_t, int64_t, int64_t);
int64_t rt_gpu_provider_readback_raw(int64_t, int64_t, int64_t, int64_t);
int64_t rt_gpu_provider_completion_release(int64_t, int64_t, int64_t);
int64_t rt_gpu_provider_device_image_authority_word(
        int64_t, int64_t, int64_t, int64_t);
int64_t rt_gpu_provider_unload(int64_t);
int64_t rt_gpu_provider_quarantine_drain(int64_t);
int64_t rt_cuda_provider_mapping_retain_v1(int64_t, int64_t);
int64_t rt_cuda_provider_mapping_release_v1(int64_t, int64_t, int64_t);
int64_t rt_cuda_provider_mapping_selected_identity_v1(int64_t, int64_t, int64_t);
int64_t rt_cuda_provider_context_scope_enter_v1(int64_t, int64_t, int64_t, int64_t);
int64_t rt_cuda_provider_context_scope_leave_v1(int64_t, int64_t, int64_t, int64_t);
int64_t rt_cuda_provider_context_create_detached_v1(int64_t, int64_t, int64_t);
int64_t rt_cuda_provider_context_destroy_detached_v1(int64_t, int64_t, int64_t, int64_t);

static int check_cuda_mapping(const char *path, const char *digest) {
    const int64_t cuda = SIMPLE_GPU_BACKEND_CUDA;
    int64_t identity, generation, a, b, session, resource;
    if (rt_cuda_provider_mapping_retain_v1(7001, 1) != 0 ||
            unsetenv("SIMPLE_CUDA_PROVIDER_RECEIPT") ||
            setenv("SIMPLE_CUDA_PROVIDER_PATH", path, 1) ||
            setenv("SIMPLE_CUDA_PROVIDER_SHA256", digest, 1)) return 21;
    identity = rt_gpu_provider_identity(cuda);
    generation = rt_gpu_provider_generation(cuda);
    if (identity != 7001 || generation <= 0 ||
            rt_cuda_provider_mapping_retain_v1(identity + 1, generation) != 0 ||
            rt_cuda_provider_mapping_retain_v1(identity, generation + 1) != 0) return 22;
    a = rt_cuda_provider_mapping_retain_v1(identity, generation);
    b = rt_cuda_provider_mapping_retain_v1(identity, generation);
    if (a <= 0 || b <= 0 || b == a ||
            rt_gpu_provider_session_close(cuda, a) != SIMPLE_GPU_STATUS_INVALID ||
            rt_gpu_provider_resource_alloc(cuda, a, 8, 0, 0) != 0 ||
            rt_gpu_provider_quarantine_drain(cuda) != SIMPLE_GPU_STATUS_OK ||
            rt_cuda_provider_mapping_release_v1(a, identity + 1, generation) != SIMPLE_GPU_STATUS_INVALID ||
            rt_cuda_provider_mapping_release_v1(a, identity, generation + 1) != SIMPLE_GPU_STATUS_INVALID ||
            rt_gpu_provider_unload(cuda) != 0) return 23;
    if (rt_cuda_provider_mapping_selected_identity_v1(a, identity, generation) != 9271 ||
            rt_cuda_provider_mapping_selected_identity_v1(b, identity, generation) != 9271 ||
            rt_cuda_provider_mapping_selected_identity_v1(a, identity + 1, generation) != 0 ||
            rt_cuda_provider_mapping_selected_identity_v1(a, identity, generation + 1) != 0 ||
            setenv("SIMPLE_TEST_CUDA_NO_DEVICE", "1", 1) ||
            rt_cuda_provider_mapping_selected_identity_v1(a, identity, generation) != 0 ||
            unsetenv("SIMPLE_TEST_CUDA_NO_DEVICE") ||
            setenv("SIMPLE_TEST_CUDA_WRONG_HANDLE", "1", 1) ||
            rt_cuda_provider_mapping_selected_identity_v1(a, identity, generation) != 0 ||
            unsetenv("SIMPLE_TEST_CUDA_WRONG_HANDLE") ||
            setenv("SIMPLE_TEST_CUDA_NO_IDENTITY", "1", 1) ||
            rt_cuda_provider_mapping_selected_identity_v1(a, identity, generation) != 0 ||
            unsetenv("SIMPLE_TEST_CUDA_NO_IDENTITY")) return 27;
    session = rt_gpu_provider_session_open(cuda, 3);
    resource = rt_gpu_provider_resource_alloc(cuda, session, 8, 0, 0);
    if (session <= 0 || resource <= 0 ||
            rt_cuda_provider_mapping_selected_identity_v1(session, identity, generation) != 0 ||
            rt_cuda_provider_mapping_release_v1(session, identity, generation) != SIMPLE_GPU_STATUS_INVALID ||
            rt_gpu_provider_resource_release(cuda, session, resource) != SIMPLE_GPU_STATUS_OK ||
            rt_gpu_provider_session_close(cuda, session) != SIMPLE_GPU_STATUS_OK ||
            rt_gpu_provider_unload(cuda) != 0) return 24;
    if (rt_cuda_provider_mapping_release_v1(a, identity, generation) != SIMPLE_GPU_STATUS_OK ||
            rt_cuda_provider_mapping_release_v1(a, identity, generation) != SIMPLE_GPU_STATUS_INVALID ||
            rt_cuda_provider_mapping_selected_identity_v1(a, identity, generation) != 0 ||
            rt_gpu_provider_unload(cuda) != 0 ||
            rt_cuda_provider_mapping_release_v1(b, identity, generation) != SIMPLE_GPU_STATUS_OK ||
            rt_gpu_provider_unload(cuda) != 1) return 25;
    if (rt_gpu_provider_generation(cuda) <= generation ||
            rt_cuda_provider_mapping_retain_v1(identity, generation) != 0 ||
            rt_cuda_provider_mapping_selected_identity_v1(b, identity, generation) != 0 ||
            rt_cuda_provider_mapping_release_v1(b, identity, generation) != SIMPLE_GPU_STATUS_INVALID ||
            rt_gpu_provider_unload(cuda) != 1) return 26;
    puts("gpu_provider_abi_lifetime_v1=pass cuda_mapping_retention selected_identity");
    return 0;
}

typedef struct CudaScopeForeignAttempt {
    int64_t mapping, identity, generation, guard;
    int64_t outcome, witness;
} CudaScopeForeignAttempt;

static void *attempt_foreign_cuda_scope_leave(void *value) {
    CudaScopeForeignAttempt *attempt = (CudaScopeForeignAttempt *)value;
    attempt->outcome = rt_cuda_provider_context_scope_leave_v1(
        attempt->mapping, attempt->identity, attempt->generation, attempt->guard);
    return NULL;
}

static int check_cuda_scope(const char *mode, const char *path, const char *digest) {
    const int64_t cuda = SIMPLE_GPU_BACKEND_CUDA;
    int64_t identity, generation, mapping, second, guard, next;
    pthread_t foreign;
    CudaScopeForeignAttempt attempt;
    if (unsetenv("SIMPLE_CUDA_PROVIDER_RECEIPT") ||
            setenv("SIMPLE_CUDA_PROVIDER_PATH", path, 1) ||
            setenv("SIMPLE_CUDA_PROVIDER_SHA256", digest, 1)) return 30;
    identity = rt_gpu_provider_identity(cuda);
    generation = rt_gpu_provider_generation(cuda);
    mapping = rt_cuda_provider_mapping_retain_v1(identity, generation);
    if (mapping <= 0 || rt_cuda_provider_mapping_selected_identity_v1(mapping, identity, generation) != 9271)
        return 31;
    if (!strcmp(mode, "--cuda-scope-absent") ||
            !strcmp(mode, "--cuda-scope-driver-unavailable")) {
        if (!strcmp(mode, "--cuda-scope-driver-unavailable") &&
                setenv("SIMPLE_TEST_CUDA_STACK_UNAVAILABLE", "1", 1)) return 32;
        if (rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, 73) != 0 ||
                rt_cuda_provider_context_create_detached_v1(mapping, identity, generation) != 0 ||
                rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_OK ||
                rt_gpu_provider_unload(cuda) != 1) return 33;
        printf("gpu_provider_abi_lifetime_v1=pass %s canonical-fallback-safe\n", mode);
        return 0;
    }
    if (!strcmp(mode, "--cuda-scope-uncertain-enter")) {
        if (setenv("SIMPLE_TEST_CUDA_STACK_PUSH_ERROR", "1", 1) ||
                rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, 73) != SIMPLE_GPU_STATUS_UNCERTAIN ||
                rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, 73) != SIMPLE_GPU_STATUS_BUSY ||
                rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_BUSY ||
                rt_gpu_provider_unload(cuda) != 0) return 34;
        puts("gpu_provider_abi_lifetime_v1=pass cuda_scope_uncertain_enter");
        return 0;
    }
    if (rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation + 1, 73) != 0 ||
            rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, 41) != SIMPLE_GPU_STATUS_INVALID ||
            setenv("SIMPLE_TEST_CUDA_STACK_CURRENT_ERROR", "1", 1) ||
            rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, 73) != SIMPLE_GPU_STATUS_FAILED ||
            unsetenv("SIMPLE_TEST_CUDA_STACK_CURRENT_ERROR")) return 35;
    guard = rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, 73);
    if (guard <= 0 || rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_BUSY ||
            rt_gpu_provider_unload(cuda) != 0) return 36;
    if (!strcmp(mode, "--cuda-scope-uncertain-leave")) {
        if (setenv("SIMPLE_TEST_CUDA_STACK_WRONG_PRIOR", "1", 1) ||
                rt_cuda_provider_context_scope_leave_v1(mapping, identity, generation, guard) != SIMPLE_GPU_STATUS_UNCERTAIN ||
                rt_cuda_provider_context_scope_leave_v1(mapping, identity, generation, guard) != SIMPLE_GPU_STATUS_UNCERTAIN ||
                rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_BUSY ||
                rt_gpu_provider_unload(cuda) != 0) return 37;
        puts("gpu_provider_abi_lifetime_v1=pass cuda_scope_uncertain_leave");
        return 0;
    }
    attempt = (CudaScopeForeignAttempt){mapping, identity, generation, guard, 0};
    if (pthread_create(&foreign, NULL, attempt_foreign_cuda_scope_leave, &attempt) ||
            pthread_join(foreign, NULL) || attempt.outcome != SIMPLE_GPU_STATUS_INVALID) return 38;
    second = rt_cuda_provider_mapping_retain_v1(identity, generation);
    if (second <= 0 || rt_cuda_provider_context_scope_enter_v1(second, identity, generation, 73) != SIMPLE_GPU_STATUS_BUSY ||
            rt_cuda_provider_context_scope_leave_v1(second, identity, generation, guard) != SIMPLE_GPU_STATUS_INVALID ||
            rt_cuda_provider_mapping_release_v1(second, identity, generation) != SIMPLE_GPU_STATUS_OK ||
            setenv("SIMPLE_TEST_CUDA_STACK_INTERVENING", "1", 1) ||
            rt_cuda_provider_context_scope_leave_v1(mapping, identity, generation, guard) != SIMPLE_GPU_STATUS_INVALID ||
            unsetenv("SIMPLE_TEST_CUDA_STACK_INTERVENING") ||
            rt_cuda_provider_context_scope_leave_v1(mapping, identity, generation, guard) != SIMPLE_GPU_STATUS_OK ||
            rt_cuda_provider_context_scope_leave_v1(mapping, identity, generation, guard) != SIMPLE_GPU_STATUS_INVALID)
        return 39;
    next = rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, 73);
    if (next <= 0 || next == guard ||
            rt_cuda_provider_context_scope_leave_v1(mapping, identity, generation, guard) != SIMPLE_GPU_STATUS_INVALID ||
            rt_cuda_provider_context_scope_leave_v1(mapping, identity, generation, next) != SIMPLE_GPU_STATUS_OK ||
            rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_OK ||
            rt_gpu_provider_unload(cuda) != 1) return 40;
    puts("gpu_provider_abi_lifetime_v1=pass cuda_scope_restored exact_thread=true stale_refused=true");
    return 0;
}

static void *attempt_foreign_cuda_context_destroy(void *value) {
    CudaScopeForeignAttempt *attempt = (CudaScopeForeignAttempt *)value;
    attempt->witness = rt_cuda_provider_mapping_selected_identity_v1(
        attempt->mapping, attempt->identity, attempt->generation);
    attempt->outcome = rt_cuda_provider_context_destroy_detached_v1(
        attempt->mapping, attempt->identity, attempt->generation, attempt->guard);
    return NULL;
}

static int check_cuda_detached(const char *mode, const char *path, const char *digest) {
    const int64_t cuda = SIMPLE_GPU_BACKEND_CUDA;
    int64_t identity, generation, mapping, context, second, guard;
    pthread_t foreign;
    CudaScopeForeignAttempt attempt;
    if (unsetenv("SIMPLE_CUDA_PROVIDER_RECEIPT") ||
            setenv("SIMPLE_CUDA_PROVIDER_PATH", path, 1) ||
            setenv("SIMPLE_CUDA_PROVIDER_SHA256", digest, 1)) return 41;
    identity = rt_gpu_provider_identity(cuda);
    generation = rt_gpu_provider_generation(cuda);
    mapping = rt_cuda_provider_mapping_retain_v1(identity, generation);
    if (mapping <= 0 || rt_cuda_provider_context_create_detached_v1(mapping, identity, generation + 1) != 0)
        return 42;
    if (!strcmp(mode, "--cuda-detached-incomplete-surface")) {
        if (rt_cuda_provider_mapping_selected_identity_v1(mapping, identity, generation) != 9271 ||
                rt_cuda_provider_context_create_detached_v1(mapping, identity, generation) != 0 ||
                rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_OK ||
                rt_gpu_provider_unload(cuda) != 1) return 49;
        puts("gpu_provider_abi_lifetime_v1=pass incomplete_cuda_raw_surface canonical-fallback-safe");
        return 0;
    }
    if (!strcmp(mode, "--cuda-detached-create-uncertain")) {
        if (setenv("SIMPLE_TEST_CUDA_CONTEXT_CREATE_ERROR", "1", 1) ||
                rt_cuda_provider_context_create_detached_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_UNCERTAIN ||
                rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_BUSY ||
                rt_gpu_provider_unload(cuda) != 0) return 43;
        puts("gpu_provider_abi_lifetime_v1=pass cuda_detached_create_uncertain");
        return 0;
    }
    context = rt_cuda_provider_context_create_detached_v1(mapping, identity, generation);
    if (context != 89 ||
            rt_cuda_provider_context_create_detached_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_BUSY ||
            rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_BUSY ||
            rt_gpu_provider_unload(cuda) != 0) return 44;
    if (!strcmp(mode, "--cuda-detached-destroy-uncertain") ||
            !strcmp(mode, "--cuda-detached-destroy-wrong-prior")) {
        const char *fault = !strcmp(mode, "--cuda-detached-destroy-uncertain") ?
            "SIMPLE_TEST_CUDA_CONTEXT_DESTROY_ERROR" : "SIMPLE_TEST_CUDA_STACK_WRONG_PRIOR";
        if (setenv(fault, "1", 1) ||
                rt_cuda_provider_context_destroy_detached_v1(mapping, identity, generation, context) != SIMPLE_GPU_STATUS_UNCERTAIN ||
                rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, context) != SIMPLE_GPU_STATUS_BUSY ||
                rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_BUSY ||
                rt_gpu_provider_unload(cuda) != 0) return 45;
        printf("gpu_provider_abi_lifetime_v1=pass %s retained\n", mode);
        return 0;
    }
    attempt = (CudaScopeForeignAttempt){mapping, identity, generation, context, 0};
    if (pthread_create(&foreign, NULL, attempt_foreign_cuda_context_destroy, &attempt) ||
            pthread_join(foreign, NULL) || attempt.outcome != SIMPLE_GPU_STATUS_INVALID ||
            attempt.witness != 0 ||
            rt_cuda_provider_mapping_selected_identity_v1(mapping, identity, generation) != 9271) return 46;
    second = rt_cuda_provider_mapping_retain_v1(identity, generation);
    if (second <= 0 ||
            rt_cuda_provider_context_scope_enter_v1(second, identity, generation, context) != SIMPLE_GPU_STATUS_INVALID ||
            rt_cuda_provider_context_destroy_detached_v1(second, identity, generation, context) != SIMPLE_GPU_STATUS_INVALID ||
            rt_cuda_provider_mapping_release_v1(second, identity, generation) != SIMPLE_GPU_STATUS_OK ||
            rt_cuda_provider_context_destroy_detached_v1(mapping, identity, generation, 73) != SIMPLE_GPU_STATUS_INVALID)
        return 47;
    guard = rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, context);
    if (guard <= 0 || rt_cuda_provider_mapping_selected_identity_v1(mapping, identity, generation) != 0 ||
            rt_cuda_provider_context_destroy_detached_v1(mapping, identity, generation, context) != SIMPLE_GPU_STATUS_BUSY ||
            rt_cuda_provider_context_scope_leave_v1(mapping, identity, generation, guard) != SIMPLE_GPU_STATUS_OK ||
            rt_cuda_provider_context_destroy_detached_v1(mapping, identity, generation, context) != SIMPLE_GPU_STATUS_OK ||
            rt_cuda_provider_context_destroy_detached_v1(mapping, identity, generation, context) != SIMPLE_GPU_STATUS_INVALID ||
            rt_cuda_provider_mapping_release_v1(mapping, identity, generation) != SIMPLE_GPU_STATUS_OK ||
            rt_gpu_provider_unload(cuda) != 1) return 48;
    puts("gpu_provider_abi_lifetime_v1=pass cuda_detached_restored destroyed_once=true");
    return 0;
}

int main(int argc, char **argv) {
    int64_t session, resource, completion;
    uint8_t input[4] = {9, 8, 7, 6}, output[16] = {0}, expected[16];
    uint64_t i;
    int receipt_mode = 0;
    SimpleGpuReceiptV1 receipt = {.struct_size = sizeof(receipt)};
    SimpleGpuBytesV1 bytes = {.struct_size = sizeof(bytes), .data = output,
        .length = sizeof(output)};
    if (argc == 4 && strcmp(argv[1], "--cuda-mapping") == 0)
        return check_cuda_mapping(argv[2], argv[3]);
    if (argc == 4 && strncmp(argv[1], "--cuda-scope", 12) == 0)
        return check_cuda_scope(argv[1], argv[2], argv[3]);
    if (argc == 4 && strncmp(argv[1], "--cuda-detached", 15) == 0)
        return check_cuda_detached(argv[1], argv[2], argv[3]);
    if (argc == 4 && strcmp(argv[1], "--receipt-refuse") == 0) {
        if (unsetenv("SIMPLE_VULKAN_PROVIDER_SHA256") ||
                setenv("SIMPLE_VULKAN_PROVIDER_PATH", argv[2], 1) ||
                setenv("SIMPLE_VULKAN_PROVIDER_RECEIPT", argv[3], 1)) return 2;
        if (rt_gpu_provider_loaded(SIMPLE_GPU_BACKEND_VULKAN) != 0) return 9;
        puts("gpu_provider_abi_lifetime_v1=pass refused=receipt");
        return 0;
    }
    if (argc == 4 && strcmp(argv[1], "--receipt-disagree") == 0) {
        if (setenv("SIMPLE_VULKAN_PROVIDER_PATH", argv[2], 1) ||
                setenv("SIMPLE_VULKAN_PROVIDER_RECEIPT", argv[3], 1) ||
                setenv("SIMPLE_VULKAN_PROVIDER_SHA256",
                    "0000000000000000000000000000000000000000000000000000000000000000", 1))
            return 2;
        if (rt_gpu_provider_loaded(SIMPLE_GPU_BACKEND_VULKAN) != 0) return 9;
        puts("gpu_provider_abi_lifetime_v1=pass refused=receipt-digest-disagree");
        return 0;
    }
    if (argc == 4 && strcmp(argv[1], "--receipt") == 0) {
        receipt_mode = 1;
        if (unsetenv("SIMPLE_VULKAN_PROVIDER_SHA256") ||
                setenv("SIMPLE_VULKAN_PROVIDER_PATH", argv[2], 1) ||
                setenv("SIMPLE_VULKAN_PROVIDER_RECEIPT", argv[3], 1)) return 2;
    } else if (argc != 3 || unsetenv("SIMPLE_VULKAN_PROVIDER_RECEIPT") ||
            setenv("SIMPLE_VULKAN_PROVIDER_PATH", argv[1], 1) ||
            setenv("SIMPLE_VULKAN_PROVIDER_SHA256", argv[2], 1)) {
        return 2;
    }
    if (!rt_gpu_provider_loaded(SIMPLE_GPU_BACKEND_VULKAN) ||
            rt_gpu_provider_identity(SIMPLE_GPU_BACKEND_VULKAN) != 7001 ||
            rt_gpu_provider_capability_bits(SIMPLE_GPU_BACKEND_VULKAN) != 3 ||
            rt_gpu_provider_generation(SIMPLE_GPU_BACKEND_VULKAN) <= 0) return 3;
    session = rt_gpu_provider_session_open(SIMPLE_GPU_BACKEND_VULKAN, 3);
    if (!session || rt_gpu_provider_device_image_authority_word(
            SIMPLE_GPU_BACKEND_VULKAN, session, 1, 0) != 0) return 8;
    resource = rt_gpu_provider_resource_alloc(SIMPLE_GPU_BACKEND_VULKAN,
        session, sizeof(output), 0, 1);
    for (i = 0; i < sizeof(expected); i++) expected[i] = (uint8_t)(i + 1);
    completion = rt_gpu_provider_submit_raw(SIMPLE_GPU_BACKEND_VULKAN,
        session, resource, 1, (int64_t)(uintptr_t)input, sizeof(input), 909);
    if (!session || !resource || !completion ||
            rt_gpu_provider_submit_raw(SIMPLE_GPU_BACKEND_VULKAN, session,
                resource, 1, (int64_t)(uintptr_t)input, sizeof(input), 910) != 0 ||
            rt_gpu_provider_resource_release(SIMPLE_GPU_BACKEND_VULKAN,
                session, resource) != SIMPLE_GPU_STATUS_BUSY ||
            rt_gpu_provider_unload(SIMPLE_GPU_BACKEND_VULKAN) != 0) return 4;
    if (rt_gpu_provider_wait_raw(SIMPLE_GPU_BACKEND_VULKAN, session, completion,
            1000000, (int64_t)(uintptr_t)&receipt) != SIMPLE_GPU_STATUS_OK ||
            receipt.checksum != checksum_v1(expected, sizeof(expected)) ||
            receipt.device_elapsed_ns != 77 ||
            rt_gpu_provider_wait_raw(SIMPLE_GPU_BACKEND_VULKAN, session, completion,
                1000000, (int64_t)(uintptr_t)&receipt) != SIMPLE_GPU_STATUS_INVALID) return 5;
    if (rt_gpu_provider_readback_raw(SIMPLE_GPU_BACKEND_VULKAN, session, resource,
            (int64_t)(uintptr_t)&bytes) != SIMPLE_GPU_STATUS_OK ||
            bytes.length != sizeof(output) || output[0] != 1 || output[15] != 16) return 6;
    if (rt_gpu_provider_completion_release(SIMPLE_GPU_BACKEND_VULKAN, session, completion) ||
            rt_gpu_provider_completion_release(SIMPLE_GPU_BACKEND_VULKAN, session, completion)
                != SIMPLE_GPU_STATUS_INVALID ||
            rt_gpu_provider_resource_release(SIMPLE_GPU_BACKEND_VULKAN, session, resource) ||
            rt_gpu_provider_session_close(SIMPLE_GPU_BACKEND_VULKAN, session) ||
            !rt_gpu_provider_unload(SIMPLE_GPU_BACKEND_VULKAN)) return 7;
    puts(receipt_mode
        ? "gpu_provider_abi_lifetime_v1=pass authenticated=receipt exact_once=true retained_unload=true"
        : "gpu_provider_abi_lifetime_v1=pass authenticated=true exact_once=true retained_unload=true");
    return 0;
}
#endif
