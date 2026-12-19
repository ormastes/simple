/* Native ABI for portable MIR source providers. The Simple emitter owns
 * code generation. This boundary owns borrowed input and allocated output. */
#include "simple_backend_plugin_v1.h"
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if !defined(SIMPLE_PORTABLE_PROVIDER_BACKEND) && defined(SIMPLE_PORTABLE_PROVIDER_BACKEND_NAME)
#define SBP_STR_INNER_V1(x) #x
#define SBP_STR_V1(x) SBP_STR_INNER_V1(x)
#define SIMPLE_PORTABLE_PROVIDER_BACKEND SBP_STR_V1(SIMPLE_PORTABLE_PROVIDER_BACKEND_NAME)
#endif

#ifndef SIMPLE_PORTABLE_PROVIDER_BACKEND
#error "Define the provider backend when compiling the portable source ABI"
#endif

#if defined(SIMPLE_PORTABLE_PROVIDER_GPU_SOURCE)
#define SBP_PROVIDER_CAPABILITY SIMPLE_BACKEND_CAP_GPU_EMIT_V1
#define SBP_PROVIDER_RESULT SIMPLE_BACKEND_RESULT_GPU_SOURCE_V1
#else
#define SBP_PROVIDER_CAPABILITY SIMPLE_BACKEND_CAP_SOURCE_EMIT_V1
#define SBP_PROVIDER_RESULT SIMPLE_BACKEND_RESULT_SOURCE_V1
#endif

#define SBP_C_ROLE UINT32_C(2)
#define SBP_C_ARGUMENT (-3)
#define SBP_C_STATE (-4)
#define SBP_C_ALLOCATION (-5)
#define SBP_C_MAX_INPUT UINT64_C(16777216)
#define SBP_SLICE(s) { (const uint8_t *)(s), (uint64_t)(sizeof(s) - 1) }

static const char portable_digest[] = SIMPLE_BACKEND_PORTABLE_MIR_DIGEST_V1;
static const char provider_backend[] = SIMPLE_PORTABLE_PROVIDER_BACKEND;
extern int32_t simple_portable_source_emit_v1(int64_t input, int64_t input_size, int64_t context);

typedef struct PortableCBuffer {
    struct PortableCBuffer *next;
    uint64_t size;
    uint8_t bytes[];
} PortableCBuffer;

typedef struct {
    PortableCBuffer *source;
    PortableCBuffer *diagnostic;
    PortableCBuffer *leased;
    int source_ready;
} PortableCSession;

static PortableCSession *session_at(uint64_t handle) {
    return (PortableCSession *)(uintptr_t)handle;
}

static int slice_equals(simple_backend_slice_v1 slice, const char *value, size_t size) {
    return slice.size == size && slice.data && memcmp(slice.data, value, size) == 0;
}

/* A failed caller may reserve a diagnostic while success reserves source.
 * The Simple emitter writes exactly the returned allocation size. */
int64_t simple_portable_source_reserve_v1(int64_t context, int32_t diagnostic, int64_t size) {
    PortableCSession *session = session_at((uint64_t)context);
    if (!session || size <= 0 || (uint64_t)size > SIMPLE_BACKEND_SOURCE_RESULT_MAX_BYTES_V1 ||
        (diagnostic != 0 && diagnostic != 1)) return 0;
    PortableCBuffer **slot = diagnostic ? &session->diagnostic : &session->source;
    if (*slot) return 0;
    *slot = malloc(sizeof(PortableCBuffer) + (size_t)size);
    if (!*slot) return 0;
    (*slot)->size = (uint64_t)size;
    return (int64_t)(intptr_t)(*slot)->bytes;
}

static int32_t open_session(const simple_backend_request_v1 *request, uint64_t *handle) {
    if (!request || !handle || request->abi_version != SIMPLE_BACKEND_PLUGIN_ABI_V1 ||
        request->struct_size < sizeof(*request) || request->role != SBP_C_ROLE ||
        (request->required_capabilities & ~SBP_PROVIDER_CAPABILITY) != 0 ||
        !slice_equals(request->backend_name, provider_backend, sizeof(provider_backend) - 1) ||
        !slice_equals(request->mir_abi_digest, portable_digest, sizeof(portable_digest) - 1)) {
        return SBP_C_ARGUMENT;
    }
    *handle = 0;
    PortableCSession *session = calloc(1, sizeof(*session));
    if (!session) return SBP_C_ALLOCATION;
    *handle = (uint64_t)(uintptr_t)session;
    return 0;
}

static int32_t compile_module(uint64_t handle, simple_backend_slice_v1 mir,
                              simple_backend_compile_result_v1 *out) {
    PortableCSession *session = session_at(handle);
    if (!session || !out || !mir.data || mir.size == 0 || mir.size > SBP_C_MAX_INPUT) {
        return SBP_C_ARGUMENT;
    }
    *out = (simple_backend_compile_result_v1){
        .abi_version = SIMPLE_BACKEND_PLUGIN_ABI_V1, .struct_size = sizeof(*out)
    };
    if (session->source || session->source_ready) return SBP_C_STATE;
    free(session->diagnostic);
    session->diagnostic = NULL;
    int32_t status = simple_portable_source_emit_v1((int64_t)(intptr_t)mir.data,
        (int64_t)mir.size, (int64_t)(intptr_t)session);
    if (!status && !session->source) status = SBP_C_STATE;
    if (status) {
        free(session->source);
        session->source = NULL;
    } else {
        session->source_ready = 1;
    }
    out->status = status;
    return status;
}

static simple_backend_owned_buffer_v1 take_buffer(PortableCSession *session, PortableCBuffer **slot) {
    PortableCBuffer *buffer = *slot;
    if (!buffer) return (simple_backend_owned_buffer_v1){0};
    *slot = NULL;
    buffer->next = session->leased;
    session->leased = buffer;
    return (simple_backend_owned_buffer_v1){buffer->bytes, buffer->size, (uint64_t)(uintptr_t)buffer};
}

static int32_t finalize_source(uint64_t handle, simple_backend_compile_result_v1 *out) {
    PortableCSession *session = session_at(handle);
    if (!session || !out) return SBP_C_ARGUMENT;
    if (!session->source_ready) return SBP_C_STATE;
    *out = (simple_backend_compile_result_v1){
        .abi_version = SIMPLE_BACKEND_PLUGIN_ABI_V1, .struct_size = sizeof(*out),
        .result_kind = SBP_PROVIDER_RESULT,
        .payload = take_buffer(session, &session->source),
    };
    session->source_ready = 0;
    return 0;
}

static int32_t diagnostics(uint64_t handle, simple_backend_owned_buffer_v1 *out) {
    PortableCSession *session = session_at(handle);
    if (!session || !out) return SBP_C_ARGUMENT;
    *out = take_buffer(session, &session->diagnostic);
    return 0;
}

static int32_t close_session(uint64_t handle) {
    PortableCSession *session = session_at(handle);
    if (!session) return SBP_C_ARGUMENT;
    free(session->source);
    free(session->diagnostic);
    while (session->leased) {
        PortableCBuffer *buffer = session->leased;
        session->leased = buffer->next;
        free(buffer);
    }
    free(session);
    return 0;
}

static int32_t release_buffer(uint64_t handle, simple_backend_owned_buffer_v1 buffer) {
    PortableCSession *session = session_at(handle);
    if (!session || !buffer.data) return SBP_C_ARGUMENT;
    for (PortableCBuffer **slot = &session->leased; *slot; slot = &(*slot)->next) {
        PortableCBuffer *owned = *slot;
        if ((uint64_t)(uintptr_t)owned != buffer.owner_token) continue;
        if (owned->bytes != buffer.data || owned->size != buffer.size) return SBP_C_ARGUMENT;
        *slot = owned->next;
        free(owned);
        return 0;
    }
    return SBP_C_ARGUMENT;
}

static const simple_backend_vtable_v1 portable_c_vtable = {
    SIMPLE_BACKEND_PLUGIN_ABI_V1, sizeof(simple_backend_vtable_v1),
    open_session, compile_module, finalize_source, diagnostics, close_session, release_buffer
};

static const simple_backend_descriptor_v1 portable_c_descriptor = {
    SIMPLE_BACKEND_PLUGIN_ABI_V1, sizeof(simple_backend_descriptor_v1),
    SBP_SLICE(provider_backend), SBP_SLICE("1"),
    SBP_SLICE("simple-" SIMPLE_PORTABLE_PROVIDER_BACKEND "-portable-v1"),
    SBP_SLICE(portable_digest), UINT64_C(1) << (SBP_C_ROLE - 1), SBP_PROVIDER_CAPABILITY,
    SBP_SLICE("*"), &portable_c_vtable
};

SIMPLE_BACKEND_PLUGIN_EXPORT const simple_backend_descriptor_v1 *simple_backend_plugin_v1(void) {
    return &portable_c_descriptor;
}
