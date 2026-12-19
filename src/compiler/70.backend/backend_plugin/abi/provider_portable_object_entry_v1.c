/* Native ABI for portable MIR object providers (LLVM / Cranelift).
 * The Simple emitter owns code generation; this boundary owns borrowed
 * request config encoding, targets_wire admission, and leased output buffers. */
#include "simple_backend_plugin_v1.h"
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if defined(SIMPLE_PORTABLE_PROVIDER_LLVM)
#ifndef SIMPLE_PORTABLE_PROVIDER_BACKEND
#define SIMPLE_PORTABLE_PROVIDER_BACKEND "llvm"
#endif
#ifndef SIMPLE_PORTABLE_PROVIDER_CAPABILITIES
/* ObjectEmit(2) | DebugInfo(4) | Optimization(8) | CrossTarget(16) */
#define SIMPLE_PORTABLE_PROVIDER_CAPABILITIES (UINT64_C(2) | UINT64_C(4) | UINT64_C(8) | UINT64_C(16))
#endif
#ifndef SIMPLE_PORTABLE_PROVIDER_TARGETS_WIRE
#define SIMPLE_PORTABLE_PROVIDER_TARGETS_WIRE \
    "4:host6:native6:x86_647:aarch647:riscv643:x863:arm7:riscv32"
#endif
#elif defined(SIMPLE_PORTABLE_PROVIDER_CRANELIFT)
#ifndef SIMPLE_PORTABLE_PROVIDER_BACKEND
#define SIMPLE_PORTABLE_PROVIDER_BACKEND "cranelift"
#endif
#ifndef SIMPLE_PORTABLE_PROVIDER_CAPABILITIES
/* ObjectEmit(2) | DebugInfo(4) | Optimization(8) */
#define SIMPLE_PORTABLE_PROVIDER_CAPABILITIES (UINT64_C(2) | UINT64_C(4) | UINT64_C(8))
#endif
#ifndef SIMPLE_PORTABLE_PROVIDER_TARGETS_WIRE
#define SIMPLE_PORTABLE_PROVIDER_TARGETS_WIRE \
    "4:host6:native6:x86_647:aarch647:riscv64"
#endif
#endif

#if !defined(SIMPLE_PORTABLE_PROVIDER_BACKEND) && defined(SIMPLE_PORTABLE_PROVIDER_BACKEND_NAME)
#define SBP_STR_INNER_V1(x) #x
#define SBP_STR_V1(x) SBP_STR_INNER_V1(x)
#define SIMPLE_PORTABLE_PROVIDER_BACKEND SBP_STR_V1(SIMPLE_PORTABLE_PROVIDER_BACKEND_NAME)
#endif

#ifndef SIMPLE_PORTABLE_PROVIDER_BACKEND
#error "Define SIMPLE_PORTABLE_PROVIDER_BACKEND when compiling the portable object ABI"
#endif
#ifndef SIMPLE_PORTABLE_PROVIDER_CAPABILITIES
#define SIMPLE_PORTABLE_PROVIDER_CAPABILITIES (UINT64_C(2) | UINT64_C(4) | UINT64_C(8))
#endif
#ifndef SIMPLE_PORTABLE_PROVIDER_TARGETS_WIRE
#define SIMPLE_PORTABLE_PROVIDER_TARGETS_WIRE "4:host6:native6:x86_647:aarch647:riscv64"
#endif

#define SBP_OBJ_ROLE UINT32_C(2) /* CompilerAot */
#define SBP_OBJ_STATUS_ARGUMENT (-3)
#define SBP_OBJ_STATUS_STATE (-4)
#define SBP_OBJ_STATUS_ALLOCATION (-5)
#define SBP_OBJ_STATUS_TARGET (-110)
#define SBP_OBJ_MAX_INPUT UINT64_C(16777216)
#define SBP_SLICE(s) { (const uint8_t *)(s), (uint64_t)(sizeof(s) - 1) }

static const char portable_obj_digest[] = SIMPLE_BACKEND_PORTABLE_MIR_DIGEST_V1;
static const char provider_obj_backend[] = SIMPLE_PORTABLE_PROVIDER_BACKEND;
static const char provider_obj_targets_wire[] = SIMPLE_PORTABLE_PROVIDER_TARGETS_WIRE;

extern int32_t simple_portable_object_emit_v1(
    int64_t config, int64_t config_size,
    int64_t input, int64_t input_size,
    int64_t context);

typedef struct PortableObjBuffer {
    struct PortableObjBuffer *next;
    uint64_t size;
    uint8_t bytes[];
} PortableObjBuffer;

typedef struct {
    uint8_t *config_wire;
    uint64_t config_size;
    PortableObjBuffer *object;
    PortableObjBuffer *diagnostic;
    PortableObjBuffer *leased;
    int object_ready;
} PortableObjSession;

static PortableObjSession *obj_session_at(uint64_t handle) {
    return (PortableObjSession *)(uintptr_t)handle;
}

static int obj_slice_equals(simple_backend_slice_v1 slice, const char *value, size_t size) {
    return slice.size == size && slice.data && memcmp(slice.data, value, size) == 0;
}

static size_t obj_target_arch(const uint8_t *s, size_t n, char out[16]) {
    size_t len = 0;
    while (len < n && s[len] != '-') ++len;
    if (len == 0 || len >= 16) return 0;
    for (size_t i = 0; i < len; ++i)
        out[i] = (char)((s[i] >= 'A' && s[i] <= 'Z') ? s[i] + 32 : s[i]);
    out[len] = 0;
    if (!strcmp(out, "amd64") || !strcmp(out, "x64")) { memcpy(out, "x86_64", 7); len = 6; }
    else if (!strcmp(out, "arm64")) { memcpy(out, "aarch64", 8); len = 7; }
    return len;
}

static int obj_target_equal(const uint8_t *a, size_t an, const uint8_t *b, size_t bn) {
    if (an != bn) return 0;
    for (size_t i = 0; i < an; ++i) {
        uint8_t x = a[i], y = b[i];
        if (x >= 'A' && x <= 'Z') x += 32;
        if (y >= 'A' && y <= 'Z') y += 32;
        if (x != y) return 0;
    }
    return 1;
}

static int obj_targets_admit(simple_backend_slice_v1 wire, simple_backend_slice_v1 target) {
    if (!wire.data || !wire.size || !target.data || !target.size) return 0;
    char want[16] = {0};
    size_t want_n = obj_target_arch(target.data, (size_t)target.size, want);
    int is_host = obj_target_equal(target.data, (size_t)target.size, (const uint8_t *)"host", 4);
    int matched = 0;
    if (wire.size == 1 && wire.data[0] == '*') return 1;
    for (size_t at = 0, n = (size_t)wire.size; at < n;) {
        size_t len = 0, digits = 0;
        if (wire.data[at] == '0') return 0;
        while (at < n && wire.data[at] >= '0' && wire.data[at] <= '9' && digits < 5) {
            len = len * 10 + (size_t)(wire.data[at++] - '0'); ++digits;
        }
        if (!digits || digits > 4 || at >= n || wire.data[at] != ':' || !len || len > 4096) return 0;
        ++at;
        if (len > n - at) return 0;
        const uint8_t *entry = wire.data + at;
        at += len;
        if (matched) continue;
        if (len == 1 && entry[0] == '*') { matched = 1; continue; }
        if (obj_target_equal(entry, len, (const uint8_t *)"host", 4)) {
            matched = is_host;
        } else if (obj_target_equal(entry, len, target.data, (size_t)target.size)) {
            matched = 1;
        } else if (want_n) {
            char have[16] = {0};
            size_t have_n = obj_target_arch(entry, len, have);
            matched = !memchr(entry, '-', len) && have_n && !strcmp(have, want);
        }
    }
    return matched;
}

static void obj_put_u32_le(uint8_t *dst, size_t *at, uint32_t v) {
    dst[*at + 0] = (uint8_t)(v & 0xffu);
    dst[*at + 1] = (uint8_t)((v >> 8) & 0xffu);
    dst[*at + 2] = (uint8_t)((v >> 16) & 0xffu);
    dst[*at + 3] = (uint8_t)((v >> 24) & 0xffu);
    *at += 4;
}

static void obj_put_u64_le(uint8_t *dst, size_t *at, uint64_t v) {
    obj_put_u32_le(dst, at, (uint32_t)(v & 0xffffffffu));
    obj_put_u32_le(dst, at, (uint32_t)((v >> 32) & 0xffffffffu));
}

static int obj_encode_request_wire(const simple_backend_request_v1 *request,
                                   uint8_t **wire_out, uint64_t *size_out) {
    static const uint8_t empty_features[4] = {0, 0, 0, 0};
    simple_backend_slice_v1 feat = request->features_wire;
    if (feat.size == 0) {
        feat.data = empty_features;
        feat.size = sizeof(empty_features);
    }
    const simple_backend_slice_v1 fields[6] = {
        request->backend_name, request->target, request->cpu,
        feat, request->optimization, request->mir_abi_digest
    };
    size_t total = SIMPLE_BACKEND_REQUEST_HEADER_SIZE_V1;
    for (size_t i = 0; i < 6; ++i) {
        size_t limit = (i == 3) ? 32768u : 4096u;
        if (fields[i].size > limit) return 0;
        if (i != 2 && (fields[i].size == 0 || !fields[i].data)) return 0;
        if (fields[i].size > 0 && !fields[i].data) return 0;
        if (i == 3 && fields[i].size < 4) return 0;
        if (fields[i].size > SIMPLE_BACKEND_REQUEST_MAX_V1 - total) return 0;
        total += (size_t)fields[i].size;
    }
    uint8_t *wire = (uint8_t *)malloc(total);
    if (!wire) return 0;
    size_t at = 0;
    obj_put_u32_le(wire, &at, SIMPLE_BACKEND_REQUEST_MAGIC_V1);
    obj_put_u32_le(wire, &at, SIMPLE_BACKEND_REQUEST_VERSION_V1);
    obj_put_u32_le(wire, &at, SIMPLE_BACKEND_PLUGIN_ABI_V1);
    obj_put_u32_le(wire, &at, request->role);
    obj_put_u64_le(wire, &at, request->required_capabilities);
    for (size_t i = 0; i < 6; ++i) obj_put_u32_le(wire, &at, (uint32_t)fields[i].size);
    for (size_t i = 0; i < 6; ++i) {
        if (fields[i].size > 0) {
            memcpy(wire + at, fields[i].data, (size_t)fields[i].size);
            at += (size_t)fields[i].size;
        }
    }
    *wire_out = wire;
    *size_out = (uint64_t)total;
    return 1;
}

int64_t simple_portable_object_reserve_v1(int64_t context, int32_t diagnostic, int64_t size) {
    PortableObjSession *session = obj_session_at((uint64_t)context);
    if (!session || size <= 0 || (uint64_t)size > SIMPLE_BACKEND_OBJECT_RESULT_MAX_BYTES_V1 ||
        (diagnostic != 0 && diagnostic != 1)) return 0;
    PortableObjBuffer **slot = diagnostic ? &session->diagnostic : &session->object;
    if (*slot) return 0;
    *slot = (PortableObjBuffer *)malloc(sizeof(PortableObjBuffer) + (size_t)size);
    if (!*slot) return 0;
    (*slot)->next = NULL;
    (*slot)->size = (uint64_t)size;
    return (int64_t)(intptr_t)(*slot)->bytes;
}

static int32_t obj_open_session(const simple_backend_request_v1 *request, uint64_t *handle) {
    if (!request || !handle || request->abi_version != SIMPLE_BACKEND_PLUGIN_ABI_V1 ||
        request->struct_size < sizeof(*request) || request->role != SBP_OBJ_ROLE ||
        (request->required_capabilities & ~SIMPLE_PORTABLE_PROVIDER_CAPABILITIES) != 0 ||
        !obj_slice_equals(request->backend_name, provider_obj_backend, sizeof(provider_obj_backend) - 1) ||
        !obj_slice_equals(request->mir_abi_digest, portable_obj_digest, sizeof(portable_obj_digest) - 1)) {
        return SBP_OBJ_STATUS_ARGUMENT;
    }
    simple_backend_slice_v1 targets_slice = SBP_SLICE(provider_obj_targets_wire);
    if (!obj_targets_admit(targets_slice, request->target)) {
        return SBP_OBJ_STATUS_TARGET;
    }
    *handle = 0;
    uint8_t *config_wire = NULL;
    uint64_t config_size = 0;
    if (!obj_encode_request_wire(request, &config_wire, &config_size)) {
        return SBP_OBJ_STATUS_ARGUMENT;
    }
    PortableObjSession *session = (PortableObjSession *)calloc(1, sizeof(*session));
    if (!session) {
        free(config_wire);
        return SBP_OBJ_STATUS_ALLOCATION;
    }
    session->config_wire = config_wire;
    session->config_size = config_size;
    *handle = (uint64_t)(uintptr_t)session;
    return 0;
}

static int32_t obj_compile_module(uint64_t handle, simple_backend_slice_v1 mir,
                                  simple_backend_compile_result_v1 *out) {
    PortableObjSession *session = obj_session_at(handle);
    if (!session || !out || !mir.data || mir.size == 0 || mir.size > SBP_OBJ_MAX_INPUT) {
        return SBP_OBJ_STATUS_ARGUMENT;
    }
    *out = (simple_backend_compile_result_v1){
        .abi_version = SIMPLE_BACKEND_PLUGIN_ABI_V1, .struct_size = sizeof(*out)
    };
    free(session->object);
    session->object = NULL;
    session->object_ready = 0;
    free(session->diagnostic);
    session->diagnostic = NULL;
    int32_t status = simple_portable_object_emit_v1(
        (int64_t)(intptr_t)session->config_wire, (int64_t)session->config_size,
        (int64_t)(intptr_t)mir.data, (int64_t)mir.size,
        (int64_t)(intptr_t)session);
    if (!status && !session->object) status = SBP_OBJ_STATUS_STATE;
    if (status) {
        free(session->object);
        session->object = NULL;
    } else {
        session->object_ready = 1;
        out->result_kind = 1;
    }
    out->status = status;
    return status;
}

static simple_backend_owned_buffer_v1 obj_take_buffer(PortableObjSession *session, PortableObjBuffer **slot) {
    PortableObjBuffer *buffer = *slot;
    if (!buffer) return (simple_backend_owned_buffer_v1){0};
    *slot = NULL;
    buffer->next = session->leased;
    session->leased = buffer;
    return (simple_backend_owned_buffer_v1){buffer->bytes, buffer->size, (uint64_t)(uintptr_t)buffer};
}

static int32_t obj_finalize_object(uint64_t handle, simple_backend_compile_result_v1 *out) {
    PortableObjSession *session = obj_session_at(handle);
    if (!session || !out) return SBP_OBJ_STATUS_ARGUMENT;
    if (!session->object_ready) return SBP_OBJ_STATUS_STATE;
    *out = (simple_backend_compile_result_v1){
        .abi_version = SIMPLE_BACKEND_PLUGIN_ABI_V1, .struct_size = sizeof(*out),
        .result_kind = SIMPLE_BACKEND_RESULT_OBJECT_V1,
        .payload = obj_take_buffer(session, &session->object),
    };
    session->object_ready = 0;
    return 0;
}

static int32_t obj_diagnostics(uint64_t handle, simple_backend_owned_buffer_v1 *out) {
    PortableObjSession *session = obj_session_at(handle);
    if (!session || !out) return SBP_OBJ_STATUS_ARGUMENT;
    *out = obj_take_buffer(session, &session->diagnostic);
    return 0;
}

static int32_t obj_close_session(uint64_t handle) {
    PortableObjSession *session = obj_session_at(handle);
    if (!session) return SBP_OBJ_STATUS_ARGUMENT;
    free(session->config_wire);
    free(session->object);
    free(session->diagnostic);
    while (session->leased) {
        PortableObjBuffer *buffer = session->leased;
        session->leased = buffer->next;
        free(buffer);
    }
    free(session);
    return 0;
}

static int32_t obj_release_buffer(uint64_t handle, simple_backend_owned_buffer_v1 buffer) {
    PortableObjSession *session = obj_session_at(handle);
    if (!session || !buffer.data) return SBP_OBJ_STATUS_ARGUMENT;
    for (PortableObjBuffer **slot = &session->leased; *slot; slot = &(*slot)->next) {
        PortableObjBuffer *owned = *slot;
        if ((uint64_t)(uintptr_t)owned != buffer.owner_token) continue;
        if (owned->bytes != buffer.data || owned->size != buffer.size) return SBP_OBJ_STATUS_ARGUMENT;
        *slot = owned->next;
        free(owned);
        return 0;
    }
    return SBP_OBJ_STATUS_ARGUMENT;
}

static const simple_backend_vtable_v1 portable_obj_vtable = {
    SIMPLE_BACKEND_PLUGIN_ABI_V1, sizeof(simple_backend_vtable_v1),
    obj_open_session, obj_compile_module, obj_finalize_object,
    obj_diagnostics, obj_close_session, obj_release_buffer
};

static const simple_backend_descriptor_v1 portable_obj_descriptor = {
    SIMPLE_BACKEND_PLUGIN_ABI_V1, sizeof(simple_backend_descriptor_v1),
    SBP_SLICE(provider_obj_backend), SBP_SLICE("1"),
    SBP_SLICE("simple-" SIMPLE_PORTABLE_PROVIDER_BACKEND "-portable-v1"),
    SBP_SLICE(portable_obj_digest),
    UINT64_C(1) << (SBP_OBJ_ROLE - 1),
    SIMPLE_PORTABLE_PROVIDER_CAPABILITIES,
    SBP_SLICE(provider_obj_targets_wire),
    &portable_obj_vtable
};

SIMPLE_BACKEND_PLUGIN_EXPORT const simple_backend_descriptor_v1 *simple_backend_plugin_v1(void) {
    return &portable_obj_descriptor;
}
