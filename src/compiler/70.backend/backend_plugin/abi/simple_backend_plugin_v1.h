#ifndef SIMPLE_BACKEND_PLUGIN_V1_H
#define SIMPLE_BACKEND_PLUGIN_V1_H
#include <stdint.h>
#if defined(_WIN32)
#define SIMPLE_BACKEND_PLUGIN_EXPORT __declspec(dllexport)
#else
#define SIMPLE_BACKEND_PLUGIN_EXPORT __attribute__((visibility("default")))
#endif
#define SIMPLE_BACKEND_PLUGIN_ABI_V1 UINT32_C(1)
#define SIMPLE_BACKEND_PLUGIN_ENTRY_V1 "simple_backend_plugin_v1"
#define SIMPLE_BACKEND_PORTABLE_MIR_DIGEST_V1 "simple-portable-mir-sdn-v1"
#define SIMPLE_BACKEND_CAP_SOURCE_EMIT_V1 (UINT64_C(1) << 6)
#define SIMPLE_BACKEND_CAP_GPU_EMIT_V1 (UINT64_C(1) << 7)
#define SIMPLE_BACKEND_RESULT_OBJECT_V1 UINT32_C(2)
#define SIMPLE_BACKEND_RESULT_SOURCE_V1 UINT32_C(3)
#define SIMPLE_BACKEND_RESULT_GPU_SOURCE_V1 UINT32_C(4)
/* Descriptor-describe envelope result_kind. Payload, little-endian: id, version,
 * build, mir_abi_digest each as u32 length + bytes, then roles:u64,
 * capabilities:u64, targets_wire_len:u32 + raw targets_wire bytes. */
#define SIMPLE_BACKEND_RESULT_DESCRIPTOR_V1 UINT32_C(5)
#define SIMPLE_BACKEND_SOURCE_RESULT_MAX_BYTES_V1 UINT64_C(16777216)
#define SIMPLE_BACKEND_OBJECT_RESULT_MAX_BYTES_V1 UINT64_C(67108864)
/* Boxed Simple [u8] bridge envelope, little-endian:
 * magic:u32, version:u32, status:i32, result_kind:u32, payload_len:u64,
 * diagnostic_len:u64, then payload bytes followed by diagnostic bytes. */
#define SIMPLE_BACKEND_BRIDGE_MAGIC_V1 UINT32_C(0x31504253) /* "SBP1" */
#define SIMPLE_BACKEND_BRIDGE_VERSION_V1 UINT32_C(1)
#define SIMPLE_BACKEND_BRIDGE_HEADER_SIZE_V1 UINT32_C(32)
/* Complete request, little endian: magic/version/ABI/role:u32, caps:u64,
 * six u32 byte lengths, then backend/target/cpu/features/optimization/MIR ABI.
 * Features are count:u32 followed by length:u32 + UTF-8 bytes per item.
 * Text slices are borrowed only during open_session. Legacy 16-byte requests
 * are rejected; empty CPU explicitly means the provider's default CPU.
 * Limits: 64 KiB request, 4 KiB text/item, 128 features, 32 KiB feature wire. */
#define SIMPLE_BACKEND_REQUEST_MAGIC_V1 UINT32_C(0x31514253) /* SBQ1 */
#define SIMPLE_BACKEND_REQUEST_VERSION_V1 UINT32_C(1)
#define SIMPLE_BACKEND_REQUEST_HEADER_SIZE_V1 UINT32_C(48)
#define SIMPLE_BACKEND_REQUEST_MAX_V1 UINT32_C(65536)
/* The existing boxed first argument remains ABI-compatible. Production
 * admitted calls encode the already-open provider handle instead of a path:
 * magic:u32, version:u32, handle:u64. Untagged bytes retain legacy path mode. */
#define SIMPLE_BACKEND_BRIDGE_PROVIDER_HANDLE_MAGIC_V1 UINT32_C(0x31484253) /* "SBH1" */
#define SIMPLE_BACKEND_BRIDGE_PROVIDER_HANDLE_SIZE_V1 UINT32_C(16)
typedef struct { const uint8_t *data; uint64_t size; } simple_backend_slice_v1;
/* Provider-owned output; release exactly once when data is non-NULL. */
typedef struct { const uint8_t *data; uint64_t size; uint64_t owner_token; }
    simple_backend_owned_buffer_v1;
typedef struct {
    uint32_t abi_version, struct_size, role, reserved0;
    simple_backend_slice_v1 backend_name, target, cpu, features_wire;
    simple_backend_slice_v1 optimization, mir_abi_digest;
    uint64_t required_capabilities;
} simple_backend_request_v1;
typedef struct {
    uint32_t abi_version, struct_size, result_kind;
    int32_t status;
    simple_backend_owned_buffer_v1 payload;
} simple_backend_compile_result_v1;
typedef int32_t (*simple_backend_open_session_v1_fn)(const simple_backend_request_v1 *, uint64_t *);
typedef int32_t (*simple_backend_compile_module_v1_fn)(uint64_t, simple_backend_slice_v1, simple_backend_compile_result_v1 *);
typedef int32_t (*simple_backend_finalize_object_v1_fn)(uint64_t, simple_backend_compile_result_v1 *);
typedef int32_t (*simple_backend_diagnostics_v1_fn)(uint64_t, simple_backend_owned_buffer_v1 *);
typedef int32_t (*simple_backend_close_session_v1_fn)(uint64_t);
typedef int32_t (*simple_backend_release_buffer_v1_fn)(uint64_t, simple_backend_owned_buffer_v1);
typedef struct {
    uint32_t abi_version, struct_size;
    simple_backend_open_session_v1_fn open_session;
    simple_backend_compile_module_v1_fn compile_module;
    simple_backend_finalize_object_v1_fn finalize_object;
    simple_backend_diagnostics_v1_fn diagnostics;
    simple_backend_close_session_v1_fn close_session;
    simple_backend_release_buffer_v1_fn release_buffer;
} simple_backend_vtable_v1;
typedef struct {
    uint32_t abi_version, struct_size;
    simple_backend_slice_v1 provider_identity, provider_version, build_id, mir_abi_digest;
    uint64_t roles, capabilities;
    /* targets_wire: concatenated "<decimal length>:<bytes>" entries (length 1..4096,
     * no separators), e.g. "4:host" or "6:x86_64" "22:x86_64-pc-windows-msvc".
     * Entries: "*" (any target), "host" (only a request for "host"), an arch
     * name, or a full triple. The bare single byte "*" is also accepted (legacy
     * portable providers). Empty or malformed lists never admit (status 110). */
    simple_backend_slice_v1 targets_wire;
    const simple_backend_vtable_v1 *vtable;
} simple_backend_descriptor_v1;
typedef const simple_backend_descriptor_v1 *(*simple_backend_plugin_entry_v1_fn)(void);
SIMPLE_BACKEND_PLUGIN_EXPORT const simple_backend_descriptor_v1 *simple_backend_plugin_v1(void);
/* Runtime-owned typed bridge. All arguments and the result are boxed Simple
 * [u8] values. The first argument is either the admitted-handle packet above
 * or a legacy path. Provider buffers are copied before release. */
int64_t spl_backend_plugin_run_v1(int64_t provider_bytes, int64_t request_bytes,
                                  int64_t mir_bytes);
/* Reports the provider's real descriptor (same provider argument forms as run;
 * no request, no session). Status 105 when the descriptor/vtable is unusable. */
int64_t spl_backend_plugin_describe_v1(int64_t provider_bytes);
/* Retained batch bridge. Open owns one provider session until close. Compile
 * and finalize return runtime-owned copies, so provider buffers are released
 * before each call returns. Negative open results are negated status codes. */
int64_t spl_backend_plugin_batch_open_v1(int64_t provider_bytes,
                                        int64_t request_bytes);
int64_t spl_backend_plugin_batch_compile_v1(int64_t batch_handle,
                                           int64_t mir_bytes);
int64_t spl_backend_plugin_batch_finalize_v1(int64_t batch_handle);
int32_t spl_backend_plugin_batch_close_v1(int64_t batch_handle);
#endif
