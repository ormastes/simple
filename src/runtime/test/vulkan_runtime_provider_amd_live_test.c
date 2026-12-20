/*
 * Live physical-GPU verification test for the pure-C Vulkan runtime provider DSO
 * (src/runtime/providers/vulkan/vulkan_runtime_provider_v1.c).
 *
 * Dynamically loads libsimple_vulkan_runtime_provider_v1.<dll|so|dylib> (no SDK
 * headers, no link-time dependency), verifies every required/async v1 symbol,
 * queries physical device identity/limits/FP32 controls, executes a real SPIR-V
 * u32 range-filter compute kernel synchronously and through an async ring
 * session, checks strided/region/checksum readback, and shuts down cleanly.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond)                                                              \
    do {                                                                         \
        if (!(cond)) {                                                           \
            fprintf(stderr, "FAIL line=%d: %s\n", __LINE__, #cond);              \
            return 1;                                                            \
        }                                                                        \
    } while (0)

#ifndef TEST_DYNLOAD_HOST
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
typedef HMODULE LibHandle;
static LibHandle open_lib(const char *path) { return LoadLibraryA(path); }
static void *sym_lib(LibHandle h, const char *name) { return (void *)(uintptr_t)GetProcAddress(h, name); }
static void close_lib(LibHandle h) { if (h) FreeLibrary(h); }
static const char *default_lib_path(void) { return "build/providers/libsimple_vulkan_runtime_provider_v1.dll"; }
#else
#include <dlfcn.h>
typedef void *LibHandle;
static LibHandle open_lib(const char *path) { return dlopen(path, RTLD_NOW | RTLD_LOCAL); }
static void *sym_lib(LibHandle h, const char *name) { return dlsym(h, name); }
static void close_lib(LibHandle h) { if (h) dlclose(h); }
#ifdef __APPLE__
static const char *default_lib_path(void) { return "build/providers/libsimple_vulkan_runtime_provider_v1.dylib"; }
#else
static const char *default_lib_path(void) { return "build/providers/libsimple_vulkan_runtime_provider_v1.so"; }
#endif
#endif

typedef int64_t (*fn_i64_v)(void);
typedef int32_t (*fn_i32_v)(void);
typedef int64_t (*fn_i64_i64)(int64_t);
typedef int64_t (*fn_i64_2i64)(int64_t, int64_t);
typedef int64_t (*fn_i64_3i64)(int64_t, int64_t, int64_t);
typedef int64_t (*fn_i64_4i64)(int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*fn_i64_5i64)(int64_t, int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*fn_i64_7i64)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
typedef const char *(*fn_cstr_v)(void);
typedef const char *(*fn_cstr_i64)(int64_t);
typedef uint32_t (*fn_u32_i64)(int64_t);

/* Real SPIR-V from src/lib/gc_async_mut/processing/vulkan_db_filter_u32.spl:
 * push constants: { u32 count, u32 min_val, u32 max_val } (12 bytes)
 * binding 0 SSBO: in-place u32[count] -> 1u if (min_val <= x <= max_val) else 0u.
 */
static const uint32_t k_filter_spirv[] = {
    119734787u, 65536u, 524299u, 65u, 0u, 131089u, 1u, 393227u,
    1u, 1280527431u, 1685353262u, 808793134u, 0u, 196622u, 0u, 1u,
    458767u, 5u, 4u, 1852399981u, 0u, 11u, 19u, 393232u,
    4u, 17u, 128u, 1u, 1u, 262215u, 11u, 11u,
    28u, 262215u, 19u, 11u, 24u, 196679u, 27u, 2u,
    327752u, 27u, 0u, 35u, 0u, 327752u, 27u, 1u,
    35u, 4u, 327752u, 27u, 2u, 35u, 8u, 262215u,
    40u, 6u, 4u, 196679u, 41u, 3u, 327752u, 41u,
    0u, 35u, 0u, 262215u, 43u, 33u, 0u, 262215u,
    43u, 34u, 0u, 262215u, 64u, 11u, 25u, 131091u,
    2u, 196641u, 3u, 2u, 262165u, 6u, 32u, 0u,
    262167u, 9u, 6u, 3u, 262176u, 10u, 1u, 9u,
    262203u, 10u, 11u, 1u, 262187u, 6u, 12u, 0u,
    262176u, 13u, 1u, 6u, 262187u, 6u, 16u, 1u,
    262203u, 10u, 19u, 1u, 262187u, 6u, 23u, 128u,
    327710u, 27u, 6u, 6u, 6u, 262176u, 28u, 9u,
    27u, 262203u, 28u, 29u, 9u, 262165u, 30u, 32u,
    1u, 262187u, 30u, 31u, 0u, 262176u, 32u, 9u,
    6u, 131092u, 35u, 196637u, 40u, 6u, 196638u, 41u,
    40u, 262176u, 42u, 2u, 41u, 262203u, 42u, 43u,
    2u, 262176u, 45u, 2u, 6u, 262187u, 30u, 50u,
    1u, 262187u, 30u, 57u, 2u, 393260u, 9u, 64u,
    23u, 16u, 16u, 327734u, 2u, 4u, 0u, 3u,
    131320u, 5u, 327745u, 13u, 14u, 11u, 12u, 262205u,
    6u, 15u, 14u, 327745u, 13u, 17u, 11u, 16u,
    262205u, 6u, 18u, 17u, 327745u, 13u, 20u, 19u,
    12u, 262205u, 6u, 21u, 20u, 327812u, 6u, 22u,
    18u, 21u, 327812u, 6u, 24u, 22u, 23u, 327808u,
    6u, 25u, 15u, 24u, 327745u, 32u, 33u, 29u,
    31u, 262205u, 6u, 34u, 33u, 327856u, 35u, 36u,
    25u, 34u, 196855u, 38u, 0u, 262394u, 36u, 37u,
    38u, 131320u, 37u, 393281u, 45u, 46u, 43u, 31u,
    25u, 262205u, 6u, 47u, 46u, 327745u, 32u, 51u,
    29u, 50u, 262205u, 6u, 52u, 51u, 327854u, 35u,
    53u, 47u, 52u, 196855u, 55u, 0u, 262394u, 53u,
    54u, 55u, 131320u, 54u, 327745u, 32u, 58u, 29u,
    57u, 262205u, 6u, 59u, 58u, 327858u, 35u, 60u,
    47u, 59u, 131321u, 55u, 131320u, 55u, 458997u, 35u,
    61u, 53u, 37u, 60u, 54u, 393385u, 6u, 62u,
    61u, 16u, 12u, 196670u, 46u, 62u, 131321u, 38u,
    131320u, 38u, 65789u, 65592u
};

static const char *const k_required_syms[] = {
    "rt_simple_gpu_provider_abi_version",
    "rt_simple_gpu_provider_backend_bits",
    "rt_vulkan_provider_is_available",
    "rt_vulkan_is_available",
    "rt_vk_provider_available",
    "rt_vulkan_provider_device_count",
    "rt_vulkan_device_count",
    "rt_vulkan_init",
    "rt_vulkan_shutdown",
    "rt_vulkan_select_device",
    "rt_vulkan_get_device",
    "rt_vulkan_selected_device_index",
    "rt_vulkan_device_name",
    "rt_vulkan_selected_device_name",
    "rt_vulkan_device_type",
    "rt_vulkan_selected_device_type",
    "rt_vulkan_device_driver_identity",
    "rt_vulkan_selected_device_driver_identity",
    "rt_vulkan_selected_device_driver_identity_hash",
    "rt_vulkan_device_memory",
    "rt_vulkan_device_api_version_raw",
    "rt_vulkan_selected_device_identity_v1",
    "rt_vulkan_selected_device_core_api_versions_v1",
    "rt_vulkan_selected_device_compute_queue_v1",
    "rt_vulkan_selected_device_compute_limits_v1",
    "rt_vulkan_selected_device_resource_bounds_v1",
    "rt_vulkan_selected_device_fp32_controls_v1",
    "rt_vulkan_get_last_error",
    "rt_vulkan_alloc_buffer",
    "rt_vulkan_free_buffer",
    "rt_vulkan_copy_to_buffer_raw",
    "rt_vulkan_copy_from_buffer_raw",
    "rt_vulkan_copy_from_buffer_strided_raw",
    "rt_vulkan_copy_from_buffer_regions_raw",
    "rt_vulkan_copy_buffer",
    "rt_vulkan_readback_u32_raw_checksum",
    "rt_vulkan_readback_u32_checksum_only",
    "rt_vulkan_compile_spirv_raw",
    "rt_vulkan_compile_glsl",
    "rt_vulkan_destroy_shader",
    "rt_vulkan_create_compute_pipeline_raw",
    "rt_vulkan_destroy_pipeline",
    "rt_vulkan_create_descriptor_set",
    "rt_vulkan_bind_buffer",
    "rt_vulkan_destroy_descriptor_set",
    "rt_vulkan_begin_compute",
    "rt_vulkan_bind_pipeline",
    "rt_vulkan_bind_descriptors",
    "rt_vulkan_push_constants_raw",
    "rt_vulkan_dispatch",
    "rt_vulkan_dispatch_nobarrier",
    "rt_vulkan_cmd_compute_barrier",
    "rt_vulkan_end_compute",
    "rt_vulkan_discard_command",
    "rt_vulkan_fence_submission_supported",
    "rt_vulkan_accepted_compute_submit_count",
    "rt_vulkan_submit_and_wait",
    "rt_vulkan_submit_and_wait_fence",
    "rt_vulkan_submit_no_wait",
    "rt_vulkan_wait_fence",
    "rt_vulkan_destroy_fence",
    "rt_vulkan_wait_idle",
    "rt_vulkan_dependency_quarantine_lock",
    "rt_vulkan_dependency_quarantine_unlock",
    "rt_vulkan_async_session_supported",
    "rt_vulkan_async_session_create",
    "rt_vulkan_async_session_create_with_wait",
    "rt_vulkan_async_session_acquire",
    "rt_vulkan_async_session_command",
    "rt_vulkan_async_session_submit",
    "rt_vulkan_async_session_poll",
    "rt_vulkan_async_session_retire",
    "rt_vulkan_async_session_receipt",
    "rt_vulkan_async_session_cancel",
    "rt_vulkan_async_session_close",
    "rt_vulkan_async_session_capacity",
    "rt_vulkan_async_session_in_flight",
    "rt_vulkan_async_session_published_sequence",
    "rt_vulkan_async_session_recover",
    "rt_vulkan_async_session_abandon_device",
    "rt_vulkan_async_session_snapshot",
    "rt_vulkan_async_session_snapshot_word",
    "rt_vulkan_async_session_static_origin_v1",
    "rt_vulkan_init_headless_present",
    "rt_vulkan_init_window_present",
    "rt_vulkan_init_external_window_present",
    "rt_vulkan_present_buffer",
    "rt_vulkan_present_buffer_regions_raw",
    "rt_vulkan_last_present_copy_bytes",
    "rt_vulkan_last_present_copy_rects",
    "rt_vulkan_destroy_swapchain"
};
#endif /* TEST_DYNLOAD_HOST */

#ifdef TEST_DYNLOAD_HOST
/* Minimal host stubs for unrelated Metal/interpreter symbols referenced by runtime_dynload.c. */
const char *rt_string_data(int64_t s) { (void)s; return ""; }
int64_t rt_string_len(int64_t s) { (void)s; return 0; }
int64_t rt_array_len(void *a) { (void)a; return 0; }
int64_t rt_value_int(int64_t v) { return v; }
void rt_array_set(void *a, int64_t i, int64_t v) { (void)a; (void)i; (void)v; }
const char *rt_interp_cstr(int64_t v) { (void)v; return ""; }
int64_t rt_array_get(void *a, int64_t i) { (void)a; (void)i; return 0; }
int64_t rt_value_as_int(int64_t v) { return v; }
#endif

int main(int argc, char **argv) {
#ifdef TEST_DYNLOAD_HOST
    (void)argc;
    (void)argv;
    extern int64_t rt_gpu_provider_loaded(int64_t);
    extern int64_t rt_gpu_provider_abi_version(int64_t);
    extern int64_t rt_gpu_provider_backend_bits(int64_t);
    extern int64_t rt_gpu_provider_unload(int64_t);
    extern int64_t rt_vulkan_is_available(void);
    extern int64_t rt_vulkan_device_count(void);
    extern int64_t rt_vulkan_init(void);
    extern int64_t rt_vulkan_selected_device_index(void);
    extern int64_t rt_vulkan_alloc_buffer(int64_t, int64_t);
    extern int64_t rt_vulkan_async_session_supported(void);
    extern int64_t rt_vulkan_async_session_create(int64_t);
    extern int64_t rt_vulkan_async_session_close(int64_t);
    CHECK(rt_gpu_provider_loaded(2) == 1);
    CHECK(rt_gpu_provider_abi_version(2) == 1);
    CHECK(rt_gpu_provider_backend_bits(2) == 2);
    CHECK(rt_vulkan_is_available() == 1);
    int64_t dcnt = rt_vulkan_device_count();
    CHECK(dcnt >= 1);
    CHECK(rt_vulkan_init() == 1);
    CHECK(rt_vulkan_selected_device_index() >= 0);
    CHECK(rt_vulkan_alloc_buffer(4096, 0x80) > 0);
    CHECK(rt_vulkan_async_session_supported() == 1);
    CHECK(rt_vulkan_async_session_create(2) == 0);
    int64_t dsess = rt_vulkan_async_session_create(4);
    CHECK(dsess > 0);
    CHECK(rt_vulkan_async_session_close(dsess) == 1);
    CHECK(rt_gpu_provider_unload(2) == 1);
    printf("vulkan_runtime_provider_dynload_admit: PASS (devices=%lld)\n", (long long)dcnt);
    return 0;
#else
    const char *path = (argc > 1 && argv[1][0]) ? argv[1] : getenv("SIMPLE_VULKAN_PROVIDER_PATH");
    if (!path || !path[0]) path = default_lib_path();

    LibHandle lib = open_lib(path);
    CHECK(lib != NULL);

    for (size_t i = 0; i < sizeof(k_required_syms) / sizeof(k_required_syms[0]); i++) {
        void *p = sym_lib(lib, k_required_syms[i]);
        if (!p) {
            fprintf(stderr, "Missing symbol: %s\n", k_required_syms[i]);
            return 1;
        }
    }

    fn_i64_v p_abi = (fn_i64_v)sym_lib(lib, "rt_simple_gpu_provider_abi_version");
    fn_i64_v p_bits = (fn_i64_v)sym_lib(lib, "rt_simple_gpu_provider_backend_bits");
    fn_i64_v p_avail = (fn_i64_v)sym_lib(lib, "rt_vulkan_is_available");
    fn_i64_v p_count = (fn_i64_v)sym_lib(lib, "rt_vulkan_device_count");
    fn_i64_v p_init = (fn_i64_v)sym_lib(lib, "rt_vulkan_init");
    fn_i64_v p_shutdown = (fn_i64_v)sym_lib(lib, "rt_vulkan_shutdown");
    fn_i64_v p_get_dev = (fn_i64_v)sym_lib(lib, "rt_vulkan_get_device");
    fn_i64_v p_sel_idx = (fn_i64_v)sym_lib(lib, "rt_vulkan_selected_device_index");
    fn_cstr_v p_sel_name = (fn_cstr_v)sym_lib(lib, "rt_vulkan_selected_device_name");
    fn_cstr_v p_sel_type = (fn_cstr_v)sym_lib(lib, "rt_vulkan_selected_device_type");
    fn_cstr_v p_sel_drv = (fn_cstr_v)sym_lib(lib, "rt_vulkan_selected_device_driver_identity");
    fn_i64_v p_sel_hash = (fn_i64_v)sym_lib(lib, "rt_vulkan_selected_device_driver_identity_hash");
    fn_i64_i64 p_dev_mem = (fn_i64_i64)sym_lib(lib, "rt_vulkan_device_memory");
    fn_u32_i64 p_api_raw = (fn_u32_i64)sym_lib(lib, "rt_vulkan_device_api_version_raw");
    fn_cstr_i64 p_id_v1 = (fn_cstr_i64)sym_lib(lib, "rt_vulkan_selected_device_identity_v1");
    fn_i64_i64 p_core_v1 = (fn_i64_i64)sym_lib(lib, "rt_vulkan_selected_device_core_api_versions_v1");
    fn_i64_i64 p_queue_v1 = (fn_i64_i64)sym_lib(lib, "rt_vulkan_selected_device_compute_queue_v1");
    fn_i64_2i64 p_limits_v1 = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_selected_device_compute_limits_v1");
    fn_i64_2i64 p_bounds_v1 = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_selected_device_resource_bounds_v1");
    fn_i64_i64 p_fp32_v1 = (fn_i64_i64)sym_lib(lib, "rt_vulkan_selected_device_fp32_controls_v1");
    fn_cstr_v p_last_err = (fn_cstr_v)sym_lib(lib, "rt_vulkan_get_last_error");

    fn_i64_2i64 p_alloc = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_alloc_buffer");
    fn_i64_i64 p_free = (fn_i64_i64)sym_lib(lib, "rt_vulkan_free_buffer");
    fn_i64_4i64 p_copy_to = (fn_i64_4i64)sym_lib(lib, "rt_vulkan_copy_to_buffer_raw");
    fn_i64_4i64 p_copy_from = (fn_i64_4i64)sym_lib(lib, "rt_vulkan_copy_from_buffer_raw");
    fn_i64_7i64 p_copy_strided = (fn_i64_7i64)sym_lib(lib, "rt_vulkan_copy_from_buffer_strided_raw");
    fn_i64_5i64 p_copy_regions = (fn_i64_5i64)sym_lib(lib, "rt_vulkan_copy_from_buffer_regions_raw");
    fn_i64_3i64 p_copy_buf = (fn_i64_3i64)sym_lib(lib, "rt_vulkan_copy_buffer");
    fn_i64_4i64 p_rb_chk = (fn_i64_4i64)sym_lib(lib, "rt_vulkan_readback_u32_raw_checksum");
    fn_i64_3i64 p_chk_only = (fn_i64_3i64)sym_lib(lib, "rt_vulkan_readback_u32_checksum_only");

    fn_i64_2i64 p_compile_spirv = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_compile_spirv_raw");
    fn_i64_i64 p_destroy_shader = (fn_i64_i64)sym_lib(lib, "rt_vulkan_destroy_shader");
    fn_i64_4i64 p_create_pipe = (fn_i64_4i64)sym_lib(lib, "rt_vulkan_create_compute_pipeline_raw");
    fn_i64_i64 p_destroy_pipe = (fn_i64_i64)sym_lib(lib, "rt_vulkan_destroy_pipeline");
    fn_i64_i64 p_create_ds = (fn_i64_i64)sym_lib(lib, "rt_vulkan_create_descriptor_set");
    fn_i64_3i64 p_bind_buf = (fn_i64_3i64)sym_lib(lib, "rt_vulkan_bind_buffer");
    fn_i64_i64 p_destroy_ds = (fn_i64_i64)sym_lib(lib, "rt_vulkan_destroy_descriptor_set");

    fn_i64_v p_begin = (fn_i64_v)sym_lib(lib, "rt_vulkan_begin_compute");
    fn_i64_2i64 p_bind_pipe = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_bind_pipeline");
    fn_i64_2i64 p_bind_ds = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_bind_descriptors");
    fn_i64_4i64 p_push = (fn_i64_4i64)sym_lib(lib, "rt_vulkan_push_constants_raw");
    fn_i64_4i64 p_dispatch = (fn_i64_4i64)sym_lib(lib, "rt_vulkan_dispatch");
    fn_i64_i64 p_end = (fn_i64_i64)sym_lib(lib, "rt_vulkan_end_compute");
    fn_i64_i64 p_submit = (fn_i64_i64)sym_lib(lib, "rt_vulkan_submit_and_wait");
    fn_i64_v p_submits = (fn_i64_v)sym_lib(lib, "rt_vulkan_accepted_compute_submit_count");

    fn_i64_v p_async_sup = (fn_i64_v)sym_lib(lib, "rt_vulkan_async_session_supported");
    fn_i64_i64 p_async_create = (fn_i64_i64)sym_lib(lib, "rt_vulkan_async_session_create");
    fn_i64_i64 p_async_acq = (fn_i64_i64)sym_lib(lib, "rt_vulkan_async_session_acquire");
    fn_i64_2i64 p_async_cmd = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_async_session_command");
    fn_i64_2i64 p_async_sub = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_async_session_submit");
    fn_i64_2i64 p_async_poll = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_async_session_poll");
    fn_i64_2i64 p_async_ret = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_async_session_retire");
    fn_i64_2i64 p_async_rcpt = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_async_session_receipt");
    fn_i64_i64 p_async_pub = (fn_i64_i64)sym_lib(lib, "rt_vulkan_async_session_published_sequence");
    fn_i64_i64 p_async_close = (fn_i64_i64)sym_lib(lib, "rt_vulkan_async_session_close");
    fn_i64_2i64 p_async_orig = (fn_i64_2i64)sym_lib(lib, "rt_vulkan_async_session_static_origin_v1");

    CHECK(p_abi() == 1);
    CHECK(p_bits() == 2);
    CHECK(p_avail() == 1);
    int64_t dev_count = p_count();
    CHECK(dev_count >= 1);

    CHECK(p_init() == 1);
    int64_t token = p_get_dev();
    CHECK(token > 0);
    CHECK(p_sel_idx() >= 0);

    const char *name = p_sel_name();
    const char *type = p_sel_type();
    const char *drv = p_sel_drv();
    const char *id_v1 = p_id_v1(token);
    uint32_t api_raw = p_api_raw(0);
    int64_t mem_bytes = p_dev_mem(0);
    int64_t drv_hash = p_sel_hash();

    CHECK(name && name[0] != '\0');
    CHECK(type && type[0] != '\0');
    CHECK(drv && drv[0] != '\0');
    CHECK(drv_hash > 0);
    CHECK(id_v1 && strncmp(id_v1, "v1:", 3) == 0 && strlen(id_v1) >= 68);
    /* Stale token must be rejected */
    const char *bad_id = p_id_v1(token + 777);
    CHECK(bad_id == NULL || bad_id[0] == '\0');

    int64_t core_ver = p_core_v1(token);
    int64_t queue_v1 = p_queue_v1(token);
    int64_t lim0 = p_limits_v1(token, 0);
    int64_t lim1 = p_limits_v1(token, 1);
    int64_t lim2 = p_limits_v1(token, 2);
    int64_t lim3 = p_limits_v1(token, 3);
    int64_t lim4 = p_limits_v1(token, 4);
    int64_t bnd0 = p_bounds_v1(token, 0);
    int64_t bnd1 = p_bounds_v1(token, 1);
    int64_t fp32 = p_fp32_v1(token);
    printf("Device[0]: name=\"%s\" type=\"%s\" api=0x%08x vram_mb=%lld\n",
           name, type, api_raw, (long long)(mem_bytes / (1024LL * 1024LL)));
    printf("Driver: %s (hash=%lld)\n", drv, (long long)drv_hash);
    printf("Identity: %s\n", id_v1);
    printf("Limits: core=0x%llx queue=0x%llx lim=(0x%llx,0x%llx,0x%llx,0x%llx,0x%llx) bounds=(%lld,%lld) fp32=0x%llx\n",
           (long long)core_ver, (long long)queue_v1,
           (unsigned long long)(uint64_t)lim0, (unsigned long long)(uint64_t)lim1,
           (unsigned long long)(uint64_t)lim2, (unsigned long long)(uint64_t)lim3,
           (unsigned long long)(uint64_t)lim4,
           (long long)bnd0, (long long)bnd1, (long long)fp32);
    CHECK(core_ver > 0);
    CHECK(queue_v1 > 0);
    CHECK(((uint64_t)lim0 & 0xFFFFFFFFu) > 0 && ((uint64_t)lim0 >> 32) > 0);
    CHECK(((uint64_t)lim1 & 0xFFFFFFFFu) > 0 && ((uint64_t)lim1 >> 32) > 0);
    CHECK(((uint64_t)lim2 & 0xFFFFFFFFu) > 0 && ((uint64_t)lim2 >> 32) > 0);
    CHECK(((uint64_t)lim3 & 0xFFFFFFFFu) > 0 && ((uint64_t)lim3 >> 32) > 0);
    CHECK(((uint64_t)lim4 & 0xFFFFFFFFu) > 0 && ((uint64_t)lim4 >> 32) > 0);
    CHECK(bnd0 > 0 && bnd1 > 0);
    CHECK(fp32 >= 0);

    /* Synchronous SPIR-V compute test */
    int64_t shader = p_compile_spirv((int64_t)(uintptr_t)k_filter_spirv, (int64_t)sizeof(k_filter_spirv));
    if (shader <= 0) {
        fprintf(stderr, "compile_spirv failed: %s\n", p_last_err());
        return 1;
    }
    int64_t pipe = p_create_pipe(shader, (int64_t)(uintptr_t)"main", 4, 12);
    CHECK(pipe > 0);
    int64_t ds = p_create_ds(pipe);
    CHECK(ds > 0);

    enum { N = 8 };
    uint32_t input[N] = {10u, 25u, 30u, 50u, 5u, 31u, 20u, 40u};
    uint32_t expect_mask[N] = {0u, 1u, 1u, 0u, 0u, 1u, 1u, 0u};
    uint32_t output[N] = {0};
    uint32_t push[3] = {N, 20u, 35u};

    int64_t buf = p_alloc((int64_t)sizeof(input), 0x80);
    CHECK(buf > 0);
    CHECK(p_copy_to(buf, (int64_t)(uintptr_t)input, (int64_t)sizeof(input), 0) == 1);
    CHECK(p_bind_buf(ds, 0, buf) == 1);

    int64_t cmd = p_begin();
    CHECK(cmd > 0);
    CHECK(p_bind_pipe(cmd, pipe) == 1);
    CHECK(p_bind_ds(cmd, ds) == 1);
    CHECK(p_push(cmd, pipe, (int64_t)(uintptr_t)push, (int64_t)sizeof(push)) == 1);
    CHECK(p_dispatch(cmd, 1, 1, 1) == 1);
    CHECK(p_end(cmd) == 1);
    CHECK(p_submit(cmd) == 1);
    CHECK(p_submits() >= 1);

    CHECK(p_copy_from((int64_t)(uintptr_t)output, (int64_t)sizeof(output), buf, 0) == 1);
    for (int i = 0; i < N; i++) {
        if (output[i] != expect_mask[i]) {
            fprintf(stderr, "Sync filter mismatch[%d]: got %u expect %u\n", i, output[i], expect_mask[i]);
            return 1;
        }
    }

    /* Checksum + strided + regions + copy_buffer readback */
    uint32_t rb_buf[N] = {0};
    int64_t chk1 = p_rb_chk((int64_t)(uintptr_t)rb_buf, N, buf, 0);
    int64_t chk2 = p_chk_only(buf, N, 0);
    CHECK(chk1 > 0 && chk1 == chk2);
    for (int i = 0; i < N; i++) CHECK(rb_buf[i] == expect_mask[i]);

    int64_t buf2 = p_alloc((int64_t)sizeof(input), 0x80);
    CHECK(buf2 > 0);
    CHECK(p_copy_buf(buf2, buf, (int64_t)sizeof(input)) == 1);
    uint32_t strided[4] = {0};
    /* 2 rows of 8 bytes at src_stride=16 -> elements [0,1] and [4,5] */
    CHECK(p_copy_strided((int64_t)(uintptr_t)strided, (int64_t)sizeof(strided), buf2, 0, 8, 2, 16) == 1);
    CHECK(strided[0] == 0u && strided[1] == 1u && strided[2] == 0u && strided[3] == 1u);

    uint32_t reg_out[2] = {0};
    /* Each region quad is (src_offset, row_bytes, row_count, src_stride), 32 bytes */
    int64_t rects[8] = {4, 4, 1, 4, 24, 4, 1, 4};
    CHECK(p_copy_regions((int64_t)(uintptr_t)reg_out, (int64_t)sizeof(reg_out), buf2,
                         (int64_t)(uintptr_t)rects, (int64_t)sizeof(rects)) == 1);
    CHECK(reg_out[0] == 1u && reg_out[1] == 1u);

    /* Async ring session live test */
    CHECK(p_async_sup() == 1);
    int64_t sess = p_async_create(4);
    CHECK(sess > 0);
    CHECK(p_async_orig(sess, token) == 0);
    CHECK(p_copy_to(buf, (int64_t)(uintptr_t)input, (int64_t)sizeof(input), 0) == 1);
    int64_t atok = p_async_acq(sess);
    CHECK(atok > 0);
    int64_t acmd = p_async_cmd(sess, atok);
    CHECK(acmd > 0);
    CHECK(p_bind_pipe(acmd, pipe) == 1);
    CHECK(p_bind_ds(acmd, ds) == 1);
    CHECK(p_push(acmd, pipe, (int64_t)(uintptr_t)push, (int64_t)sizeof(push)) == 1);
    CHECK(p_dispatch(acmd, 1, 1, 1) == 1);
    CHECK(p_end(acmd) == 1);
    int64_t sub_fh = p_async_sub(sess, atok);
    CHECK(sub_fh > 0);
    while (p_async_poll(sess, atok) == 0) {
        /* wait for fence completion */
    }
    CHECK(p_async_poll(sess, atok) == 1);
    CHECK(p_async_ret(sess, atok) == 1);
    int64_t pub_seq = p_async_pub(sess);
    CHECK(pub_seq >= 1);
    CHECK(p_async_rcpt(sess, pub_seq) == 1);
    memset(output, 0, sizeof(output));
    CHECK(p_copy_from((int64_t)(uintptr_t)output, (int64_t)sizeof(output), buf, 0) == 1);
    for (int i = 0; i < N; i++) CHECK(output[i] == expect_mask[i]);
    CHECK(p_async_close(sess) == 1);

    CHECK(p_destroy_ds(ds) == 1);
    CHECK(p_destroy_pipe(pipe) == 1);
    CHECK(p_destroy_shader(shader) == 1);
    CHECK(p_free(buf2) == 1);
    CHECK(p_free(buf) == 1);
    CHECK(p_shutdown() == 1);
    close_lib(lib);

    printf("vulkan_runtime_provider_amd_live_test: PASS (sync+async+readback+strided+regions)\n");
    return 0;
#endif
}
